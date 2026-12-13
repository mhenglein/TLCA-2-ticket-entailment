import Ticket.Shapes

/-! One order-three target separates arbitrarily many subtrees.
The shape forgets contexts, variable identities and merge witnesses. -/
namespace Ticket.Boundary

namespace Counter

def p : Ty := .atom 0

def F : Ty := (p ⟶ p) ⟶ p

def G : Ty := p ⟶ p ⟶ p

def A : Ty := F ⟶ G ⟶ p

def spine (o : Ty → α) : Nat → Shape α
  | 0 => .neu (o p) (.var (o p))
  | n + 1 =>
      .neu (o p)
        (.app (o p) (o p)
          (.app (o p) (o (p ⟶ p)) (.var (o G)) (.neu (o p) (.var (o p))))
          (spine o n))

def wrap (o : Ty → α) : Nat → Shape α → Shape α
  | 0, t => t
  | n + 1, t =>
      .neu (o p)
        (.app (o (p ⟶ p)) (o p) (.var (o F))
          (.lam (o p) (o p) (wrap o n t)))

def family (o : Ty → α) (n m : Nat) : Shape α :=
  .lam (o F) (o (G ⟶ p))
    (.lam (o G) (o p) (wrap o n (spine o (m-1))))

def pCount (xs : Ctx) : Nat :=
  (xs.filter (· == p)).length

def shapeLeaves : Shape α → Nat
  | .var _ => 1
  | .app _ _ l r => shapeLeaves l + shapeLeaves r
  | .neu _ t | .lam _ _ t => shapeLeaves t

theorem pCount_le_length (xs : Ctx) : pCount xs ≤ xs.length := by
  induction xs with
  | nil => simp [pCount]
  | cons x xs ih =>
      unfold pCount at *
      simp only [List.filter, List.length_cons]
      split
      · simp only [List.length_cons]
        exact Nat.succ_le_succ ih
      · exact Nat.le_trans ih (Nat.le_succ _)

theorem pCount_merge_le {l r z : Ctx} (e : Merge l r z) :
    pCount z ≤ pCount l + pCount r := by
  induction e with
  | nil => simp [pCount]
  | left e ih =>
      unfold pCount at *
      simp only [List.filter]
      split
      · simp only [List.length_cons]
        omega
      · omega
  | right e ih =>
      unfold pCount at *
      simp only [List.filter]
      split
      · simp only [List.length_cons]
        omega
      · omega
  | both e ih =>
      unfold pCount at *
      simp only [List.filter]
      split
      · simp only [List.length_cons]
        omega
      · omega

theorem pCount_tail_le (a : Ty) (l : Ctx) :
    pCount l ≤ pCount (a :: l) := by
  unfold pCount
  simp only [List.filter]
  split
  · simp only [List.length_cons]
    omega
  · omega

theorem pCount_zero_of_no_p {l : Ctx}
    (h : ∀ a ∈ l, a ≠ p) : pCount l = 0 := by
  simpa [pCount] using h

theorem pCount_merge_left_zero {l r z : Ctx}
    (hl : pCount l = 0) (e : Merge l r z) :
    pCount r = pCount z := by
  induction e with
  | nil => simp [pCount] at hl ⊢
  | @left l r z a e ih =>
      cases hbeq : (a == p) with
      | false =>
          have hno : ∀ x ∈ l, x ≠ p := by
            simpa [pCount, hbeq] using hl
          have hleft := pCount_zero_of_no_p hno
          simpa [pCount, hbeq] using ih hleft
      | true =>
          simp [pCount, hbeq] at hl
  | @right l r z a e ih =>
      cases hbeq : (a == p) with
      | false =>
          have hi := ih hl
          simpa [pCount, hbeq] using hi
      | true =>
          have hi := ih hl
          simpa [pCount, hbeq] using congrArg Nat.succ hi
  | @both l r z a e ih =>
      cases hbeq : (a == p) with
      | false =>
          have hno : ∀ x ∈ l, x ≠ p := by
            simpa [pCount, hbeq] using hl
          have hleft := pCount_zero_of_no_p hno
          simpa [pCount, hbeq] using ih hleft
      | true =>
          simp [pCount, hbeq] at hl

theorem pCount_build {t : Shape α} {k : Bool} {z : Ctx} {a : Ty}
    (h : Builds o t k z a) : pCount z ≤ shapeLeaves t := by
  induction h with
  | @var a' => simpa [shapeLeaves, pCount] using (pCount_le_length ([a'] : Ctx))
  | app f u e ihf ihu =>
      simp only [shapeLeaves]
      have hm := pCount_merge_le e.merge
      omega
  | neu t ih => simpa [shapeLeaves] using ih
  | lam t ih => exact Nat.le_trans (pCount_tail_le _ _) ih

theorem pCount_var_arrow {x : α} {z : Ctx} {a b : Ty}
    (h : Builds o (.var x) true z (a ⟶ b)) : pCount z = 0 := by
  cases h
  simp [pCount, p]

theorem pCount_app_bound {x y : α} {t u : Shape α}
    {z : Ctx} {b : Ty} {lo ro : Nat}
    (h : Builds o (.app x y t u) true z b)
    (hf : ∀ {l a}, Builds o t true l (a ⟶ b) → pCount l ≤ lo)
    (hu : ∀ {r a}, Builds o u false r a → pCount r ≤ ro) :
    pCount z ≤ lo + ro := by
  cases h with
  | app f v e =>
      have hfl := hf f
      have hvr := hu v
      have hm := pCount_merge_le e.merge
      omega

theorem pCount_neu_app_bound {x y w : α} {t u : Shape α}
    {z : Ctx} {b : Ty} {lo ro : Nat}
    (h : Builds o (.neu x (.app y w t u)) false z b)
    (hf : ∀ {l a}, Builds o t true l (a ⟶ b) → pCount l ≤ lo)
    (hu : ∀ {r a}, Builds o u false r a → pCount r ≤ ro) :
    pCount z ≤ lo + ro := by
  cases h with
  | neu q => exact pCount_app_bound q hf hu

def pctx (n : Nat) : Ctx := List.replicate n p

def ctxG (n : Nat) : Ctx := pctx n ++ [G]

def ctxGF (n : Nat) : Ctx := pctx n ++ [G, F]

theorem ctxG_succ (n : Nat) : ctxG (n + 1) = p :: ctxG n := by
  simp [ctxG, pctx, List.replicate_succ]

theorem ctxGF_succ (n : Nat) : ctxGF (n + 1) = p :: ctxGF n := by
  simp [ctxGF, pctx, List.replicate_succ]

theorem shareMerge : (n : Nat) →
    Merge [p, G] (ctxG (n+1)) (ctxG (n+1))
  | 0 => .both (.both .nil)
  | n+1 => .right (shareMerge n)

theorem freshMerge : (n : Nat) →
    Merge [p, G] (ctxG (n+1)) (ctxG (n+2))
  | 0 => .left (.right (.both .nil))
  | n+1 => .right (freshMerge n)

theorem rshare : (n : Nat) →
    RMerge [p, G] (ctxG (n+1)) (ctxG (n+1))
  | 0 => .both (.both .nil)
  | n+1 => .right (shareMerge n)

theorem rfresh : (n : Nat) →
    RMerge [p, G] (ctxG (n+1)) (ctxG (n+2))
  | 0 => .right (.left (.both .nil))
  | n+1 => .right (freshMerge n)

theorem pCount_rmerge_left_zero {l r z : Ctx}
    (hl : pCount l = 0) (e : RMerge l r z) :
    pCount r = pCount z := by
  induction e with
  | nil => simp [pCount] at hl ⊢
  | @right l r z a e =>
      have hi := pCount_merge_left_zero hl e
      cases hbeq : (a == p) <;> simpa [pCount, hbeq] using hi
  | @both l r z a e =>
      have hno : ∀ x ∈ l, x ≠ p := by
        simpa [pCount] using (show ∀ x ∈ l, x ≠ p from (by
          have h := (by simpa [pCount] using hl : ¬a = p ∧ ∀ x ∈ l, x ≠ p)
          exact h.2))
      have hleft := pCount_zero_of_no_p hno
      have hi := pCount_merge_left_zero hleft e
      cases hbeq : (a == p) <;> simpa [pCount, hbeq] using hi

theorem build_var_ctx {x : α} {z : Ctx} {a : Ty}
    (h : Builds o (.var x) true z a) : z = [a] := by
  cases h
  rfl

theorem build_lam_inner {x y : α} {t : Shape α} {z : Ctx} {a b : Ty}
    (h : Builds o (.lam x y t) false z (a ⟶ b)) :
    Builds o t false (a :: z) b := by
  cases h
  exact ‹Builds o t false (_ :: _) _›

theorem build_neu_app_data {x y w : α} {t u : Shape α}
    {z : Ctx} {b : Ty}
    (h : Builds o (.neu x (.app y w t u)) false z b) :
    ∃ a l r, Builds o t true l (a ⟶ b) ∧
      Builds o u false r a ∧ RMerge l r z := by
  cases h with
  | neu q =>
    cases q with
    | app f v e => exact ⟨_, _, _, f, v, e⟩

theorem arrow_mem_ctxGF {q : Nat} {a : Ty}
    (h : a ⟶ p ∈ ctxGF q) : a = p ⟶ p := by
  simp [ctxGF, pctx] at h
  rcases h with h | h
  · simp [p] at h
  · rcases h with h | h
    · cases h
    · cases h
      rfl

def gHead (o : Ty → α) : Shape α :=
  .app (o p) (o (p ⟶ p)) (.var (o G)) (.neu (o p) (.var (o p)))

theorem gHead_build (o : Ty → α) :
    Builds o (gHead o) true [p, G] (p ⟶ p) := by
  exact .app .var (.neu .var) (.right (.left .nil))

theorem gHead_pcount (o : Ty → α) {z : Ctx} {a b : Ty}
    (h : Builds o (gHead o) true z (a ⟶ b)) : pCount z ≤ 1 := by
  have h' := pCount_app_bound (h := h) (lo := 0) (ro := 1)
    (by
      intro l c f
      have hf := pCount_var_arrow f
      omega)
    (by
      intro r c v
      have hv := pCount_build v
      simpa [shapeLeaves] using hv)
  omega

theorem spine_pcount (o : Ty → α) {k : Nat} {z : Ctx} {a : Ty}
    (h : Builds o (spine o k) false z a) : pCount z ≤ k + 1 := by
  induction k generalizing z a with
  | zero =>
    have hb := pCount_build h
    simpa [shapeLeaves, spine] using hb
  | succ k ih =>
    rw [show spine o (k+1) =
      .neu (o p) (.app (o p) (o p) (gHead o) (spine o k)) by rfl] at h
    have hb := pCount_neu_app_bound (h := h)
      (lo := 1) (ro := k+1)
      (by
        intro l c f
        exact gHead_pcount o f)
      (by
        intro r c v
        exact ih v)
    omega

theorem spine_build (o : Ty → α) {k q : Nat}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (h : q ≤ k + 1) :
    Builds o (spine o k) false (ctxG q) p := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      have hq' : q = 1 ∨ q = 2 := by omega
      rcases hq' with rfl | rfl
      · rw [show spine o 1 =
          .neu (o p) (.app (o p) (o p) (gHead o) (spine o 0)) by rfl]
        exact .neu (.app (gHead_build o) (.neu .var)
          (.both (.left .nil)))
      · rw [show spine o 1 =
          .neu (o p) (.app (o p) (o p) (gHead o) (spine o 0)) by rfl]
        exact .neu (.app (gHead_build o) (.neu .var)
          (.right (.left (.left .nil))))
    | succ k =>
      have hq' : q = 1 ∨ 2 ≤ q := by omega
      rcases hq' with rfl | hq'
      · rw [show spine o (k + 2) =
          .neu (o p) (.app (o p) (o p) (gHead o) (spine o (k+1))) by rfl]
        exact .neu (.app (gHead_build o)
          (spine_build o (Nat.succ_pos _) (by omega) (by omega)) (rshare 0))
      · let q' := q - 1
        have hqpos : 1 ≤ q' := by dsimp [q']; omega
        have hqle : q' ≤ k + 2 := by dsimp [q']; omega
        rw [show spine o (k + 2) =
          .neu (o p) (.app (o p) (o p) (gHead o) (spine o (k+1))) by rfl]
        have right := spine_build o (by omega : 1 ≤ k+1) hqpos hqle
        have merge : RMerge [p,G] (ctxG q') (ctxG q) := by
          dsimp [q']
          cases q with
          | zero => omega
          | succ q =>
            cases q with
            | zero => omega
            | succ q =>
              simpa using (rfresh q)
        exact .neu (.app (gHead_build o) right merge)

theorem wrap_bound (o : Ty → α) {q n m : Nat} {z : Ctx}
    (hm : 2 ≤ m) (hz : z ⊆ ctxGF q) (hp : pCount z = q)
    (h : Builds o (wrap o n (spine o (m-1))) false z p) :
    q + n ≤ m := by
  induction n generalizing q z with
  | zero =>
      have hs : Builds o (spine o (m-1)) false z p := by
        simpa [wrap] using h
      have hb := spine_pcount o hs
      omega
  | succ n ih =>
      rw [show wrap o (Nat.succ n) (spine o (m-1)) =
        .neu (o p)
          (.app (o (p ⟶ p)) (o p) (.var (o F))
            (.lam (o p) (o p) (wrap o n (spine o (m-1))))) by rfl] at h
      obtain ⟨a, l, r, hf, hu, e⟩ := build_neu_app_data h
      have hl : l = [a ⟶ p] := build_var_ctx hf
      have hmem : a ⟶ p ∈ ctxGF q := by
        apply hz
        apply e.merge.subL.subset
        simp [hl]
      have ha : a = p ⟶ p := arrow_mem_ctxGF hmem
      rw [ha] at hu
      have hbody : Builds o (wrap o n (spine o (m-1))) false
          (p :: r) p := build_lam_inner hu
      have hlzero : pCount l = 0 := by
        rw [hl, ha]
        simp [pCount, p]
      have hpr : pCount r = pCount z :=
        pCount_rmerge_left_zero hlzero e
      have hprq : pCount r = q := hpr.trans hp
      have hrz : r ⊆ ctxGF q := List.Subset.trans e.merge.subR.subset hz
      have hsub : p :: r ⊆ ctxGF (q + 1) := by
        rw [ctxGF_succ]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (hrz hx)
      have hpc : pCount (p :: r) = q + 1 := by
        change Nat.succ (pCount r) = q + 1
        omega
      have hi := ih hsub hpc hbody
      omega

theorem mergeF : (q : Nat) →
    Merge [F] (ctxG q) (ctxGF q)
  | 0 => .right (.left .nil)
  | q+1 => .right (mergeF q)

theorem rmergeF : (q : Nat) →
    RMerge [F] (ctxG q) (ctxGF q)
  | 0 => .right (.left .nil)
  | q+1 => .right (mergeF q)

theorem mergeFShare : (q : Nat) →
    Merge [F] (ctxGF q) (ctxGF q)
  | 0 => .right (.both .nil)
  | q+1 => .right (mergeFShare q)

theorem rmergeFShare : (q : Nat) →
    RMerge [F] (ctxGF q) (ctxGF q)
  | 0 => .right (.both .nil)
  | q+1 => .right (mergeFShare q)

theorem wrap_build (o : Ty → α) {q n m : Nat}
    (hm : 2 ≤ m) (hpos : 1 ≤ q + n) (hcount : q + n ≤ m) :
    Builds o (wrap o n (spine o (m-1))) false
      (if n = 0 then ctxG q else ctxGF q) p := by
  cases n with
  | zero =>
    have hq : 1 ≤ q := by omega
    have hk : 1 ≤ m - 1 := by omega
    have hs := spine_build o hk hq (by omega : q ≤ (m-1)+1)
    simpa [wrap] using hs
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero _)]
    have hpos' : 1 ≤ (q+1) + n := by omega
    have hcount' : (q+1) + n ≤ m := by omega
    by_cases hn : n = 0
    · subst n
      have inner := wrap_build o (q := q+1) (n := 0) (m := m) hm hpos' hcount'
      have inner' : Builds o (wrap o 0 (spine o (m-1))) false
          (p :: ctxG q) p := by
        simpa [ctxG_succ] using inner
      have lam : Builds o
          (.lam (o p) (o p) (wrap o 0 (spine o (m-1)))) false
          (ctxG q) (p ⟶ p) := .lam inner'
      have app : Builds o
          (.app (o (p ⟶ p)) (o p) (.var (o F))
            (.lam (o p) (o p) (wrap o 0 (spine o (m-1))))) true
          (ctxGF q) p := .app .var lam (rmergeF q)
      simpa [wrap] using (show Builds o
          (.neu (o p)
            (.app (o (p ⟶ p)) (o p) (.var (o F))
              (.lam (o p) (o p) (wrap o 0 (spine o (m-1)))))) false
          (ctxGF q) p from .neu app)
    · have inner := wrap_build o (q := q+1) (n := n) (m := m) hm hpos' hcount'
      have inner' : Builds o (wrap o n (spine o (m-1))) false
          (p :: ctxGF q) p := by
        rw [if_neg hn] at inner
        simpa [ctxGF_succ] using inner
      have lam : Builds o
          (.lam (o p) (o p) (wrap o n (spine o (m-1)))) false
          (ctxGF q) (p ⟶ p) := .lam inner'
      have app : Builds o
          (.app (o (p ⟶ p)) (o p) (.var (o F))
            (.lam (o p) (o p) (wrap o n (spine o (m-1))))) true
          (ctxGF q) p := .app .var lam (rmergeFShare q)
      simpa [wrap] using (show Builds o
          (.neu (o p)
            (.app (o (p ⟶ p)) (o p) (.var (o F))
              (.lam (o p) (o p) (wrap o n (spine o (m-1)))))) false
          (ctxGF q) p from .neu app)

theorem family_valid_of_le (o : Ty → α) {n m : Nat}
    (hn : 1 ≤ n) (hm : 2 ≤ m) (h : n ≤ m) :
    Language o A (family o n m) := by
  have body := wrap_build o (q := 0) (n := n) (m := m) hm (by omega) (by omega)
  rw [if_neg (by omega : ¬n = 0)] at body
  have body' : Builds o (wrap o n (spine o (m-1))) false [G,F] p := by
    simpa [ctxGF, pctx] using body
  exact .lam (.lam body')

theorem family_valid_iff (o : Ty → α) {n m : Nat}
    (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Language o A (family o n m) ↔ n ≤ m := by
  constructor
  · intro h
    change Builds o (family o n m) false [] A at h
    have houter : Builds o
        (.lam (o F) (o (G ⟶ p))
          (.lam (o G) (o p) (wrap o n (spine o (m-1))))) false
        [] (F ⟶ G ⟶ p) := by
      simpa [family, A] using h
    have hmid : Builds o
        (.lam (o G) (o p) (wrap o n (spine o (m-1)))) false
        [F] (G ⟶ p) := build_lam_inner houter
    have hbody : Builds o (wrap o n (spine o (m-1))) false
        [G, F] p := build_lam_inner hmid
    have hb := wrap_bound o (q := 0) hm
      (by simp [ctxGF, pctx])
      (by simp [pCount, p, G, F])
      hbody
    omega
  · exact family_valid_of_le o hn hm

end Counter

end Ticket.Boundary
