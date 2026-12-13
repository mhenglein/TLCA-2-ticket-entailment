import Ticket.Replay
import Ticket.TypedSharp
import Ticket.Small

/-! A fresh binder lets us use all the padding. The extra functions
leave only one label, already present in the rigid component. -/
namespace Ticket.TypedSharp

theorem weave (pre middle post : Ctx) :
    Merge middle (pre ++ post) (pre ++ (middle ++ post)) := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    induction middle with
    | nil => exact (Merge.empty post).swap
    | cons _ _ ih => exact .left ih
  | cons _ _ ih => exact .right ih

/-- Each padding position receives a separate older binary function. -/
def helpers (z : Ctx) := (z.map (· ⟶ c)).reverse

private theorem helper_step (x : Ty) (z : Ctx) :
    Merge [x,x ⟶ c] (z ++ helpers z) ((x :: z) ++ helpers (x :: z)) := by
  have e : Merge [x ⟶ c] (z ++ helpers z) ((z ++ helpers z) ++ [x ⟶ c]) := by
    simpa using weave (z ++ helpers z) [x ⟶ c] []
  simpa only [helpers,List.map_cons,List.reverse_cons,List.cons_append,List.append_assoc] using
    (Merge.left (a := x) e)

theorem pad (z ts : Ctx) (hc : c ∈ ts) :
    ∃ (n : Nat) (f g : F), Generated false (p :: (z ++ helpers z)) p n f ∧
      Peel p f (z ++ helpers z) g ∧ Tags ts g := by
  induction z with
  | nil =>
    refine ⟨_,_,_,.neu .var,.leaf,?_⟩
    intro _ _ _ j
    cases j
  | cons x z ih =>
    obtain ⟨_,_,_,u,d,h⟩ := ih
    have e := helper_step x z
    refine ⟨_,_,_,.neu (.app (.app .var (.neu .var) (.right (.left .nil))) u (.right e)),
      .nodeR (.node .leaf .leaf (.right (.left .nil))) d e,?_⟩
    intro _ _ _ j
    cases j with
    | pl i =>
      cases i with
      | here => exact hc
      | nl t | nr t => cases t
    | pr i => exact h i

theorem attach {l r z ts : Ctx} {n : Nat} {f : F}
    (d : Generated true l c n f) (tg : Tags ts f) (hc : c ∈ ts)
    (e : Merge l (r ++ helpers r) z) :
    ∃ (m : Nat) (g : F), Generated false z c m (.par f g) ∧ Tags ts (.par f g) := by
  obtain ⟨_,_,_,u,b,h⟩ := pad r ts hc
  refine ⟨_,_,.lam (.neu (.app d u (.right e))) (.nodeR d.plain b e),?_⟩
  intro _ _ _ j
  cases j with
  | pl i => exact tg i
  | pr i => exact h i

theorem required {l z : Ctx} {f g : F} (rigid : ∀ u, Run f u → u = l)
    (absent : ¬ l.Sublist z) : ∀ v, Run (.par f g) v → ¬ v.Sublist z := by
  intro v r w
  cases r with
  | par x _ e => exact absent ((rigid _ x) ▸ (e.subL.trans w))

theorem min_labels {f : F} {w v ts : Ctx} {m : Nat} (d : Plain f w)
    (e : Ext m w v) (h : ∀ u, Run f u → ¬ u.Sublist v) (tg : Tags ts f) :
    m ≤ ts.length := by
  apply Nat.le_of_not_gt
  intro i
  obtain ⟨u,r,j⟩ := weak ts f tg d (fun _ l s => e (Nat.le_trans l i) s)
  exact h u r j

def Separates (m : Nat) (w v : Ctx) (c : Ty) : Prop :=
  Ext m w v ∧ Ext m v w ∧ Prov (close w c) ∧
  (∀ ts : Ctx, ts.length < m → Transfers ts w v) ∧
  ∃ (ts : Ctx) (f : F) (n : Nat), ts.Nodup ∧ ts.length = m ∧ Tags ts f ∧
    Generated false w c n f ∧ Witness NF (close w c).subs false w c n f ∧
    (∀ u, Run f u → ¬ u.Sublist v) ∧ (∀ us, Tags us f → m ≤ us.length)

theorem separate {m n : Nat} {w v ts : Ctx} {c : Ty} {f : F}
    (eq : Ext m w v ∧ Ext m v w) (nd : ts.Nodup) (len : ts.length = m)
    (tags : Tags ts f) (d : Generated false w c n f) (h : ∀ u, Run f u → ¬ u.Sublist v) :
    Separates m w v c := by
  refine ⟨eq.1,eq.2,d.normal.sound,?_,ts,f,n,nd,len,tags,d,d.forClosure,h,
    fun _ => min_labels d.plain eq.1 h⟩
  intro us i g hg r
  exact weak us g hg r (fun _ l s => eq.1 (Nat.le_trans l i) s)

theorem zero_case (x : Ty) : Separates 0 [x] [] x := by
  refine separate (ts := []) ⟨?_,?_⟩ (by simp) rfl (by intro _ _ _ j; cases j) (.neu .var) ?_
  · intro u h _
    have z := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    rw [z]
    exact .slnil
  · intro _ _ i
    exact i.trans (List.nil_sublist _)
  · intro u r
    cases r
    simp

theorem close_order (u : Ctx) (c : Ty) (d : Nat) :
    (close u c).order ≤ d ↔ c.order ≤ d ∧ ∀ x ∈ u, x.order < d := by
  induction u generalizing c with
  | nil => simp [close]
  | cons y u ih =>
    simp only [close,ih,Ty.order,Nat.max_le,List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩


private theorem bit_order {x : Ty} (h : x ∈ [a,b]) : x.order = 0 := by
  simp at h
  rcases h with rfl | rfl <;> rfl

private theorem fold_order {z : Ctx} (h : z ⊆ [a,b]) :
    (z.foldr (· ⟶ ·) c).order = 1 := by
  induction z with
  | nil => rfl
  | cons x z ih =>
    obtain ⟨u,v⟩ := List.cons_subset.mp h
    rw [List.foldr_cons,Ty.order,bit_order u,ih v]
    rfl

def suffix (m : Nat) := helpers (pairs (m-1) ++ pairs m)
def w (m : Nat) := source m ++ suffix m
def v (m : Nat) := target m ++ suffix m

theorem source_order (m : Nat) : (close (w m) c).order = 2 := by
  have h : (H m).order = 1 := fold_order (by simpa [t] using alt_mem (m-1))
  apply Nat.le_antisymm
  · rw [close_order]
    refine ⟨by decide,?_⟩
    intro x i
    simp only [w,source,List.mem_append,List.mem_singleton] at i
    rcases i with (((j | j) | j) | j) | j
    · rw [bit_order (pairs_mem _ j)]; decide
    · rw [bit_order (alt_mem _ j)]; decide
    · rw [j,h]; decide
    · rw [bit_order (pairs_mem _ j)]; decide
    · simp only [suffix,helpers,List.mem_reverse,List.mem_map] at j
      obtain ⟨y,k,rfl⟩ := j
      have bnd := List.append_subset.mpr ⟨pairs_mem (m-1),pairs_mem m⟩
      rw [Ty.order,bit_order (bnd k)]
      decide
  · have i := (close_order (w m) c _).mp (Nat.le_refl _)
    have g := i.2 (H m) (by simp [w,source])
    rw [h] at g
    exact g

theorem ext_suffix {l r : Ctx} {m : Nat} (h : Ext m l r) (s : Ctx) :
    Ext m (l ++ s) (r ++ s) := by
  intro u j i
  obtain ⟨x,y,rfl,b,d⟩ := sublist_append_split i
  rw [List.length_append] at j
  exact (h (by omega) b).append d

theorem suffix_excludes {m : Nat} (hm : 2 ≤ m) : ∀ q ∈ suffix m, q ≠ H m := by
  intro q i
  simp only [suffix,helpers,List.mem_reverse,List.mem_map] at i
  obtain ⟨x,_,rfl⟩ := i
  intro e
  have g := congrArg rdepth e
  simp only [H,depth_fold,List.length_reverse,t,Sharp.alt_length] at g
  have j : rdepth (x ⟶ c) = 2 := rfl
  omega

theorem typed_sharp {m : Nat} (hm : 2 ≤ m) : Separates m (w m) (v m) c := by
  obtain ⟨ts,f,_,nd,len,hc,tags,d,rigid⟩ := typed_chain (show 1 ≤ m by omega)
  have e : Merge (t m ++ [H m]) ((pairs (m-1) ++ pairs m) ++ suffix m) (w m) := by
    simpa only [w,source,List.append_assoc] using
      weave (pairs (m-1)) (t m ++ [H m]) (pairs m ++ suffix m)
  obtain ⟨_,_,u,tg⟩ := attach d tags hc e
  obtain ⟨e₁,e₂⟩ := equal_profiles (show 1 ≤ m by omega)
  exact separate ⟨ext_suffix e₁ _,ext_suffix e₂ _⟩ nd len tg u
    (required rigid (test_not_target m (suffix_excludes hm)))

theorem swap_one (x y : Ty) : Ext 1 [x,y] [y,x] := by
  intro u len i
  match u with
  | [] => exact List.nil_sublist _
  | [z] => simp at i ⊢; exact i.symm
  | _ :: _ :: _ => simp at len

theorem one_case : Separates 1 [a,H 1] [H 1,a] c := by
  obtain ⟨_,_,_,nd,len,_,tags,d,rigid⟩ := typed_chain (Nat.le_refl 1)
  refine separate ⟨swap_one _ _,swap_one _ _⟩ nd len tags (.neu d) ?_
  intro u i j
  rw [rigid u i] at j
  have he := j.eq_of_length (by rfl)
  exact (H_ne 1).1 (List.cons.inj he).1.symm

theorem all_sizes (m : Nat) :
    ∃ u z x, (close u x).order ≤ 2 ∧ Separates m u z x := by
  match m with
  | 0 => exact ⟨[p],[],p,by decide,zero_case p⟩
  | 1 => exact ⟨_,_,_,by decide,one_case⟩
  | n+2 => exact ⟨_,_,_,Nat.le_of_eq (source_order _),typed_sharp (by omega)⟩

private theorem first_order {k : Bool} {u : Ctx} {x : Ty} {n : Nat} {f : F}
    (d : Generated k u x n f) (h : (close u x).order ≤ 1) :
    f = .emp ∨ ∃ y, f = .leaf y := by
  induction d with
  | var => exact .inr ⟨_,rfl⟩
  | app d _ e _ _ =>
    obtain ⟨y,i,j⟩ := d.normal.head rfl
    have l := ((close_order _ _ _).mp h).2 y (e.merge.subL.mem i)
    have r := Boundary.spine_order j
    rw [Ty.order] at r
    omega
  | neu _ ih => exact ih h
  | lam _ e ih =>
    rcases ih h with rfl | ⟨_,rfl⟩
    · cases e
    · cases e; exact .inl rfl

theorem least_order {u z : Ctx} {x : Ty} {m : Nat} (hm : 1 ≤ m)
    (s : Separates m u z x) : 2 ≤ (close u x).order := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨_,f,_,_,_,_,d,_,_,lower⟩ := s.2.2.2.2
  have small := first_order d (show (close u x).order ≤ 1 by omega)
  have tg : Tags [] f := by
    intro _ _ _ i
    rcases small with rfl | ⟨_,rfl⟩ <;> cases i
  exact Nat.not_le_of_lt hm (lower [] tg)

/-- The palette is exact. Any listed but unused label could be deleted. -/
theorem exact_labels {ts : Ctx} {f : F} {m : Nat} (len : ts.length = m)
    (h : Tags ts f) (minimum : ∀ us, Tags us f → m ≤ us.length) (b : Ty) :
    b ∈ ts ↔ ∃ l r, Under b l r f := by
  constructor
  · intro i
    apply Classical.byContradiction
    intro missing
    have g : Tags (ts.erase b) f := by
      intro x l r j
      have ne : x ≠ b := by
        rintro rfl
        exact missing ⟨_,_,j⟩
      exact (List.mem_erase_of_ne ne).mpr (h j)
    have k := minimum _ g
    rw [List.length_erase_of_mem i] at k
    have := List.length_pos_of_mem i
    omega
  · rintro ⟨_,_,j⟩
    exact h j

theorem exact_two {m : Nat} (hm : 1 ≤ m) :
    ∃ (u z : Ctx) (x : Ty) (f : F) (n : Nat) (ts : Ctx),
      (close u x).order = 2 ∧ Prov (close u x) ∧ Ext m u z ∧ Ext m z u ∧
      Generated false u x n f ∧ Witness NF (close u x).subs false u x n f ∧
      ts.Nodup ∧ ts.length = m ∧ (∀ b, b ∈ ts ↔ ∃ l r, Under b l r f) ∧
      (∀ v, Run f v → ¬ v.Sublist z) ∧ (∀ us : Ctx, us.length < m → Transfers us u z) := by
  obtain ⟨u,z,x,le,s⟩ := all_sizes m
  have eq := Nat.le_antisymm le (least_order hm s)
  obtain ⟨i,j,p,t,ts,f,n,nd,len,h,d,w,no,g⟩ := s
  exact ⟨u,z,x,f,n,ts,eq,p,i,j,d,w,nd,len,exact_labels len h g,no,t⟩

end Ticket.TypedSharp
