import Std

/- Ticket/Core.lean -/

/-! The four schemes of TLCA 2. Contexts list the most recent variable first. -/
namespace Ticket

inductive Ty where
  | atom : Nat → Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr, BEq, Inhabited

infixr:60 " ⟶ " => Ty.arr
abbrev Ctx := List Ty

inductive Prov : Ty → Prop where
  | i {a} : Prov (a ⟶ a)
  | b {a b c} : Prov ((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b)
  | bp {a b c} : Prov ((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c)
  | w {a b} : Prov ((a ⟶ a ⟶ b) ⟶ a ⟶ b)
  | mp {a b} : Prov (a ⟶ b) → Prov a → Prov b

inductive Merge : Ctx → Ctx → Ctx → Prop where
  | nil : Merge [] [] []
  | left {l r z a} : Merge l r z → Merge (a :: l) r (a :: z)
  | right {l r z a} : Merge l r z → Merge l (a :: r) (a :: z)
  | both {l r z a} : Merge l r z → Merge (a :: l) (a :: r) (a :: z)

inductive RMerge : Ctx → Ctx → Ctx → Prop where
  | nil : RMerge [] [] []
  | right {l r z a} : Merge l r z → RMerge l (a :: r) (a :: z)
  | both {l r z a} : Merge l r z → RMerge (a :: l) (a :: r) (a :: z)

theorem RMerge.merge {l r z} (h : RMerge l r z) : Merge l r z := by
  cases h with
  | nil => exact .nil
  | right e => exact .right e
  | both e => exact .both e

/-- The flag is true for neutral (variable-headed) proofs, false for all normal proofs.
The final index is an upper bound on the number of proof nodes. -/
inductive NF : Bool → Ctx → Ty → Nat → Prop where
  | var {a} : NF true [a] a 1
  | app {a b l r z n m} : NF true l (a ⟶ b) n → NF false r a m →
      RMerge l r z → NF true z b (n + m + 1)
  | neu {l a n} : NF true l a n → NF false l a (n+1)
  | lam {l a b n} : NF false (a :: l) b n → NF false l (a ⟶ b) (n+1)

end Ticket

/- Ticket/Basic.lean -/

namespace Ticket

/-! Direct normal inhabitants for the four axiom schemes.  These are the
    usual beta-normal forms of I, B, B' and W. -/

theorem normI (a : Ty) : ∃ n, NF false [] (a ⟶ a) n :=
  ⟨3, .lam (.neu .var)⟩

theorem normB (a b c : Ty) : ∃ n, NF false []
    ((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b) n := by
  let gx : NF true [c, c ⟶ a] a 4 :=
    .app (.var) (.neu .var) (.right (.left .nil))
  let fgx : NF false [c, c ⟶ a, a ⟶ b] b 8 :=
    .neu (.app (.var) (.neu gx) (.right (.right (.left .nil))))
  exact ⟨11, .lam (.lam (.lam fgx))⟩

theorem normBp (a b c : Ty) : ∃ n, NF false []
    ((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c) n := by
  let m : Merge [b ⟶ c] [a ⟶ b] [b ⟶ c, a ⟶ b] :=
    .left (.right .nil)
  let rm : RMerge [b ⟶ c] [a, a ⟶ b] [a, b ⟶ c, a ⟶ b] :=
    .right m
  let fx : NF true [a, a ⟶ b] b 4 :=
    .app (.var) (.neu .var) (.right (.left .nil))
  let gfx : NF false [a, b ⟶ c, a ⟶ b] c 8 :=
    .neu (.app (.var) (.neu fx) rm)
  exact ⟨11, .lam (.lam (.lam gfx))⟩

theorem normW (a b : Ty) : ∃ n, NF false []
    ((a ⟶ a ⟶ b) ⟶ a ⟶ b) n := by
  let hx : NF true [a, a ⟶ a ⟶ b] (a ⟶ b) 4 :=
    .app (.var) (.neu .var) (.right (.left .nil))
  let hxx : NF false [a, a ⟶ a ⟶ b] b 8 :=
    .neu (.app hx (.neu .var) (.both (.left .nil)))
  exact ⟨10, .lam (.lam hxx)⟩

end Ticket

/- Ticket/Merge.lean -/

namespace Ticket
variable {l r z w : Ctx} {a b : Ty}

theorem Merge.swap (h : Merge l r z) : Merge r l z := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih
  | both _ ih => exact .both ih

theorem Merge.subL (h : Merge l r z) : l.Sublist z := by
  induction h with
  | nil => exact .slnil
  | left _ ih | both _ ih => exact ih.cons_cons _
  | right _ ih => exact ih.cons _

theorem Merge.subR (h : Merge l r z) : r.Sublist z := h.swap.subL

theorem Merge.empty (l : Ctx) : Merge l [] l := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .left ih

theorem Merge.absorb (h : l.Sublist z) : Merge z l z := by
  induction h with
  | slnil => exact .nil
  | cons _ _ ih => exact .left ih
  | cons_cons _ _ ih => exact .both ih

theorem Merge.nilR (h : Merge l [] z) : l = z := by
  induction l generalizing z with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | left e => rw [ih e]

theorem Merge.union (hl : l.Sublist w) (hr : r.Sublist w) :
    ∃ z, Merge l r z ∧ z.Sublist w := by
  induction hl generalizing r with
  | slnil => cases hr; exact ⟨[], .nil, .slnil⟩
  | cons a _ ih =>
    cases hr with
    | cons _ h =>
      obtain ⟨_, h₁, h₂⟩ := ih h
      exact ⟨_, h₁, h₂.cons _⟩
    | cons_cons _ h =>
      obtain ⟨_, h₁, h₂⟩ := ih h
      exact ⟨_, .right h₁, h₂.cons_cons _⟩
  | cons_cons a _ ih =>
    cases hr with
    | cons _ h =>
      obtain ⟨_, h₁, h₂⟩ := ih h
      exact ⟨_, .left h₁, h₂.cons_cons _⟩
    | cons_cons _ h =>
      obtain ⟨_, h₁, h₂⟩ := ih h
      exact ⟨_, .both h₁, h₂.cons_cons _⟩

theorem Merge.assoc (h : Merge l r z) {u : Ctx} (g : Merge z u w) :
    ∃ t, Merge r u t ∧ Merge l t w := by
  induction g generalizing l r with
  | nil => cases h; exact ⟨_, .nil, .nil⟩
  | right _ ih =>
    obtain ⟨_, p, q⟩ := ih h
    exact ⟨_, .right p, .right q⟩
  | left _ ih =>
    cases h with
    | left e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, p, .left q⟩
    | right e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, .left p, .right q⟩
    | both e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, .left p, .both q⟩
  | both _ ih =>
    cases h with
    | left e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, .right p, .both q⟩
    | right e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, .both p, .right q⟩
    | both e =>
      obtain ⟨_, p, q⟩ := ih e
      exact ⟨_, .both p, .both q⟩

/-- Enumerate every cover by two sublists. Try assigning a position to
the right first, so early covers leave more hypotheses for the argument.
The remaining choices give it to the function alone or to both sides. -/
def splits : Ctx → List (Ctx × Ctx)
  | [] => [([], [])]
  | a :: z => (splits z).flatMap fun (l,r) => [(l,a::r),(a::l,r),(a::l,a::r)]

theorem mem_splits : (l,r) ∈ splits z ↔ Merge l r z := by
  constructor
  · induction z generalizing l r with
    | nil => simp [splits]; rintro rfl rfl; exact .nil
    | cons a z ih =>
      simp only [splits, List.mem_flatMap, Prod.exists, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨x,y,h,e|e|e⟩ <;> cases e
      · exact .right (ih h)
      · exact .left (ih h)
      · exact .both (ih h)
  · intro h
    induction h with
    | nil => simp [splits]
    | left _ ih => exact List.mem_flatMap.mpr ⟨_, ih, by simp⟩
    | right _ ih => exact List.mem_flatMap.mpr ⟨_, ih, by simp⟩
    | both _ ih => exact List.mem_flatMap.mpr ⟨_, ih, by simp⟩

def rsplits : Ctx → List (Ctx × Ctx)
  | [] => [([], [])]
  | a :: z => (splits z).flatMap fun (l,r) => [(l,a::r),(a::l,a::r)]

theorem mem_rsplits : (l,r) ∈ rsplits z ↔ RMerge l r z := by
  constructor
  · cases z with
    | nil => simp [rsplits]; rintro rfl rfl; exact .nil
    | cons a z =>
      simp only [rsplits, List.mem_flatMap, Prod.exists, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨x,y,h,e|e⟩ <;> cases e
      · exact .right (mem_splits.mp h)
      · exact .both (mem_splits.mp h)
  · intro h
    cases h with
    | nil => simp [rsplits]
    | right e => exact List.mem_flatMap.mpr ⟨_, mem_splits.mpr e, by simp⟩
    | both e => exact List.mem_flatMap.mpr ⟨_, mem_splits.mpr e, by simp⟩

end Ticket

/- Ticket/Sound.lean -/

/-! Discharge every used variable, starting with the newest one.
This is the list version of Padovani's Lemmas 1.8-1.10. -/
namespace Ticket

def close : Ctx → Ty → Ty
  | [], a => a
  | x :: xs, a => close xs (x ⟶ a)

section
variable {a b c : Ty} {l r z : Ctx}

theorem liftArrow (h : Prov (a ⟶ b)) (z : Ctx) :
    Prov (close z a ⟶ close z b) := by
  induction z generalizing a b with
  | nil => exact h
  | cons x z ih => exact ih (Prov.mp .b h)

private theorem orient (m : Merge l r z) : RMerge l r z ∨ RMerge r l z := by
  cases m with
  | nil => exact .inl .nil
  | left h => exact .inr (.right h.swap)
  | right h => exact .inl (.right h)
  | both h => exact .inl (.both h)

private theorem joinRight (m : Merge l r z)
    (ih : ∀ {x y : Ctx} {s t : Ty}, RMerge x y z →
      Prov (close x (s ⟶ t)) → Prov (close y s) → Prov (close z t))
    (f : Prov (close l (a ⟶ b))) (u : Prov (close r (c ⟶ a))) :
    Prov (close z (c ⟶ b)) := by
  rcases orient m with h|h
  · exact ih h (.mp (liftArrow .b _) f) u
  · exact ih h (.mp (liftArrow .bp _) u) f

theorem joinArrow (m : RMerge l r z)
    (f : Prov (close l (a ⟶ b))) (u : Prov (close r a)) :
    Prov (close z b) := by
  induction z generalizing l r a b with
  | nil => cases m; exact .mp f u
  | cons c z ih =>
    cases m with
    | right e => exact joinRight e (fun h => ih h) f u
    | both e =>
      have g : Prov (close _ ((a ⟶ b) ⟶ c ⟶ b)) :=
        Prov.mp (liftArrow .bp _) u
      exact .mp (liftArrow .w z) (joinRight e.swap (fun h => ih h) g f)

theorem NF.sound {k n} (h : NF k z a n) : Prov (close z a) := by
  induction h with
  | var => exact .i
  | app _ _ m ihf ihu => exact joinArrow m ihf ihu
  | neu _ ih | lam _ ih => exact ih

end
inductive CL where
  | i | b | bp | w
  | app : CL → CL → CL
  deriving Repr

inductive Has : CL → Ty → Prop where
  | i {a} : Has .i (a ⟶ a)
  | b {a b c} : Has .b ((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b)
  | bp {a b c} : Has .bp ((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c)
  | w {a b} : Has .w ((a ⟶ a ⟶ b) ⟶ a ⟶ b)
  | app {s t a b} : Has s (a ⟶ b) → Has t a → Has (.app s t) b

theorem prov_iff_has {a : Ty} : Prov a ↔ ∃ t, Has t a := by
  constructor
  · intro h
    induction h with
    | i => exact ⟨_, .i⟩
    | b => exact ⟨_, .b⟩
    | bp => exact ⟨_, .bp⟩
    | w => exact ⟨_, .w⟩
    | mp _ _ ihf ihu =>
      obtain ⟨_, f⟩ := ihf
      obtain ⟨_, u⟩ := ihu
      exact ⟨_, .app f u⟩
  · rintro ⟨_, h⟩
    induction h with
    | i => exact .i
    | b => exact .b
    | bp => exact .bp
    | w => exact .w
    | app _ _ f u => exact .mp f u

end Ticket

/- Ticket/Normalize.lean -/

namespace Ticket

/-! Small context-composition lemmas used by hereditary substitution. -/

private theorem mergeComposeR (h : Merge l r z) (d : Merge z u w) :
    ∃ t, Merge r u t ∧ Merge l t w := Merge.assoc h d

private theorem mergeComposeL (h : Merge l r z) (d : Merge z u w) :
    ∃ t, Merge l u t ∧ Merge r t w := by
  obtain ⟨t, h₁, h₂⟩ := Merge.assoc h.swap d
  exact ⟨t, h₁, h₂⟩

/- If a context is used by both branches of a merge, a new context can be
   shared by both branches as well. -/
theorem Merge.bothCompose (h : Merge l r z) (d : Merge z u w) :
    ∃ l' r', Merge l u l' ∧ Merge r u r' ∧ Merge l' r' w := by
  induction d generalizing l r with
  | nil =>
      cases h
      exact ⟨[], [], .nil, .nil, .nil⟩
  | @left z u w x d ih =>
      cases h with
      | left h =>
          obtain ⟨l', r', p, q, e⟩ := ih h
          exact ⟨x :: l', r', .left p, q, .left e⟩
      | right h =>
          obtain ⟨l', r', p, q, e⟩ := ih h
          exact ⟨l', x :: r', p, .left q, .right e⟩
      | both h =>
          obtain ⟨l', r', p, q, e⟩ := ih h
          exact ⟨x :: l', x :: r', .left p, .left q, .both e⟩
  | @right z u w x d ih =>
      obtain ⟨l', r', p, q, e⟩ := ih h
      exact ⟨x :: l', x :: r', .right p, .right q, .both e⟩
  | @both z u w x d ih =>
      cases h with
      | left h =>
          obtain ⟨l', r', p, q, e⟩ := ih h
          exact ⟨x :: l', x :: r', .both p, .right q, .both e⟩
      | right h =>
          obtain ⟨l', r', p, q, e⟩ := ih h
          exact ⟨x :: l', x :: r', .right p, .both q, .both e⟩
      | both h =>
          obtain ⟨l', r', p, q, e⟩ := ih h
          exact ⟨x :: l', x :: r', .both p, .both q, .both e⟩

theorem RMerge.bothCompose (h : Merge l r z) (d : RMerge z u w) :
    ∃ l' r', RMerge l u l' ∧ RMerge r u r' ∧ RMerge l' r' w := by
  cases d with
  | nil =>
      cases h
      exact ⟨[], [], .nil, .nil, .nil⟩
  | @right _ _ _ x d =>
      obtain ⟨l', r', p, q, e⟩ := Merge.bothCompose h d
      exact ⟨x :: l', x :: r', .right p, .right q, .both e⟩
  | @both _ _ _ x d =>
      cases h with
      | left h =>
          obtain ⟨l', r', p, q, e⟩ := Merge.bothCompose h d
          exact ⟨x :: l', x :: r', .both p, .right q, .both e⟩
      | right h =>
          obtain ⟨l', r', p, q, e⟩ := Merge.bothCompose h d
          exact ⟨x :: l', x :: r', .right p, .both q, .both e⟩
      | both h =>
          obtain ⟨l', r', p, q, e⟩ := Merge.bothCompose h d
          exact ⟨x :: l', x :: r', .both p, .both q, .both e⟩

/- Compose the right branch of a merge with a right-merge. -/
theorem RMerge.composeR (h : Merge l r z) (d : RMerge z u w) :
    ∃ t, RMerge r u t ∧ RMerge l t w := by
  cases d with
  | nil =>
      cases h
      exact ⟨[], .nil, .nil⟩
  | @right _ _ _ x d =>
      obtain ⟨t, p, q⟩ := mergeComposeR h d
      exact ⟨x :: t, .right p, .right q⟩
  | @both _ _ _ x d =>
      cases h with
      | left h =>
          obtain ⟨t, p, q⟩ := mergeComposeR h d
          exact ⟨x :: t, .right p, .both q⟩
      | right h =>
          obtain ⟨t, p, q⟩ := mergeComposeR h d
          exact ⟨x :: t, .both p, .right q⟩
      | both h =>
          obtain ⟨t, p, q⟩ := mergeComposeR h d
          exact ⟨x :: t, .both p, .both q⟩

theorem RMerge.composeL (h : Merge l r z) (d : RMerge z u w) :
    ∃ t, RMerge l u t ∧ RMerge r t w := by
  cases d with
  | nil =>
      cases h
      exact ⟨[], .nil, .nil⟩
  | @right _ _ _ x d =>
      obtain ⟨t, p, q⟩ := mergeComposeL h d
      exact ⟨x :: t, .right p, .right q⟩
  | @both _ _ _ x d =>
      cases h with
      | left h =>
          obtain ⟨t, p, q⟩ := mergeComposeL h d
          exact ⟨x :: t, .both p, .right q⟩
      | right h =>
          obtain ⟨t, p, q⟩ := mergeComposeL h d
          exact ⟨x :: t, .right p, .both q⟩
      | both h =>
          obtain ⟨t, p, q⟩ := mergeComposeL h d
          exact ⟨x :: t, .both p, .both q⟩

def ChildRel (a : Ty) (u v v' : Ctx) : Prop :=
    v = v' ∨ ∃ p t o, v = p ++ a :: t ∧ v' = p ++ o ∧ RMerge t u o

private theorem ChildRel.cons (h : ChildRel a u v v') (x : Ty) :
    ChildRel a u (x :: v) (x :: v') := by
  rcases h with rfl | ⟨p, t, o, hv, hv', ho⟩
  · exact .inl rfl
  · right
    refine ⟨x :: p, t, o, ?_, ?_, ho⟩
    · simp [hv]
    · simp [hv']

private theorem mergeReplace (e : Merge l r (pre ++ a :: tail))
    (d : RMerge tail u out) :
    ∃ l' r', ChildRel a u l l' ∧ ChildRel a u r r' ∧
      Merge l' r' (pre ++ out) := by
  induction pre generalizing l r with
  | nil =>
      cases e with
      | left h =>
          obtain ⟨t, p, q⟩ := RMerge.composeL h d
          exact ⟨t, r, .inr ⟨[], _, t, rfl, rfl, p⟩,
            .inl rfl, q.merge.swap⟩
      | right h =>
          obtain ⟨t, p, q⟩ := RMerge.composeR h d
          exact ⟨l, t, .inl rfl, .inr ⟨[], _, t, rfl, rfl, p⟩, q.merge⟩
      | both h =>
          obtain ⟨l', r', p, q, e⟩ := RMerge.bothCompose h d
          exact ⟨l', r', .inr ⟨[], _, l', rfl, rfl, p⟩,
            .inr ⟨[], _, r', rfl, rfl, q⟩, e.merge⟩
  | cons x pre ih =>
      cases e with
      | left h =>
          obtain ⟨l', r', p, q, e⟩ := ih h
          exact ⟨x :: l', r', p.cons x, q, .left e⟩
      | right h =>
          obtain ⟨l', r', p, q, e⟩ := ih h
          exact ⟨l', x :: r', p, q.cons x, .right e⟩
      | both h =>
          obtain ⟨l', r', p, q, e⟩ := ih h
          exact ⟨x :: l', x :: r', p.cons x, q.cons x, .both e⟩

theorem RMerge.replace (e : RMerge l r (pre ++ a :: tail))
    (d : RMerge tail u out) :
    ∃ l' r', ChildRel a u l l' ∧ ChildRel a u r r' ∧
      RMerge l' r' (pre ++ out) := by
  induction pre generalizing l r with
  | nil =>
      cases e with
      | right h =>
          obtain ⟨t, p, q⟩ := RMerge.composeR h d
          exact ⟨l, t, .inl rfl, .inr ⟨[], _, t, rfl, rfl, p⟩, q⟩
      | both h =>
          obtain ⟨l', r', p, q, e⟩ := RMerge.bothCompose h d
          exact ⟨l', r', .inr ⟨[], _, l', rfl, rfl, p⟩,
            .inr ⟨[], _, r', rfl, rfl, q⟩, e⟩
  | cons x pre ih =>
      cases e with
      | right h =>
          obtain ⟨l', r', p, q, e⟩ := mergeReplace h d
          exact ⟨l', x :: r', p, q.cons x, .right e⟩
      | both h =>
          obtain ⟨l', r', p, q, e⟩ := mergeReplace h d
          exact ⟨x :: l', x :: r', p.cons x, q.cons x, .both e⟩

/-! Hereditary substitution on proofs. The only way a neutral proof can
become a lambda is through the replaced head. Its type is then no larger
than the substitution type. Thus any new cut has strictly smaller rank. -/

def Ty.weight : Ty → Nat
  | .atom _ => 1
  | .arr a b => a.weight + b.weight + 1

def Cut (a : Ty) : Prop :=
  ∀ ⦃b l r z i j⦄, NF false l (a ⟶ b) i → NF false r a j → RMerge l r z →
    ∃ n, NF false z b n

private def Result (a : Ty) (k : Bool) (z : Ctx) (b : Ty) : Prop :=
  (∃ n, NF k z b n) ∨ (b.weight ≤ a.weight ∧ ∃ n, NF false z b n)

private theorem Result.normal (h : Result a false z b) : ∃ n, NF false z b n :=
  h.elim id And.right

private theorem Result.fromNeu (h : Result a true z b) : ∃ n, NF false z b n := by
  rcases h with ⟨_,p⟩|⟨_,p⟩
  · exact ⟨_,.neu p⟩
  · exact p

private theorem substProof {a b : Ty} {z u z' : Ctx} {i j : Nat} {k : Bool}
    (smaller : ∀ t : Ty, t.weight < a.weight → Cut t)
    (v : NF false u a j) (p : NF k z b i) (h : ChildRel a u z z') : Result a k z' b := by
  induction p generalizing z' with
  | @var b =>
    rcases h with rfl|⟨pre,t,o,e,rfl,d⟩
    · exact .inl ⟨_,.var⟩
    cases pre with
    | cons x xs => simp at e
    | nil =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      have eq := d.merge.swap.nilR
      simp only [List.nil_append,← eq]
      exact .inr ⟨Nat.le_refl _,_,v⟩
  | @app t b l r z i j f p m ihf ihp =>
    rcases h with rfl|⟨pre,tail,out,rfl,rfl,d⟩
    · exact .inl ⟨_,.app f p m⟩
    obtain ⟨x,y,hx,hy,e⟩ := m.replace d
    obtain ⟨_,q⟩ := (ihp hy).normal
    rcases ihf hx with ⟨_,g⟩ | ⟨le,_,g⟩
    · exact .inl ⟨_,.app g q e⟩
    · simp only [Ty.weight] at le
      exact .inr ⟨by omega,smaller t (by omega) g q e⟩
  | neu _ ih => exact .inl (ih h).fromNeu
  | @lam _ x _ _ _ ih =>
    obtain ⟨_,p⟩ := (ih (h.cons x)).normal
    exact .inl ⟨_,.lam p⟩

theorem cut (a : Ty) : Cut a := by
  induction a using (measure Ty.weight).wf.induction with
  | h a ih =>
    intro b l r z i j p q m
    cases p with
    | neu n => exact ⟨_,.neu (.app n q m)⟩
    | lam n =>
      have d : ChildRel a r (a :: l) z := .inr ⟨[],l,z,rfl,rfl,m⟩
      exact (substProof (fun t h => ih t h) q n d).normal

theorem Prov.normal {a : Ty} (h : Prov a) : ∃ n, NF false [] a n := by
  induction h with
  | i => exact normI _
  | b => exact normB _ _ _
  | bp => exact normBp _ _ _
  | w => exact normW _ _
  | mp _ _ ih iu =>
    obtain ⟨_,p⟩ := ih
    obtain ⟨_,q⟩ := iu
    exact cut _ p q .nil

end Ticket

/- Ticket/Forest.lean -/

/-! A forest records the stable part of a normal proof, following Padovani.
A plain reading assigns its leaves to the variables used. A flexible reading
may replace any application by a descendant application of the same type. -/
namespace Ticket

inductive F where
  | emp
  | leaf (a : Ty)
  | par (x y : F)
  | node (a : Ty) (x y : F)
  deriving Inhabited, Repr

inductive Under (a : Ty) (x y : F) : F → Prop where
  | here : Under a x y (.node a x y)
  | pl {l r} : Under a x y l → Under a x y (.par l r)
  | pr {l r} : Under a x y r → Under a x y (.par l r)
  | nl {b l r} : Under a x y l → Under a x y (.node b l r)
  | nr {b l r} : Under a x y r → Under a x y (.node b l r)

inductive Plain : F → Ctx → Prop where
  | emp : Plain .emp []
  | leaf {a} : Plain (.leaf a) [a]
  | par {x y l r z} : Plain x l → Plain y r → Merge l r z → Plain (.par x y) z
  | node {a x y l r z} : Plain x l → Plain y r → RMerge l r z → Plain (.node a x y) z

inductive Run : F → Ctx → Prop where
  | emp : Run .emp []
  | leaf {a} : Run (.leaf a) [a]
  | par {x y l r z} : Run x l → Run y r → Merge l r z → Run (.par x y) z
  | node {a x y l r z u v} : Under a u v (.node a x y) →
      Run u l → Run v r → RMerge l r z → Run (.node a x y) z

def F.In (s : Ctx) : F → Prop
  | .emp => True
  | .leaf a => a ∈ s
  | .par x y => In s x ∧ In s y
  | .node a x y => a ∈ s ∧ In s x ∧ In s y

/-- Interpret an application label using the proof predicate P. The
original proof uses NF. A finite monitor can add its state to the label. -/
def F.Valid (P : Bool → Ctx → Ty → Nat → Prop) (n : Nat) (f : F) : Prop :=
  ∀ ⦃a x y⦄, Under a x y f → ∀ ⦃l r z⦄, Run x l → Run y r → RMerge l r z →
    ∃ m, m ≤ n ∧ P true z a m

variable {a b : Ty} {x y f : F} {l r z s : Ctx} {n m : Nat}

theorem Plain.run (p : Plain f z) : Run f z := by
  induction p with
  | emp => exact .emp
  | leaf => exact .leaf
  | par _ _ h u v => exact .par u v h
  | node _ _ h u v => exact .node .here u v h

theorem Run.apply (p : Run x l) (q : Run y r) (h : RMerge l r z) :
    Run (.node a x y) z := .node .here p q h

theorem Under.inside {u v : F} (h : Under a x y f)
    (i : Under b u v (.node a x y)) : Under b u v f := by
  induction h with
  | here => exact i
  | pl _ ih => exact .pl ih
  | pr _ ih => exact .pr ih
  | nl _ ih => exact .nl ih
  | nr _ ih => exact .nr ih

theorem Under.lift {u v : F} (h : Under a x y (.node a u v))
    (p : Run (.node a x y) z) : Run (.node a u v) z := by
  cases p with
  | node i p q e => exact .node (h.inside i) p q e

variable {P : Bool → Ctx → Ty → Nat → Prop}

theorem F.Valid.grow (h : F.Valid P n f) (le : n ≤ m) : F.Valid P m f := by
  intro a x y i l r z u v e
  obtain ⟨k, hk, p⟩ := h i u v e
  exact ⟨k, Nat.le_trans hk le, p⟩

/-- Removing the newest variable. The last condition is the lifting property:
any alternative reading of the remainder can use the same discharge. -/
structure Rem (P : Bool → Ctx → Ty → Nat → Prop) (s : Ctx) (n : Nat) (f : F) (a : Ty) (z : Ctx) (g : F) : Prop where
  alphabet : F.In s g
  valid : F.Valid P n g
  read : Plain g z
  lift : ∀ {w}, Run g w → Run f (a :: w)

theorem validPar (p : F.Valid P n x) (q : F.Valid P n y) : F.Valid P n (.par x y) := by
  intro a u v i
  cases i with
  | pl h => exact p h
  | pr h => exact q h

theorem discharge (p : Plain f (a :: z)) (hs : F.In s f) (hv : F.Valid P n f) :
    ∃ g, Rem P s n f a z g := by
  generalize ez : a :: z = w at p
  induction p generalizing z with
  | emp => contradiction
  | leaf =>
    cases ez
    exact ⟨.emp, trivial, (by intro _ _ _ i; cases i), .emp, by intro _ h; cases h; exact .leaf⟩
  | @par x y l r t u v e ih jh =>
    cases ez
    obtain ⟨sx,sy⟩ := hs
    have vx : F.Valid P n x := fun _ _ _ i => hv (.pl i)
    have vy : F.Valid P n y := fun _ _ _ i => hv (.pr i)
    cases e with
    | left d =>
      obtain ⟨g,h⟩ := ih sx vx rfl
      refine ⟨.par g y, ⟨h.alphabet,sy⟩, validPar h.valid vy, .par h.read v d, ?_⟩
      intro _ r
      cases r with | par p q m => exact .par (h.lift p) q (.left m)
    | right d =>
      obtain ⟨g,h⟩ := jh sy vy rfl
      refine ⟨.par x g, ⟨sx,h.alphabet⟩, validPar vx h.valid, .par u h.read d, ?_⟩
      intro _ r
      cases r with | par p q m => exact .par p (h.lift q) (.right m)
    | both d =>
      obtain ⟨g,h⟩ := ih sx vx rfl
      obtain ⟨g',h'⟩ := jh sy vy rfl
      refine ⟨.par g g', ⟨h.alphabet,h'.alphabet⟩, validPar h.valid h'.valid,
        .par h.read h'.read d, ?_⟩
      intro _ r
      cases r with | par p q m => exact .par (h.lift p) (h'.lift q) (.both m)
  | @node b x y l r t u v e ih jh =>
    cases ez
    obtain ⟨_,sx,sy⟩ := hs
    have vx : F.Valid P n x := fun _ _ _ i => hv (.nl i)
    have vy : F.Valid P n y := fun _ _ _ i => hv (.nr i)
    cases e with
    | right d =>
      obtain ⟨g,h⟩ := jh sy vy rfl
      refine ⟨.par x g, ⟨sx,h.alphabet⟩, validPar vx h.valid, .par u h.read d, ?_⟩
      intro _ r
      cases r with | par p q m => exact .apply p (h.lift q) (.right m)
    | both d =>
      obtain ⟨g,h⟩ := ih sx vx rfl
      obtain ⟨g',h'⟩ := jh sy vy rfl
      refine ⟨.par g g', ⟨h.alphabet,h'.alphabet⟩, validPar h.valid h'.valid,
        .par h.read h'.read d, ?_⟩
      intro _ r
      cases r with | par p q m => exact .apply (h.lift p) (h'.lift q) (.both m)

def Ty.subs : Ty → Ctx
  | .atom i => [.atom i]
  | .arr a b => (a ⟶ b) :: (a.subs ++ b.subs)

theorem Ty.self_mem (a : Ty) : a ∈ a.subs := by cases a <;> simp [subs]

def Closed (s : Ctx) : Prop := ∀ ⦃a b⦄, (a ⟶ b) ∈ s → a ∈ s ∧ b ∈ s

theorem Ty.closed (a : Ty) : Closed a.subs := by
  induction a with
  | atom i => intro a b h; simp [subs] at h
  | arr a b ia ib =>
    intro x y h
    simp only [subs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with e|h|h
    · cases e
      exact ⟨.inr (.inl a.self_mem), .inr (.inr b.self_mem)⟩
    · exact ⟨.inr (.inl (ia h).1), .inr (.inl (ia h).2)⟩
    · exact ⟨.inr (.inr (ib h).1), .inr (.inr (ib h).2)⟩

theorem NF.target {k} (h : NF k z a n) (hs : Closed s) (hz : z ⊆ s) (hk : k = true) :
    a ∈ s := by
  induction h with
  | var => exact hz (by simp)
  | app _ _ e i _ => exact (hs (i (List.Subset.trans e.merge.subL.subset hz) rfl)).2
  | neu | lam => contradiction

/-- The flexible language of this witness only produces sequents that have
proofs at most as large as the given one. -/
structure Witness (P : Bool → Ctx → Ty → Nat → Prop) (s : Ctx) (k : Bool) (z : Ctx) (a : Ty) (n : Nat) (f : F) : Prop where
  alphabet : F.In s f
  valid : F.Valid P n f
  read : Plain f z
  realize : ∀ ⦃w⦄, Run f w → ∃ m, m ≤ n ∧ P k w a m

theorem NF.witness {k} (h : NF k z a n) (hs : Closed s) (hz : z ⊆ s) (ha : a ∈ s) :
    ∃ f, Witness NF s k z a n f := by
  induction h with
  | var =>
    refine ⟨.leaf _, ha, (by intro _ _ _ i; cases i), .leaf, ?_⟩
    intro _ p; cases p; exact ⟨_, Nat.le_refl _, .var⟩
  | @app a b l r z n m p q e ih jh =>
    have hl := List.Subset.trans e.merge.subL.subset hz
    have hr := List.Subset.trans e.merge.subR.subset hz
    have hf := p.target hs hl rfl
    obtain ⟨x,wx⟩ := ih hl hf
    obtain ⟨y,wy⟩ := jh hr (hs hf).1
    have v : F.Valid NF (n+m+1) (.node b x y) := by
      intro c u v i
      cases i with
      | nl i => exact wx.valid.grow (by omega) i
      | nr i => exact wy.valid.grow (by omega) i
      | here =>
        intro _ _ _ rx ry rm
        obtain ⟨_,hx,px⟩ := wx.realize rx
        obtain ⟨_,hy,py⟩ := wy.realize ry
        exact ⟨_, by omega, .app px py rm⟩
    refine ⟨.node b x y, ⟨ha,wx.alphabet,wy.alphabet⟩, v, .node wx.read wy.read e, ?_⟩
    intro _ rw
    cases rw with | node i rx ry rm => exact v i rx ry rm
  | @neu z a n p ih =>
    obtain ⟨x,hx⟩ := ih hz ha
    refine ⟨_, hx.alphabet, hx.valid.grow (by omega), hx.read, ?_⟩
    intro _ rw
    obtain ⟨m,hm,q⟩ := hx.realize rw
    exact ⟨_, Nat.succ_le_succ hm, .neu q⟩
  | @lam z a b n p ih =>
    obtain ⟨hx,hy⟩ := hs ha
    obtain ⟨f,hf⟩ := ih (List.cons_subset.mpr ⟨hx,hz⟩) hy
    obtain ⟨g,hg⟩ := discharge hf.read hf.alphabet hf.valid
    refine ⟨_, hg.alphabet, hg.valid.grow (by omega), hg.read, ?_⟩
    intro _ rw
    obtain ⟨m,hm,q⟩ := hf.realize (hg.lift rw)
    exact ⟨_, Nat.succ_le_succ hm, .lam q⟩

end Ticket

/- Ticket/Fit.lean -/

/-! Finite information for unmatched roots. If every reduced subsequence of length
at most k survives in a new word, then a plain reading over at most k - 1
application labels can still be read flexibly on some subword. -/
namespace Ticket

instance : LawfulBEq Ty where
  rfl := by
    intro a
    induction a with
    | atom i => simp [BEq.beq, instBEqTy.beq]
    | arr a b ia ib => exact Bool.and_eq_true_iff.mpr ⟨ia,ib⟩
  eq_of_beq := by
    intro a
    induction a with
    | atom i =>
      intro b
      cases b with
      | atom j => intro h; exact congrArg Ty.atom (eq_of_beq (a := i) (b := j) h)
      | arr => intro h; contradiction
    | arr a b ia ib =>
      intro t
      cases t with
      | atom => intro h; contradiction
      | arr x y =>
        intro h
        have hh : ((a == x) && (b == y)) = true := h
        obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp hh
        rw [ia u,ib v]

def Ext (k : Nat) (w v : Ctx) : Prop :=
  ∀ ⦃t : Ctx⦄, t.length ≤ k → t.Sublist w → t.Sublist v

variable {k : Nat} {a b : Ty} {l r z s w v : Ctx} {x y f : F}

/-- Adjacent letters must differ in the *test*, even if its source
contains long constant runs. -/
def Reduced : Ctx → Prop
  | [] => True
  | a :: w => w.head? ≠ some a ∧ Reduced w

def Tests (k : Nat) (w v : Ctx) : Prop :=
  ∀ ⦃t : Ctx⦄, Reduced t → t.length ≤ k → t.Sublist w → t.Sublist v

theorem Tests.sub (h : Tests k w v) (i : z.Sublist w) : Tests k z v :=
  fun _ d m t => h d m (t.trans i)

/-- The first occurrence may be reused. A test starting with the same
letter already has its own first letter. Prefix only the other tests. -/
theorem Tests.first (h : Tests (k+1) (a :: w) v) :
    ∃ t, (a :: t).Sublist v ∧ Tests k (a :: w) (a :: t) := by
  have g : ∀ t : Ctx, Reduced t → t.length ≤ k → t.Sublist (a :: w) →
      ∃ u, (a :: u).Sublist v ∧ t.Sublist (a :: u) := by
    intro t d m i
    by_cases eq : t.head? = some a
    · cases t with
      | nil => cases eq
      | cons b t =>
        have e : b = a := Option.some.inj eq
        subst b
        exact ⟨t,h d (Nat.le_succ_of_le m) i,.refl _⟩
    · have r : t.Sublist w := by
        cases i with
        | cons _ i => exact i
        | cons_cons _ _ => exact (eq rfl).elim
      exact ⟨t,h ⟨eq,d⟩ (Nat.succ_le_succ m) (r.cons_cons _),(List.Sublist.refl _).cons _⟩
  clear h
  induction v with
  | nil => obtain ⟨_,i,_⟩ := g [] trivial (Nat.zero_le _) (List.nil_sublist _); cases i
  | cons b v ih =>
    by_cases e : a = b
    · subst b
      refine ⟨v,.refl _,?_⟩
      intro t d m i
      obtain ⟨_,p,q⟩ := g t d m i
      exact q.trans p
    · have g' : ∀ t : Ctx, Reduced t → t.length ≤ k → t.Sublist (a :: w) →
          ∃ u, (a :: u).Sublist v ∧ t.Sublist (a :: u) := by
        intro t d m i
        obtain ⟨u,p,q⟩ := g t d m i
        cases p with
        | cons _ p => exact ⟨u,p,q⟩
        | cons_cons => contradiction
      obtain ⟨u,hu,he⟩ := ih g'
      exact ⟨u,hu.cons _,he⟩

def Tags (s : Ctx) (f : F) : Prop := ∀ ⦃a x y⦄, Under a x y f → a ∈ s

theorem F.In.tags (h : F.In s f) : Tags s f := by
  intro a x y i
  induction i with
  | here => exact h.1
  | pl _ ih => exact ih h.1
  | pr _ ih => exact ih h.2
  | nl _ ih => exact ih h.2.1
  | nr _ ih => exact ih h.2.2

def Weak (k : Nat) (f : F) : Prop :=
  ∀ ⦃w v⦄, Plain f w → Ext k w v → ∃ u, Run f u ∧ u.Sublist v

def ReducedWeak (k : Nat) (f : F) : Prop :=
  ∀ ⦃w v⦄, Plain f w → Tests k w v → ∃ u, Run f u ∧ u.Sublist v

def Strong (k : Nat) (f : F) : Prop :=
  ∀ ⦃a w v⦄, Plain f (a :: w) → Tests k (a :: w) (a :: v) → ∃ u, Run f (a :: u) ∧ u.Sublist v

private theorem joinKeep {u : Ctx} (i : u.Sublist (a :: v))
    (j : r.Sublist v) :
    ∃ t, t.Sublist v ∧ RMerge u (a :: r) (a :: t) := by
  cases i with
  | cons _ i =>
    obtain ⟨_,h,g⟩ := Merge.union i j
    exact ⟨_,g,.right h⟩
  | cons_cons _ i =>
    obtain ⟨_,h,g⟩ := Merge.union i j
    exact ⟨_,g,.both h⟩

private theorem keepRight (wx : ReducedWeak k x) (sy : Strong k y)
    (p : Plain x l) (q : Plain y r) (e : RMerge l r (a :: w)) (h : Tests k (a :: w) (a :: v)) :
    ∃ l' r' t, Run x l' ∧ Run y r' ∧ t.Sublist v ∧ RMerge l' r' (a :: t) := by
  obtain ⟨u,pu,iu⟩ := wx p (h.sub e.merge.subL)
  cases e with
  | right d | both d =>
    obtain ⟨t,pt,it⟩ := sy q (h.sub (d.subR.cons_cons _))
    obtain ⟨j,hj,ej⟩ := joinKeep iu it
    exact ⟨_,_,_,pu,pt,hj,ej⟩

theorem strong_of_weak (all : ∀ g, Tags s g → ReducedWeak k g) (t : Tags s f) :
    Strong k f := by
  induction f with
  | emp => intro a w v p; cases p
  | leaf b =>
    intro a w v p _
    cases p
    exact ⟨_, .leaf, List.nil_sublist _⟩
  | par x y ix iy =>
    have tx : Tags s x := fun _ _ _ i => t (.pl i)
    have ty : Tags s y := fun _ _ _ i => t (.pr i)
    intro a w v p h
    cases p with
    | par u d e =>
      cases e with
      | left m =>
        obtain ⟨_,_,_,g,j,i,e⟩ := keepRight (all y ty) (ix tx) d u (.right m.swap) h
        exact ⟨_,.par j g e.merge.swap,i⟩
      | right m =>
        obtain ⟨_,_,_,g,j,i,e⟩ := keepRight (all x tx) (iy ty) u d (.right m) h
        exact ⟨_,.par g j e.merge,i⟩
      | both m =>
        obtain ⟨_,_,_,g,j,i,e⟩ := keepRight (all x tx) (iy ty) u d (.both m) h
        exact ⟨_,.par g j e.merge,i⟩
  | node b x y _ iy =>
    have tx : Tags s x := fun _ _ _ i => t (.nl i)
    have ty : Tags s y := fun _ _ _ i => t (.nr i)
    intro a w v p h
    cases p with
    | node u d e =>
      obtain ⟨_,_,_,g,j,i,e⟩ := keepRight (all x tx) (iy ty) u d e h
      exact ⟨_,.apply g j e,i⟩

private def Occurs (a : Ty) (f : F) := ∃ x y, Under a x y f

private theorem deepest (p : Plain f w) (o : Occurs a f) :
    ∃ x y u, Under a x y f ∧ Plain (.node a x y) u ∧ u.Sublist w ∧
      ¬ Occurs a x ∧ ¬ Occurs a y := by
  induction p with
  | emp | leaf => obtain ⟨_,_,i⟩ := o; cases i
  | par _ _ e ix iy =>
    obtain ⟨_,_,i⟩ := o
    cases i with
    | pl j =>
      obtain ⟨_,_,_,h,p,g,v⟩ := ix ⟨_,_,j⟩
      exact ⟨_,_,_,.pl h,p,g.trans e.subL,v⟩
    | pr j =>
      obtain ⟨_,_,_,h,p,g,v⟩ := iy ⟨_,_,j⟩
      exact ⟨_,_,_,.pr h,p,g.trans e.subR,v⟩
  | @node b x y l r z u v e ix iy =>
    by_cases hx : Occurs a x
    · obtain ⟨_,_,_,h,p,g,d⟩ := ix hx
      exact ⟨_,_,_,.nl h,p,g.trans e.merge.subL,d⟩
    by_cases hy : Occurs a y
    · obtain ⟨_,_,_,h,p,g,d⟩ := iy hy
      exact ⟨_,_,_,.nr h,p,g.trans e.merge.subR,d⟩
    obtain ⟨_,_,i⟩ := o
    cases i with
    | here => exact ⟨_,_,_,.here,.node u v e,.refl _,hx,hy⟩
    | nl j => exact (hx ⟨_,_,j⟩).elim
    | nr j => exact (hy ⟨_,_,j⟩).elim

private theorem shrinkTags (h : Tags s f) (d : ¬ Occurs a f) : Tags (s.erase a) f := by
  intro b x y i
  have ne : b ≠ a := by rintro rfl; exact d ⟨_,_,i⟩
  exact (List.mem_erase_of_ne ne).mpr (h i)

private theorem weakStep (h : ∀ t : Ctx, t.length < s.length → ∀ g, Tags t g →
    ReducedWeak (t.length+1) g) (tg : Tags s f) : ReducedWeak (s.length+1) f := by
  induction f with
  | emp => intro w v p _; cases p; exact ⟨_,.emp,List.nil_sublist _⟩
  | leaf b =>
    intro w v p h
    cases p
    exact ⟨_,.leaf,h (by simp [Reduced]) (by simp) (.refl _)⟩
  | par x y ix iy =>
    intro w v p h
    cases p with
    | par u d e =>
      obtain ⟨_,p',i⟩ := ix (fun _ _ _ j => tg (.pl j)) u (h.sub e.subL)
      obtain ⟨_,q',j⟩ := iy (fun _ _ _ j => tg (.pr j)) d (h.sub e.subR)
      obtain ⟨_,m,g⟩ := Merge.union i j
      exact ⟨_, .par p' q' m, g⟩
  | node b x y _ _ =>
    intro w v p hw
    obtain ⟨u,d,t,j,pt,i,nu,nd⟩ := deepest p (a := b) ⟨_,_,.here⟩
    have hb := tg (.here)
    have eq := List.length_erase_of_mem hb
    have pos : 0 < s.length := List.length_pos_of_mem hb
    have small := h (s.erase b) (by omega)
    have tu : Tags s u := fun _ _ _ e => tg (j.inside (.nl e))
    have td : Tags s d := fun _ _ _ e => tg (j.inside (.nr e))
    have wu := small _ (shrinkTags tu nu)
    have sd := strong_of_weak small (shrinkTags td nd)
    cases t with
    | nil => exact ⟨_, j.lift pt.run, List.nil_sublist _⟩
    | cons a t =>
      obtain ⟨v',iv,he⟩ := (hw.sub i).first
      rw [show s.length = (s.erase b).length + 1 by omega] at he
      cases pt with
      | node p q e =>
        obtain ⟨_,_,_,g,j',i',e'⟩ := keepRight wu sd p q e he
        exact ⟨_,j.lift (.apply g j' e'),(i'.cons_cons _).trans iv⟩

theorem reducedWeak (s : Ctx) (f : F) (tg : Tags s f) : ReducedWeak (s.length+1) f := by
  induction s using (measure (fun s : Ctx => s.length)).wf.induction generalizing f with
  | h s ih => exact weakStep (fun t h => ih t h) tg

theorem weak (s : Ctx) (f : F) (tg : Tags s f) : Weak (s.length+1) f :=
  fun _ _ p h => reducedWeak s f tg p (fun _ _ m i => h m i)

end Ticket

/- Ticket/Parts.lean -/

namespace Ticket

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => let t := sublists l; t ++ t.map (a :: ·)

theorem mem_sublists {α : Type} {x y : List α} : x ∈ sublists y ↔ x.Sublist y := by
  induction y generalizing x with
  | nil => simp [sublists]
  | cons a y ih =>
    rw [List.sublist_cons_iff]
    simp only [sublists,List.mem_append,List.mem_map,ih]
    exact or_congr_right ⟨fun ⟨t,h,e⟩ => ⟨t,e.symm,h⟩, fun ⟨t,e,h⟩ => ⟨t,h,e.symm⟩⟩

def words (s : Ctx) : Nat → List Ctx
  | 0 => [[]]
  | k+1 => [] :: s.flatMap fun a => (words s k).map (a :: ·)

variable {s z w l r v : Ctx} {x y f g : F} {k : Nat}

theorem mem_words (h : w ⊆ s) (m : w.length ≤ k) : w ∈ words s k := by
  induction k generalizing w with
  | zero => simp at m; simp [m,words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      obtain ⟨i,j⟩ := List.cons_subset.mp h
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨a,i,List.mem_map.mpr ⟨w,ih j (by simpa using m),rfl⟩⟩))

theorem Merge.subset (e : Merge l r z) (u : l ⊆ s) (v : r ⊆ s) : z ⊆ s := by
  induction e with
  | nil => exact u
  | left _ ih =>
    obtain ⟨h,t⟩ := List.cons_subset.mp u
    exact List.cons_subset.mpr ⟨h,ih t v⟩
  | right _ ih =>
    obtain ⟨h,t⟩ := List.cons_subset.mp v
    exact List.cons_subset.mpr ⟨h,ih u t⟩
  | both _ ih =>
    obtain ⟨h,t⟩ := List.cons_subset.mp u
    exact List.cons_subset.mpr ⟨h,ih t (List.cons_subset.mp v).2⟩

theorem Plain.subset (h : Plain f z) (i : F.In s f) : z ⊆ s := by
  induction h with
  | emp => simp
  | leaf => exact List.cons_subset.mpr ⟨i,by simp⟩
  | par _ _ e u v => exact e.subset (u i.1) (v i.2)
  | node _ _ e u v => exact e.merge.subset (u i.2.1) (v i.2.2)

noncomputable def profile (s w : Ctx) : List Ctx := by
  classical
  exact (words s (s.length+1)).filter fun t => decide (Reduced t ∧ t.Sublist w)

theorem profile_mem (s w : Ctx) : profile s w ∈ sublists (words s (s.length+1)) :=
  mem_sublists.mpr List.filter_sublist

theorem profile_tests (e : profile s v = profile s w) (i : v ⊆ s) : Tests (s.length+1) v w := by
  classical
  intro t d m h
  have g : t ∈ profile s v :=
    List.mem_filter.mpr ⟨mem_words (List.Subset.trans h.subset i) m,decide_eq_true ⟨d,h⟩⟩
  rw [e] at g
  exact (of_decide_eq_true (List.mem_filter.mp g).2).2

/-- Equal finite sets of profiles give spare readings. -/
def Spare (f g : F) : Prop :=
  ∀ ⦃w⦄, Plain f w → ∃ v, Run g v ∧ v.Sublist w

theorem spare_of_profiles (ig : F.In s g)
    (h : ∀ p ∈ sublists (words s (s.length+1)),
      (∃ w, Plain f w ∧ profile s w = p) → ∃ v, Plain g v ∧ profile s v = p) :
    Spare f g := by
  intro w pw
  obtain ⟨v,pv,e⟩ := h _ (profile_mem s w) ⟨w,pw,rfl⟩
  exact reducedWeak s g ig.tags pv (profile_tests e (pv.subset ig))

def F.parts : F → List F
  | .emp => []
  | .leaf a => [.leaf a]
  | .par x y => x.parts ++ y.parts
  | .node a x y => [.node a x y]

inductive Span (p : F → Ctx → Prop) : List F → Ctx → Prop where
  | nil : Span p [] []
  | cons {x xs l r z} : p x l → Span p xs r → Merge l r z → Span p (x :: xs) z

variable {p : F → Ctx → Prop} {xs ys : List F}

theorem Span.join (u : Span p xs l) (v : Span p ys r) (e : Merge l r z) :
    Span p (xs ++ ys) z := by
  induction u generalizing z with
  | nil => rw [← e.swap.nilR]; exact v
  | cons i _ h ih =>
    obtain ⟨_,m,n⟩ := h.assoc e
    exact .cons i (ih m) n

theorem Span.split (h : Span p (xs ++ ys) z) :
    ∃ l r, Span p xs l ∧ Span p ys r ∧ Merge l r z := by
  induction xs generalizing z with
  | nil => exact ⟨[],z,.nil,h,(Merge.empty _).swap⟩
  | cons a t ih =>
    cases h with
    | cons u v e =>
      obtain ⟨l,r,pl,pr,d⟩ := ih v
      obtain ⟨_,g,j⟩ := d.swap.assoc e.swap
      exact ⟨_,_,.cons u pl g.swap,pr,j.swap⟩

theorem Plain.span (h : Plain f z) : Span Plain f.parts z := by
  induction h with
  | emp => exact .nil
  | leaf => exact .cons .leaf .nil (Merge.empty _)
  | par _ _ e u v => exact u.join v e
  | node u v e => exact .cons (.node u v e) .nil (Merge.empty _)

theorem Span.single (h : Span p [f] w) : p f w := by
  cases h with
  | cons u v e => cases v; rw [← e.nilR]; exact u

theorem Span.run (h : Span Run f.parts w) : Run f w := by
  induction f generalizing w with
  | emp => cases h; exact .emp
  | leaf | node => exact h.single
  | par x y i j =>
    obtain ⟨_,_,p,q,e⟩ := Span.split h
    exact .par (i p) (j q) e

def Sim (f g : F) : Prop := ∀ ⦃w⦄, Plain f w → Run g w

theorem Sim.refl (f : F) : Sim f f := fun _ p => p.run

theorem Sim.node {a : Ty} {u v : F} (i : Sim x u) (j : Sim y v) :
    Sim (.node a x y) (.node a u v) := by
  intro _ h
  cases h with | node p q e => exact .apply (i p) (j q) e

end Ticket

/- Ticket/AF.lean -/

/-!
  Almost-full relations.

  `AF r` says that every infinite sequence contains an increasing pair for `r`.
  This is the formulation used by Mellie's and Padovani's finiteness argument.
  The elementary closure lemmas below are deliberately independent of any
  reflexivity or transitivity assumptions on `r`.
-/
namespace Ticket

def AF {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ f : Nat → α, ∃ i j, i < j ∧ r (f i) (f j)

def Bad {α : Type u} (r : α → α → Prop) (f : Nat → α) : Prop :=
  ∀ i j, i < j → ¬ r (f i) (f j)

/- `Inf P` means that `P` holds arbitrarily far out in the natural numbers. -/
def Inf (P : Nat → Prop) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ P m

def Strict (u : Nat → Nat) : Prop :=
  ∀ n, u n < u (n + 1)

def Subseq {α : Type u} (u v : Nat → α) : Prop :=
  ∃ e : Nat → Nat, Strict e ∧ ∀ n, u n = v (e n)

theorem inf_or_inf_not (P : Nat → Prop) : Inf P ∨ Inf (fun n => ¬ P n) := by
  classical
  by_cases hP : Inf P
  · exact Or.inl hP
  · right
    intro n
    apply Classical.byContradiction
    intro hn
    apply hP
    intro k
    let m := max k n
    refine ⟨m, Nat.le_max_left _ _, ?_⟩
    apply Classical.byContradiction
    intro hm
    exact hn ⟨m, Nat.le_max_right _ _, hm⟩

theorem Inf.tail {P : Nat → Prop} {a : Nat} (h : Inf P) :
    Inf (fun n => a < n ∧ P n) := by
  intro n
  obtain ⟨m, hm, hPm⟩ := h (max n (a + 1))
  exact ⟨m, by omega, ⟨by omega, hPm⟩⟩

noncomputable def chooseInf (P : Nat → Prop) (h : Inf P) : Nat → Nat
  | 0 => Classical.choose (h 0)
  | n + 1 => Classical.choose (h (chooseInf P h n + 1))

theorem chooseInf_spec {P : Nat → Prop} (h : Inf P) (n : Nat) :
    chooseInf P h n + 1 ≤ chooseInf P h (n + 1) ∧
      P (chooseInf P h n) := by
  induction n with
  | zero =>
      have hs := Classical.choose_spec (h 0)
      have hn := Classical.choose_spec (h (chooseInf P h 0 + 1))
      exact ⟨hn.1, hs.2⟩
  | succ n ih =>
      have hcur := Classical.choose_spec (h (chooseInf P h n + 1))
      have hn := Classical.choose_spec (h (chooseInf P h (n + 1) + 1))
      exact ⟨hn.1, by simpa [chooseInf] using hcur.2⟩

theorem chooseInf_strict {P : Nat → Prop} (h : Inf P) : Strict (chooseInf P h) := by
  intro n
  exact (chooseInf_spec h n).1

theorem Strict.monotone {u : Nat → Nat} (hu : Strict u) :
    ∀ i j, i ≤ j → u i ≤ u j := by
  intro i j hij
  induction hij with
  | refl => exact Nat.le_refl _
  | @step j hij ih => exact Nat.le_trans ih (Nat.le_of_lt (hu j))

theorem Strict.strictMono {u : Nat → Nat} (hu : Strict u) :
    ∀ i j, i < j → u i < u j := by
  intro i j hij
  have hi := hu i
  have hm := hu.monotone (i + 1) j (by omega)
  exact Nat.lt_of_lt_of_le hi hm

theorem Subseq.refl {α : Type u} (u : Nat → α) : Subseq u u := by
  exact ⟨id, (by intro n; exact Nat.lt_succ_self n), by intro n; rfl⟩

theorem Subseq.trans {α : Type u} {u v w : Nat → α}
    (huv : Subseq u v) (hvw : Subseq v w) : Subseq u w := by
  obtain ⟨e, he, hue⟩ := huv
  obtain ⟨d, hd, hvd⟩ := hvw
  refine ⟨fun n => d (e n), ?_, ?_⟩
  · intro n
    have hde := hd (e n)
    have hmono : ∀ i j, i ≤ j → d i ≤ d j := by
      intro i j hij
      induction hij with
      | refl => exact Nat.le_refl _
      | @step j hij ih => exact Nat.le_trans ih (Nat.le_of_lt (hd j))
    have hen := he n
    exact (Nat.lt_of_lt_of_le hde (hmono (e n + 1) (e (n + 1)) (by omega)))
  · intro n
    rw [hue n, hvd]

theorem not_inf_eventually {P : Nat → Prop} (h : ¬ Inf P) :
    ∃ n, ∀ m, n ≤ m → ¬ P m := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro n
  apply Classical.byContradiction
  intro hnone
  apply hn
  refine ⟨n, ?_⟩
  intro m hm
  apply Classical.byContradiction
  intro hPm
  exact hnone ⟨m, hm, Classical.byContradiction hPm⟩

noncomputable def badIndex {α : Type u} (u : Nat → α) (r : α → α → Prop)
    (hcut : ∀ n, ∃ k, ∀ m, k ≤ m → ¬ (n < m ∧ r (u n) (u m))) : Nat → Nat
  | 0 => 0
  | n + 1 => max (badIndex u r hcut n + 1)
      (Classical.choose (hcut (badIndex u r hcut n)))

theorem badIndex_strict {α : Type u} {u : Nat → α} {r : α → α → Prop}
    {hcut : ∀ n, ∃ k, ∀ m, k ≤ m → ¬ (n < m ∧ r (u n) (u m))} :
    Strict (badIndex u r hcut) := by
  intro n
  dsimp [badIndex]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)

theorem badIndex_cut {α : Type u} {u : Nat → α} {r : α → α → Prop}
    {hcut : ∀ n, ∃ k, ∀ m, k ≤ m → ¬ (n < m ∧ r (u n) (u m))} (n : Nat) :
    Classical.choose (hcut (badIndex u r hcut n)) ≤ badIndex u r hcut (n + 1) := by
  dsimp [badIndex]
  exact Nat.le_max_right _ _

theorem AF.infinite_successor {α : Type u} {r : α → α → Prop}
    (haf : AF r) (u : Nat → α) :
    ∃ n, Inf (fun m => n < m ∧ r (u n) (u m)) := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hcut : ∀ n, ∃ k, ∀ m, k ≤ m →
      ¬ (n < m ∧ r (u n) (u m)) := by
    intro n
    exact not_inf_eventually (fun hn => hnone ⟨n, hn⟩)
  let q := badIndex u r hcut
  have hq : Strict q := by
    dsimp [q]
    exact badIndex_strict
  have hbad : Bad r (fun n => u (q n)) := by
    intro i j hij hr
    have hqij : q i < q j := by
      have hm := hq.monotone (i + 1) j (by omega)
      have hi := hq i
      omega
    have hqle : badIndex u r hcut (i + 1) ≤ q j := by
      have hm := hq.monotone (i + 1) j (by omega)
      exact hm
    have hcut_i := Classical.choose_spec (hcut (q i))
    have hqi := badIndex_cut (u := u) (r := r) (hcut := hcut) i
    exact hcut_i (q j) (Nat.le_trans hqi hqle) ⟨hqij, hr⟩
  obtain ⟨i, j, hij, hr⟩ := haf (fun n => u (q n))
  exact hbad i j hij hr

theorem Strict.comp {u v : Nat → Nat} (hu : Strict u) (hv : Strict v) :
    Strict (fun n => u (v n)) := by
  intro n
  have hstep : u (v n) < u (v n + 1) := hu (v n)
  have hmono : ∀ i j, i ≤ j → u i ≤ u j := hu.monotone
  have hvn := hv n
  exact Nat.lt_of_lt_of_le hstep (hmono (v n + 1) (v (n + 1)) (by omega))

structure HomState where
  val : Nat → Nat
  strict : Strict val

namespace HomState

noncomputable def anchor {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) : Nat :=
  Classical.choose (AF.infinite_successor haf (fun n => f (s.val n)))

theorem anchor_inf {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) :
    Inf (fun m => anchor haf f s < m ∧
      r (f (s.val (anchor haf f s))) (f (s.val m))) := by
  exact Classical.choose_spec (AF.infinite_successor haf (fun n => f (s.val n)))

noncomputable def tailIndices {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) : Nat → Nat :=
  chooseInf
    (fun m => anchor haf f s < m ∧
      r (f (s.val (anchor haf f s))) (f (s.val m)))
    (anchor_inf haf f s)

noncomputable def step {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) : HomState :=
  { val := fun n => s.val (tailIndices haf f s n)
    strict := by
      exact s.strict.comp (chooseInf_strict (anchor_inf haf f s)) }

theorem step_rel {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) (n : Nat) :
    r (f (s.val (anchor haf f s)))
      (f ((step haf f s).val n)) := by
  have hp := chooseInf_spec (anchor_inf haf f s) n
  exact hp.2.2

theorem step_subseq {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) :
    Subseq (step haf f s).val s.val := by
  exact ⟨tailIndices haf f s, chooseInf_strict (anchor_inf haf f s), by
    intro n; rfl⟩

end HomState

noncomputable def initialState : HomState :=
  { val := id
    strict := by intro n; exact Nat.lt_succ_self n }

noncomputable def states {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) : Nat → HomState
  | 0 => initialState
  | n + 1 => HomState.step haf f (states haf f n)

theorem states_strict {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (n : Nat) :
    Strict (states haf f n).val := by
  cases n with
  | zero => exact initialState.strict
  | succ n => exact (HomState.step haf f (states haf f n)).strict

theorem states_subseq_succ {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (n : Nat) :
    Subseq (states haf f (n + 1)).val (states haf f n).val := by
  exact HomState.step_subseq haf f (states haf f n)

theorem states_subseq_of_le {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) :
    ∀ i j, i ≤ j → Subseq (states haf f j).val (states haf f i).val := by
  intro i j hij
  induction hij with
  | refl => exact Subseq.refl _
  | @step j hij ih =>
      exact Subseq.trans (states_subseq_succ haf f j) ih

noncomputable def chosen {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (n : Nat) : Nat :=
  (states haf f n).val (HomState.anchor haf f (states haf f n))

theorem chosen_strict {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) : Strict (chosen haf f) := by
  intro n
  let s := states haf f n
  let sNext := states haf f (n + 1)
  let a := HomState.anchor haf f s
  let b := HomState.anchor haf f sNext
  have hp := chooseInf_spec (HomState.anchor_inf haf f s) b
  have hab : a < HomState.tailIndices haf f s b := hp.2.1
  have hs := states_strict haf f n
  have hval := hs.strictMono a (HomState.tailIndices haf f s b) hab
  change s.val a < s.val (HomState.tailIndices haf f s b)
  exact hval

theorem chosen_subseq_after {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) {i j : Nat} (hij : i < j) :
    Subseq (states haf f j).val (states haf f (i + 1)).val := by
  apply states_subseq_of_le haf f (i + 1) j
  omega

theorem chosen_rel {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) {i j : Nat} (hij : i < j) :
    r (f (chosen haf f i)) (f (chosen haf f j)) := by
  obtain ⟨e, he, heq⟩ := chosen_subseq_after haf f hij
  have hrel := HomState.step_rel haf f (states haf f i) (e (HomState.anchor haf f (states haf f j)))
  have hjval := heq (HomState.anchor haf f (states haf f j))
  change r (f ((states haf f i).val (HomState.anchor haf f (states haf f i))))
      (f ((states haf f j).val (HomState.anchor haf f (states haf f j))))
  change r (f ((states haf f i).val (HomState.anchor haf f (states haf f i))))
      (f ((states haf f (i + 1)).val (e (HomState.anchor haf f (states haf f j))))) at hrel
  rw [← hjval] at hrel
  exact hrel

theorem AF.homogeneous {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) :
    ∃ g : Nat → Nat, Strict g ∧
      ∀ i j, i < j → r (f (g i)) (f (g j)) := by
  exact ⟨chosen haf f, chosen_strict haf f, fun i j hij => chosen_rel haf f hij⟩

theorem AF.inter {α : Type u} {r s : α → α → Prop}
    (hr : AF r) (hs : AF s) :
    AF (fun a b => r a b ∧ s a b) := by
  intro f
  obtain ⟨g, hg, hrg⟩ := AF.homogeneous hr f
  obtain ⟨i, j, hij, hsj⟩ := hs (fun n => f (g n))
  exact ⟨g i, g j, hg.strictMono i j hij, hrg i j hij, hsj⟩

theorem not_af_iff {α : Type u} {r : α → α → Prop} :
    ¬ AF r ↔ ∃ f : Nat → α, Bad r f := by
  constructor
  · intro h
    classical
    apply Classical.byContradiction
    intro h'
    exact h (fun f => Classical.byContradiction (fun hf =>
      h' ⟨f, fun i j hij hr => hf ⟨i, j, hij, hr⟩⟩))
  · rintro ⟨f, hf⟩ h
    obtain ⟨i, j, hij, hr⟩ := h f
    exact hf i j hij hr

namespace AF

theorem mono {α : Type u} {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b) (h : AF r) : AF s := by
  intro f
  obtain ⟨i, j, hij, hr⟩ := h f
  exact ⟨i, j, hij, hrs _ _ hr⟩

theorem pull {α β : Type u} {r : α → α → Prop}
    (h : AF r) (g : β → α) : AF (fun x y => r (g x) (g y)) := by
  intro f
  obtain ⟨i, j, hij, hr⟩ := h (fun n => g (f n))
  exact ⟨i, j, hij, hr⟩

theorem of_subrelation {α : Type u} {r s : α → α → Prop}
    (h : AF s) (hrs : ∀ a b, s a b → r a b) : AF r :=
  mono hrs h

/- A list-valued relation is the subsequence embedding relation.  The `skip`
   constructor drops a head of the target and `cons` matches the two heads. -/
inductive Emb {α : Type u} (r : α → α → Prop) : List α → List α → Prop where
  | nil : Emb r [] ys
  | skip : Emb r xs ys → Emb r xs (y :: ys)
  | cons : r x y → Emb r xs ys → Emb r (x :: xs) (y :: ys)

theorem Emb.refl {α : Type u} {r : α → α → Prop}
    (hrefl : ∀ a, r a a) : ∀ xs : List α, Emb r xs xs := by
  intro xs
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (hrefl x) ih

theorem Emb.nil_left {α : Type u} {r : α → α → Prop} (ys : List α) :
    Emb r [] ys := by
  exact .nil

theorem Emb.mono {α : Type u} {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b) {xs ys : List α}
    (h : Emb r xs ys) : Emb s xs ys := by
  revert s
  induction h with
  | nil =>
      intro s hrs
      exact .nil
  | skip h ih =>
      intro s hrs
      exact .skip (ih hrs)
  | cons hxy h ih =>
      intro s hrs
      exact .cons (hrs _ _ hxy) (ih hrs)

/- A useful finite pigeonhole lemma.  It is proved directly by induction on the
   finite list, avoiding any imported cardinality theorem. -/
theorem repeat_of_mem {α : Type u} {f : Nat → α} :
    ∀ xs : List α, (∀ n, f n ∈ xs) → ∃ i j, i < j ∧ f i = f j := by
  intro xs
  induction xs generalizing f with
  | nil =>
      intro h
      have := h 0
      simp at this
  | cons a xs ih =>
      intro hm
      by_cases ha : ∃ n, f n = a
      · obtain ⟨n, hn⟩ := ha
        by_cases hrep : ∃ i j, i < j ∧ f i = f j
        · exact hrep
        exfalso
        have hnot : ∀ i j, i < j → f i ≠ f j := by
          intro i j hij heq
          exact hrep ⟨i, j, hij, heq⟩
        have htail : ∀ k, f (n + k + 1) ∈ xs := by
          intro k
          have hk : f (n + k + 1) ≠ a := by
            intro heq
            have hidx : n < n + k + 1 := by omega
            exact hnot n (n + k + 1) hidx (hn.trans heq.symm)
          have hmem := hm (n + k + 1)
          simp only [List.mem_cons] at hmem
          rcases hmem with hmem | hmem
          · exact False.elim (hk hmem)
          · exact hmem
        obtain ⟨i, j, hij, heq⟩ := ih (f := fun k => f (n + k + 1)) htail
        exact hrep ⟨n + i + 1, n + j + 1, by omega, heq⟩
      · have htail : ∀ n, f n ∈ xs := by
          intro n
          have hmem := hm n
          simp only [List.mem_cons] at hmem
          rcases hmem with hmem | hmem
          · exact False.elim (ha ⟨n, hmem⟩)
          · exact hmem
        exact ih htail

theorem finite {α : Type u} {r : α → α → Prop}
    (xs : List α) (hall : ∀ a : α, a ∈ xs) (hdiag : ∀ a : α, r a a) : AF r := by
  intro f
  obtain ⟨i, j, hij, heq⟩ := repeat_of_mem (f := f) xs (fun n => hall (f n))
  exact ⟨i, j, hij, heq ▸ hdiag (f i)⟩

end AF
end Ticket

/- Ticket/Minimal.lean -/

/-! Minimal bad sequences for relations that lift along children.
There is no assumption of reflexivity, transitivity, or finite branching. -/
namespace Ticket
namespace AF

variable {α : Type} {r : α → α → Prop}

theorem minimum {β : Type} (p : β → Prop) (m : β → Nat) (ex : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → m x ≤ m y := by
  obtain ⟨x,h⟩ := ex
  induction x using (measure m).wf.induction with
  | h x ih =>
    by_cases e : ∃ y, p y ∧ m y < m x
    · obtain ⟨y,i,j⟩ := e
      exact ih y j i
    · exact ⟨x,h,fun y i => Nat.le_of_not_gt fun j => e ⟨y,i,j⟩⟩

private def Agree (n : Nat) (f g : Nat → α) : Prop := ∀ i, i < n → f i = g i

/-- At step n keep a bad extension of the current prefix minimizing the
rank at position n. Every finite part of the diagonal eventually stabilizes. -/
private theorem diagonal (rank : α → Nat) (bad : ¬ AF r) :
    ∃ f, Bad r f ∧ ∀ n g, Bad r g → Agree n f g → rank (f n) ≤ rank (g n) := by
  classical
  obtain ⟨u,hu⟩ := not_af_iff.mp bad
  let B := {v : Nat → α // Bad r v}
  have step (n : Nat) (v : B) : ∃ w : B, Agree n v.val w.val ∧
      ∀ t : B, Agree n v.val t.val → rank (w.val n) ≤ rank (t.val n) :=
    minimum (fun t : B => Agree n v.val t.val) (fun t => rank (t.val n)) ⟨v,fun _ _ => rfl⟩
  let g : Nat → B := Nat.rec (motive := fun _ => B) ⟨u,hu⟩
    (fun n v => Classical.choose (step n v))
  have spec (n : Nat) : Agree n (g n).val (g (n+1)).val ∧
      ∀ t : B, Agree n (g n).val t.val → rank ((g (n+1)).val n) ≤ rank (t.val n) :=
    Classical.choose_spec (step n (g n))
  let f := fun n => (g (n+1)).val n
  have stab (n : Nat) : Agree n f (g n).val := by
    intro i hi
    induction hi with
    | refl => rfl
    | @step n le ih => exact ih.trans ((spec n).1 i le)
  refine ⟨f,?_,?_⟩
  · intro i j h
    rw [stab (j+1) i (by omega),stab (j+1) j (by omega)]
    exact (g (j+1)).property i j h
  · intro n v hv e
    exact (spec n).2 ⟨v,hv⟩ fun i hi => (stab n i hi).symm.trans (e i hi)

theorem minimal (child : α → α → Prop) (rank : α → Nat)
    (smaller : ∀ ⦃x y⦄, child x y → rank x < rank y)
    (lift : ∀ ⦃a x y⦄, r a x → child x y → r a y) (h : ¬ AF r) :
    ∃ f : Nat → α, Bad r f ∧
      AF (fun x y : {x // ∃ i, child x (f i)} => r x.val y.val) := by
  classical
  obtain ⟨f,b,minimality⟩ := diagonal rank h
  refine ⟨f,b,?_⟩
  intro u
  apply Classical.byContradiction; intro hn
  have bad : ∀ i j, i < j → ¬ r (u i).val (u j).val :=
    fun i j h p => hn ⟨i,j,h,p⟩
  let parent := fun i => Classical.choose (u i).property
  have cp (i) : child (u i).val (f (parent i)) := Classical.choose_spec (u i).property
  obtain ⟨m,_,hm⟩ := minimum (fun _ : Nat => True) parent ⟨0,trivial⟩
  let n := parent m
  let g := fun i => if i < n then f i else (u (m+(i-n))).val
  have e : Agree n f g := fun i hi => (if_pos hi).symm
  have b' : Bad r g := by
    intro i j ij
    by_cases i' : i < n
    · rw [← e i i']
      by_cases j' : j < n
      · rw [← e j j']; exact b i j ij
      · simp only [g,if_neg j']
        exact fun p => b i _ (Nat.lt_of_lt_of_le i' (hm _ trivial)) (lift p (cp _))
    · have j' : ¬ j < n := by omega
      simp only [g,if_neg i',if_neg j']
      exact bad _ _ (by omega)
  have impossible := minimality n g b' e
  simp [g] at impossible
  exact (Nat.not_le_of_gt (smaller (cp m))) impossible

theorem higman (hr : AF r) : AF (Emb r) := by
  classical
  apply Classical.byContradiction; intro h
  let tail := fun (x y : List α) => ∃ a, y = a :: x
  have sl : ∀ ⦃x y⦄, tail x y → x.length < y.length := by
    rintro x y ⟨_,rfl⟩; simp
  have up : ∀ ⦃a x y⦄, Emb r a x → tail x y → Emb r a y := by
    rintro a x y e ⟨_,rfl⟩; exact .skip e
  obtain ⟨f,b,children⟩ := minimal tail List.length sl up h
  have form : ∀ i, ∃ p : α × List α, f i = p.1 :: p.2 := by
    intro i
    cases e : f i with
    | nil =>
      exfalso
      apply b i (i+1) (Nat.lt_succ_self _)
      rw [e]; exact .nil
    | cons a t => exact ⟨(a,t),rfl⟩
  let p := fun i => Classical.choose (form i)
  have ep (i) : f i = (p i).1 :: (p i).2 := Classical.choose_spec (form i)
  let q := fun i => (⟨(p i).2,i,(p i).1,ep i⟩ : {x // ∃ j, tail x (f j)})
  have good := (hr.pull (fun i => (p i).1)).inter (children.pull q)
  obtain ⟨i,j,hij,u,v⟩ := good id
  apply b i j hij
  rw [ep i, ep j]
  exact .cons u v

end AF
end Ticket

/- Ticket/Tree.lean -/

/-! Almost fullness for forests over a fixed alphabet. The lifting to forests
uses the short-subsequence lemma in place of a width bound. -/
namespace Ticket
variable {α β : Type} {s w : Ctx} {x y f g : F}

theorem AF.equalOn (u : α → β) (xs : List β) (h : ∀ i, u i ∈ xs) :
    AF (fun i j => u i = u j) :=
  fun v => AF.repeat_of_mem (f := fun n => u (v n)) xs (fun _ => h _)

theorem AF.finitelyManyTests (xs : List β) (p : α → β → Prop) :
    AF (fun i j => ∀ b ∈ xs, p i b → p j b) := by
  classical
  induction xs with
  | nil => exact fun _ => ⟨0,1,by decide,by simp⟩
  | cons a xs ih =>
    have c := AF.equalOn (fun i => decide (p i a)) [true,false] (by
      intro i; cases decide (p i a) <;> simp)
    apply AF.mono _ (c.inter ih)
    rintro i j ⟨e,t⟩ b h
    rcases List.mem_cons.mp h with rfl|h
    · simpa using (show decide (p i b) = true → decide (p j b) = true from fun u => e ▸ u)
    · exact t b h

private theorem padSpan {u : α → F} {xs ys : List α} {l r v : Ctx}
    (e : AF.Emb (fun i j => Sim (u i) (u j)) xs ys)
    (p : Span Plain (xs.map u) r) (q : Span Run (ys.map u) v)
    (sv : v.Sublist w) (d : Merge l r w) :
    ∃ t, Span Run (ys.map u) t ∧ Merge l t w := by
  induction e generalizing l r v with
  | nil =>
    cases p
    rw [d.nilR]
    exact ⟨_,q,Merge.absorb sv⟩
  | skip _ ih =>
    cases q with
    | cons i j m =>
      obtain ⟨_,t,h⟩ := ih p j (m.subR.trans sv) d
      obtain ⟨_,a,b⟩ := h.assoc (Merge.absorb (m.subL.trans sv))
      exact ⟨_,.cons i t a.swap,b⟩
  | cons h _ ih =>
    cases p with
    | cons p t m =>
      cases q with
      | cons _ j n =>
        obtain ⟨_,a,b⟩ := m.swap.assoc d.swap
        obtain ⟨_,t',c⟩ := ih t j (n.subR.trans sv) b.swap
        obtain ⟨_,a',b'⟩ := a.swap.assoc c
        exact ⟨_,.cons (h p) t' a',b'⟩

private theorem mapParts (u : α → F) (l : List F)
    (h : ∀ t ∈ l, ∃ i, u i = t) : ∃ xs, List.map u xs = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨i,rfl⟩ := h a (by simp)
    obtain ⟨xs,e⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact ⟨i::xs,by simp [e]⟩

private theorem runSpan {z : Ctx} (p : Run g z) : Span Run g.parts z := by
  induction g generalizing z with
  | emp => cases p; exact .nil
  | par x y ix iy => cases p with | par a b k => exact (ix a).join (iy b) k
  | leaf | node => exact .cons p .nil (Merge.empty _)

theorem afParts (u : α → F) (h : AF (fun i j => Sim (u i) (u j)))
    (v : β → F) (iv : ∀ b, F.In s (v b))
    (covers : ∀ b, ∀ t ∈ (v b).parts, ∃ i, u i = t) :
    AF (fun i j => Sim (v i) (v j)) := by
  classical
  let l := fun b => Classical.choose (mapParts u _ (covers b))
  have hl (b) : (l b).map u = (v b).parts := Classical.choose_spec (mapParts u _ (covers b))
  have test := AF.finitelyManyTests (sublists (words s (s.length+1)))
    (fun b p => ∃ w, Plain (v b) w ∧ profile s w = p)
  apply AF.mono _ ((h.higman.pull l).inter test)
  rintro i j ⟨e,d⟩ w p
  obtain ⟨z,q,m⟩ := spare_of_profiles (iv j) d p
  have pi := p.span
  have pj := runSpan q
  rw [← hl i] at pi
  rw [← hl j] at pj
  obtain ⟨t,r,n⟩ := padSpan e pi pj m (Merge.empty w).swap
  rw [hl j, n.swap.nilR] at r
  exact r.run

def F.root : F → Prop
  | .leaf _ | .node .. => True
  | _ => False

def F.label : F → Bool × Ty
  | .leaf a => (false,a)
  | .node a _ _ => (true,a)
  | _ => (false,.atom 0)

def F.depth : F → Nat
  | .leaf _ | .emp => 1
  | .node _ l r | .par l r => l.depth + r.depth + 1

theorem part_info (h : F.In s f) (i : x ∈ f.parts) :
    F.In s x ∧ x.root ∧ x.depth ≤ f.depth := by
  induction f with
  | emp => cases i
  | leaf | node =>
    simp only [F.parts,List.mem_singleton] at i
    subst x
    exact ⟨h,trivial,Nat.le_refl _⟩
  | par l r il ir =>
    rcases List.mem_append.mp i with j|j
    · obtain ⟨a,b,c⟩ := il h.1 j
      exact ⟨a,b,by simp only [F.depth]; omega⟩
    · obtain ⟨a,b,c⟩ := ir h.2 j
      exact ⟨a,b,by simp only [F.depth]; omega⟩

theorem part_under {a : Ty} {u v : F} (i : x ∈ f.parts) (e : Under a u v x) :
    Under a u v f := by
  induction f with
  | emp => cases i
  | leaf | node => simp only [F.parts,List.mem_singleton] at i; exact i ▸ e
  | par l r il ir =>
    rcases List.mem_append.mp i with j|j
    · exact .pl (il j)
    · exact .pr (ir j)

abbrev Tree (s : Ctx) := {f : F // F.In s f ∧ f.root}

/-- Allow the target root to be skipped on the right. Matching labels
at both roots recover ordinary simulation. Leaves only need a label test. -/
def Dive (x y : F) : Prop :=
  match x with
  | .node a _ _ => ∃ l r, Under a l r y ∧ Sim x (.node a l r)
  | _ => True

def Branch (b : Bool) : F → F
  | .node _ l r => if b then l else r
  | _ => .emp

def Child (x y : Tree s) : Prop := ∃ b, x.val ∈ (Branch b y.val).parts

theorem child_lt {x y : Tree s} (h : Child x y) : x.val.depth < y.val.depth := by
  obtain ⟨b,i⟩ := h
  obtain ⟨f,hf,_⟩ := y
  cases f with
  | emp | par | leaf => cases i
  | node a l r =>
    cases b
    · have q := (part_info hf.2.2 i).2.2
      change x.val.depth < l.depth + r.depth + 1
      change x.val.depth ≤ r.depth at q
      omega
    · have q := (part_info hf.2.1 i).2.2
      change x.val.depth < l.depth + r.depth + 1
      change x.val.depth ≤ l.depth at q
      omega

theorem dive_up {a x y : Tree s} (h : Dive a.val x.val) (d : Child x y) :
    Dive a.val y.val := by
  obtain ⟨b,i⟩ := d
  obtain ⟨f,_⟩ := a
  cases f with
  | emp | leaf | par => trivial
  | node t l r =>
    obtain ⟨u,v,e,q⟩ := h
    refine ⟨_,_,?_,q⟩
    have k := part_under i e
    obtain ⟨g,_⟩ := y
    cases g with
    | emp | leaf | par => cases k
    | node a x y => cases b; exact .nr k; exact .nl k

theorem matchRoots {x y : Tree s} (h : Dive x.val y.val) (e : x.val.label = y.val.label) :
    Sim x.val y.val := by
  obtain ⟨x,_,rx⟩ := x
  obtain ⟨y,_,ry⟩ := y
  cases x <;> cases y <;> simp [F.root,F.label] at rx ry e
  · cases e; exact Sim.refl _
  · obtain ⟨_,_,i,q⟩ := h
    subst_vars
    exact fun _ p => i.lift (q p)

theorem afLabels (u : α → Tree s) : AF (fun i j => (u i).val.label = (u j).val.label) := by
  apply AF.equalOn _ (s.map (false, ·) ++ s.map (true, ·))
  intro i
  obtain ⟨f,h,r⟩ := u i
  cases f with
  | emp | par => cases r
  | node a x y => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,h.1,rfl⟩))
  | leaf a => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,h,rfl⟩))

theorem afTrees (s : Ctx) : AF (fun x y : Tree s => Sim x.val y.val) := by
  classical
  suffices h : AF (fun x y : Tree s => Dive x.val y.val) from
    AF.mono (fun _ _ t => matchRoots t.1 t.2) (h.inter (afLabels id))
  apply Classical.byContradiction
  intro bad
  obtain ⟨f,h,small⟩ := AF.minimal (r := fun a b : Tree s => Dive a.val b.val) (Child (s := s)) (fun x => x.val.depth)
    (fun _ _ h => child_lt h) (fun _ _ _ h d => dive_up h d) bad
  let C := {x : Tree s // ∃ i, Child x (f i)}
  let u := fun i : C => i.val.val
  have hu : AF (fun i j => Sim (u i) (u j)) :=
    AF.mono (fun _ _ t => matchRoots t.1 t.2) (small.inter (afLabels (fun i : C => i.val)))
  have sub (b : Bool) (i : Nat) : F.In s (Branch b (f i).val) := by
    obtain ⟨t,p,_⟩ := f i
    cases t with
    | node => cases b; exact p.2.2; exact p.2.1
    | emp | leaf | par => trivial
  have sides (b : Bool) :
      AF (fun i j => Sim (Branch b (f i).val) (Branch b (f j).val)) := by
    refine afParts u hu _ (sub b) ?_
    intro i t it
    have p := part_info (sub b i) it
    exact ⟨⟨⟨t,p.1,p.2.1⟩,i,b,it⟩,rfl⟩
  have combine : ∀ x y : Tree s, x.val.label = y.val.label →
      Sim (Branch true x.val) (Branch true y.val) →
      Sim (Branch false x.val) (Branch false y.val) → Dive x.val y.val := by
    rintro ⟨x,_,rx⟩ ⟨y,_,ry⟩ e p q
    cases x with
    | emp | leaf | par => trivial
    | node a l r =>
      cases y <;> simp [F.root,F.label] at ry e
      subst_vars
      exact ⟨_,_,.here,Sim.node p q⟩
  obtain ⟨i,j,ij,e,p,q⟩ := ((afLabels f).inter ((sides true).inter (sides false))) id
  exact h i j ij (combine _ _ e p q)

theorem afForest (s : Ctx) : AF (fun x y : {f // F.In s f} => Sim x.val y.val) := by
  refine afParts (fun i : Tree s => i.val) (afTrees s) _ (fun i => i.property) ?_
  intro i t ht
  have h := part_info i.property ht
  exact ⟨⟨t,h.1,h.2.1⟩,rfl⟩

end Ticket

/- Ticket/Read.lean -/

/-! Finite-state recognition of the two forest languages. The extra query
'below a' asks whether an application tagged a can supply the given word. -/
namespace Ticket
inductive Query where
  | plain
  | flex
  | below (a : Ty)
  deriving DecidableEq, Repr

def combine (sp : Ctx → List (Ctx × Ctx)) (p q : Ctx → Bool) (w : Ctx) : Bool :=
  (sp w).any fun (l,r) => p l && q r

def seek (a b : Ty) (p q : Query → Ctx → Bool) (w : Ctx) : Bool :=
  (a == b && combine rsplits (p .flex) (q .flex) w) ||
  p (.below a) w || q (.below a) w

def F.test : F → Query → Ctx → Bool
  | .emp, .below _, _ | .leaf _, .below _, _ => false
  | .emp, _, w => w.isEmpty
  | .leaf a, _, w => w == [a]
  | .par x y, .below a, w => test x (.below a) w || test y (.below a) w
  | .par x y, t, w => combine splits (test x t) (test y t) w
  | .node _ x y, .plain, w => combine rsplits (test x .plain) (test y .plain) w
  | .node a x y, .flex, w => seek a a (test x) (test y) w
  | .node b x y, .below a, w => seek a b (test x) (test y) w

variable {a b : Ty} {s w z : Ctx} {x y f g : F} {p q : Ctx → Bool}

theorem combine_iff : combine splits p q w = true ↔
    ∃ l r, Merge l r w ∧ p l = true ∧ q r = true := by
  simp only [combine,List.any_eq_true,Prod.exists,mem_splits,Bool.and_eq_true]

theorem rcombine_iff : combine rsplits p q w = true ↔
    ∃ l r, RMerge l r w ∧ p l = true ∧ q r = true := by
  simp only [combine,List.any_eq_true,Prod.exists,mem_rsplits,Bool.and_eq_true]

theorem F.plain_iff : f.test .plain w = true ↔ Plain f w := by
  induction f generalizing w with
  | emp =>
    simp [test]; constructor
    · rintro rfl; exact .emp
    · intro h; cases h; rfl
  | leaf a =>
    simp [test]; constructor
    · rintro rfl; exact .leaf
    · intro h; cases h; rfl
  | par x y ih jh =>
    simp only [test,combine_iff,ih,jh]
    constructor
    · rintro ⟨_,_,e,i,j⟩; exact .par i j e
    · intro h; cases h with | par i j e => exact ⟨_,_,e,i,j⟩
  | node a x y ih jh =>
    simp only [test,rcombine_iff,ih,jh]
    constructor
    · rintro ⟨_,_,e,i,j⟩; exact .node i j e
    · intro h; cases h with | node i j e => exact ⟨_,_,e,i,j⟩

def Site (a : Ty) (f : F) (w : Ctx) : Prop :=
  ∃ x y l r, Under a x y f ∧ RMerge l r w ∧ Run x l ∧ Run y r

private theorem siteNode :
    Site a (.node b x y) w ↔
    ((a = b ∧ ∃ l r, RMerge l r w ∧ Run x l ∧ Run y r) ∨ Site a x w) ∨ Site a y w := by
  constructor
  · rintro ⟨u,v,l,r,i,e,p,q⟩
    cases i with
    | here => exact .inl (.inl ⟨rfl,l,r,e,p,q⟩)
    | nl h => exact .inl (.inr ⟨_,_,_,_,h,e,p,q⟩)
    | nr h => exact .inr ⟨_,_,_,_,h,e,p,q⟩
  · rintro ((⟨rfl,_,_,e,p,q⟩|⟨_,_,_,_,h,e,p,q⟩)|⟨_,_,_,_,h,e,p,q⟩)
    · exact ⟨_,_,_,_,.here,e,p,q⟩
    · exact ⟨_,_,_,_,.nl h,e,p,q⟩
    · exact ⟨_,_,_,_,.nr h,e,p,q⟩

private theorem runNode : Run (.node a x y) w ↔ Site a (.node a x y) w := by
  constructor
  · intro r; cases r with | node i l r m => exact ⟨_,_,_,_,i,m,l,r⟩
  · rintro ⟨_,_,_,_,i,m,l,r⟩; exact .node i l r m

private theorem tests (f : F) :
    (∀ w, f.test .flex w = true ↔ Run f w) ∧
    (∀ a w, f.test (.below a) w = true ↔ Site a f w) := by
  induction f with
  | emp =>
    constructor
    · intro w; simp [F.test]; constructor
      · rintro rfl; exact .emp
      · intro h; cases h; rfl
    · intro a w; simp only [F.test,Bool.false_eq_true,false_iff]
      rintro ⟨_,_,_,_,i,_⟩; cases i
  | leaf b =>
    constructor
    · intro w; simp [F.test]; constructor
      · rintro rfl; exact .leaf
      · intro h; cases h; rfl
    · intro a w; simp only [F.test,Bool.false_eq_true,false_iff]
      rintro ⟨_,_,_,_,i,_⟩; cases i
  | par x y ix iy =>
    constructor
    · intro w; simp only [F.test,combine_iff,ix.1,iy.1]
      constructor
      · rintro ⟨_,_,m,p,q⟩; exact .par p q m
      · intro h; cases h with | par p q m => exact ⟨_,_,m,p,q⟩
    · intro a w
      simp only [F.test,Bool.or_eq_true,ix.2,iy.2]
      constructor
      · rintro (⟨_,_,_,_,i,t⟩|⟨_,_,_,_,i,t⟩)
        · exact ⟨_,_,_,_,.pl i,t⟩
        · exact ⟨_,_,_,_,.pr i,t⟩
      · rintro ⟨_,_,_,_,i,t⟩
        cases i with
        | pl j => exact .inl ⟨_,_,_,_,j,t⟩
        | pr j => exact .inr ⟨_,_,_,_,j,t⟩
  | node b x y ix iy =>
    have eq : ∀ a w, seek a b x.test y.test w = true ↔ Site a (.node b x y) w := by
      intro a w
      simp only [seek,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,rcombine_iff,
        ix.1,iy.1,ix.2,iy.2,siteNode]
    exact ⟨fun w => (eq b w).trans runNode.symm,eq⟩

theorem F.run_iff : f.test .flex w = true ↔ Run f w := (tests f).1 w

def queries (s : Ctx) : List Query := .plain :: .flex :: s.map .below
def domain (ws : List Ctx) : List Ctx := ws.flatMap sublists

def probes (s : Ctx) (ws : List Ctx) : List (Query × Ctx) :=
  (queries s).flatMap fun t => (domain ws).map (t, ·)

def key (s : Ctx) (ws : List Ctx) (f : F) : List Bool :=
  (probes s ws).map fun (t,w) => f.test t w

variable {ws : List Ctx}

theorem domain_mem (h : w ∈ ws) : w ∈ domain ws :=
  List.mem_flatMap.mpr ⟨w,h,mem_sublists.mpr (.refl _)⟩

theorem domain_down (h : w ∈ domain ws) (i : z.Sublist w) : z ∈ domain ws := by
  obtain ⟨v,vw,hv⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨v,vw,mem_sublists.mpr (i.trans (mem_sublists.mp hv))⟩

theorem key_eq : key s ws f = key s ws g ↔
    ∀ t ∈ queries s, ∀ w ∈ domain ws, f.test t w = g.test t w := by
  unfold key
  rw [List.map_inj_left]
  constructor
  · intro h t i w j
    exact h (t,w) (List.mem_flatMap.mpr ⟨t,i,List.mem_map.mpr ⟨w,j,rfl⟩⟩)
  · rintro H ⟨t,w⟩
    intro i
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp i
    obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    cases e
    exact H _ hq _ hu

private theorem combine_eq {sp : Ctx → List (Ctx × Ctx)}
    (sub : ∀ l r, (l,r) ∈ sp w → Merge l r w)
    {t} (ht : t ∈ queries s) (hw : w ∈ domain ws)
    (h : key s ws x = key s ws f) (j : key s ws y = key s ws g) :
    combine sp (x.test t) (y.test t) w = combine sp (f.test t) (g.test t) w := by
  apply Bool.eq_iff_iff.mpr
  simp only [combine,List.any_eq_true,Prod.exists]
  apply exists_congr; intro l; apply exists_congr; intro r
  apply and_congr_right; intro hmem
  rw [key_eq.mp h t ht l (domain_down hw (sub l r hmem).subL),
      key_eq.mp j t ht r (domain_down hw (sub l r hmem).subR)]

theorem key_par (h : key s ws x = key s ws f) (j : key s ws y = key s ws g) :
    key s ws (.par x y) = key s ws (.par f g) := by
  apply key_eq.mpr
  intro t ht w hw
  cases t with
  | plain | flex => exact combine_eq (fun _ _ i => mem_splits.mp i) ht hw h j
  | below a => simp only [F.test,key_eq.mp h _ ht _ hw,key_eq.mp j _ ht _ hw]

theorem key_node (i : a ∈ s) (h : key s ws x = key s ws f) (j : key s ws y = key s ws g) :
    key s ws (.node a x y) = key s ws (.node a f g) := by
  apply key_eq.mpr
  intro t ht w hw
  have c := combine_eq (sp := rsplits) (fun _ _ e => (mem_rsplits.mp e).merge)
    (t := .flex) (by simp [queries]) hw h j
  have u : Query.below a ∈ queries s := by simp [queries,i]
  cases t with
  | plain => exact combine_eq (fun _ _ e => (mem_rsplits.mp e).merge) ht hw h j
  | flex => simp only [F.test,seek,c,key_eq.mp h _ u _ hw,key_eq.mp j _ u _ hw]
  | below b => simp only [F.test,seek,c,key_eq.mp h _ ht _ hw,key_eq.mp j _ ht _ hw]

end Ticket

/- Ticket/Short.lean -/

/-! Contraction of neighbouring equal letters. For short words one chain
with distinct application labels realizes exactly the unavoidable readings. -/
namespace Ticket

inductive Squeeze : Ctx → Ctx → Prop where
  | nil : Squeeze [] []
  | keep {a w v} : Squeeze w v → Squeeze (a :: w) (a :: v)
  | share {a w v} : Squeeze w (a :: v) → Squeeze (a :: w) (a :: v)

variable {a b : Ty} {l r z w v x y s : Ctx} {f : F}

theorem Squeeze.refl (w : Ctx) : Squeeze w w := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .keep ih

theorem Squeeze.head (p : Squeeze w v) : w.head? = v.head? := by cases p <;> rfl

private theorem Squeeze.drop (p : Squeeze w (a :: a :: v)) : Squeeze w (a :: v) := by
  induction w with
  | nil => cases p
  | cons _ _ ih =>
    cases p with
    | keep h => exact .share h
    | share h => exact .share (ih h)

/-- Consume a matching pair unless the source run must be shortened first. -/
def squeezes : Ctx → Ctx → Bool
  | [], v => v.isEmpty
  | _ :: _, [] => false
  | a :: w, b :: v =>
    a == b && (if w.head? == some a && v.head? != some a
      then squeezes w (b :: v) else squeezes w v)

theorem squeezes_iff : squeezes w v = true ↔ Squeeze w v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons => constructor <;> intro h <;> cases h
  | cons a w ih =>
    cases v with
    | nil => constructor <;> intro h <;> cases h
    | cons b v =>
      simp only [squeezes,Bool.and_eq_true,beq_iff_eq]
      constructor
      · rintro ⟨rfl,h⟩
        split at h
        · exact .share (ih.mp h)
        · exact .keep (ih.mp h)
      · intro p
        cases p with
        | keep h =>
          refine ⟨rfl,?_⟩
          simp [h.head, ih, h]
        | share h =>
          refine ⟨rfl,?_⟩
          by_cases e : v.head? = some a
          · have eq : ∃ u, v = a :: u := by
              cases v with
              | nil => cases e
              | cons b v => exact ⟨v, by rw [show b = a from Option.some.inj e]⟩
            obtain ⟨u,rfl⟩ := eq
            simpa using ih.mpr h.drop
          · simp [h.head,e,ih,h]

private theorem addR (d : Merge x y (a :: v)) (i : Squeeze l x) (j : Squeeze r y) :
    ∃ u t, RMerge u t (a :: v) ∧ Squeeze l u ∧ Squeeze (a :: r) t := by
  cases d with
  | left h => exact ⟨_,_,.both h,i,.keep j⟩
  | right h => exact ⟨_,_,.right h,i,.share j⟩
  | both h => exact ⟨_,_,.both h,i,.share j⟩

private theorem addBoth (d : Merge x y (a :: v)) (i : Squeeze l x) (j : Squeeze r y) :
    ∃ u t, RMerge u t (a :: v) ∧ Squeeze (a :: l) u ∧ Squeeze (a :: r) t := by
  cases d with
  | left h => exact ⟨_,_,.both h,.share i,.keep j⟩
  | right h => exact ⟨_,_,.both h,.keep i,.share j⟩
  | both h => exact ⟨_,_,.both h,.share i,.share j⟩

theorem Merge.squeeze (e : Merge l r w) (p : Squeeze w v) :
    ∃ x y, Merge x y v ∧ Squeeze l x ∧ Squeeze r y := by
  induction p generalizing l r with
  | nil => cases e; exact ⟨_,_,.nil,.nil,.nil⟩
  | keep h ih =>
    cases e with
    | left d => obtain ⟨_,_,t,i,j⟩ := ih d; exact ⟨_,_,.left t,.keep i,j⟩
    | right d => obtain ⟨_,_,t,i,j⟩ := ih d; exact ⟨_,_,.right t,i,.keep j⟩
    | both d => obtain ⟨_,_,t,i,j⟩ := ih d; exact ⟨_,_,.both t,.keep i,.keep j⟩
  | share h ih =>
    cases e with
    | left d =>
      obtain ⟨_,_,t,i,j⟩ := ih d
      obtain ⟨_,_,u,g,k⟩ := addR t.swap j i
      exact ⟨_,_,u.merge.swap,k,g⟩
    | right d =>
      obtain ⟨_,_,t,i,j⟩ := ih d
      obtain ⟨_,_,u,g,k⟩ := addR t i j
      exact ⟨_,_,u.merge,g,k⟩
    | both d =>
      obtain ⟨_,_,t,i,j⟩ := ih d
      obtain ⟨_,_,u,g,k⟩ := addBoth t i j
      exact ⟨_,_,u.merge,g,k⟩

theorem RMerge.squeeze (e : RMerge l r w) (p : Squeeze w v) :
    ∃ x y, RMerge x y v ∧ Squeeze l x ∧ Squeeze r y := by
  cases p with
  | nil => cases e; exact ⟨_,_,.nil,.nil,.nil⟩
  | keep h =>
    cases e with
    | right d => obtain ⟨_,_,t,i,j⟩ := d.squeeze h; exact ⟨_,_,.right t,i,.keep j⟩
    | both d => obtain ⟨_,_,t,i,j⟩ := d.squeeze h; exact ⟨_,_,.both t,.keep i,.keep j⟩
  | share h =>
    cases e with
    | right d => obtain ⟨_,_,t,i,j⟩ := d.squeeze h; exact addR t i j
    | both d => obtain ⟨_,_,t,i,j⟩ := d.squeeze h; exact addBoth t i j

theorem Plain.squeeze (e : Plain f w) (p : Squeeze w v) : Plain f v := by
  induction e generalizing v with
  | emp => cases p; exact .emp
  | leaf => cases p with
    | keep h => cases h; exact .leaf
    | share h => cases h
  | par _ _ d i j =>
    obtain ⟨_,_,u,g,k⟩ := d.squeeze p
    exact .par (i g) (j k) u
  | node _ _ d i j =>
    obtain ⟨_,_,u,g,k⟩ := d.squeeze p
    exact .node (i g) (j k) u

theorem Run.squeeze (e : Run f w) (p : Squeeze w v) : Run f v := by
  induction e generalizing v with
  | emp => cases p; exact .emp
  | leaf => cases p with
    | keep h => cases h; exact .leaf
    | share h => cases h
  | par _ _ d i j =>
    obtain ⟨_,_,u,g,k⟩ := d.squeeze p
    exact .par (i g) (j k) u
  | node c _ _ d i j =>
    obtain ⟨_,_,u,g,k⟩ := d.squeeze p
    exact .node c (i g) (j k) u

/-- The right leaf fixes the next letter. A jump is impossible because
each label occurs at most once on the chain. -/
theorem exactChain (ts : Ctx) (nd : ts.Nodup) (sub : ts ⊆ s) (hw : w ⊆ s)
    (n : w.length ≤ ts.length + 1) :
    ∃ f, F.In s f ∧ Tags ts f ∧ Plain f w ∧ ∀ v, Run f v → Squeeze w v := by
  induction w generalizing ts with
  | nil =>
    exact ⟨.emp,trivial,(by intro _ _ _ h; cases h),.emp,by intro _ h; cases h; exact .nil⟩
  | cons a w ih =>
    obtain ⟨ha,ht⟩ := List.cons_subset.mp hw
    cases w with
    | nil =>
      exact ⟨.leaf a,ha,(by intro _ _ _ h; cases h),.leaf,by intro _ h; cases h; exact .keep .nil⟩
    | cons b w =>
      cases ts with
      | nil => simp at n
      | cons c ts =>
        obtain ⟨nc,nt⟩ := List.nodup_cons.mp nd
        obtain ⟨hc,st⟩ := List.cons_subset.mp sub
        obtain ⟨g,ig,tg,pg,rg⟩ := ih ts nt st ht (by simpa using n)
        refine ⟨.node c g (.leaf a),⟨hc,ig,ha⟩,?_,.node pg .leaf (.right (Merge.empty _)),?_⟩
        · intro d u v e
          cases e with
          | here => exact List.mem_cons_self
          | nl h => exact List.mem_cons_of_mem _ (tg h)
          | nr h => cases h
        · intro v h
          cases h with
          | node u pl pr d =>
            cases u with
            | nl j => exact (nc (tg j)).elim
            | nr j => cases j
            | here =>
              cases pr
              cases d with
              | right h => rw [← h.nilR]; exact .keep (rg _ pl)
              | both h => rw [← h.nilR]; exact .share (rg _ pl)

end Ticket

/- Ticket/DecideForest.lean -/

/-! Decide whether some finite forest separates one plain reading from the
forbidden flexible readings. Each iteration adds a previously absent table.
The count of absent tables is used only in the termination proof. -/
namespace Ticket

def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => let t := bits n; t.map (false :: ·) ++ t.map (true :: ·)

theorem mem_bits (bs : List Bool) : bs ∈ bits bs.length := by
  induction bs with
  | nil => simp [bits]
  | cons b t ih =>
    cases b <;> simp [bits,ih]

variable {s w : Ctx} {ws : List Ctx} {fs : List F} {f g : F}

def generate (s : Ctx) (fs : List F) : List F :=
  .emp :: (s.map F.leaf ++ fs.reverse.flatMap fun x =>
    fs.reverse.flatMap fun y => .par x y :: s.map fun a => .node a x y)

theorem generate_iff : f ∈ generate s fs ↔
    f = .emp ∨ (∃ a ∈ s, F.leaf a = f) ∨
    (∃ x ∈ fs, ∃ y ∈ fs, f = .par x y ∨ ∃ a ∈ s, F.node a x y = f) := by
  simp only [generate,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_reverse]

def Inside (s : Ctx) (fs : List F) : Prop := ∀ f ∈ fs, F.In s f

theorem generate_in (i : Inside s fs) : Inside s (generate s fs) := by
  intro f hf
  rcases generate_iff.mp hf with rfl|⟨a,h,rfl⟩|⟨x,hx,y,hy,rfl|⟨a,h,rfl⟩⟩
  · trivial
  · exact h
  · exact ⟨i x hx,i y hy⟩
  · exact ⟨h,i x hx,i y hy⟩

def fresh (s : Ctx) (ws : List Ctx) (fs : List F) (f : F) : Bool :=
  let code := key s ws f
  !(fs.any fun g => code == key s ws g)

def nextF (s : Ctx) (ws : List Ctx) (fs : List F) : Option F :=
  (generate s fs).find? (fresh s ws fs)

def Represented (s : Ctx) (ws : List Ctx) (fs : List F) (f : F) : Prop :=
  ∃ g ∈ fs, key s ws f = key s ws g

theorem saturated (h : nextF s ws fs = none) (i : F.In s f) :
    Represented s ws fs f := by
  have step : ∀ g ∈ generate s fs, Represented s ws fs g := by
    intro g hg
    have r := List.find?_eq_none.mp h g hg
    simpa [fresh,Represented,List.any_eq_true] using r
  induction f with
  | emp => exact step _ (generate_iff.mpr (.inl rfl))
  | leaf a => exact step _ (generate_iff.mpr (.inr (.inl ⟨_,i,rfl⟩)))
  | par x y ix iy =>
    obtain ⟨l,u,p⟩ := ix i.1
    obtain ⟨r,v,q⟩ := iy i.2
    obtain ⟨g,m,t⟩ := step (.par l r) (generate_iff.mpr (.inr (.inr ⟨_,u,_,v,.inl rfl⟩)))
    exact ⟨g,m,(key_par p q).trans t⟩
  | node a x y ix iy =>
    obtain ⟨l,u,p⟩ := ix i.2.1
    obtain ⟨r,v,q⟩ := iy i.2.2
    obtain ⟨g,m,t⟩ := step (.node a l r)
      (generate_iff.mpr (.inr (.inr ⟨_,u,_,v,.inr ⟨a,i.1,rfl⟩⟩)))
    exact ⟨g,m,(key_node i.1 p q).trans t⟩

private def missing (s : Ctx) (ws : List Ctx) (fs : List F) : List (List Bool) :=
  (bits (probes s ws).length).filter fun t => !(fs.any fun g => t == key s ws g)

private theorem decr (h : nextF s ws fs = some f) :
    (missing s ws (f :: fs)).length < (missing s ws fs).length := by
  have eq : missing s ws (f :: fs) =
      (missing s ws fs).filter (fun t => !(t == key s ws f)) := by
    simp [missing,List.filter_filter]
  have m : key s ws f ∈ missing s ws fs := by
    apply List.mem_filter.mpr
    have he : (key s ws f).length = (probes s ws).length := by simp [key]
    exact ⟨he ▸ mem_bits (key s ws f),List.find?_some (p := fresh s ws fs) h⟩
  rw [eq]
  have sub : ((missing s ws fs).filter (fun t => !(t == key s ws f))).Sublist
      (missing s ws fs) := List.filter_sublist
  apply Nat.lt_of_not_ge
  intro le
  rw [← sub.eq_of_length_le le] at m
  simp at m

def separates (w : Ctx) (ws : List Ctx) (f : F) : Bool :=
  f.test .plain w && !(ws.any (f.test .flex))

def Solution (s w : Ctx) (ws : List Ctx) : Prop :=
  ∃ f, F.In s f ∧ Plain f w ∧ ∀ t ∈ ws, ¬Run f t

theorem separates_iff :
    separates w ws f = true ↔ Plain f w ∧ ∀ t ∈ ws, ¬ Run f t := by
  simp [separates,F.plain_iff,List.any_eq_false,F.run_iff]

theorem solved (i : F.In s f) (h : separates w ws f = true) : Solution s w ws :=
  ⟨f,i,separates_iff.mp h⟩

private theorem impossible (h : nextF s (w :: ws) fs = none)
    (n : ∀ g ∈ fs, ¬ separates w ws g = true) : ¬ Solution s w ws := by
  rintro ⟨f,i,p,v⟩
  obtain ⟨g,hg,e⟩ := saturated h i
  apply n g hg
  apply separates_iff.mpr
  constructor
  · apply F.plain_iff.mp
    rw [← key_eq.mp e .plain (by simp [queries]) _ (domain_mem (by simp))]
    exact F.plain_iff.mpr p
  · intro t ht u
    apply v t ht
    apply F.run_iff.mp
    rw [key_eq.mp e .flex (by simp [queries]) _ (domain_mem (by simp [ht]))]
    exact F.run_iff.mpr u

def saturate (s w : Ctx) (ws : List Ctx) (fs : List F) (i : Inside s fs)
    (n : ∀ g ∈ fs, ¬ separates w ws g = true) : Decidable (Solution s w ws) :=
  if doneNow : (generate s fs).any (separates w ws) then
    isTrue (by
      obtain ⟨f,hf,h⟩ := List.any_eq_true.mp doneNow
      exact solved (generate_in i f hf) h)
  else
    match h : nextF s (w :: ws) fs with
    | none => isFalse (impossible h n)
    | some f =>
      have m : f ∈ generate s fs := List.mem_of_find?_eq_some h
      saturate s w ws (f :: fs)
        (by intro g hg; rcases List.mem_cons.mp hg with rfl|t
            · exact generate_in i _ m
            · exact i _ t)
        (by intro g hg; rcases List.mem_cons.mp hg with rfl|t
            · exact fun q => doneNow (List.any_eq_true.mpr ⟨_,m,q⟩)
            · exact n _ t)
termination_by (missing s (w :: ws) fs).length
decreasing_by exact decr h

/-- A cheap candidate for all cases where parallel leaves suffice. -/
def scatter : Ctx → F
  | [] => .emp
  | a :: t => .par (.leaf a) (scatter t)

theorem scatter_in (i : w ⊆ s) : F.In s (scatter w) := by
  induction w with
  | nil => trivial
  | cons a t ih =>
    obtain ⟨u,v⟩ := List.cons_subset.mp i
    exact ⟨u,ih v⟩

theorem solution_avoids (u : Solution s w ws) : ∀ v ∈ ws, ¬ Squeeze w v := by
  obtain ⟨_,_,p,d⟩ := u
  exact fun v i c => d v i (p.squeeze c).run

theorem distinct_tags (s : Ctx) : s.eraseDups.Nodup := by
  induction s using (measure (fun t : Ctx => t.length)).wf.induction with
  | h s ih =>
    cases s with
    | nil => simp
    | cons a t =>
      rw [List.eraseDups_cons,List.nodup_cons]
      exact ⟨by simp, ih _ (Nat.lt_succ_of_le (List.length_filter_le _ _))⟩

/-- At most one distinct application label per gap in the word suffices. -/
theorem short_solution (hw : w ⊆ s) (n : w.length ≤ s.eraseDups.length + 1) :
    Solution s w ws ↔ ∀ v ∈ ws, ¬ Squeeze w v := by
  refine ⟨solution_avoids,fun h => ?_⟩
  obtain ⟨f,i,_,p,e⟩ := exactChain s.eraseDups (distinct_tags s)
    (fun {_} j => List.mem_eraseDups.mp j) hw n
  exact ⟨f,i,p,fun v j g => h v j (e v g)⟩

theorem scatter_plain (w : Ctx) : Plain (scatter w) w := by
  induction w with
  | nil => exact .emp
  | cons a w ih => exact .par .leaf ih (.left (Merge.empty _).swap)

/-- Never build a table for a short context. The negative shortcut also
works for long contexts. With no forbidden word, scatter always suffices. -/
def feasible (s w : Ctx) (ws : List Ctx) : Decidable (Solution s w ws) :=
  if i : ∀ a ∈ w, a ∈ s then
    have hw : w ⊆ s := fun {_} e => i _ e
    if d : ws.any (squeezes w) then
      isFalse (by
        obtain ⟨v,h,e⟩ := List.any_eq_true.mp d
        exact fun u => solution_avoids u v h (squeezes_iff.mp e))
    else if n : w.length ≤ s.eraseDups.length + 1 then
      isTrue ((short_solution hw n).mpr fun v h c =>
        d (List.any_eq_true.mpr ⟨v,h,squeezes_iff.mpr c⟩))
    else if q : ws.any ((scatter w).test .flex) then
      saturate s w ws [] (by simp [Inside]) (by simp)
    else
      isTrue ⟨_,scatter_in hw,scatter_plain w,fun _ h c =>
        q (List.any_eq_true.mpr ⟨_,h,F.run_iff.mpr c⟩)⟩
  else isFalse (by rintro ⟨_,j,p,_⟩; exact i (fun _ t => p.subset j t))

end Ticket

/- Ticket/Transfer.lean -/

/-! A converse for the reduced subsequence test. It characterizes transfer
to a subword, a different question from reading the whole target exactly. -/
namespace Ticket

variable {w v ts : Ctx}

/-- Every forest on this palette that reads w plainly can read
some subsequence of v flexibly. Only application labels are restricted. -/
def Transfers (ts w v : Ctx) : Prop :=
  ∀ f, Tags ts f → Plain f w → ∃ u, Run f u ∧ u.Sublist v

theorem Reduced.rigid (d : Reduced w) (e : Squeeze w v) : w = v := by
  induction e with
  | nil => rfl
  | keep _ ih => rw [ih d.2]
  | share e _ => exact (d.1 e.head).elim

theorem scatter_tags (ts w : Ctx) : Tags ts (scatter w) := by
  induction w with
  | nil => intro _ _ _ h; cases h
  | cons a w ih =>
    intro _ _ _ h
    cases h with
    | pl i => cases i
    | pr i => exact ih i

theorem transfer_iff (nd : ts.Nodup) :
    Transfers ts w v ↔ Tests (ts.length+1) w v := by
  constructor
  · intro h t d m j
    have hw : t ⊆ ts ++ w := fun {_} i => List.mem_append.mpr (.inr (j.subset i))
    obtain ⟨g,_,tg,p,e⟩ := exactChain ts nd
      (fun {_} i => List.mem_append.mpr (.inl i)) hw m
    have T : Tags ts (.par (scatter w) g) := by
      intro _ _ _ i
      cases i with
      | pl k => exact scatter_tags _ _ k
      | pr k => exact tg k
    obtain ⟨u,r,b⟩ := h _ T (.par (scatter_plain w) p (Merge.absorb j))
    cases r with
    | par _ q c => rw [d.rigid (e _ q)]; exact c.subR.trans b
  · intro h f tg p
    exact reducedWeak ts f tg p h

/-- Forbid a finite family of words and all their subsequences. A single
forest then suffices exactly when each word misses some reduced test. -/
theorem solution_domain_iff {s w : Ctx} {ws : List Ctx} (nd : s.Nodup) (hw : w ⊆ s) :
    Solution s w (domain ws) ↔ ∀ v ∈ ws, ¬ Tests (s.length+1) w v := by
  constructor
  · rintro ⟨f,i,p,h⟩ v j t
    obtain ⟨_,r,g⟩ := reducedWeak s f i.tags p t
    exact h _ (domain_down (domain_mem j) g) r
  · induction ws with
    | nil =>
      exact fun _ => ⟨_,scatter_in hw,scatter_plain w,by simp [domain]⟩
    | cons v ws ih =>
      intro h
      obtain ⟨f,i,p,e⟩ := ih (fun u j => h u (List.mem_cons_of_mem v j))
      have missing : ∃ t : Ctx, Reduced t ∧ t.length ≤ s.length+1 ∧ t.Sublist w ∧
          ¬ t.Sublist v := by
        apply Classical.byContradiction
        intro bad
        exact h v List.mem_cons_self (fun t d l j => Classical.byContradiction
          (fun no => bad ⟨t,d,l,j,no⟩))
      obtain ⟨t,d,l,j,no⟩ := missing
      obtain ⟨g,k,_,u,r⟩ := exactChain s nd (fun {_} a => a) (j.subset.trans hw) l
      refine ⟨.par f g,⟨i,k⟩,.par p u (Merge.absorb j),?_⟩
      intro z a b
      cases b with
      | par x y m =>
        obtain ⟨v',hv',hz⟩ := List.mem_flatMap.mp a
        have sub := mem_sublists.mp hz
        rcases List.mem_cons.mp hv' with rfl|hv'
        · apply no
          rw [d.rigid (r _ y)]
          exact m.subR.trans sub
        · exact e _ (domain_down (domain_mem hv') (m.subL.trans sub)) x

end Ticket

/- Ticket/Sharp.lean -/

/-! A uniform lower bound. Two letters suffice even if we require equality
of the full subsequence profiles up to the proposed smaller cutoff. -/
namespace Ticket.Sharp

def alt : Ty → Ty → Nat → Ctx
  | a, _, 0 => [a]
  | a, b, n+1 => a :: alt b a n

def pairs : Ty → Ty → Nat → Ctx
  | _, _, 0 => []
  | a, b, n+1 => b :: a :: pairs b a n

theorem alt_length (a b : Ty) (n : Nat) : (alt a b n).length = n+1 := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp [alt,ih]

theorem alt_reduced (a b : Ty) (n : Nat) (hne : a ≠ b) : Reduced (alt a b n) := by
  induction n generalizing a b with
  | zero => simp [alt,Reduced]
  | succ n ih =>
    rw [alt,Reduced]
    exact ⟨by cases n <;> simpa [alt] using hne.symm, ih b a hne.symm⟩

theorem binary (a b : Ty) (n : Nat) :
    alt a b n ⊆ [a,b] ∧ pairs a b n ⊆ [a,b] := by
  induction n generalizing a b with
  | zero => simp [alt,pairs]
  | succ n ih =>
    have sub : [b,a] ⊆ [a,b] := by simp
    obtain ⟨l,r⟩ := ih b a
    rw [alt,pairs]
    exact ⟨List.cons_subset.mpr ⟨by simp,l.trans sub⟩,
      List.cons_subset.mpr ⟨by simp,List.cons_subset.mpr ⟨by simp,r.trans sub⟩⟩⟩

/-- Use at most one letter per pair. -/
theorem any_binary (a b : Ty) (n : Nat) {t : Ctx}
    (len : t.length ≤ n) (h : t ⊆ [a,b]) : t.Sublist (pairs a b n) := by
  induction n generalizing a b t with
  | zero => simp at len; subst t; exact List.nil_sublist _
  | succ n ih =>
    cases t with
    | nil => exact List.nil_sublist _
    | cons x t =>
      obtain ⟨hx,ht⟩ := List.cons_subset.mp h
      have q := ih b a (t := t) (by simpa using len) (ht.trans (by simp))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rw [pairs]
      rcases hx with e|e <;> subst x
      · exact .cons b (.cons_cons a q)
      · exact .cons_cons b (q.cons a)

theorem no_alt (a b : Ty) (n : Nat) (hne : a ≠ b) :
    ¬ (alt a b n).Sublist (pairs a b n) := by
  induction n generalizing a b with
  | zero => intro h; cases h
  | succ n ih =>
    rw [alt,pairs]
    intro h
    cases h with
    | cons _ h => exact ih b a hne.symm h.of_cons_cons
    | cons_cons => contradiction

theorem sharp_profiles {ts : Ctx} (nd : ts.Nodup) {a b : Ty} (hne : a ≠ b) :
    ∃ w v : Ctx, w ⊆ [a,b] ∧ v ⊆ [a,b] ∧ Ext ts.length w v ∧ Ext ts.length v w ∧
      ¬ Transfers ts w v := by
  let v := pairs a b ts.length
  let t := alt a b ts.length
  obtain ⟨ht,hv⟩ := binary a b ts.length
  have hw : v ++ t ⊆ [a,b] := by
    intro x h
    exact (List.mem_append.mp h).elim (fun i => hv i) (fun i => ht i)
  refine ⟨v ++ t,v,hw,hv,?_,?_,?_⟩
  · intro u l j
    exact any_binary a b _ l (j.subset.trans hw)
  · intro u _ j
    exact j.trans (List.sublist_append_left _ _)
  · intro h
    exact no_alt a b _ hne ((transfer_iff nd).mp h (alt_reduced a b _ hne)
      (Nat.le_of_eq (alt_length a b _)) (List.sublist_append_right v t))

theorem sharp (n : Nat) : ∃ ts : Ctx, ts.Nodup ∧ ts.length = n ∧
    ∃ f, Tags ts f ∧ ¬ Weak n f := by
  let ts := (List.range n).map Ty.atom
  have nd : ts.Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun e r => e (Ty.atom.inj r)) List.nodup_range)
  have ln : ts.length = n := by simp [ts]
  obtain ⟨_,_,_,_,ew,_,noTr⟩ := sharp_profiles nd (a := .atom 0) (b := .atom 1) (by decide)
  rw [ln] at ew
  refine ⟨ts,nd,ln,Classical.byContradiction fun bad => noTr ?_⟩
  intro f tf pf
  have wf : Weak n f := Classical.byContradiction (fun nf => bad ⟨f,tf,nf⟩)
  exact wf pf ew

/-- The shortcut for exact separation can fail at the very next
length, even for a family closed under taking subsequences. -/
theorem short_limit {s : Ctx} (nd : s.Nodup) {a b : Ty} (ne : a ≠ b) (ab : [a,b] ⊆ s) :
    ∃ w v : Ctx, w ⊆ s ∧ w.length = s.length + 2 ∧ v ⊆ s ∧
      (∀ z ∈ domain [v], ¬ Squeeze w z) ∧ ¬ Solution s w (domain [v]) := by
  obtain ⟨hw,hv⟩ := binary a b (s.length+1)
  refine ⟨_,_,hw.trans ab,alt_length a b (s.length+1),hv.trans ab,?_,?_⟩
  · intro z j c
    obtain ⟨_,h,i⟩ := List.mem_flatMap.mp j
    cases List.mem_singleton.mp h
    exact no_alt _ _ _ ne (((alt_reduced _ _ _ ne).rigid c) ▸ mem_sublists.mp i)
  · intro e
    exact (solution_domain_iff nd (hw.trans ab)).mp e _ List.mem_cons_self
      (fun _ _ l j => any_binary _ _ _ l (j.subset.trans hw))

end Ticket.Sharp

/- Ticket/Rules.lean -/

namespace Ticket

structure Goal where
  k : Bool
  ctx : Ctx
  ty : Ty
  deriving Repr, DecidableEq

def Goal.proof (q : Goal) (n : Nat) : Prop := NF q.k q.ctx q.ty n
def Goal.ok (s : Ctx) (q : Goal) : Prop := q.ctx ⊆ s ∧ q.ty ∈ s

/-- The types obtainable from a variable by taking zero or more arguments. -/
def Ty.spine : Ty → List Ty
  | .atom i => [.atom i]
  | .arr a b => (a ⟶ b) :: b.spine

theorem Ty.mem_spine (a : Ty) : a ∈ a.spine := by cases a <;> simp [spine]

theorem Ty.next {a b t : Ty} (i : (a ⟶ b) ∈ t.spine) : b ∈ t.spine := by
  induction t with
  | atom => simp [spine] at i
  | arr u v _ iv =>
    rw [spine,List.mem_cons] at i ⊢
    rcases i with e|e
    · cases e; exact .inr b.mem_spine
    · exact .inr (iv e)

theorem NF.head {l a n k} (p : NF k l a n) (e : k = true) :
    ∃ x ∈ l, a ∈ Ty.spine x := by
  induction p with
  | var => exact ⟨_,List.mem_cons_self,Ty.mem_spine _⟩
  | app _ _ h i _ =>
    obtain ⟨x,m,t⟩ := i rfl
    exact ⟨x,h.merge.subL.subset m,Ty.next t⟩
  | neu | lam => contradiction

def domains (l : Ctx) (b : Ty) : Ctx :=
  (l.flatMap Ty.spine).filterMap fun
    | .arr a t => if t == b then some a else none
    | _ => none

theorem NF.domain {l a b n} (p : NF true l (a ⟶ b) n) : a ∈ domains l b := by
  obtain ⟨x,m,t⟩ := p.head rfl
  exact List.mem_filterMap.mpr ⟨_,List.mem_flatMap.mpr ⟨x,m,t⟩,by simp⟩

def rules : Goal → List (List Goal)
  | ⟨true,z,b⟩ =>
    (if z == [b] then [[]] else []) ++
    (rsplits z).flatMap fun (l,r) => (domains l b).map fun a =>
      [⟨true,l,a ⟶ b⟩, ⟨false,r,a⟩]
  | ⟨false,z,.arr a b⟩ => [[⟨false,a::z,b⟩],[⟨true,z,a ⟶ b⟩]]
  | ⟨false,z,.atom i⟩ => [[⟨true,z,.atom i⟩]]

theorem rule_neutral {z b ps} :
    ps ∈ rules ⟨true,z,b⟩ ↔ (z = [b] ∧ ps = []) ∨
      ∃ l r, RMerge l r z ∧ ∃ a ∈ domains l b,
        [Goal.mk true l (a ⟶ b),Goal.mk false r a] = ps := by
  simp only [rules,List.mem_append,List.mem_flatMap,Prod.exists,mem_rsplits,List.mem_map]
  split <;> rename_i h <;> simp_all

theorem Goal.build {q : Goal} {ps : List Goal} (h : ps ∈ rules q)
    (hp : ∀ p ∈ ps, ∃ n, Goal.proof p n) : ∃ n, q.proof n := by
  obtain ⟨k,z,t⟩ := q
  cases k with
  | true =>
    rcases rule_neutral.mp h with ⟨rfl,rfl⟩|⟨l,r,e,a,_,rfl⟩
    · exact ⟨_,NF.var⟩
    · obtain ⟨_,p⟩ := hp _ List.mem_cons_self
      obtain ⟨_,u⟩ := hp _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨_,NF.app p u e⟩
  | false =>
    cases t with
    | atom =>
      simp [rules] at h
      subst ps
      obtain ⟨_,p⟩ := hp _ List.mem_cons_self
      exact ⟨_,NF.neu p⟩
    | arr =>
      simp [rules] at h
      rcases h with rfl | rfl
      · obtain ⟨_,p⟩ := hp _ List.mem_cons_self
        exact ⟨_,NF.lam p⟩
      · obtain ⟨_,p⟩ := hp _ List.mem_cons_self
        exact ⟨_,NF.neu p⟩

theorem Goal.breakdown {s q n} (h : Goal.proof q n) (cs : Closed s) (o : Goal.ok s q) :
    ∃ ps ∈ rules q, ∀ p ∈ ps, Goal.ok s p ∧ ∃ m, m < n ∧ Goal.proof p m := by
  obtain ⟨k,z,t⟩ := q
  obtain ⟨hz,ht⟩ := o
  simp only [Goal.proof] at h
  cases h with
  | var => exact ⟨[],rule_neutral.mpr (.inl ⟨rfl,rfl⟩),by simp⟩
  | @app a b l r z i j p u e =>
    have hl := List.Subset.trans e.merge.subL.subset hz
    have hr := List.Subset.trans e.merge.subR.subset hz
    have f := p.target cs hl rfl
    refine ⟨_,rule_neutral.mpr (.inr ⟨_,_,e,_,p.domain,rfl⟩),?_⟩
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨⟨hl,f⟩,i,by omega,p⟩
    · exact ⟨⟨hr,(cs f).1⟩,j,by omega,u⟩
  | @neu _ _ i p =>
    refine ⟨[⟨true,z,t⟩],by cases t <;> simp [rules],?_⟩
    intro q h
    rw [List.mem_singleton] at h
    subst q
    exact ⟨⟨hz,ht⟩,i,Nat.lt_succ_self _,p⟩
  | @lam z a b i p =>
    refine ⟨[⟨false,a::z,b⟩],by simp [rules],?_⟩
    intro q h
    rw [List.mem_singleton] at h
    subst q
    exact ⟨⟨List.cons_subset.mpr ⟨(cs ht).1,hz⟩,(cs ht).2⟩,i,Nat.lt_succ_self _,p⟩

end Ticket

/- Ticket/Termination.lean -/

namespace Ticket

abbrev History := List Goal

def tag (q : Goal) := (q.k, q.ty)
def forbidden (h : History) (q : Goal) : List Ctx :=
  (h.filter fun p => tag p == tag q).map Goal.ctx

theorem forbidden_iff {w h q} :
    w ∈ forbidden h q ↔ ∃ p ∈ h, tag p = tag q ∧ p.ctx = w := by
  simp [forbidden,and_assoc]

def Allowed (s : Ctx) (h : History) (q : Goal) : Prop :=
  q.ty ∈ s ∧ Solution s q.ctx (forbidden h q)

instance allowedDec (s : Ctx) (h : History) (q : Goal) : Decidable (Allowed s h q) :=
  letI := feasible s q.ctx (forbidden h q)
  inferInstanceAs (Decidable (q.ty ∈ s ∧ Solution s q.ctx (forbidden h q)))

def Next (s : Ctx) (t h : History) : Prop := ∃ q, t = q :: h ∧ Allowed s h q

variable {s : Ctx} {q : Goal} {h : History}

theorem noPath (v : Nat → History) (u : Nat → Goal)
    (steps : ∀ i, v (i+1) = u i :: v i)
    (legal : ∀ i, Allowed s (v i) (u i)) : False := by
  classical
  have earlier (i j : Nat) (lt : i < j) : u i ∈ v j := by
    induction lt with
    | refl => rw [steps]; exact List.mem_cons_self
    | step _ ih => rw [steps]; exact List.mem_cons_of_mem _ ih
  let f := fun i => Classical.choose (legal i).2
  have info (i) : F.In s (f i) ∧ Plain (f i) (u i).ctx ∧
      ∀ w ∈ forbidden (v i) (u i), ¬ Run (f i) w :=
    Classical.choose_spec (legal i).2
  let g := fun i => (⟨f i,(info i).1⟩ : {t // F.In s t})
  have labels := AF.equalOn (fun i => tag (u i)) (s.map (true, ·) ++ s.map (false, ·)) (by
    intro i
    unfold tag
    cases e : (u i).k with
    | true => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,(legal i).1,rfl⟩))
    | false => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,(legal i).1,rfl⟩)))
  obtain ⟨i,j,lt,e,p⟩ := (labels.inter ((afForest s).pull g)) id
  exact (info j).2.2 (u i).ctx
    (forbidden_iff.mpr ⟨u i,earlier i j lt,e,rfl⟩) (p (info i).2.1)

/-- All extensions passing the separation test are well founded, even
without checking that consecutive goals match a proof rule. -/
theorem termination (s : Ctx) : WellFounded (Next s) := by
  classical
  apply WellFounded.intro
  intro h
  apply Classical.byContradiction
  intro bad
  let B := {v : History // ¬ Acc (Next s) v}
  have step (x : B) : ∃ q, Allowed s x.val q ∧ ¬ Acc (Next s) (q :: x.val) := by
    apply Classical.byContradiction
    intro hn
    apply x.property
    apply Acc.intro
    rintro _ ⟨q,rfl,u⟩
    exact Classical.byContradiction (fun a => hn ⟨_,u,a⟩)
  let advance := fun x : B => (⟨Classical.choose (step x) :: x.val,
    (Classical.choose_spec (step x)).2⟩ : B)
  let seq : Nat → B := Nat.rec (motive := fun _ => B) ⟨h,bad⟩ (fun _ x => advance x)
  exact noPath (fun i => (seq i).val) (fun i => Classical.choose (step (seq i)))
    (fun _ => rfl) (fun i => (Classical.choose_spec (step (seq i))).1)

end Ticket

/- Ticket/Search.lean -/

/-! An executable decision procedure. No bound on search depth is supplied
by the caller. The proof of well-foundedness is erased at runtime. -/
namespace Ticket

def search (s : Ctx) (h : History) (q : Goal) : Bool :=
  if _a : Allowed s h q then
    (rules q).any fun ps => ps.all fun p => search s (q :: h) p
  else false
termination_by (termination s).wrap h
decreasing_by
  change Next s (q :: h) h
  exact ⟨q,rfl,_a⟩

variable {s : Ctx} {q : Goal} {h : History} {n : Nat}

theorem search_iff : search s h q = true ↔
    Allowed s h q ∧ ∃ ps ∈ rules q, ∀ p ∈ ps, search s (q :: h) p = true := by
  rw [search]
  split <;> rename_i e <;> simp [e,List.any_eq_true,List.all_eq_true]

theorem search_sound (r : search s h q = true) : ∃ n, q.proof n := by
  induction h using (termination s).induction generalizing q with
  | h h ih =>
    obtain ⟨a,_,e,u⟩ := search_iff.mp r
    exact Goal.build e (fun p i => ih _ ⟨q,rfl,a⟩ (u p i))

/-- Every recorded ancestor requires strictly more nodes. -/
def Larger (h : History) (n : Nat) : Prop :=
  ∀ p ∈ h, ∀ i, p.proof i → n < i

theorem allowed_of_larger (cs : Closed s) (o : q.ok s) (p : q.proof n) (v : Larger h n) :
    Allowed s h q := by
  obtain ⟨f,w⟩ := NF.witness p cs o.1 o.2
  refine ⟨o.2,f,w.alphabet,w.read,?_⟩
  intro t i e
  obtain ⟨r,j,d,rfl⟩ := forbidden_iff.mp i
  obtain ⟨m,le,u⟩ := w.realize e
  have a : r.k = q.k := congrArg Prod.fst d
  have b : r.ty = q.ty := congrArg Prod.snd d
  exact Nat.not_lt_of_ge le (v r j m (by unfold Goal.proof; rw [a,b]; exact u))

theorem search_complete (cs : Closed s) (o : q.ok s) (u : q.proof n)
    (v : Larger h n) : search s h q = true := by
  induction h using (termination s).induction generalizing q n with
  | h h ih =>
    obtain ⟨m,p,minimal⟩ := AF.minimum q.proof id ⟨n,u⟩
    have a := allowed_of_larger cs o u v
    obtain ⟨ps,rule,sub⟩ := Goal.breakdown p cs o
    refine search_iff.mpr ⟨a,ps,rule,?_⟩
    intro t i
    obtain ⟨ok,k,lt,proof⟩ := sub t i
    refine ih _ ⟨q,rfl,a⟩ ok proof ?_
    intro r j l g
    rcases List.mem_cons.mp j with rfl|j
    · exact Nat.lt_of_lt_of_le lt (minimal l g)
    · exact Nat.lt_trans (Nat.lt_of_lt_of_le lt (minimal n u)) (v r j l g)

def decideTicket (a : Ty) : Bool :=
  search a.subs.eraseDups [] ⟨false,[],a⟩

theorem sound {a : Ty} (h : decideTicket a = true) : Prov a := by
  obtain ⟨n,p⟩ := search_sound (s := a.subs.eraseDups) (h := []) (q := ⟨false,[],a⟩) h
  exact NF.sound p

theorem complete {a : Ty} (p : Prov a) : decideTicket a = true := by
  obtain ⟨n,h⟩ := p.normal
  have cs : Closed a.subs.eraseDups := by
    intro x y h
    simpa only [List.mem_eraseDups] using a.closed (List.mem_eraseDups.mp h)
  exact search_complete (q := ⟨false,[],a⟩) (n := n) (h := []) cs
    ⟨by simp, List.mem_eraseDups.mpr a.self_mem⟩ h (by simp [Larger])

theorem ticket_iff (a : Ty) : decideTicket a = true ↔ Prov a := ⟨sound,complete⟩

theorem negative_iff (a : Ty) : decideTicket a = false ↔ ¬ Prov a := by
  rw [← ticket_iff]
  cases decideTicket a <;> simp

theorem combinators_iff (a : Ty) : decideTicket a = true ↔ ∃ t, Has t a :=
  (ticket_iff a).trans prov_iff_has

def decision (a : Ty) : Decidable (Prov a) :=
  if h : decideTicket a = true then isTrue (sound h) else isFalse (fun p => h (complete p))

end Ticket

/- Ticket/Examples.lean -/

/-! Two proof-level examples. The second replays Branden Fitelson's
15-line condensed-detachment certificate in §3 of the companion paper
archived at https://doi.org/10.5281/zenodo.25103088. Each use of a previous
line has fresh implicit type arguments. Lean checks the instantiations. -/
namespace Ticket.Examples

theorem identity (a : Ty) : decideTicket (a ⟶ a) = true := complete .i

/-- A variable cannot simply be left unused. Both hypotheses here are atomic. -/
theorem noDiscard (i j : Nat) :
    decideTicket (.atom i ⟶ .atom j ⟶ .atom i) = false := by
  apply (negative_iff _).mpr
  intro h
  obtain ⟨_,p⟩ := h.normal
  cases p with
  | neu u => obtain ⟨_,e,_⟩ := u.head rfl; cases e
  | lam p =>
    cases p with
    | neu u =>
      obtain ⟨x,e,d⟩ := u.head rfl
      simp at e; subst x; simp [Ty.spine] at d
    | lam p =>
      cases p with
      | neu u =>
        cases u with
        | app f _ m =>
          obtain ⟨x,e,d⟩ := f.head rfl
          have a := m.merge.subL.subset e
          simp at a
          rcases a with rfl|rfl <;> simp [Ty.spine] at d

section
variable {a b c d e : Ty}

private theorem line4 : Prov ((((a ⟶ b) ⟶ c ⟶ b) ⟶ d) ⟶ (c ⟶ a) ⟶ d) :=
  .mp .bp .bp
private theorem line5 : Prov ((a ⟶ ((b ⟶ c) ⟶ d ⟶ c) ⟶ e) ⟶ a ⟶ (d ⟶ b) ⟶ e) :=
  .mp .b line4
private theorem line6 : Prov (((a ⟶ b) ⟶ c) ⟶ (a ⟶ d) ⟶ (d ⟶ b) ⟶ c) :=
  .mp line5 .b
private theorem line7 :
    Prov ((((a ⟶ b) ⟶ (b ⟶ c) ⟶ d) ⟶ e) ⟶ ((a ⟶ c) ⟶ d) ⟶ e) :=
  .mp .bp line6
private theorem line8 : Prov (((a ⟶ b) ⟶ a) ⟶ (a ⟶ b) ⟶ b) :=
  .mp line4 .w
private theorem line9 : Prov ((a ⟶ a ⟶ b) ⟶ ((a ⟶ b) ⟶ b) ⟶ b) :=
  .mp line4 line8
private theorem line10 : Prov (((a ⟶ a) ⟶ b) ⟶ (((a ⟶ a) ⟶ b) ⟶ b) ⟶ b) :=
  .mp line7 line9
private theorem line11 :
    Prov (((a ⟶ a) ⟶ b) ⟶ (b ⟶ c) ⟶ (((a ⟶ a) ⟶ c) ⟶ c) ⟶ c) :=
  .mp line6 line10
private theorem line12 :
    Prov ((a ⟶ b) ⟶ ((a ⟶ b) ⟶ c) ⟶ (((b ⟶ b) ⟶ c) ⟶ c) ⟶ c) :=
  .mp line4 line11
private theorem line13 :
    Prov (((((a ⟶ b) ⟶ c) ⟶ (((b ⟶ b) ⟶ c) ⟶ c) ⟶ c) ⟶ d) ⟶ (a ⟶ b) ⟶ d) :=
  .mp .bp line12
private theorem line14 :
    Prov ((((a ⟶ b) ⟶ c) ⟶ d) ⟶
      ((((a ⟶ b) ⟶ e) ⟶ (((b ⟶ b) ⟶ e) ⟶ e) ⟶ e) ⟶ c) ⟶ d) :=
  .mp .bp line13
theorem line15 :
    Prov ((a ⟶ b) ⟶ ((((a ⟶ b) ⟶ c) ⟶ (((b ⟶ b) ⟶ c) ⟶ c) ⟶ c) ⟶ d) ⟶
      (((b ⟶ b) ⟶ d) ⟶ d) ⟶ d) :=
  .mp line13 line14
end

def Z (a c d : Ty) : Ty :=
  let k := c ⟶ c
  let s := k ⟶ d
  let r := s ⟶ (s ⟶ d) ⟶ d
  k ⟶ (r ⟶ a) ⟶ ((k ⟶ a) ⟶ a) ⟶ a

theorem provZ (a c d : Ty) : Prov (Z a c d) :=
  line15 (a := c) (b := c) (c := d) (d := a)

theorem acceptZ (a c d : Ty) : decideTicket (Z a c d) = true := complete (provZ a c d)

end Ticket.Examples

/- Ticket/Steps.lean -/

/-! Exact size bookkeeping for certificate extraction. Each permitted rule
contributes one node, including the change from neutral to normal mode. -/
namespace Ticket
variable {q p t : Goal} {n m : Nat} {s : Ctx}

theorem rule_zero (h : [] ∈ rules q) :
    ∃ a, q = ⟨true,[a],a⟩ := by
  obtain ⟨k,z,b⟩ := q
  cases k with
  | false => cases b <;> simp [rules] at h
  | true =>
    rcases rule_neutral.mp h with ⟨rfl,_⟩|⟨_,_,_,_,_,e⟩
    · exact ⟨_,rfl⟩
    · cases e

theorem rule_one (h : [p] ∈ rules q) :
    (∃ z a, q = ⟨false,z,a⟩ ∧ p = ⟨true,z,a⟩) ∨
    (∃ z a b, q = ⟨false,z,a ⟶ b⟩ ∧ p = ⟨false,a :: z,b⟩) := by
  obtain ⟨k,z,b⟩ := q
  cases k with
  | true =>
    rcases rule_neutral.mp h with ⟨_,e⟩|⟨_,_,_,_,_,e⟩ <;> cases e
  | false =>
    cases b with
    | atom => simp [rules] at h; exact .inl ⟨_,_,rfl,h⟩
    | arr =>
      simp [rules] at h
      rcases h with h|h
      · exact .inr ⟨_,_,_,rfl,h⟩
      · exact .inl ⟨_,_,rfl,h⟩

theorem rule_two (h : [p,t] ∈ rules q) :
    ∃ l r z a b, q = ⟨true,z,b⟩ ∧ p = ⟨true,l,a ⟶ b⟩ ∧
      t = ⟨false,r,a⟩ ∧ RMerge l r z := by
  obtain ⟨k,z,b⟩ := q
  cases k with
  | false => cases b <;> simp [rules] at h
  | true =>
    rcases rule_neutral.mp h with ⟨_,e⟩|⟨l,r,e,a,_,h⟩
    · cases e
    · cases h; exact ⟨_,_,_,_,_,rfl,rfl,rfl,e⟩

theorem rule_var (a : Ty) : [] ∈ rules ⟨true,[a],a⟩ :=
  rule_neutral.mpr (.inl ⟨rfl,rfl⟩)

theorem rule_neu (z : Ctx) (a : Ty) :
    [⟨true,z,a⟩] ∈ rules ⟨false,z,a⟩ := by cases a <;> simp [rules]

theorem rule_lam (z : Ctx) (a b : Ty) :
    [⟨false,a :: z,b⟩] ∈ rules ⟨false,z,a ⟶ b⟩ := by simp [rules]

theorem rule_app {a b l r z} (f : NF true l (a ⟶ b) n) (e : RMerge l r z) :
    [⟨true,l,a ⟶ b⟩,⟨false,r,a⟩] ∈ rules ⟨true,z,b⟩ :=
  rule_neutral.mpr (.inr ⟨_,_,e,_,f.domain,rfl⟩)

/-- One step of a proof with a given size. The predicate on the
premises includes the alphabet invariant needed for recursion. -/
inductive Step (r : Goal → List (List Goal)) (P : Goal → Nat → Prop) (q : Goal) : Nat → Prop where
  | zero : [] ∈ r q → Step r P q 1
  | one {p : Goal} {n : Nat} : [p] ∈ r q → P p n → Step r P q (n+1)
  | two {p t : Goal} {n m : Nat} : [p,t] ∈ r q → P p n → P t m → Step r P q (n+m+1)

theorem Goal.step (h : q.proof n) (cs : Closed s) (o : q.ok s) :
    Step rules (fun p m => p.ok s ∧ p.proof m) q n := by
  obtain ⟨k,z,t⟩ := q
  obtain ⟨hz,ht⟩ := o
  simp only [Goal.proof] at h
  cases h with
  | var => exact .zero (rule_var _)
  | neu p => exact .one (rule_neu _ _) ⟨⟨hz,ht⟩,p⟩
  | lam p =>
    obtain ⟨a,b⟩ := cs ht
    exact .one (rule_lam _ _ _) ⟨⟨List.cons_subset.mpr ⟨a,hz⟩,b⟩,p⟩
  | app p u e =>
    have l := List.Subset.trans e.merge.subL.subset hz
    have r := List.Subset.trans e.merge.subR.subset hz
    have f := p.target cs l rfl
    exact .two (rule_app p e) ⟨⟨l,f⟩,p⟩ ⟨⟨r,(cs f).1⟩,u⟩

end Ticket

/- Ticket/Best.lean -/

/-! Minimum-size certificates for the finite normal-goal search.

The certificate type is deliberately independent of `NF`.  A certificate
records only its root goal and the rule instance used at each node.  The
`best` function evaluates the finite rule list and keeps the least-size
successful certificate.  Its well-founded recursion is the same relation
used by `search`.
-/
namespace Ticket

inductive Cert where
  | zero (q : Goal)
  | one (q : Goal) (p : Cert)
  | two (q : Goal) (p r : Cert)
  deriving Repr

namespace Cert

def root : Cert → Goal
  | .zero q => q
  | .one q _ => q
  | .two q _ _ => q

def nodes : Cert → Nat
  | .zero _ => 1
  | .one _ p => p.nodes + 1
  | .two _ p q => p.nodes + q.nodes + 1

def check (r : Goal → List (List Goal)) : Cert → Bool
  | .zero q => [] ∈ r q
  | .one q p => [p.root] ∈ r q && p.check r
  | .two q p t => [p.root,t.root] ∈ r q && p.check r && t.check r

theorem check_zero (r : Goal → List (List Goal)) (q : Goal) :
    (Cert.zero q).check r = true ↔ [] ∈ r q := by simp [check]

theorem check_one (r : Goal → List (List Goal)) (q : Goal) (p : Cert) :
    (Cert.one q p).check r = true ↔ [p.root] ∈ r q ∧ p.check r = true := by
  simp [check]

theorem check_two (r : Goal → List (List Goal)) (q : Goal) (p t : Cert) :
    (Cert.two q p t).check r = true ↔
      [p.root,t.root] ∈ r q ∧ p.check r = true ∧ t.check r = true := by
  simp [check, and_assoc]

end Cert

def smaller (x y : Option Cert) : Option Cert :=
  match x, y with
  | none, z => z
  | z, none => z
  | some p, some q => if p.nodes ≤ q.nodes then some p else some q

def pick : List (Option Cert) → Option Cert
  | [] => none
  | x :: xs => smaller x (pick xs)

theorem smaller_left_spec (p : Cert) (q : Option Cert) :
    ∃ u, smaller (some p) q = some u ∧ u.nodes ≤ p.nodes := by
  cases q with
  | none => exact ⟨p, by simp [smaller], Nat.le_refl _⟩
  | some q =>
    by_cases e : p.nodes ≤ q.nodes
    · exact ⟨p, by simp [smaller,e], Nat.le_refl _⟩
    · exact ⟨q, by simp [smaller,e], Nat.le_of_not_ge e⟩

theorem smaller_right_spec (p : Option Cert) (q : Cert) :
    ∃ u, smaller p (some q) = some u ∧ u.nodes ≤ q.nodes := by
  cases p with
  | none => exact ⟨q, by simp [smaller], Nat.le_refl _⟩
  | some p =>
    by_cases e : p.nodes ≤ q.nodes
    · exact ⟨p, by simp [smaller,e], e⟩
    · exact ⟨q, by simp [smaller,e], Nat.le_refl _⟩

theorem pick_mem {xs : List (Option Cert)} {p : Cert}
    (h : some p ∈ xs) : ∃ q, pick xs = some q ∧ q.nodes ≤ p.nodes := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨u,hu,le⟩ := smaller_left_spec p (pick xs)
      exact ⟨u, by simpa [pick] using hu, le⟩
    · obtain ⟨q,hq,le⟩ := ih h
      obtain ⟨u,hu,le'⟩ := smaller_right_spec x q
      exact ⟨u, by simpa [pick,hq] using hu, Nat.le_trans le' le⟩

theorem smaller_mem {x y : Option Cert} {q : Cert}
    (h : smaller x y = some q) : x = some q ∨ y = some q := by
  cases x with
  | none =>
    cases y with
    | none => simp [smaller] at h
    | some y => exact .inr (by simpa [smaller] using h)
  | some x =>
    cases y with
    | none => exact .inl (by simpa [smaller] using h)
    | some y =>
      by_cases e : x.nodes ≤ y.nodes
      · exact .inl (by simpa [smaller,e] using h)
      · exact .inr (by simpa [smaller,e] using h)

theorem pick_mem_of_some {xs : List (Option Cert)} {q : Cert}
    (h : pick xs = some q) : some q ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    have e := smaller_mem (x := x) (y := pick xs) h
    rcases e with e|e
    · exact List.mem_cons.mpr (.inl e.symm)
    · exact List.mem_cons.mpr (.inr (ih e))

def assemble (q : Goal) (get : Goal → Option Cert) : List Goal → Option Cert
  | [] => some (.zero q)
  | [p] => (get p).map (.one q)
  | [p,t] => (get p).bind fun u => (get t).map (.two q u)
  | _ => none

theorem assemble_spec {q : Goal} {get : Goal → Option Cert} {ps : List Goal} {c : Cert}
    (h : assemble q get ps = some c) :
    (ps = [] ∧ c = .zero q) ∨
    (∃ p u, ps = [p] ∧ get p = some u ∧ c = .one q u) ∨
    (∃ p t u v, ps = [p,t] ∧ get p = some u ∧ get t = some v ∧ c = .two q u v) := by
  cases ps with
  | nil => simp [assemble] at h; exact .inl ⟨rfl,h.symm⟩
  | cons p ps =>
    cases ps with
    | nil =>
      cases hp : get p with
      | none => simp [assemble,hp] at h
      | some u =>
        have hc : c = .one q u := Option.some.inj (by simpa [assemble,hp] using h.symm)
        exact .inr (.inl ⟨p,u,rfl,hp,hc⟩)
    | cons t ps =>
      cases ps with
      | nil =>
        cases hp : get p with
        | none => simp [assemble,hp] at h
        | some u =>
          cases ht : get t with
          | none => simp [assemble,hp,ht] at h
          | some v =>
            have hc : c = .two q u v :=
              Option.some.inj (by simpa [assemble,hp,ht] using h.symm)
            exact .inr (.inr ⟨p,t,u,v,rfl,hp,ht,hc⟩)
      | cons a ps => simp [assemble] at h

def best (r : Goal → List (List Goal)) (s : Ctx) (h : History) (q : Goal) : Option Cert :=
  if _a : Allowed s h q then
    pick ((r q).map (assemble q (fun p => best r s (q :: h) p)))
  else none
termination_by (termination s).wrap h
decreasing_by
  all_goals
    change Next s (q :: h) h
    exact ⟨q,rfl,_a⟩

theorem best_le_candidate {r : Goal → List (List Goal)} {s : Ctx} {h : History} {q : Goal}
    (ha : Allowed s h q) {ps : List Goal} {t : Cert}
    (hm : ps ∈ r q)
    (ht : assemble q (fun p => best r s (q :: h) p) ps = some t) :
    ∃ c, best r s h q = some c ∧ c.nodes ≤ t.nodes := by
  rw [best]
  split
  · have hc : some t ∈ (r q).map (assemble q (fun p => best r s (q :: h) p)) :=
      List.mem_map.mpr ⟨ps,hm,ht⟩
    obtain ⟨c,hc',le⟩ := pick_mem hc
    exact ⟨c,hc',le⟩
  · contradiction

theorem best_zero {r : Goal → List (List Goal)} {s : Ctx} {h : History} {q : Goal}
    (ha : Allowed s h q) (hm : [] ∈ r q) :
    ∃ c, best r s h q = some c ∧ c.nodes ≤ 1 := by
  obtain ⟨c,hc,le⟩ :=
    best_le_candidate (t := .zero q) ha hm (by simp [assemble])
  exact ⟨c,hc,by simpa [Cert.nodes] using le⟩

theorem best_one {r : Goal → List (List Goal)} {s : Ctx} {h : History} {q p : Goal}
    (ha : Allowed s h q) (hm : [p] ∈ r q)
    {u : Cert} (hu : best r s (q :: h) p = some u) :
    ∃ c, best r s h q = some c ∧ c.nodes ≤ u.nodes + 1 := by
  obtain ⟨c,hc,le⟩ :=
    best_le_candidate (t := .one q u) ha hm (by simp [assemble,hu])
  exact ⟨c,hc,by simpa [Cert.nodes] using le⟩

theorem best_two {r : Goal → List (List Goal)} {s : Ctx} {h : History}
    {q p t : Goal} (ha : Allowed s h q) (hm : [p,t] ∈ r q)
    {u v : Cert} (hu : best r s (q :: h) p = some u)
    (hv : best r s (q :: h) t = some v) :
    ∃ c, best r s h q = some c ∧ c.nodes ≤ u.nodes + v.nodes + 1 := by
  obtain ⟨c,hc,le⟩ :=
    best_le_candidate (t := .two q u v) ha hm (by simp [assemble,hu,hv])
  exact ⟨c,hc,by simpa [Cert.nodes] using le⟩

theorem best_sound {r : Goal → List (List Goal)} {s : Ctx} {h : History} {q : Goal}
    {c : Cert} (hb : best r s h q = some c) :
    c.root = q ∧ c.check r = true := by
  induction h using (termination s).induction generalizing q c with
  | h h ih =>
    rw [best] at hb
    split at hb <;> rename_i a
    · have hd : some c ∈ (r q).map (assemble q (fun p => best r s (q :: h) p)) :=
        pick_mem_of_some hb
      obtain ⟨ps,hps,he⟩ := List.mem_map.mp hd
      obtain hz|ho|ht := assemble_spec he
      · obtain ⟨rfl,rfl⟩ := hz
        exact ⟨rfl,by simp [Cert.check,hps]⟩
      · obtain ⟨p,u,rfl,hu,rfl⟩ := ho
        have cu := ih _ ⟨q,rfl,a⟩ hu
        exact ⟨rfl,by simp [Cert.check,hps,cu.1,cu.2]⟩
      · obtain ⟨p,t,u,v,rfl,hu,hv,rfl⟩ := ht
        have cu := ih _ ⟨q,rfl,a⟩ hu
        have cv := ih _ ⟨q,rfl,a⟩ hv
        exact ⟨rfl,by simp [Cert.check,hps,cu.1,cu.2,cv.1,cv.2]⟩
    · simp at hb

end Ticket

/- Ticket/Minimum.lean -/

/-! The pruning test preserves the size of a smallest proof. We separate
the induction from the choice of rule set so that state restrictions can
use exactly the same minimizer. -/
namespace Ticket

def Higher (P : Goal → Nat → Prop) (h : History) (n : Nat) : Prop :=
  ∀ p ∈ h, ∀ i, P p i → n < i

theorem best_bound {r : Goal → List (List Goal)} {s : Ctx}
    (P : Goal → Nat → Prop) (G : Goal → Prop)
    (permit : ∀ {q n h}, G q → P q n → Higher P h n → Allowed s h q)
    (split : ∀ {q n}, G q → P q n → Step r (fun p m => G p ∧ P p m) q n)
    {q n h} (o : G q) (p : P q n) (large : Higher P h n) :
    ∃ c, best r s h q = some c ∧ c.nodes ≤ n := by
  induction h using (termination s).induction generalizing q n with
  | h h ih =>
    obtain ⟨m,t,lo⟩ := AF.minimum (P q) id ⟨n,p⟩
    have mn : m ≤ n := lo n p
    have ok := permit o p large
    have sub (u : Goal) (i : Nat) (g : G u ∧ P u i) (lt : i < m) :
        ∃ c, best r s (q :: h) u = some c ∧ c.nodes ≤ i := by
      refine ih _ ⟨q,rfl,ok⟩ g.1 g.2 ?_
      intro v j k d
      rcases List.mem_cons.mp j with rfl|j
      · exact Nat.lt_of_lt_of_le lt (lo _ d)
      · exact Nat.lt_trans (Nat.lt_of_lt_of_le lt mn) (large v j k d)
    cases split o t with
    | zero a =>
      obtain ⟨c,e,l⟩ := best_zero ok a
      exact ⟨c,e,Nat.le_trans l mn⟩
    | one a b =>
      obtain ⟨_,e,l⟩ := sub _ _ b (by omega)
      obtain ⟨c,f,d⟩ := best_one ok a e
      exact ⟨c,f,by omega⟩
    | two a b d =>
      obtain ⟨_,e,l⟩ := sub _ _ b (by omega)
      obtain ⟨_,f,k⟩ := sub _ _ d (by omega)
      obtain ⟨c,g,x⟩ := best_two ok a e f
      exact ⟨c,g,by omega⟩

theorem Cert.normal {c : Cert} (v : c.check rules = true) : c.root.proof c.nodes := by
  induction c with
  | zero q =>
    obtain ⟨_,rfl⟩ := rule_zero ((check_zero _ _).mp v)
    exact NF.var
  | one q u ih =>
    obtain ⟨e,h⟩ := (check_one _ _ _).mp v
    have f := ih h
    rcases rule_one e with ⟨_,_,rfl,r⟩|⟨_,_,_,rfl,r⟩ <;> rw [r] at f
    · exact NF.neu f
    · exact NF.lam f
  | two q u t ih jh =>
    obtain ⟨e,h,k⟩ := (check_two _ _ _ _).mp v
    obtain ⟨_,_,_,_,_,rfl,r,d,m⟩ := rule_two e
    have f := ih h
    have g := jh k
    rw [r] at f
    rw [d] at g
    exact NF.app f g m

def goalOf (a : Ty) : Goal := ⟨false,[],a⟩

def verifyCert (a : Ty) (c : Cert) : Bool :=
  decide (c.root = goalOf a) && c.check rules

/-- This test uses the local proof rules alone. No search history,
termination relation or optimization claim is part of the checker. -/
theorem verifyCert_normal {a : Ty} {c : Cert} (v : verifyCert a c = true) :
    NF false [] a c.nodes := by
  simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq] at v
  have p := Cert.normal v.2
  rw [v.1] at p
  exact p

theorem verifyCert_sound {a : Ty} {c : Cert} (v : verifyCert a c = true) : Prov a :=
  NF.sound (verifyCert_normal v)

def minimumProof (a : Ty) : Option Cert :=
  best rules a.subs.eraseDups [] (goalOf a)

theorem Ty.closed_unique (a : Ty) : Closed a.subs.eraseDups := by
  intro x y h
  simpa only [List.mem_eraseDups] using a.closed (List.mem_eraseDups.mp h)

theorem root_ok (a : Ty) : (goalOf a).ok a.subs.eraseDups :=
  ⟨by simp [goalOf],List.mem_eraseDups.mpr a.self_mem⟩

theorem minimumProof_bound {a : Ty} {n : Nat} (p : NF false [] a n) :
    ∃ c, minimumProof a = some c ∧ c.nodes ≤ n :=
  best_bound Goal.proof (Goal.ok a.subs.eraseDups)
    (fun o p h => allowed_of_larger a.closed_unique o p h)
    (fun o p => Goal.step p a.closed_unique o) (root_ok a) (n := n) (h := []) p
    (by simp [Higher])

theorem minimumProof_correct {a : Ty} {c : Cert} (e : minimumProof a = some c) :
    verifyCert a c = true ∧ ∀ n, NF false [] a n → c.nodes ≤ n := by
  have s := best_sound e
  refine ⟨by simp [verifyCert,s.1,s.2],?_⟩
  intro n p
  obtain ⟨_,d,l⟩ := minimumProof_bound p
  rw [e] at d
  cases d
  exact l

theorem minimumProof_none (a : Ty) : minimumProof a = none ↔ ¬ Prov a := by
  constructor
  · intro e p
    obtain ⟨_,u⟩ := p.normal
    obtain ⟨_,d,_⟩ := minimumProof_bound u
    rw [e] at d
    cases d
  · intro h
    cases e : minimumProof a with
    | none => rfl
    | some c => exact (h (verifyCert_sound (minimumProof_correct e).1)).elim

end Ticket

/- Ticket/Machine.lean -/

/-! A finite-state restriction on normal proof trees. Transitions see
the rule, its types and child states. They do not inspect context lists
or how the proof assigns positions to the two branches. -/
namespace Ticket

structure Monitor (d : Nat) where
  var : Ty → Fin d
  app : Ty → Ty → Fin d → Fin d → Fin d
  neu : Ty → Fin d → Fin d
  lam : Ty → Ty → Fin d → Fin d
  final : Fin d → Bool

namespace Monitor
variable {d : Nat}

/-- The specification adds exactly one state to each ordinary rule. -/
inductive Deriv (M : Monitor d) : Bool → Ctx → Ty → Fin d → Nat → Prop where
  | var {a} : Deriv M true [a] a (M.var a) 1
  | app {a b l r z i j n m} : Deriv M true l (a ⟶ b) i n → Deriv M false r a j m →
      RMerge l r z → Deriv M true z b (M.app a b i j) (n+m+1)
  | neu {z a i n} : Deriv M true z a i n → Deriv M false z a (M.neu a i) (n+1)
  | lam {z a b i n} : Deriv M false (a :: z) b i n →
      Deriv M false z (a ⟶ b) (M.lam a b i) (n+1)

variable {M : Monitor d} {k : Bool} {s z : Ctx} {a b : Ty} {i j : Fin d} {n m : Nat}

theorem Deriv.forget (p : M.Deriv k z a i n) : NF k z a n := by
  induction p with
  | var => exact .var
  | neu _ ih => exact .neu ih
  | lam _ ih => exact .lam ih
  | app _ _ e f g => exact .app f g e

theorem annotate (M : Monitor d) (p : NF k z a n) : ∃ i, M.Deriv k z a i n := by
  induction p with
  | var => exact ⟨_,.var⟩
  | neu _ ih => obtain ⟨_,t⟩ := ih; exact ⟨_,.neu t⟩
  | lam _ ih => obtain ⟨_,t⟩ := ih; exact ⟨_,.lam t⟩
  | app _ _ e f g =>
    obtain ⟨_,t⟩ := f
    obtain ⟨_,u⟩ := g
    exact ⟨_,.app t u e⟩

/-- Reuse the existing alphabet of labels. Marked goals use only codes.
Actual hypotheses keep their ordinary types, even if a type happens to
equal a code. No step decodes a leaf or treats a node as a leaf. -/
def code (a : Ty) (i : Fin d) : Ty := a ⟶ .atom i.val

theorem code_inj (e : code a i = code b j) : a = b ∧ i = j := by
  simp only [code,Ty.arr.injEq,Ty.atom.injEq] at e
  exact ⟨e.1,Fin.ext e.2⟩

def mark (q : Goal) (i : Fin d) : Goal := ⟨q.k,q.ctx,code q.ty i⟩

theorem mark_inj {p q : Goal} (e : mark p i = mark q j) : p = q ∧ i = j := by
  obtain ⟨k,z,a⟩ := p
  obtain ⟨l,w,b⟩ := q
  simp only [mark,Goal.mk.injEq] at e
  obtain ⟨rfl,rfl,r⟩ := e
  obtain ⟨rfl,rfl⟩ := code_inj r
  exact ⟨rfl,rfl⟩

def palette (d : Nat) (s : Ctx) : Ctx :=
  s ++ s.flatMap fun a => (List.finRange d).map (code a)

theorem ordinary_mem (d : Nat) (h : a ∈ s) : a ∈ palette d s :=
  List.mem_append.mpr (.inl h)

theorem code_mem (h : a ∈ s) (i : Fin d) : code a i ∈ palette d s :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,h,
    List.mem_map.mpr ⟨i,by simp,rfl⟩⟩))

def Holds (M : Monitor d) (k : Bool) (z : Ctx) (t : Ty) (n : Nat) : Prop :=
  ∃ a i, t = code a i ∧ M.Deriv k z a i n

theorem holds_code : M.Holds k z (code a i) n ↔ M.Deriv k z a i n := by
  constructor
  · rintro ⟨b,j,e,p⟩
    obtain ⟨rfl,rfl⟩ := code_inj e
    exact p
  · exact fun p => ⟨_,_,rfl,p⟩

/-- Flexible jumps now preserve the exact state of the entire replaced
subtree. No assumption about monotonicity of transitions is needed. -/
theorem Deriv.witness (h : M.Deriv k z a i n) (hs : Closed s) (hz : z ⊆ s) (ha : a ∈ s) :
    ∃ f, Witness M.Holds (palette d s) k z (code a i) n f := by
  induction h with
  | var =>
    refine ⟨.leaf _, ordinary_mem _ ha, (by intro _ _ _ u; cases u), .leaf, ?_⟩
    intro _ p
    cases p
    exact ⟨_,Nat.le_refl _,holds_code.mpr .var⟩
  | @app a b l r z i j n m p q e ih jh =>
    have hl := List.Subset.trans e.merge.subL.subset hz
    have hr := List.Subset.trans e.merge.subR.subset hz
    have hf := p.forget.target hs hl rfl
    obtain ⟨x,wx⟩ := ih hl hf
    obtain ⟨y,wy⟩ := jh hr (hs hf).1
    have v : F.Valid M.Holds (n+m+1) (.node (code b (M.app a b i j)) x y) := by
      intro c u v t
      cases t with
      | nl t => exact wx.valid.grow (by omega) t
      | nr t => exact wy.valid.grow (by omega) t
      | here =>
        intro _ _ _ rx ry rm
        obtain ⟨_,hx,px⟩ := wx.realize rx
        obtain ⟨_,hy,py⟩ := wy.realize ry
        exact ⟨_,by omega,holds_code.mpr (.app (holds_code.mp px) (holds_code.mp py) rm)⟩
    refine ⟨.node (code b (M.app a b i j)) x y,⟨code_mem ha _,wx.alphabet,wy.alphabet⟩,v,.node wx.read wy.read e,?_⟩
    intro _ rw
    cases rw with | node t rx ry rm => exact v t rx ry rm
  | neu _ ih =>
    obtain ⟨x,hx⟩ := ih hz ha
    refine ⟨_,hx.alphabet,hx.valid.grow (by omega),hx.read,?_⟩
    intro _ rw
    obtain ⟨_,hm,q⟩ := hx.realize rw
    exact ⟨_,Nat.succ_le_succ hm,holds_code.mpr (.neu (holds_code.mp q))⟩
  | lam _ ih =>
    obtain ⟨hx,hy⟩ := hs ha
    obtain ⟨f,hf⟩ := ih (List.cons_subset.mpr ⟨hx,hz⟩) hy
    obtain ⟨g,hg⟩ := discharge hf.read hf.alphabet hf.valid
    refine ⟨_,hg.alphabet,hg.valid.grow (by omega),hg.read,?_⟩
    intro _ rw
    obtain ⟨_,hm,q⟩ := hf.realize (hg.lift rw)
    exact ⟨_,Nat.succ_le_succ hm,holds_code.mpr (.lam (holds_code.mp q))⟩

end Monitor
end Ticket

/- Ticket/Transitions.lean -/

/-! Product of the normal proof rules with a finite bottom-up monitor.
Only the result type is marked. Contexts and variable order are unchanged. -/
namespace Ticket.Monitor

variable {d : Nat} {M : Monitor d} {q p t : Goal} {i j u : Fin d}
  {n m : Nat} {ps xs : List Goal}

def up (M : Monitor d) (q p : Goal) (j : Fin d) : Fin d :=
  match p.k, q.ty with
  | true, _ => M.neu q.ty j
  | false, .arr a b => M.lam a b j
  | _, _ => M.neu q.ty j

def stamp (M : Monitor d) (q : Goal) : List Goal → List (Fin d × List Goal)
  | [] => [(M.var q.ty,[])]
  | [p] => (List.finRange d).map fun j => (M.up q p j,[mark p j])
  | [p,t] => (List.finRange d).flatMap fun j => (List.finRange d).map fun u =>
      (M.app t.ty q.ty j u,[mark p j,mark t u])
  | _ => []

def moves (M : Monitor d) (v : Goal) : List (List Goal) :=
  match v.ty with
  | .arr a (.atom n) =>
    let q := Goal.mk v.k v.ctx a
    ((rules q).flatMap (M.stamp q)).filterMap fun (i,ps) =>
      if i.val = n then some ps else none
  | _ => []

theorem moves_iff : xs ∈ M.moves (mark q i) ↔ ∃ ps ∈ rules q, (i,xs) ∈ M.stamp q ps := by
  obtain ⟨k,z,a⟩ := q
  simp only [moves,mark,code,List.mem_filterMap,Prod.exists,List.mem_flatMap]
  constructor
  · rintro ⟨j,ys,⟨ps,h,e⟩,t⟩
    split at t
    · rename_i v
      have f := Fin.ext v
      subst j
      cases t
      exact ⟨_,h,e⟩
    · cases t
  · rintro ⟨ps,h,e⟩
    exact ⟨i,xs,⟨_,h,e⟩,by simp⟩

theorem stamp_one (p : Goal) (i : Fin d) :
    (M.up q p i,[mark p i]) ∈ M.stamp q [p] :=
  List.mem_map.mpr ⟨i,by simp,rfl⟩

theorem stamp_two (p t : Goal) (i j : Fin d) :
    (M.app t.ty q.ty i j,[mark p i,mark t j]) ∈ M.stamp q [p,t] :=
  List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩

theorem stamp_cases (h : (i,xs) ∈ M.stamp q ps) :
    (ps = [] ∧ i = M.var q.ty ∧ xs = []) ∨
    (∃ p j, ps = [p] ∧ i = M.up q p j ∧ xs = [mark p j]) ∨
    (∃ p t j u, ps = [p,t] ∧ i = M.app t.ty q.ty j u ∧ xs = [mark p j,mark t u]) := by
  match ps with
  | [] =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact .inl ⟨rfl,rfl,rfl⟩
  | [p] =>
    obtain ⟨j,_,e⟩ := List.mem_map.mp h
    cases e
    exact .inr (.inl ⟨p,j,rfl,rfl,rfl⟩)
  | [p,t] =>
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨u,_,e⟩ := List.mem_map.mp h
    cases e
    exact .inr (.inr ⟨p,t,j,u,rfl,rfl,rfl⟩)
  | _ :: _ :: _ :: _ => cases h

theorem checked {c : Cert} (ok : c.check M.moves = true) (r : c.root = mark q i) :
    M.Deriv q.k q.ctx q.ty i c.nodes := by
  induction c generalizing q i with
  | zero v =>
    change v = _ at r
    subst v
    obtain ⟨ps,h,e⟩ := moves_iff.mp ((Cert.check_zero _ _).mp ok)
    rcases stamp_cases e with ⟨rfl,rfl,_⟩|⟨_,_,_,_,w⟩|⟨_,_,_,_,_,_,w⟩
    · obtain ⟨a,rfl⟩ := rule_zero h
      exact .var
    · cases w
    · cases w
  | one v c ih =>
    change v = _ at r
    subst v
    obtain ⟨m,u⟩ := (Cert.check_one _ _ _).mp ok
    obtain ⟨ps,h,e⟩ := moves_iff.mp m
    rcases stamp_cases e with ⟨_,_,w⟩|⟨p,j,rfl,rfl,w⟩|⟨_,_,_,_,_,_,w⟩
    · cases w
    · have s := ih u (List.cons.inj w).1
      rcases rule_one h with ⟨_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩
      · exact .neu s
      · exact .lam s
    · simp at w
  | two v c b ih jh =>
    change v = _ at r
    subst v
    obtain ⟨m,u,t⟩ := (Cert.check_two _ _ _ _).mp ok
    obtain ⟨ps,h,e⟩ := moves_iff.mp m
    rcases stamp_cases e with ⟨_,_,w⟩|⟨_,_,_,_,w⟩|⟨p,y,j,k,rfl,rfl,w⟩
    · cases w
    · simp at w
    · have a := ih u (List.cons.inj w).1
      have g := jh t (List.cons.inj (List.cons.inj w).2).1
      obtain ⟨_,_,_,_,_,rfl,rfl,rfl,d⟩ := rule_two h
      exact .app a g d

end Ticket.Monitor

/- Ticket/Constrained.lean -/

/-! Decision and minimum certificates for finite-state constraints. -/
namespace Ticket.Monitor
variable {d : Nat} {M : Monitor d} {q p : Goal} {s : Ctx} {n : Nat} {i : Fin d}

def Meaning (M : Monitor d) (v : Goal) (n : Nat) : Prop :=
  M.Holds v.k v.ctx v.ty n

def Good (d : Nat) (s : Ctx) (v : Goal) : Prop :=
  ∃ q, ∃ i : Fin d, v = mark q i ∧ q.ok s

theorem meaning_mark :
    M.Meaning (mark q i) n ↔ M.Deriv q.k q.ctx q.ty i n := holds_code

theorem permit {h : History} (cs : Closed s) (g : Good d s p) (t : M.Meaning p n)
    (large : Higher M.Meaning h n) : Allowed (palette d s) h p := by
  obtain ⟨q,i,rfl,hz,ha⟩ := g
  obtain ⟨f,w⟩ := (meaning_mark.mp t).witness cs hz ha
  refine ⟨code_mem ha i,f,w.alphabet,w.read,?_⟩
  intro z j e
  obtain ⟨r,m,k,rfl⟩ := forbidden_iff.mp j
  obtain ⟨l,le,u⟩ := w.realize e
  have k₁ : r.k = q.k := congrArg Prod.fst k
  have k₂ : r.ty = code q.ty i := congrArg Prod.snd k
  exact Nat.not_lt_of_ge le (large r m l (by unfold Meaning; rw [k₁,k₂]; exact u))

private theorem premise (o : q.ok s) (t : M.Deriv q.k q.ctx q.ty i n) :
    Good d s (mark q i) ∧ M.Meaning (mark q i) n :=
  ⟨⟨q,i,rfl,o⟩,meaning_mark.mpr t⟩

theorem step (cs : Closed s) (g : Good d s p) (t : M.Meaning p n) :
    Step M.moves (fun q m => Good d s q ∧ M.Meaning q m) p n := by
  obtain ⟨⟨k,z,b⟩,i,rfl,hz,ha⟩ := g
  have u := meaning_mark.mp t
  simp only at u hz ha
  cases u with
  | var => exact .zero (moves_iff.mpr ⟨_,rule_var _,List.mem_singleton.mpr rfl⟩)
  | @neu z a i n h =>
    exact .one (moves_iff.mpr ⟨_,rule_neu z b,stamp_one _ i⟩)
      (premise (q := ⟨true,z,b⟩) ⟨hz,ha⟩ h)
  | @lam z a b i n h =>
    have part := cs ha
    exact .one (moves_iff.mpr ⟨_,rule_lam z a b,stamp_one _ i⟩)
      (premise (q := ⟨false,a :: z,b⟩)
        ⟨List.cons_subset.mpr ⟨part.1,hz⟩,part.2⟩ h)
  | @app a b l r z i j n m f x e =>
    have hl := List.Subset.trans e.merge.subL.subset hz
    have hr := List.Subset.trans e.merge.subR.subset hz
    have hf := f.forget.target cs hl rfl
    exact .two (moves_iff.mpr ⟨_,rule_app f.forget e,stamp_two _ _ i j⟩)
      (premise (q := ⟨true,l,a ⟶ b⟩) ⟨hl,hf⟩ f)
      (premise (q := ⟨false,r,a⟩) ⟨hr,(cs hf).1⟩ x)

def atState (M : Monitor d) (a : Ty) (i : Fin d) : Option Cert :=
  best M.moves (palette d a.subs.eraseDups) [] (mark (goalOf a) i)

/-- Evaluate every accepting root state. Refusing a nonminimal state
would be unsound because the constraint may exclude all small proofs. -/
def synth (M : Monitor d) (a : Ty) : Option Cert :=
  pick (((List.finRange d).filter M.final).map (M.atState a))

def Accepts (M : Monitor d) (a : Ty) (n : Nat) : Prop :=
  ∃ i, M.final i = true ∧ M.Deriv false [] a i n

def decideConstrained (M : Monitor d) (a : Ty) : Bool := (M.synth a).isSome

def verify (M : Monitor d) (a : Ty) (c : Cert) : Bool :=
  c.check M.moves &&
    (List.finRange d).any fun i => M.final i && decide (c.root = mark (goalOf a) i)

variable {c : Cert} {a : Ty}

theorem verify_sound (v : M.verify a c = true) : M.Accepts a c.nodes := by
  simp only [verify,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at v
  obtain ⟨u,i,_,f,r⟩ := v
  exact ⟨i,f,checked u r⟩

theorem synth_bound (t : M.Accepts a n) : ∃ c, M.synth a = some c ∧ c.nodes ≤ n := by
  obtain ⟨i,f,hi⟩ := t
  have h : Good d a.subs.eraseDups (mark (goalOf a) i) := ⟨_,_,rfl,root_ok a⟩
  obtain ⟨c,e,le⟩ := best_bound M.Meaning (Good d a.subs.eraseDups)
    (permit a.closed_unique) (step a.closed_unique) h
    ((meaning_mark (M := M) (q := goalOf a) (i := i) (n := n)).mpr hi) (h := []) (by simp [Higher])
  have k : some c ∈ ((List.finRange d).filter M.final).map (M.atState a) :=
    List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨by simp,f⟩,e⟩
  obtain ⟨u,r,l⟩ := pick_mem k
  exact ⟨u,r,Nat.le_trans l le⟩

theorem synth_correct (e : M.synth a = some c) :
    M.verify a c = true ∧ ∀ n, M.Accepts a n → c.nodes ≤ n := by
  unfold synth at e
  obtain ⟨i,f,h⟩ := List.mem_map.mp (pick_mem_of_some e)
  obtain ⟨r,v⟩ := best_sound h
  constructor
  · exact Bool.and_eq_true_iff.mpr ⟨v,List.any_eq_true.mpr
      ⟨i,(List.mem_filter.mp f).1,Bool.and_eq_true_iff.mpr
        ⟨(List.mem_filter.mp f).2,decide_eq_true r⟩⟩⟩
  · intro n t
    obtain ⟨u,d,l⟩ := synth_bound t
    unfold synth at d
    rw [e] at d
    cases d
    exact l

theorem decision_iff (M : Monitor d) (a : Ty) :
    M.decideConstrained a = true ↔ ∃ n, M.Accepts a n := by
  unfold decideConstrained
  constructor
  · intro h
    obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,verify_sound (synth_correct e).1⟩
  · rintro ⟨n,t⟩
    obtain ⟨c,e,_⟩ := synth_bound t
    exact Option.isSome_iff_exists.mpr ⟨c,e⟩

theorem accepted_provable (h : M.decideConstrained a = true) : Prov a := by
  obtain ⟨_,_,_,t⟩ := (decision_iff M a).mp h
  exact NF.sound t.forget

theorem unrestricted (f : ∀ i, M.final i = true) (a : Ty) :
    M.decideConstrained a = true ↔ Prov a := by
  refine ⟨accepted_provable,fun p => (decision_iff M a).mpr ?_⟩
  obtain ⟨n,t⟩ := p.normal
  obtain ⟨i,u⟩ := annotate M t
  exact ⟨n,i,f i,u⟩

end Ticket.Monitor

/- Ticket/Constraints.lean -/

/-! Read the constraint directly on ordinary certificates. This connects
the product construction to a specification with no marked types. -/
namespace Ticket.Monitor
variable {d : Nat} {M : Monitor d} {k : Bool} {z : Ctx} {a : Ty} {i : Fin d} {n : Nat}

def eval (M : Monitor d) : Cert → Fin d
  | .zero q => M.var q.ty
  | .one q t => M.up q t.root (M.eval t)
  | .two q u v => M.app v.root.ty q.ty (M.eval u) (M.eval v)

theorem eval_deriv (M : Monitor d) {c : Cert} (v : c.check rules = true) :
    M.Deriv c.root.k c.root.ctx c.root.ty (M.eval c) c.nodes := by
  induction c with
  | zero q =>
    obtain ⟨_,rfl⟩ := rule_zero ((Cert.check_zero _ _).mp v)
    exact .var
  | one q u ih =>
    obtain ⟨e,h⟩ := (Cert.check_one _ _ _).mp v
    have f := ih h
    rw [eval]
    rcases rule_one e with ⟨_,_,rfl,r⟩|⟨_,_,_,rfl,r⟩ <;> rw [r] at f ⊢
    · exact .neu f
    · exact .lam f
  | two q u t ih jh =>
    obtain ⟨e,h,g⟩ := (Cert.check_two _ _ _ _).mp v
    obtain ⟨_,_,_,_,_,rfl,r,w,m⟩ := rule_two e
    have f := ih h
    have x := jh g
    rw [r] at f
    rw [eval]
    rw [w] at x ⊢
    exact .app f x m

theorem Deriv.certificate (p : M.Deriv k z a i n) :
    ∃ c : Cert, c.root = ⟨k,z,a⟩ ∧ c.check rules = true ∧ M.eval c = i ∧ c.nodes = n := by
  induction p with
  | var =>
    exact ⟨.zero _,rfl,(Cert.check_zero _ _).mpr (rule_var _),rfl,rfl⟩
  | @neu z a i n _ ih =>
    obtain ⟨t,r,v,e,l⟩ := ih
    refine ⟨.one ⟨false,z,a⟩ t,rfl,(Cert.check_one _ _ _).mpr
      ⟨by rw [r]; exact rule_neu _ _,v⟩,?_,by simp [Cert.nodes,l]⟩
    rw [eval,r,e]; rfl
  | @lam z a b i n _ ih =>
    obtain ⟨t,r,v,e,l⟩ := ih
    refine ⟨.one ⟨false,z,a ⟶ b⟩ t,rfl,(Cert.check_one _ _ _).mpr
      ⟨by rw [r]; exact rule_lam _ _ _,v⟩,?_,by simp [Cert.nodes,l]⟩
    rw [eval,r,e]; rfl
  | @app a b l r z i j n m f _ merge ih jh =>
    obtain ⟨t,rt,vt,et,lt⟩ := ih
    obtain ⟨u,ru,vu,eu,lu⟩ := jh
    refine ⟨.two ⟨true,z,b⟩ t u,rfl,(Cert.check_two _ _ _ _).mpr
      ⟨by rw [rt,ru]; exact rule_app f.forget merge,vt,vu⟩,?_,by simp [Cert.nodes,lt,lu]⟩
    rw [eval,ru,et,eu]

theorem accepts_iff : M.Accepts a n ↔
    ∃ c : Cert, verifyCert a c = true ∧ M.final (M.eval c) = true ∧ c.nodes = n := by
  constructor
  · rintro ⟨_,f,p⟩
    obtain ⟨c,r,v,e,l⟩ := p.certificate
    exact ⟨c,by simp [verifyCert,goalOf,r,v],by rw [e]; exact f,l⟩
  · rintro ⟨c,v,f,rfl⟩
    simp only [verifyCert,Bool.and_eq_true,decide_eq_true_eq] at v
    have h := M.eval_deriv v.2
    rw [v.1] at h
    exact ⟨_,f,h⟩

theorem certificate_iff (M : Monitor d) (a : Ty) :
    M.decideConstrained a = true ↔
      ∃ c : Cert, verifyCert a c = true ∧ M.final (M.eval c) = true := by
  rw [decision_iff]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨c,v,f,_⟩ := accepts_iff.mp h
    exact ⟨c,v,f⟩
  · rintro ⟨c,v,f⟩
    exact ⟨_,accepts_iff.mpr ⟨c,v,f,rfl⟩⟩

/-- Count applications, saturating at the requested threshold. -/
def atLeast (b : Nat) : Monitor (b+1) where
  var := fun _ => ⟨0,Nat.zero_lt_succ _⟩
  neu := fun _ i => i
  lam := fun _ _ i => i
  app := fun _ _ i j => ⟨min b (i.val+j.val+1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  final := fun i => i.val == b

def applications : Cert → Nat
  | .zero _ => 0
  | .one _ t => applications t
  | .two _ u v => applications u + applications v + 1

theorem eval_atLeast (b : Nat) (c : Cert) :
    ((atLeast b).eval c).val = min b (applications c) := by
  induction c with
  | zero => simp [atLeast,eval,applications]
  | one q t ih =>
    rw [eval,applications]
    unfold up
    split <;> exact ih
  | two q u v ih jh =>
    rw [eval,applications]
    change min b (((atLeast b).eval u).val + ((atLeast b).eval v).val + 1) = _
    rw [ih,jh]
    omega

theorem atLeast_iff (b : Nat) (a : Ty) :
    (atLeast b).decideConstrained a = true ↔
      ∃ c : Cert, verifyCert a c = true ∧ b ≤ applications c := by
  rw [certificate_iff]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  change (((atLeast b).eval c).val == b) = true ↔ _
  rw [beq_iff_eq,eval_atLeast]
  omega

end Ticket.Monitor

/- Ticket/Family.lean -/

/-! A family with a fixed type and an unbounded minimum as the
application threshold increases. -/
namespace Ticket.Monitor

def iterator (p : Nat) : Ty :=
  let f := Ty.atom p ⟶ Ty.atom p
  f ⟶ f

variable {b p n : Nat} {k : Bool} {z : Ctx} {a : Ty} {i : Fin (b+1)}

/-- One application contributes its own node, an argument variable and
a change of mode. There may also be abstraction nodes. -/
theorem cost (u : (atLeast b).Deriv k z a i n) :
    3 * i.val + (if k then 1 else 2) ≤ n := by
  induction u with
  | var => simp [atLeast]
  | neu _ h => simp [atLeast] at * <;> omega
  | lam _ h => simp [atLeast] at * <;> omega
  | app _ _ _ l r => simp [atLeast] at * <;> omega

theorem iterator_cost (h : (atLeast b).Accepts (iterator p) n) :
    (if b = 0 then 3 else 3*b+4) ≤ n := by
  obtain ⟨i,f,t⟩ := h
  have e : i.val = b := by simpa [atLeast] using f
  unfold iterator at t
  cases t with
  | neu u => obtain ⟨_,m,_⟩ := u.forget.head rfl; cases m
  | lam u =>
    cases u with
    | lam v =>
      have l := cost v
      simp [atLeast] at e l
      split <;> omega
    | neu v =>
      cases v with
      | var => simp [atLeast] at e; split <;> omega
      | app fn _ r =>
        obtain ⟨x,m,w⟩ := fn.forget.head rfl
        have g := r.merge.subL.subset m
        simp only [List.mem_singleton] at g
        subst x
        simp [Ty.spine] at w

/-- The body f^(n+1) x. The first application uses distinct inputs.
Each further application shares f across both children. -/
private theorem iterate_body (p b n : Nat) :
    ∃ i : Fin (b+1), i.val = min b (n+1) ∧
      (atLeast b).Deriv false [.atom p, .atom p ⟶ .atom p] (.atom p) i (3*(n+1)+2) := by
  induction n with
  | zero =>
    refine ⟨_,?_,.neu (.app (n := 1) (m := 2) .var (.neu .var) (.right (.left .nil)))⟩
    rfl
  | succ n ih =>
    obtain ⟨i,e,u⟩ := ih
    rw [show 3 * (n.succ + 1) + 2 = (1 + (3 * (n+1) + 2) + 1) + 1 by omega]
    refine ⟨_,?_,.neu (.app .var u (.right (.both .nil)))⟩
    simp only [atLeast]
    omega

theorem iterator_attained (p b : Nat) :
    (atLeast b).Accepts (iterator p) (if b = 0 then 3 else 3*b+4) := by
  cases b with
  | zero =>
    refine ⟨_,?_,.lam (.neu .var)⟩
    rfl
  | succ b =>
    obtain ⟨i,e,u⟩ := iterate_body p (b+1) b
    rw [if_neg (Nat.succ_ne_zero _)]
    refine ⟨_,?_,.lam (.lam u)⟩
    simpa [atLeast] using e

theorem iterator_minimum (p b : Nat) :
    ∃ c, (atLeast b).synth (iterator p) = some c ∧
      c.nodes = (if b = 0 then 3 else 3*b+4) := by
  obtain ⟨c,e,h⟩ := synth_bound (iterator_attained p b)
  have l := iterator_cost (verify_sound (synth_correct e).1)
  exact ⟨c,e,Nat.le_antisymm h l⟩

end Ticket.Monitor

/- Ticket.lean -/


/-! Public contract, with the connectives spelled out for comparison with TLCA 2. -/
open Ticket

example (a b c : Ty) :
    Prov ((a ⟶ b) ⟶ ((c ⟶ a) ⟶ (c ⟶ b))) := .b
example (a b c : Ty) :
    Prov ((a ⟶ b) ⟶ ((b ⟶ c) ⟶ (a ⟶ c))) := .bp
example (a : Ty) : Prov (a ⟶ a) := .i
example (a b : Ty) : Prov ((a ⟶ (a ⟶ b)) ⟶ (a ⟶ b)) := .w
example (a b : Ty) : Prov (a ⟶ b) → Prov a → Prov b := Prov.mp
example (s : Ctx) : WellFounded (Next s) := termination s
example (a : Ty) : Decidable (Prov a) := decision a
example (a : Ty) : decideTicket a = true ↔ Prov a := ticket_iff a
example (a : Ty) : decideTicket a = false ↔ ¬ Prov a := negative_iff a
example (a : Ty) : decideTicket a = true ↔ ∃ t : CL, Has t a := combinators_iff a

#print axioms Ticket.prov_iff_has
#print axioms Ticket.NF.sound
#print axioms Ticket.cut
#print axioms Ticket.Prov.normal
#print axioms Ticket.NF.witness
#print axioms Ticket.weak
#print axioms Ticket.AF.higman
#print axioms Ticket.afForest
#print axioms Ticket.feasible
#print axioms Ticket.termination
#print axioms Ticket.decideTicket
#print axioms Ticket.search_sound
#print axioms Ticket.search_complete
#print axioms Ticket.sound
#print axioms Ticket.complete
#print axioms Ticket.ticket_iff
#print axioms Ticket.negative_iff
#print axioms Ticket.combinators_iff
#print axioms Ticket.decision
#print axioms Ticket.Examples.noDiscard
#print axioms Ticket.Examples.provZ
#print axioms Ticket.Examples.acceptZ

/-! Follow-up claims, stated without using the implementation of search. -/
example (s w : Ctx) (ws : List Ctx) (i : w ⊆ s) (n : w.length ≤ s.eraseDups.length + 1) :
    Solution s w ws ↔ ∀ v ∈ ws, ¬ Squeeze w v := short_solution i n
example (ts w v : Ctx) (d : ts.Nodup) :
    Transfers ts w v ↔ Tests (ts.length + 1) w v := transfer_iff d
example (m : Nat) : ∃ ts : Ctx, ts.Nodup ∧ ts.length = m ∧ ∃ f, Tags ts f ∧ ¬ Weak m f :=
  Sharp.sharp m
example (s w : Ctx) (ws : List Ctx) (nd : s.Nodup) (hw : w ⊆ s) :
    Solution s w (domain ws) ↔ ∀ v ∈ ws, ¬ Tests (s.length+1) w v := solution_domain_iff nd hw
example (s : Ctx) (nd : s.Nodup) (a b : Ty) (ne : a ≠ b) (ab : [a,b] ⊆ s) :
    ∃ w v : Ctx, w ⊆ s ∧ w.length = s.length + 2 ∧ v ⊆ s ∧
      (∀ z ∈ domain [v], ¬ Squeeze w z) ∧ ¬ Solution s w (domain [v]) :=
  Sharp.short_limit nd ne ab
example (a : Ty) (c : Cert) (e : minimumProof a = some c) :
    NF false [] a c.nodes ∧ ∀ n, NF false [] a n → c.nodes ≤ n :=
  ⟨verifyCert_normal (minimumProof_correct e).1, (minimumProof_correct e).2⟩
example (a : Ty) : minimumProof a = none ↔ ¬ Prov a := minimumProof_none a
example (d : Nat) (M : Monitor d) (a : Ty) :
    M.decideConstrained a = true ↔
      ∃ c, verifyCert a c = true ∧ M.final (M.eval c) = true := M.certificate_iff a
example (d : Nat) (M : Monitor d) (a : Ty) (c : Cert) (e : M.synth a = some c) :
    M.verify a c = true ∧ ∀ n, M.Accepts a n → c.nodes ≤ n := Monitor.synth_correct e
example (b : Nat) (a : Ty) :
    (Monitor.atLeast b).decideConstrained a = true ↔
      ∃ c, verifyCert a c = true ∧ b ≤ Monitor.applications c := Monitor.atLeast_iff b a
example (p b : Nat) :
    ∃ c, (Monitor.atLeast b).synth ((Ty.atom p ⟶ .atom p) ⟶ Ty.atom p ⟶ .atom p) = some c ∧
      c.nodes = (if b = 0 then 3 else 3*b+4) := Monitor.iterator_minimum p b

#print axioms Ticket.squeezes_iff
#print axioms Ticket.exactChain
#print axioms Ticket.short_solution
#print axioms Ticket.reducedWeak
#print axioms Ticket.transfer_iff
#print axioms Ticket.Sharp.sharp_profiles
#print axioms Ticket.Sharp.sharp
#print axioms Ticket.solution_domain_iff
#print axioms Ticket.Sharp.short_limit
#print axioms Ticket.Cert.normal
#print axioms Ticket.verifyCert_sound
#print axioms Ticket.best
#print axioms Ticket.best_sound
#print axioms Ticket.best_bound
#print axioms Ticket.minimumProof
#print axioms Ticket.minimumProof_correct
#print axioms Ticket.minimumProof_none
#print axioms Ticket.Monitor.Deriv.forget
#print axioms Ticket.Monitor.Deriv.witness
#print axioms Ticket.Monitor.checked
#print axioms Ticket.Monitor.verify_sound
#print axioms Ticket.Monitor.synth_correct
#print axioms Ticket.Monitor.decision_iff
#print axioms Ticket.Monitor.unrestricted
#print axioms Ticket.Monitor.accepts_iff
#print axioms Ticket.Monitor.certificate_iff
#print axioms Ticket.Monitor.atLeast_iff
#print axioms Ticket.Monitor.iterator_minimum
