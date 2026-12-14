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
The final index counts proof nodes, including each change of mode. -/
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

/- Ticket/Shapes.lean -/

/-! Proof trees with the context, variable identities and merge choices hidden.
Use the identity observation for the monitor alphabet, or a constant for bare rules. -/
namespace Ticket

def Ty.order : Ty → Nat
  | .atom _ => 0
  | .arr a b => max (a.order + 1) b.order

namespace Boundary

inductive Shape (α : Type) where
  | var (a : α)
  | app (a b : α) (l r : Shape α)
  | neu (a : α) (t : Shape α)
  | lam (a b : α) (t : Shape α)
  deriving DecidableEq, Repr

variable {α σ : Type}

inductive Builds (o : Ty → α) : Shape α → Bool → Ctx → Ty → Prop where
  | var {a} : Builds o (.var (o a)) true [a] a
  | app {a b l r z t u} : Builds o t true l (a ⟶ b) → Builds o u false r a →
      RMerge l r z → Builds o (.app (o a) (o b) t u) true z b
  | neu {l a t} : Builds o t true l a → Builds o (.neu (o a) t) false l a
  | lam {l a b t} : Builds o t false (a :: l) b → Builds o (.lam (o a) (o b) t) false l (a ⟶ b)

def Language (o : Ty → α) (a : Ty) (t : Shape α) : Prop := Builds o t false [] a

structure Machine (α σ : Type) where
  var : α → σ
  app : α → α → σ → σ → σ
  neu : α → σ → σ
  lam : α → α → σ → σ
  final : σ → Bool

def Machine.run (M : Machine α σ) : Shape α → σ
  | .var a => M.var a
  | .app a b t u => M.app a b (M.run t) (M.run u)
  | .neu a t => M.neu a (M.run t)
  | .lam a b t => M.lam a b (M.run t)

/-- Only the states reached on trees matter. We give a finite list covering
their range so a machine can use convenient concrete state representations. -/
def Regular (L : Shape α → Prop) : Prop :=
  ∃ (σ : Type) (M : Machine α σ) (ss : List σ),
    (∀ t, M.run t ∈ ss) ∧ ∀ t, L t ↔ M.final (M.run t) = true

def Shape.nodes : Shape α → Nat
  | .var _ => 1
  | .app _ _ t u => t.nodes + u.nodes + 1
  | .neu _ t | .lam _ _ t => t.nodes + 1

variable {o : Ty → α} {k : Bool} {w : Ctx} {a : Ty} {t : Shape α}

theorem Builds.normal (p : Builds o t k w a) : NF k w a t.nodes := by
  induction p with
  | var => exact .var
  | neu _ ih => exact .neu ih
  | lam _ ih => exact .lam ih
  | app _ _ e ih jh => exact .app ih jh e

theorem from_normal (o : Ty → α) {n : Nat} (p : NF k w a n) :
    ∃ t, Builds o t k w a ∧ t.nodes = n := by
  induction p with
  | var => exact ⟨_,.var,rfl⟩
  | neu _ ih => obtain ⟨_,h,rfl⟩ := ih; exact ⟨_,.neu h,rfl⟩
  | lam _ ih => obtain ⟨_,h,rfl⟩ := ih; exact ⟨_,.lam h,rfl⟩
  | app _ _ e ih jh =>
    obtain ⟨_,h,rfl⟩ := ih
    obtain ⟨_,g,rfl⟩ := jh
    exact ⟨_,.app h g e,rfl⟩

theorem language_iff (o : Ty → α) (a : Ty) :
    (∃ t, Language o a t) ↔ Prov a := by
  constructor
  · rintro ⟨t,h⟩
    exact NF.sound (Builds.normal h)
  · intro p
    obtain ⟨_,n⟩ := p.normal
    obtain ⟨t,h,_⟩ := from_normal o n
    exact ⟨t,h⟩

end Boundary
end Ticket

/- Ticket/Small.lean -/

/-! For targets of order at most two, all exact contexts occur among
the subsequences of a single list. This keeps repeated positions. -/
namespace Ticket.Boundary

def binders : Ty → Ctx
  | .atom _ => []
  | .arr a b => binders b ++ [a]

variable {root a b : Ty} {l r z : Ctx} {k : Bool} {q : Goal}

theorem binder_low (h : root.order ≤ 2) (i : a ∈ binders root) : a.order ≤ 1 := by
  induction root with
  | atom => cases i
  | arr x y ih jh =>
    simp only [binders,List.mem_append,List.mem_singleton] at i
    rw [Ty.order] at h
    rcases i with i|rfl
    · exact jh (by omega) i
    · omega

theorem binder_sub (i : a ∈ binders root) : a ∈ root.subs := by
  induction root with
  | atom => cases i
  | arr x y _ jh =>
    simp only [binders,List.mem_append,List.mem_singleton] at i
    rw [Ty.subs,List.mem_cons,List.mem_append]
    rcases i with i|rfl
    · exact .inr (.inr (jh i))
    · exact .inr (.inl (Ty.self_mem _))

theorem spine_order (i : b ∈ a.spine) : b.order ≤ a.order := by
  induction a with
  | atom => simp [Ty.spine] at i; rw [i]; exact Nat.le_refl _
  | arr x y _ jh =>
    rw [Ty.spine,List.mem_cons] at i
    rcases i with rfl|i
    · exact .refl
    · exact Nat.le_trans (jh i) (Nat.le_max_right _ _)

def Small (root : Ty) (q : Goal) : Prop :=
  q.ty ∈ root.subs ∧ ((if q.k then [] else binders q.ty) ++ q.ctx).Sublist (binders root)

theorem small_root (root : Ty) : Small root (goalOf root) :=
  ⟨root.self_mem,by simp [goalOf]⟩

theorem Small.context (h : Small root q) : q.ctx.Sublist (binders root) :=
  (List.sublist_append_right _ _).trans h.2

theorem Small.neu (h : Small root ⟨false,z,a⟩) : Small root ⟨true,z,a⟩ :=
  ⟨h.1,h.context⟩

theorem Small.lam (h : Small root ⟨false,z,a ⟶ b⟩) : Small root ⟨false,a::z,b⟩ := by
  refine ⟨(root.closed h.1).2,?_⟩
  have d : (binders (a ⟶ b) ++ z).Sublist (binders root) := h.2
  simpa [binders,List.append_assoc] using d

theorem Small.app (h : Small root ⟨true,z,b⟩) (low : root.order ≤ 2)
    {n : Nat} (p : NF true l (a ⟶ b) n) (e : RMerge l r z) :
    Small root ⟨true,l,a ⟶ b⟩ ∧ Small root ⟨false,r,a⟩ := by
  have il := e.merge.subL.trans h.context
  have ir := e.merge.subR.trans h.context
  have s : l ⊆ root.subs := fun _ i => binder_sub (il.subset i)
  have f := p.target root.closed s rfl
  obtain ⟨x,i,j⟩ := p.head rfl
  have o := Nat.le_trans (spine_order j) (binder_low low (il.subset i))
  rw [Ty.order] at o
  have nil : binders a = [] := by
    cases a with
    | atom => rfl
    | arr => rw [Ty.order] at o; omega
  refine ⟨⟨f,il⟩,(root.closed f).1,?_⟩
  change (binders a ++ r).Sublist (binders root)
  rwa [nil,List.nil_append]

def pool (root : Ty) : List Goal :=
  (sublists (binders root)).flatMap fun z =>
    root.subs.flatMap fun a => [⟨true,z,a⟩,⟨false,z,a⟩]

theorem Small.mem (h : Small root q) : q ∈ pool root := by
  refine List.mem_flatMap.mpr ⟨_,mem_sublists.mpr h.context,
    List.mem_flatMap.mpr ⟨_,h.1,?_⟩⟩
  cases q with | mk k z a => cases k <;> simp

theorem sublists_length {α : Type} (xs : List α) :
    (sublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sublists,ih,Nat.pow_succ,Nat.mul_two]

theorem flat_length {α β : Type} (xs : List α) (f : α → List β)
    (n : Nat) (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]

theorem pool_length (root : Ty) :
    (pool root).length = 2 ^ (binders root).length * (root.subs.length * 2) := by
  rw [pool,← sublists_length]
  exact flat_length _ _ _ fun _ => flat_length _ _ 2 fun _ => rfl

end Ticket.Boundary

/- Ticket/Regular.lean -/

/-! A bottom-up recognizer. Each state lists exactly those possible goals
in a finite pool that are supported by the observed subtree and its premises. -/
namespace Ticket.Boundary

variable {α : Type} [DecidableEq α] {o : Ty → α} {root : Ty} {q : Goal}
  {t : Shape α} {k : Bool} {z : Ctx} {a : Ty}

def lamTest (o : Ty → α) (x y : α) (ps : List Goal) : Goal → Bool
  | ⟨false,z,.arr a b⟩ => decide (o a = x ∧ o b = y ∧ (⟨false,a::z,b⟩ : Goal) ∈ ps)
  | _ => false

def recognizer (o : Ty → α) (root : Ty) : Machine α (List Goal) where
  var x := (pool root).filter fun q => decide ([] ∈ rules q ∧ o q.ty = x)
  neu x ps := (pool root).filter fun q =>
    decide (q.k = false ∧ o q.ty = x ∧ (⟨true,q.ctx,q.ty⟩ : Goal) ∈ ps)
  lam x y ps := (pool root).filter (lamTest o x y ps)
  app x y ps rs := (pool root).filter fun q => ps.any fun p => rs.any fun r =>
    decide ([p,r] ∈ rules q ∧ o r.ty = x ∧ o q.ty = y)
  final ps := decide (goalOf root ∈ ps)

theorem run_mem (o : Ty → α) (root : Ty) (t : Shape α) :
    (recognizer o root).run t ∈ sublists (pool root) := by
  apply mem_sublists.mpr
  cases t <;> exact List.filter_sublist

theorem recognizer_sound (h : q ∈ (recognizer o root).run t) :
    Builds o t q.k q.ctx q.ty := by
  induction t generalizing q with
  | var x =>
    obtain ⟨r,e⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    obtain ⟨a,rfl⟩ := rule_zero r
    subst x
    exact .var
  | neu x t ih =>
    obtain ⟨r,e,v⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    subst x
    rw [r]
    exact .neu (ih v)
  | lam x y t ih =>
    have m := (List.mem_filter.mp h).2
    rcases q with ⟨(_|_),z,(_|⟨a,b⟩)⟩ <;> simp only [lamTest,decide_eq_true_eq,Bool.false_eq_true] at m
    obtain ⟨rfl,rfl,v⟩ := m
    exact .lam (ih v)
  | app x y t u ih jh =>
    obtain ⟨p,i,v⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
    obtain ⟨r,j,m⟩ := List.any_eq_true.mp v
    obtain ⟨g,e,d⟩ := of_decide_eq_true m
    obtain ⟨l,r',w,a,b,rfl,rfl,rfl,mg⟩ := rule_two g
    subst x y
    exact .app (ih i) (jh j) mg

theorem recognizer_complete (low : root.order ≤ 2) (p : Builds o t k z a)
    (sm : Small root ⟨k,z,a⟩) : (⟨k,z,a⟩ : Goal) ∈ (recognizer o root).run t := by
  induction p with
  | var => exact List.mem_filter.mpr ⟨sm.mem,decide_eq_true ⟨rule_var _,rfl⟩⟩
  | neu _ ih => exact List.mem_filter.mpr ⟨sm.mem,decide_eq_true ⟨rfl,rfl,ih sm.neu⟩⟩
  | lam _ ih => exact List.mem_filter.mpr ⟨sm.mem,decide_eq_true ⟨rfl,rfl,ih sm.lam⟩⟩
  | app f _ e ih jh =>
    obtain ⟨s,r⟩ := sm.app low f.normal e
    exact List.mem_filter.mpr ⟨sm.mem,List.any_eq_true.mpr ⟨_,ih s,
      List.any_eq_true.mpr ⟨_,jh r,decide_eq_true ⟨rule_app f.normal e,rfl,rfl⟩⟩⟩⟩

theorem recognizer_iff (o : Ty → α) (low : root.order ≤ 2) (t : Shape α) :
    Language o root t ↔ (recognizer o root).final ((recognizer o root).run t) = true := by
  change _ ↔ decide (goalOf root ∈ _) = true
  rw [decide_eq_true_eq]
  exact ⟨fun p => recognizer_complete low p (small_root root),fun h => recognizer_sound h⟩

theorem regular_low {β : Type} (obs : Ty → β) (low : root.order ≤ 2) :
    Regular (Language obs root) := by
  classical
  exact ⟨List Goal,recognizer obs root,sublists (pool root),run_mem obs root,recognizer_iff obs low⟩

theorem state_bound (root : Ty) :
    (sublists (pool root)).length = 2 ^ (2 ^ (binders root).length * (root.subs.length * 2)) := by
  rw [sublists_length,pool_length]

end Ticket.Boundary

/- Ticket/Intersection.lean -/

/-! A finite observation of a proof shape can be imposed directly in the
ticket search, even when the set of valid shapes has no finite recognizer. -/
namespace Ticket.Boundary

variable {α σ : Type} {d : Nat} {a : Ty} {z : Ctx} {k : Bool} {n : Nat}
  {i : Fin d} {t : Shape α}

/-- The finite range condition can be converted to a finite carrier.
One extra index supplies a default for states outside the list. -/
def index [DecidableEq σ] (ss : List σ) (s : σ) : Fin (ss.length+1) :=
  ⟨ss.idxOf s, Nat.lt_succ_of_le List.idxOf_le_length⟩

def decode (ss : List σ) (s : σ) (i : Fin (ss.length+1)) : σ :=
  if h : i.val < ss.length then ss[i.val] else s

theorem decode_index [DecidableEq σ] {ss : List σ} {s : σ} (b : σ) (h : s ∈ ss) :
    decode ss b (index ss s) = s := by
  unfold decode
  split
  · exact List.getElem_idxOf (List.idxOf_lt_length_of_mem h)
  · exact False.elim (by rename_i e; exact e (List.idxOf_lt_length_of_mem h))

def Machine.number [DecidableEq σ] (M : Machine α σ) (ss : List σ) (defaultState : σ) :
    Machine α (Fin (ss.length+1)) where
  var x := index ss (M.var x)
  neu x u := index ss (M.neu x (decode ss defaultState u))
  lam x y u := index ss (M.lam x y (decode ss defaultState u))
  app x y u v := index ss (M.app x y (decode ss defaultState u) (decode ss defaultState v))
  final u := M.final (decode ss defaultState u)

theorem Machine.number_run [DecidableEq σ] (M : Machine α σ) (ss : List σ) (b : σ)
    (h : ∀ t, M.run t ∈ ss) (t : Shape α) :
    decode ss b ((M.number ss b).run t) = M.run t := by
  induction t with
  | var a => exact decode_index b (h (.var a))
  | neu a u ih =>
    simp only [Machine.run,Machine.number] at ih ⊢
    rw [ih]
    exact decode_index b (h (.neu a u))
  | lam a c u ih =>
    simp only [Machine.run,Machine.number] at ih ⊢
    rw [ih]
    exact decode_index b (h (.lam a c u))
  | app a c u v ih jh =>
    simp only [Machine.run,Machine.number] at ih jh ⊢
    rw [ih,jh]
    exact decode_index b (h (.app a c u v))

theorem numbered_iff (x : α) (L : Shape α → Prop) :
    Regular L ↔ ∃ d, ∃ M : Machine α (Fin d), ∀ t, L t ↔ M.final (M.run t) = true := by
  classical
  constructor
  · rintro ⟨σ,M,ss,h,e⟩
    refine ⟨_,M.number ss (M.var x),fun t => ?_⟩
    rw [e]
    exact (congrArg (fun s => M.final s = true) (M.number_run ss (M.var x) h t)).symm.to_iff
  · rintro ⟨d,M,e⟩
    exact ⟨_,M,List.finRange d,fun _ => List.mem_finRange _,e⟩

namespace Machine
variable (M : Machine α (Fin d)) (o : Ty → α)

def monitor : Monitor d where
  var a := M.var (o a)
  neu a := M.neu (o a)
  lam a b := M.lam (o a) (o b)
  app a b := M.app (o a) (o b)
  final := M.final

theorem mark (p : Builds o t k z a) :
    (M.monitor o).Deriv k z a (M.run t) t.nodes := by
  induction p with
  | var => exact .var
  | neu _ ih => exact .neu ih
  | lam _ ih => exact .lam ih
  | app _ _ e ih jh => exact .app ih jh e

theorem project (p : (M.monitor o).Deriv k z a i n) :
    ∃ t, Builds o t k z a ∧ M.run t = i ∧ t.nodes = n := by
  induction p with
  | var => exact ⟨_,.var,rfl,rfl⟩
  | neu _ ih => obtain ⟨_,h,rfl,rfl⟩ := ih; exact ⟨_,.neu h,rfl,rfl⟩
  | lam _ ih => obtain ⟨_,h,rfl,rfl⟩ := ih; exact ⟨_,.lam h,rfl,rfl⟩
  | app _ _ e ih jh =>
    obtain ⟨_,h,rfl,rfl⟩ := ih
    obtain ⟨_,g,rfl,rfl⟩ := jh
    exact ⟨_,.app h g e,rfl,rfl⟩

def meets (a : Ty) : Bool := (M.monitor o).decideConstrained a

theorem meets_iff (a : Ty) : M.meets o a = true ↔
    ∃ t, Language o a t ∧ M.final (M.run t) = true := by
  rw [meets,Monitor.decision_iff]
  constructor
  · rintro ⟨_,i,f,p⟩
    obtain ⟨_,h,rfl,_⟩ := M.project o p
    exact ⟨_,h,f⟩
  · rintro ⟨t,h,e⟩
    exact ⟨_,_,e,M.mark o h⟩

def complement : Machine α (Fin d) := { M with final := fun i => !M.final i }

theorem complement_run (t : Shape α) : M.complement.run t = M.run t := by
  induction t <;> simp_all [run,complement]

theorem inclusion_iff (a : Ty) : M.complement.meets o a = false ↔
    ∀ t, Language o a t → M.final (M.run t) = true := by
  rw [← Bool.not_eq_true,meets_iff]
  simp [complement_run,show M.complement.final = fun i => !M.final i from rfl]

theorem minimum {c : Cert} (e : (M.monitor o).synth a = some c) :
    (∃ t, Language o a t ∧ M.final (M.run t) = true ∧ t.nodes = c.nodes) ∧
    ∀ t, Language o a t → M.final (M.run t) = true → c.nodes ≤ t.nodes := by
  obtain ⟨v,bound⟩ := Monitor.synth_correct e
  obtain ⟨_,f,p⟩ := Monitor.verify_sound v
  obtain ⟨_,h,rfl,u⟩ := M.project o p
  exact ⟨⟨_,h,f,u⟩,fun _ p g => bound _ ⟨_,g,M.mark o p⟩⟩

end Machine
end Ticket.Boundary

/- Ticket/Height.lean -/

/-! Polynomial height bound for minimum proofs, and also for maximum
proofs when sizes are bounded. The potential records the context after
any outer abstractions still possible at this goal. -/
namespace Ticket.Boundary

variable {α : Type}

def Shape.height : Shape α → Nat
  | .var _ => 1
  | .neu _ t | .lam _ _ t => t.height + 1
  | .app _ _ t u => max t.height u.height + 1

theorem Shape.height_le (t : Shape α) : t.height ≤ t.nodes := by
  induction t <;> simp only [height,nodes] <;> omega

theorem Shape.nodes_lt (t : Shape α) : t.nodes < 2 ^ t.height := by
  induction t with
  | var => exact Nat.lt_succ_self 1
  | neu _ _ ih | lam _ _ _ ih => rw [height,nodes,Nat.pow_succ]; omega
  | app _ _ t u ih jh =>
    have i := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left t.height u.height)
    have j := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right t.height u.height)
    rw [height,nodes,Nat.pow_succ]
    omega

def potential (q : Goal) : Ctx := (if q.k then [] else binders q.ty) ++ q.ctx

abbrev Color := Bool × Ty × Nat
def color (q : Goal) : Color := (q.k,q.ty,(potential q).length)

def colors (a : Ty) : List Color :=
  (List.range ((binders a).length+1)).flatMap fun i =>
    a.subs.flatMap fun b => [(true,b,i),(false,b,i)]

def heightLimit (a : Ty) := ((binders a).length+1) * (a.subs.length * 2)

theorem colors_length (a : Ty) : (colors a).length = heightLimit a := by
  unfold colors heightLimit
  rw [flat_length _ _ (a.subs.length * 2) (fun _ => flat_length _ _ 2 (fun _ => rfl)),
    List.length_range]

variable {q p : Goal} {n m : Nat} {hi : Bool} {cs : List Color}

theorem same_goal (i : (potential p).Sublist (potential q)) (h : color p = color q) : p = q := by
  obtain ⟨k,z,a⟩ := p
  obtain ⟨j,w,b⟩ := q
  simp only [color,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,e⟩ := h
  have g : z = w := List.append_cancel_left (i.eq_of_length e)
  rw [g]

/-- True selects a maximum, false selects a minimum. -/
def Extreme (hi : Bool) (q : Goal) (n : Nat) : Prop :=
  ∀ m, q.proof m → if hi then m ≤ n else n ≤ m

theorem Extreme.child (h : Extreme hi q n) (cost : Nat) (eq : n = m + cost)
    (lift : ∀ i, p.proof i → q.proof (i+cost)) : Extreme hi p m := by
  intro j u
  have v := h _ (lift j u)
  cases hi <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega

/-- Colors available to smaller extremal subderivations, including the root. -/
def Available (root : Ty) (hi : Bool) (q : Goal) (n : Nat) (cs : List Color) : Prop :=
  ∀ p m, p.ty ∈ root.subs →
    (potential p).Sublist (potential q) → m ≤ n →
    p.proof m → Extreme hi p m → color p ∈ cs

end Ticket.Boundary

namespace Ticket.Boundary
variable {α : Type} {o : Ty → α} {t : Shape α} {root a b : Ty} {l r z : Ctx}
  {k hi : Bool} {cs : List Color} {q p : Goal} {n m : Nat}

theorem Available.drop (h : Available root hi q n cs)
    (sub : (potential p).Sublist (potential q)) (lt : m < n)
    (pr : q.proof n) (ex : Extreme hi q n) :
    Available root hi p m (cs.erase (color q)) := by
  intro s j i u le ps es
  have v := u.trans sub
  have ne : color s ≠ color q := by
    intro d
    have e := same_goal v d
    subst s
    have f := es n pr
    have g := ex j ps
    cases hi <;> simp only [Bool.false_eq_true,if_false,if_true] at f g <;> omega
  exact (List.mem_erase_of_ne ne).mpr (h s j i v (by omega) ps es)

theorem small_app_potential (sm : Small root ⟨true,z,b⟩) (low : root.order ≤ 2)
    (p : NF true l (a ⟶ b) n) (e : RMerge l r z) :
    (potential ⟨false,r,a⟩).Sublist z := by
  obtain ⟨x,i,j⟩ := p.head rfl
  have ord := Nat.le_trans (spine_order j) (binder_low low ((e.merge.subL.trans sm.context).subset i))
  rw [Ty.order] at ord
  cases a with
  | atom => exact e.merge.subR
  | arr => rw [Ty.order] at ord; omega

/-- At a minimum, the given subtree already has least cost. In the
bounded case we charge any subtree the greatest cost attainable there.
This second convention bounds even tall, non-maximal trees. -/
structure Charge (hi : Bool) (q : Goal) (actual weight : Nat) : Prop where
  proof : q.proof weight
  ex : Extreme hi q weight
  tight : hi = false → weight = actual

theorem greatest (h : q.proof n) (bd : ∀ i, q.proof i → i ≤ m) :
    ∃ j, q.proof j ∧ Extreme true q j := by
  obtain ⟨j,p,e⟩ := AF.minimum q.proof (fun i => m - i) ⟨n,h⟩
  refine ⟨j,p,fun i g => ?_⟩
  have u : m-j ≤ m-i := e i g
  have v := bd i g
  change i ≤ j
  omega

theorem Charge.child {w : Nat} (h : Charge hi q n w) (hp : p.proof m)
    (cost : Nat) (pos : 0 < cost) (eq : n = m + cost)
    (lift : ∀ i, p.proof i → q.proof (i+cost)) :
    ∃ j, Charge hi p m j ∧ j < w := by
  cases hi with
  | false =>
    have a := h.tight rfl
    exact ⟨m,⟨hp,h.ex.child cost (a.trans eq) lift,fun _ => rfl⟩,by omega⟩
  | true =>
    have bd (i) (g : p.proof i) : i + cost ≤ w := h.ex _ (lift i g)
    obtain ⟨j,u,v⟩ := greatest (m := w) hp (fun i g => Nat.le_trans (Nat.le_add_right i _) (bd i g))
    exact ⟨j,⟨u,v,by simp⟩,by have := bd _ u; omega⟩

theorem height_aux {w : Nat} (low : root.order ≤ 2) (h : Builds o t k z a)
    (sm : Small root ⟨k,z,a⟩) (c : Charge hi ⟨k,z,a⟩ t.nodes w)
    (av : Available root hi ⟨k,z,a⟩ w cs) : t.height ≤ cs.length := by
  induction h generalizing cs w with
  | var =>
    exact List.length_pos_of_mem (av _ _ sm.1 (.refl _) (Nat.le_refl _) c.proof c.ex)
  | @neu z a t p ih =>
    have i := av _ _ sm.1 (.refl _) (Nat.le_refl _) c.proof c.ex
    obtain ⟨j,u,lt⟩ := c.child (p := ⟨true,z,a⟩) p.normal 1 (by decide) rfl
      (fun _ h => NF.neu h)
    have d := ih sm.neu u (av.drop (List.sublist_append_right _ _) lt c.proof c.ex)
    rw [List.length_erase_of_mem i] at d
    have pos := List.length_pos_of_mem i
    rw [Shape.height]
    omega
  | @lam z a b t p ih =>
    have i := av _ _ sm.1 (.refl _) (Nat.le_refl _) c.proof c.ex
    obtain ⟨j,u,lt⟩ := c.child (p := ⟨false,a::z,b⟩) p.normal 1 (by decide) rfl
      (fun _ h => NF.lam h)
    have eq : potential ⟨false,a::z,b⟩ = potential ⟨false,z,a ⟶ b⟩ := by
      simp [potential,binders,List.append_assoc]
    have d := ih sm.lam u (av.drop (by rw [eq]; exact .refl _) lt c.proof c.ex)
    rw [List.length_erase_of_mem i] at d
    have pos := List.length_pos_of_mem i
    rw [Shape.height]
    omega
  | @app a b l r z t u p g e ih jh =>
    have i := av _ _ sm.1 (.refl _) (Nat.le_refl _) c.proof c.ex
    obtain ⟨sl,sr⟩ := sm.app low p.normal e
    obtain ⟨_,el,lt⟩ := c.child (p := ⟨true,l,a ⟶ b⟩) p.normal (u.nodes+1)
      (by omega) (by rw [Shape.nodes,Nat.add_assoc]) (by
        intro m f
        rw [← Nat.add_assoc]
        exact NF.app f g.normal e)
    obtain ⟨_,er,rt⟩ := c.child (p := ⟨false,r,a⟩) g.normal (t.nodes+1)
      (by omega) (by rw [Shape.nodes]; omega) (by
        intro m f
        rw [← Nat.add_assoc,Nat.add_comm m]
        exact NF.app p.normal f e)
    have dl := ih sl el (av.drop e.merge.subL lt c.proof c.ex)
    have dr := jh sr er (av.drop (small_app_potential sm low p.normal e) rt c.proof c.ex)
    rw [List.length_erase_of_mem i] at dl dr
    have pos := List.length_pos_of_mem i
    rw [Shape.height]
    omega

theorem height_small (low : root.order ≤ 2) (sm : Small root ⟨k,z,a⟩)
    (h : Builds o t k z a) (c : Charge hi ⟨k,z,a⟩ t.nodes n) :
    t.height ≤ heightLimit root := by
  rw [← colors_length]
  apply height_aux low h sm c
  intro p m i sub _ _ _
  have u : (potential p).length ≤ (binders root).length :=
    Nat.le_trans sub.length_le sm.2.length_le
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le u),
    List.mem_flatMap.mpr ⟨_,i,?_⟩⟩
  unfold color
  cases p.k <;> simp

theorem extreme_height (low : root.order ≤ 2) (h : Language o root t)
    (e : Extreme hi (goalOf root) t.nodes) : t.height ≤ heightLimit root :=
  height_small low (small_root root) h ⟨Builds.normal h,e,fun _ => rfl⟩

theorem bounded_height (low : root.order ≤ 2)
    (bd : ∀ i, NF false [] root i → i ≤ m) (h : Language o root t) :
    t.height ≤ heightLimit root := by
  obtain ⟨j,p,u⟩ := greatest (q := goalOf root) (Builds.normal h) bd
  exact height_small low (small_root root) h (hi := true) ⟨p,u,by simp⟩

theorem extreme_nodes (low : root.order ≤ 2) (p : NF false [] root n)
    (e : Extreme hi (goalOf root) n) : n < 2 ^ heightLimit root := by
  obtain ⟨t,h,rfl⟩ := from_normal id p
  exact Nat.lt_of_lt_of_le t.nodes_lt
    (Nat.pow_le_pow_right (by decide) (extreme_height low h e))

end Ticket.Boundary

/- Ticket/Finiteness.lean -/

/-! Finiteness concerns all valid proof trees. Finite means that a finite
list covers the language, including when several proofs look identical. -/
namespace Ticket.Boundary

variable {α : Type} {o : Ty → α} {t : Shape α} {k : Bool} {z : Ctx} {a root : Ty}
  {m n : Nat}

def Listed {β : Type} (L : β → Prop) : Prop := ∃ xs : List β, ∀ x, L x → x ∈ xs

/-- A finite cover. The proof only uses completeness of this enumeration. -/
def candidates (o : Ty → α) : Nat → Goal → List (Shape α)
  | 0, _ => []
  | n+1, q => (rules q).flatMap fun ps =>
    match ps with
    | [] => [.var (o q.ty)]
    | [p] => if p.k then (candidates o n p).map (.neu (o q.ty))
      else match q.ty with
      | .atom _ => []
      | .arr a b => (candidates o n p).map (.lam (o a) (o b))
    | [p,r] => (candidates o n p).flatMap fun t =>
      (candidates o n r).map (.app (o r.ty) (o q.ty) t)
    | _ => []

theorem Shape.positive (t : Shape α) : 0 < t.height := by
  cases t <;> exact Nat.succ_pos _

theorem Builds.mem (p : Builds o t k z a) (lim : t.height ≤ n) :
    t ∈ candidates o n ⟨k,z,a⟩ := by
  induction p generalizing n with
  | var =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_of_ge lim (Shape.positive _))
    | succ n => rw [candidates]; exact List.mem_flatMap.mpr ⟨_,rule_var _,List.mem_cons_self⟩
  | neu _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_of_ge lim (Shape.positive _))
    | succ n =>
      rw [candidates]
      exact List.mem_flatMap.mpr ⟨_,rule_neu _ _,List.mem_map.mpr
        ⟨_,ih (Nat.le_of_succ_le_succ lim),rfl⟩⟩
  | lam _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_of_ge lim (Shape.positive _))
    | succ n =>
      rw [candidates]
      exact List.mem_flatMap.mpr ⟨_,rule_lam _ _ _,List.mem_map.mpr
        ⟨_,ih (Nat.le_of_succ_le_succ lim),rfl⟩⟩
  | app f _ e ih jh =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_of_ge lim (Shape.positive _))
    | succ n =>
      rw [Shape.height] at lim
      rw [candidates]
      have le := Nat.le_of_succ_le_succ lim
      have i := Nat.le_trans (Nat.le_max_left _ _) le
      have j := Nat.le_trans (Nat.le_max_right _ _) le
      exact List.mem_flatMap.mpr ⟨_,rule_app f.normal e,
        List.mem_flatMap.mpr ⟨_,ih i,List.mem_map.mpr ⟨_,jh j,rfl⟩⟩⟩

theorem list_bound {β : Type} (xs : List β) (size : β → Nat) :
    ∃ m, ∀ x ∈ xs, size x ≤ m := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,h⟩ := ih
    exact ⟨max (size x) m,fun y i => (List.mem_cons.mp i).elim
      (fun e => by rw [e]; exact Nat.le_max_left _ _)
      (fun g => Nat.le_trans (h y g) (Nat.le_max_right _ _))⟩

def Bounded (a : Ty) : Prop := ∃ m, ∀ n, NF false [] a n → n ≤ m

theorem listed_iff (o : Ty → α) (a : Ty) : Listed (Language o a) ↔ Bounded a := by
  constructor
  · rintro ⟨ts,h⟩
    obtain ⟨n,u⟩ := list_bound ts Shape.nodes
    refine ⟨n,fun m p => ?_⟩
    obtain ⟨t,g,rfl⟩ := from_normal o p
    exact u t (h _ g)
  · rintro ⟨n,h⟩
    exact ⟨candidates o n (goalOf a),fun t p =>
      Builds.mem p (Nat.le_trans t.height_le (h _ (Builds.normal p)))⟩

theorem listed_height (o : Ty → α) (low : root.order ≤ 2) :
    Listed (Language o root) ↔ ∀ t, Language o root t → t.height ≤ heightLimit root := by
  constructor
  · intro fin
    obtain ⟨_,bd⟩ := (listed_iff o _).mp fin
    exact fun _ h => bounded_height low bd h
  · intro h
    exact ⟨candidates o (heightLimit root) (goalOf root),fun t p => Builds.mem p (h t p)⟩

/-- For all orders, one can test a proposed global bound. -/
def nodeTest (b : Nat) : Machine Unit (Fin (b+1)) where
  var _ := ⟨min b 1, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  neu _ i := ⟨min b (i.val+1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  lam _ _ i := ⟨min b (i.val+1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  app _ _ i j := ⟨min b (i.val+j.val+1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  final i := i.val == b

theorem run_nodeTest (b : Nat) (t : Shape Unit) :
    ((nodeTest b).run t).val = min b t.nodes := by
  induction t with
  | var => rfl
  | neu _ t ih | lam _ _ t ih =>
    change min b (((nodeTest b).run t).val+1) = min b (t.nodes+1)
    rw [ih]; omega
  | app _ _ t u ih jh =>
    change min b (((nodeTest b).run t).val+((nodeTest b).run u).val+1) =
      min b (t.nodes+u.nodes+1)
    rw [ih,jh]; omega

def boundCheck (a : Ty) (m : Nat) := !((nodeTest (m+1)).meets (fun _ => ()) a)

theorem boundCheck_iff (a : Ty) (m : Nat) :
    boundCheck a m = true ↔ ∀ n, NF false [] a n → n ≤ m := by
  rw [boundCheck,Bool.not_eq_true',← Bool.not_eq_true,Machine.meets_iff]
  constructor
  · intro h n p
    obtain ⟨t,g,rfl⟩ := from_normal (fun _ => ()) p
    apply Nat.le_of_not_gt
    intro lt
    apply h
    refine ⟨t,g,?_⟩
    change (((nodeTest (m+1)).run t).val == m+1) = true
    rw [beq_iff_eq,run_nodeTest]
    omega
  · rintro h ⟨t,p,g⟩
    have le := h _ (Builds.normal p)
    change (((nodeTest (m+1)).run t).val == m+1) = true at g
    rw [beq_iff_eq,run_nodeTest] at g
    omega

theorem finite_semidecision (o : Ty → α) (a : Ty) :
    Listed (Language o a) ↔ ∃ m, boundCheck a m = true := by
  rw [listed_iff,Bounded]
  exact exists_congr fun m => (boundCheck_iff a m).symm

end Ticket.Boundary

/- Ticket/Window.lean -/

/-! A second search for the low orders. A window asks for a proof taller
than a lower threshold and no taller than the fuel. It guesses one long
branch and requires the other child to be provable within the fuel. -/
namespace Ticket.Boundary

def window : Nat → Goal → Nat → Bool
  | 0, _, _ => false
  | n+1, q, lo => (rules q).any fun
    | [] => lo == 0
    | [p] => window n p (lo-1)
    | [p,r] => (window n p (lo-1) && window n r 0) ||
        (window n p 0 && window n r (lo-1))
    | _ => false

variable {α : Type} {o : Ty → α} {t : Shape α} {k : Bool} {z : Ctx}
  {a root : Ty} {q : Goal} {n lo : Nat}

theorem window_sound (o : Ty → α) (h : window n q lo = true) :
    ∃ t, Builds o t q.k q.ctx q.ty ∧ lo < t.height ∧ t.height ≤ n := by
  induction n generalizing q lo with
  | zero => cases h
  | succ n ih =>
    rw [window,List.any_eq_true] at h
    obtain ⟨ps,d,h⟩ := h
    match ps with
    | [] =>
      obtain ⟨_,rfl⟩ := rule_zero d
      have e : lo = 0 := beq_iff_eq.mp h
      exact ⟨_,.var,by rw [e,Shape.height]; decide,Nat.succ_pos _⟩
    | [p] =>
      obtain ⟨t,ht,i,j⟩ := ih (q := p) (lo := lo-1) h
      rcases rule_one d with ⟨_,_,rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩
      · exact ⟨_,.neu ht,by rw [Shape.height]; omega,Nat.succ_le_succ j⟩
      · exact ⟨_,.lam ht,by rw [Shape.height]; omega,Nat.succ_le_succ j⟩
    | [p,r] =>
      change (window n p (lo-1) && window n r 0 ||
        window n p 0 && window n r (lo-1)) = true at h
      obtain ⟨_,_,_,_,_,rfl,rfl,rfl,e⟩ := rule_two d
      simp only [Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with ⟨hp,hr⟩|⟨hp,hr⟩ <;>
        obtain ⟨t,ht,i,j⟩ := ih hp <;>
        obtain ⟨u,hu,l,m⟩ := ih hr <;>
        exact ⟨_,.app ht hu e,by rw [Shape.height]; omega,by rw [Shape.height]; omega⟩
    | _::_::_::_ => cases h

theorem window_complete (p : Builds o t k z a) (l : lo < t.height) (u : t.height ≤ n) :
    window n ⟨k,z,a⟩ lo = true := by
  induction n generalizing t k z a lo with
  | zero => omega
  | succ n ih =>
    rw [window,List.any_eq_true]
    cases p with
    | var =>
      rw [Shape.height] at l
      exact ⟨_,rule_var _,beq_iff_eq.mpr (show lo = 0 by omega)⟩
    | @neu _ _ v h =>
      have vp := v.positive
      rw [Shape.height] at l u
      exact ⟨_,rule_neu _ _,ih h (lo := lo-1) (by omega) (by omega)⟩
    | @lam _ _ _ v h =>
      have vp := v.positive
      rw [Shape.height] at l u
      exact ⟨_,rule_lam _ _ _,ih h (lo := lo-1) (by omega) (by omega)⟩
    | @app d _ lft r _ v w f g e =>
      refine ⟨_,rule_app f.normal e,?_⟩
      rw [Shape.height] at l u
      have i := v.positive
      have j := w.positive
      change (window n ⟨true,lft,d ⟶ a⟩ (lo-1) && window n ⟨false,r,d⟩ 0 ||
        window n ⟨true,lft,d ⟶ a⟩ 0 && window n ⟨false,r,d⟩ (lo-1)) = true
      rw [Bool.or_eq_true]
      by_cases d : lo-1 < v.height
      · exact .inl (Bool.and_eq_true_iff.mpr ⟨ih f d (by omega),ih g j (by omega)⟩)
      · exact .inr (Bool.and_eq_true_iff.mpr
          ⟨ih f i (by omega),ih g (lo := lo-1) (by omega) (by omega)⟩)

theorem short_proof (o : Ty → α) (low : root.order ≤ 2)
    (sm : Small root ⟨k,z,a⟩) (p : NF k z a n) :
    ∃ u, Builds o u k z a ∧ u.height ≤ heightLimit root := by
  obtain ⟨m,g,e⟩ := AF.minimum (NF k z a) id ⟨n,p⟩
  obtain ⟨u,h,rfl⟩ := from_normal o g
  exact ⟨_,h,height_small low sm h (hi := false) ⟨g,e,fun _ => rfl⟩⟩

/-- Keep the first lo edges of a long branch. Shorten everything else. -/
theorem shorten (low : root.order ≤ 2) (sm : Small root ⟨k,z,a⟩)
    (p : Builds o t k z a) (l : lo < t.height) :
    ∃ u, Builds o u k z a ∧ lo < u.height ∧ u.height ≤ lo + heightLimit root := by
  induction lo generalizing k z a t with
  | zero =>
    obtain ⟨u,h,e⟩ := short_proof o low sm p.normal
    exact ⟨_,h,u.positive,by omega⟩
  | succ lo ih =>
    cases p with
    | var => rw [Shape.height] at l; omega
    | neu p =>
      rw [Shape.height] at l
      obtain ⟨u,h,i,j⟩ := ih sm.neu p (by omega)
      exact ⟨_,.neu h,by rw [Shape.height]; omega,by rw [Shape.height]; omega⟩
    | lam p =>
      rw [Shape.height] at l
      obtain ⟨u,h,i,j⟩ := ih sm.lam p (by omega)
      exact ⟨_,.lam h,by rw [Shape.height]; omega,by rw [Shape.height]; omega⟩
    | @app _ _ _ _ _ v w f g e =>
      rw [Shape.height] at l
      obtain ⟨sf,sg⟩ := sm.app low f.normal e
      by_cases d : lo < v.height
      · obtain ⟨u,h,i,j⟩ := ih sf f d
        obtain ⟨r,x,y⟩ := short_proof o low sg g.normal
        exact ⟨_,.app h x e,by rw [Shape.height]; omega,by rw [Shape.height]; omega⟩
      · obtain ⟨u,h,i,j⟩ := ih sg g (by omega)
        obtain ⟨r,x,y⟩ := short_proof o low sf f.normal
        exact ⟨_,.app x h e,by rw [Shape.height]; omega,by rw [Shape.height]; omega⟩

def inhabitedLow (a : Ty) := window (heightLimit a) (goalOf a) 0
def infiniteLow (a : Ty) := window (heightLimit a + heightLimit a) (goalOf a) (heightLimit a)

theorem inhabitedLow_iff (low : root.order ≤ 2) : inhabitedLow root = true ↔ Prov root := by
  constructor
  · intro h
    obtain ⟨t,g,_⟩ := window_sound id h
    exact (language_iff id root).mp ⟨_,g⟩
  · intro p
    obtain ⟨n,h⟩ := p.normal
    obtain ⟨u,g,e⟩ := short_proof id low (small_root root) h
    exact window_complete g u.positive e

theorem infiniteLow_iff (o : Ty → α) (low : root.order ≤ 2) :
    infiniteLow root = true ↔ ¬ Listed (Language o root) := by
  rw [listed_height o low]
  constructor
  · intro h f
    obtain ⟨t,p,i,_⟩ := window_sound o h
    exact Nat.not_lt_of_ge (f t p) i
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro t p
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨_,u,l,w⟩ := shorten low (small_root root) p gt
    exact no (window_complete u l w)

end Ticket.Boundary

/- Ticket/Table.lean -/

/-! Two tables suffice at each depth. The first lists goals with any proof
in the height budget. The second also enforces the lower threshold. -/
namespace Ticket.Boundary
variable {q p r : Goal} {root a b : Ty} {l z : Ctx} {lo n : Nat} {ps : List Goal}

theorem domain_spine (h : a ∈ domains l b) : ∃ x ∈ l, (a ⟶ b) ∈ x.spine := by
  obtain ⟨t,i,e⟩ := List.mem_filterMap.mp h
  obtain ⟨x,j,d⟩ := List.mem_flatMap.mp i
  cases t with
  | atom => cases e
  | arr u v =>
    by_cases eq : v = b
    · simp [eq] at e
      subst u v
      exact ⟨_,j,d⟩
    · simp [eq] at e

theorem spine_sub (i : a ∈ root.subs) (j : b ∈ a.spine) : b ∈ root.subs := by
  induction a with
  | atom => simp [Ty.spine] at j; rwa [j]
  | arr u v _ ih =>
    rw [Ty.spine,List.mem_cons] at j
    rcases j with rfl|j
    · exact i
    · exact ih (root.closed i).2 j

theorem Small.premise (h : Small root q) (low : root.order ≤ 2)
    (i : ps ∈ rules q) (j : p ∈ ps) : Small root p := by
  obtain ⟨k,z,b⟩ := q
  cases k with
  | false =>
    cases b with
    | atom =>
      simp [rules] at i
      subst ps
      simp at j
      subst p
      exact h.neu
    | arr =>
      simp [rules] at i
      rcases i with rfl|rfl <;> simp at j <;> subst p
      · exact h.lam
      · exact h.neu
  | true =>
    rcases rule_neutral.mp i with ⟨_,rfl⟩|⟨l,r,e,a,d,rfl⟩
    · cases j
    obtain ⟨x,g,f⟩ := domain_spine d
    have left := e.merge.subL.trans h.context
    have mem := left.subset g
    have ty := spine_sub (binder_sub mem) f
    have order := Nat.le_trans (spine_order f) (binder_low low mem)
    rw [Ty.order] at order
    simp at j
    rcases j with rfl|rfl
    · exact ⟨ty,left⟩
    · refine ⟨(root.closed ty).1,?_⟩
      cases a with
      | atom => exact e.merge.subR.trans h.context
      | arr => rw [Ty.order] at order; omega

def passes (lo : Nat) (any tall : List Goal) : List Goal → Bool
  | [] => lo == 0
  | [p] => decide (p ∈ tall)
  | [p,r] => decide ((p ∈ tall ∧ r ∈ any) ∨ (p ∈ any ∧ r ∈ tall))
  | _ => false

def layer (root : Ty) (lo : Nat) (any tall : List Goal) :=
  (pool root).filter fun q => (rules q).any (passes lo any tall)

/-- Reuse the same list when the lower threshold is zero. -/
def rows (root : Ty) : Nat → Nat → List Goal × List Goal
  | 0, _ => ([],[])
  | n+1, lo =>
    let (any,tall) := rows root n (lo-1)
    let next := layer root 0 any any
    (next, if lo = 0 then next else layer root lo any tall)

def Agrees (root : Ty) (n lo : Nat) (xs : List Goal) : Prop :=
  ∀ q, Small root q → (q ∈ xs ↔ window n q lo = true)

theorem layer_iff (low : root.order ≤ 2) {any tall : List Goal}
    (ha : Agrees root n 0 any) (ht : Agrees root n (lo-1) tall) :
    Agrees root (n+1) lo (layer root lo any tall) := by
  intro q sm
  rw [layer,List.mem_filter,and_iff_right sm.mem,window,List.any_eq_true,List.any_eq_true]
  apply exists_congr
  intro ps
  apply and_congr_right
  intro i
  have w {p : Goal} (j : p ∈ ps) : Small root p := sm.premise low i j
  match ps with
  | [] => exact Iff.rfl
  | [p] =>
    change decide (p ∈ tall) = true ↔ _
    rw [decide_eq_true_eq]
    exact ht _ (w List.mem_cons_self)
  | [p,r] =>
    have u := w List.mem_cons_self
    have v := w (List.mem_cons_of_mem _ List.mem_cons_self)
    change decide ((p ∈ tall ∧ r ∈ any) ∨ (p ∈ any ∧ r ∈ tall)) = true ↔
      (window n p (lo-1) && window n r 0 || window n p 0 && window n r (lo-1)) = true
    rw [decide_eq_true_eq,ht _ u,ha _ v,ha _ u,ht _ v,Bool.or_eq_true,
      Bool.and_eq_true,Bool.and_eq_true]
  | _::_::_::_ => exact Iff.rfl

theorem rows_spec (low : root.order ≤ 2) (n lo : Nat) :
    Agrees root n 0 (rows root n lo).1 ∧ Agrees root n lo (rows root n lo).2 := by
  induction n generalizing lo with
  | zero => simp [Agrees,rows,window]
  | succ n ih =>
    obtain ⟨a,t⟩ := ih (lo-1)
    have i := layer_iff (lo := 0) low a a
    rw [rows]
    refine ⟨i,?_⟩
    by_cases h : lo = 0
    · subst lo
      exact i
    · simp only [if_neg h]
      exact layer_iff low a t

def answers (root : Ty) : Bool × Bool :=
  let h := heightLimit root
  let s := rows root (h+h) h
  (decide (goalOf root ∈ s.1), decide (goalOf root ∈ s.2))

theorem answers_iff {α : Type} (o : Ty → α) (low : root.order ≤ 2) :
    ((answers root).1 = true ↔ Prov root) ∧
    ((answers root).2 = true ↔ ¬ Listed (Language o root)) := by
  let h := heightLimit root
  obtain ⟨i,j⟩ := rows_spec low (h+h) h
  simp only [answers,decide_eq_true_eq]
  rw [i _ (small_root root),j _ (small_root root)]
  refine ⟨⟨fun y => ?_,fun p => ?_⟩,infiniteLow_iff o low⟩
  · obtain ⟨_,u,_⟩ := window_sound id y
    exact (language_iff id root).mp ⟨_,u⟩
  · obtain ⟨_,u⟩ := p.normal
    obtain ⟨t,v,b⟩ := short_proof id low (small_root root) u
    exact window_complete v t.positive (Nat.le_trans b (Nat.le_add_right _ _))

/-- Inhabited and infinitely many shapes. Return no verdict above order two. -/
def classify (root : Ty) : Option (Bool × Bool) :=
  if root.order ≤ 2 then some (answers root) else none

theorem classify_spec {α : Type} (o : Ty → α) (root : Ty) :
    match classify root with
    | none => 2 < root.order
    | some (yes,inf) => root.order ≤ 2 ∧ (yes = true ↔ Prov root) ∧
        (inf = true ↔ ¬ Listed (Language o root)) := by
  by_cases h : root.order ≤ 2
  · rw [classify,if_pos h]; exact ⟨h,answers_iff o h⟩
  · rw [classify,if_neg h]; exact Nat.lt_of_not_ge h

end Ticket.Boundary

/- Ticket/Cost.lean -/

/-! A structural cost bound for a whole table pass. It counts rule lists
including duplicate entries. It does not charge one time unit per list. -/
namespace Ticket.Boundary

theorem spine_weight {a b : Ty} (j : b ∈ a.spine) : b.weight ≤ a.weight := by
  induction a with
  | atom => simp [Ty.spine] at j; rw [j]; exact Nat.le_refl _
  | arr x y _ ih =>
    rw [Ty.spine,List.mem_cons] at j
    rcases j with rfl|j
    · exact .refl
    · have := ih j; rw [Ty.weight]; omega

theorem self_domain_empty (b : Ty) : domains [b] b = [] := by
  cases e : domains [b] b with
  | nil => rfl
  | cons a xs =>
    have h : a ∈ domains [b] b := e.symm ▸ List.mem_cons_self
    obtain ⟨x,i,j⟩ := domain_spine h
    rw [List.mem_singleton] at i
    subst x
    have := spine_weight j
    rw [Ty.weight] at this
    omega

theorem one_domain (x b : Ty) : (domains [x] b).length ≤ 1 := by
  induction x with
  | atom => simp [domains,Ty.spine]
  | arr a y _ ih =>
    by_cases h : y = b
    · subst y
      have e := self_domain_empty b
      simp only [domains,List.flatMap_cons,List.flatMap_nil,List.append_nil] at e ⊢
      rw [Ty.spine,List.filterMap_cons]
      rw [e]
      simp
    · simp only [domains,List.flatMap_cons,List.flatMap_nil,List.append_nil] at ih ⊢
      rw [Ty.spine,List.filterMap_cons]
      simpa [h] using ih

theorem domains_length (z : Ctx) (b : Ty) : (domains z b).length ≤ z.length := by
  induction z with
  | nil => simp [domains]
  | cons a z ih =>
    have e : domains (a::z) b = domains [a] b ++ domains z b := by
      simp [domains,List.filterMap_append]
    rw [e,List.length_cons,List.length_append]
    have := one_domain a b
    omega

theorem splits_length (z : Ctx) : (splits z).length = 3 ^ z.length := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    rw [splits,flat_length _ _ 3 (by rintro ⟨_,_⟩; rfl),ih,List.length_cons,Nat.pow_succ]

theorem rsplits_bound (z : Ctx) : (rsplits z).length ≤ 3 ^ z.length := by
  cases z with
  | nil => exact Nat.le_refl _
  | cons a z =>
    rw [rsplits,flat_length _ _ 2 (by rintro ⟨_,_⟩; rfl),splits_length,
      List.length_cons,Nat.pow_succ]
    omega

theorem flat_le {α β : Type} (xs : List α) (f : α → List β) (d : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ d) : (xs.flatMap f).length ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have j := h x List.mem_cons_self
    have k := ih (fun y i => h y (List.mem_cons_of_mem _ i))
    omega

theorem neutral_bound (z : Ctx) (b : Ty) :
    (rules ⟨true,z,b⟩).length ≤ 1 + 3 ^ z.length * z.length := by
  rw [rules,List.length_append]
  apply Nat.add_le_add
  · split <;> decide
  · refine Nat.le_trans (flat_le _ _ z.length ?_) (Nat.mul_le_mul_right _ (rsplits_bound z))
    rintro ⟨l,r⟩ i
    rw [List.length_map]
    exact Nat.le_trans (domains_length _ _) (mem_rsplits.mp i).merge.subL.length_le

def volume (qs : List Goal) := (qs.flatMap rules).length

theorem block_bound (s z : Ctx) (d : Nat) (h : z.length ≤ d) :
    volume (s.flatMap fun b => [⟨true,z,b⟩,⟨false,z,b⟩]) ≤
      s.length * (3 + 3 ^ z.length * d) := by
  rw [volume,List.flatMap_assoc]
  apply flat_le
  intro b _
  have f : (rules ⟨false,z,b⟩).length ≤ 2 := by cases b <;> simp [rules]
  have g := neutral_bound z b
  have j := Nat.mul_le_mul_left (3 ^ z.length) h
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil]
  omega

def mass (zs : List Ctx) := (zs.map fun z => 3 ^ z.length).sum

theorem mass_sublists (z : Ctx) : mass (sublists z) = 4 ^ z.length := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    have step (xs : List Ctx) : mass (xs.map (a :: ·)) = mass xs * 3 := by
      induction xs with
      | nil => rfl
      | cons x xs jh =>
        simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.pow_succ,
          Nat.add_mul] at jh ⊢
        rw [jh]
    rw [sublists,List.length_cons,Nat.pow_succ]
    change mass (sublists z ++ _) = _
    have add (u v : List Ctx) : mass (u ++ v) = mass u + mass v := by
      simp [mass,List.sum_append]
    rw [add,step,ih]
    omega

theorem volume_bound_aux (s : Ctx) (zs : List Ctx) (d : Nat) (h : ∀ z ∈ zs, z.length ≤ d) :
    volume (zs.flatMap fun z => s.flatMap fun b => [⟨true,z,b⟩,⟨false,z,b⟩]) ≤
      s.length * (3 * zs.length + mass zs * d) := by
  induction zs with
  | nil => simp [mass,volume]
  | cons z zs ih =>
    have p := block_bound s z d (h z List.mem_cons_self)
    have g := ih (fun x i => h x (List.mem_cons_of_mem _ i))
    have add (x y : List Goal) : volume (x ++ y) = volume x + volume y := by
      simp [volume,List.flatMap_append]
    have cons : mass (z :: zs) = 3 ^ z.length + mass zs := by simp [mass]
    rw [List.flatMap_cons,add,cons,List.length_cons,Nat.mul_succ,Nat.add_mul]
    apply Nat.le_trans (Nat.add_le_add p g)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    omega

/-- Maximum number of rule instances enumerated by one complete pass. -/
theorem volume_bound (a : Ty) : volume (pool a) ≤
    a.subs.length * (3 * 2 ^ (binders a).length + 4 ^ (binders a).length * (binders a).length) := by
  have h := volume_bound_aux a.subs (sublists (binders a)) (binders a).length
    (fun _ i => (mem_sublists.mp i).length_le)
  rw [sublists_length,mass_sublists] at h
  exact h

end Ticket.Boundary

/- Ticket/Nonregular.lean -/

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

/- Ticket/Boundary.lean -/

/-! Even machines that only work up to a specified number of wrappers
need at least that many states. -/
namespace Ticket.Boundary
variable {α σ : Type}

private theorem distinct_bound (k : Nat) (s : List σ) (f : Nat → σ)
    (mem : ∀ i < k, f i ∈ s)
    (inj : ∀ i j, i < k → j < k → f i = f j → i = j) : k ≤ s.length := by
  classical
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have top := mem k (Nat.lt_succ_self _)
    have h := ih (s.erase (f k)) (by
      intro i hi
      have hlt := Nat.lt_succ_of_lt hi
      have ne : f i ≠ f k := fun eq => Nat.ne_of_lt hi (inj i k hlt (Nat.lt_succ_self _) eq)
      exact (List.mem_erase_of_ne ne).mpr (mem i hlt))
      (fun i j u v => inj i j (Nat.lt_succ_of_lt u) (Nat.lt_succ_of_lt v))
    rw [List.length_erase_of_mem top] at h
    have := List.length_pos_of_mem top
    omega

namespace Counter

theorem order_three : A.order = 3 := rfl

theorem wrap_congr (o : Ty → α) (M : Machine α σ) (n : Nat) {t u : Shape α}
    (e : M.run t = M.run u) : M.run (wrap o n t) = M.run (wrap o n u) := by
  induction n with
  | zero => exact e
  | succ _ ih => simp only [wrap,Machine.run,ih]

/-- The first k diagonal tests and the mismatching pairs force k states. -/
theorem states_needed (o : Ty → α) (M : Machine α σ) (ss : List σ)
    (cover : ∀ t, M.run t ∈ ss) (k : Nat)
    (correct : ∀ i j, i < k → j < k →
      (M.final (M.run (family o (i+2) (j+2))) = true ↔ i ≤ j)) :
    k ≤ ss.length := by
  apply distinct_bound k ss (fun i => M.run (spine o (i+1))) (fun _ _ => cover _)
  intro i j u v e
  have eq (n : Nat) :
      M.run (family o n (i+2)) = M.run (family o n (j+2)) := by
    exact congrArg (fun q => M.lam (o F) (o (G ⟶ p)) (M.lam (o G) (o p) q))
      (wrap_congr o M n e)
  apply Nat.le_antisymm
  · apply (correct i j u v).mp
    rw [← eq]
    exact (correct i i u u).mpr (Nat.le_refl _)
  · apply (correct j i v u).mp
    rw [eq]
    exact (correct j j v v).mpr (Nat.le_refl _)

theorem nonregular (o : Ty → α) : ¬ Regular (Language o A) := by
  rintro ⟨σ,M,ss,cover,spec⟩
  apply Nat.not_succ_le_self ss.length
  refine states_needed o M ss cover (ss.length+1) ?_
  intro i j _ _
  rw [← spec,family_valid_iff o (by omega) (by omega)]
  omega

end Counter

theorem order_boundary (o : Ty → α) :
    (∀ a : Ty, a.order ≤ 2 → Regular (Language o a)) ∧
    (∃ a : Ty, a.order = 3 ∧ ¬ Regular (Language o a)) :=
  ⟨fun _ h => regular_low o h,Counter.A,Counter.order_three,Counter.nonregular o⟩

end Ticket.Boundary

/- Ticket/Generated.lean -/

/-! A derivation with an explicit forest. Peeling the newest position
turns precisely the applications using that position into parallel nodes.
The original children are unchanged wherever the position is absent. -/
namespace Ticket

inductive Peel (a : Ty) : F → Ctx → F → Prop where
  | leaf : Peel a (.leaf a) [] .emp
  | left {f g u l r z} : Peel a f l u → Plain g r → Merge l r z →
      Peel a (.par f g) z (.par u g)
  | right {f g v l r z} : Plain f l → Peel a g r v → Merge l r z →
      Peel a (.par f g) z (.par f v)
  | both {f g u v l r z} : Peel a f l u → Peel a g r v → Merge l r z →
      Peel a (.par f g) z (.par u v)
  | nodeR {b f g v l r z} : Plain f l → Peel a g r v → Merge l r z →
      Peel a (.node b f g) z (.par f v)
  | nodeB {b f g u v l r z} : Peel a f l u → Peel a g r v → Merge l r z →
      Peel a (.node b f g) z (.par u v)

theorem Peel.plain {a : Ty} {f g : F} {z : Ctx} (e : Peel a f z g) : Plain g z := by
  induction e with
  | leaf => exact .emp
  | left _ h d ih => exact .par ih h d
  | right h _ d ih | nodeR h _ d ih => exact .par h ih d
  | both _ _ d ih jh | nodeB _ _ d ih jh => exact .par ih jh d

inductive Generated : Bool → Ctx → Ty → Nat → F → Prop where
  | var {a} : Generated true [a] a 1 (.leaf a)
  | app {a b l r z n m f g} : Generated true l (a ⟶ b) n f → Generated false r a m g →
      RMerge l r z → Generated true z b (n+m+1) (.node b f g)
  | neu {z a n f} : Generated true z a n f → Generated false z a (n+1) f
  | lam {z a b n f g} : Generated false (a::z) b n f → Peel a f z g →
      Generated false z (a ⟶ b) (n+1) g

variable {k : Bool} {z : Ctx} {a : Ty} {n : Nat} {f g : F}

theorem Generated.normal (h : Generated k z a n f) : NF k z a n := by
  induction h with
  | var => exact .var
  | app _ _ e ih jh => exact .app ih jh e
  | neu _ ih => exact .neu ih
  | lam _ _ ih => exact .lam ih

theorem Generated.plain (h : Generated k z a n f) : Plain f z := by
  induction h with
  | var => exact .leaf
  | app _ _ e ih jh => exact .node ih jh e
  | neu _ ih => exact ih
  | lam _ d _ => exact d.plain

end Ticket

/- Ticket/Replay.lean -/

/-! Every explicit discharge supports the same replacement argument
as the existential witness used in the search. -/
namespace Ticket
variable {a : Ty} {f g : F} {z s : Ctx} {k : Bool} {n : Nat}

theorem Peel.lift (p : Peel a f z g) {w : Ctx} (r : Run g w) : Run f (a::w) := by
  induction p generalizing w with
  | leaf => cases r; exact .leaf
  | left _ _ _ ih =>
    cases r with | par u v d => exact .par (ih u) v (.left d)
  | right _ _ _ ih =>
    cases r with | par u v d => exact .par u (ih v) (.right d)
  | both _ _ _ ih jh =>
    cases r with | par u v d => exact .par (ih u) (jh v) (.both d)
  | nodeR _ _ _ ih =>
    cases r with | par u v d => exact .apply u (ih v) (.right d)
  | nodeB _ _ _ ih jh =>
    cases r with | par u v d => exact .apply (ih u) (jh v) (.both d)

theorem Peel.rem (p : Peel a f z g) (i : F.In s f) (v : F.Valid NF n f) :
    Rem NF s n f a z g := by
  have h : F.In s g ∧ F.Valid NF n g := by
    induction p with
    | leaf => exact ⟨trivial,by intro _ _ _ u; cases u⟩
    | left _ _ _ ih =>
      obtain ⟨j,d⟩ := ih i.1 (fun _ _ _ u => v (.pl u))
      exact ⟨⟨j,i.2⟩,validPar d (fun _ _ _ u => v (.pr u))⟩
    | right _ _ _ ih =>
      obtain ⟨j,d⟩ := ih i.2 (fun _ _ _ u => v (.pr u))
      exact ⟨⟨i.1,j⟩,validPar (fun _ _ _ u => v (.pl u)) d⟩
    | both _ _ _ ih jh =>
      obtain ⟨j,d⟩ := ih i.1 (fun _ _ _ u => v (.pl u))
      obtain ⟨l,e⟩ := jh i.2 (fun _ _ _ u => v (.pr u))
      exact ⟨⟨j,l⟩,validPar d e⟩
    | nodeR _ _ _ ih =>
      obtain ⟨j,d⟩ := ih i.2.2 (fun _ _ _ u => v (.nr u))
      exact ⟨⟨i.2.1,j⟩,validPar (fun _ _ _ u => v (.nl u)) d⟩
    | nodeB _ _ _ ih jh =>
      obtain ⟨j,d⟩ := ih i.2.1 (fun _ _ _ u => v (.nl u))
      obtain ⟨l,e⟩ := jh i.2.2 (fun _ _ _ u => v (.nr u))
      exact ⟨⟨j,l⟩,validPar d e⟩
  exact ⟨h.1,h.2,p.plain,p.lift⟩

theorem Generated.witness (h : Generated k z a n f) (hs : Closed s)
    (hz : z ⊆ s) (ha : a ∈ s) : Witness NF s k z a n f := by
  induction h with
  | var =>
    refine ⟨ha,(by intro _ _ _ i; cases i),.leaf,?_⟩
    intro _ r
    cases r
    exact ⟨_,Nat.le_refl _,.var⟩
  | @app a b l r z n m f g p _ e ih jh =>
    have hl := List.Subset.trans e.merge.subL.subset hz
    have ht := p.normal.target hs hl rfl
    have x := ih hl ht
    have y := jh (List.Subset.trans e.merge.subR.subset hz) (hs ht).1
    have v : F.Valid NF (n+m+1) (.node b f g) := by
      intro c u v i
      cases i with
      | nl j => exact x.valid.grow (by omega) j
      | nr j => exact y.valid.grow (by omega) j
      | here =>
        intro _ _ _ l r d
        obtain ⟨_,i,p⟩ := x.realize l
        obtain ⟨_,j,g⟩ := y.realize r
        exact ⟨_,by omega,.app p g d⟩
    refine ⟨⟨ha,x.alphabet,y.alphabet⟩,v,.node x.read y.read e,?_⟩
    intro _ rw
    cases rw with | node i u w d => exact v i u w d
  | neu _ ih =>
    have w := ih hz ha
    refine ⟨w.alphabet,w.valid.grow (by omega),w.read,?_⟩
    intro _ r
    obtain ⟨_,i,p⟩ := w.realize r
    exact ⟨_,Nat.succ_le_succ i,.neu p⟩
  | lam _ d ih =>
    obtain ⟨hx,hy⟩ := hs ha
    have w := ih (List.cons_subset.mpr ⟨hx,hz⟩) hy
    have r := d.rem w.alphabet w.valid
    refine ⟨r.alphabet,r.valid.grow (by omega),r.read,?_⟩
    intro _ t
    obtain ⟨_,i,p⟩ := w.realize (r.lift t)
    exact ⟨_,Nat.succ_le_succ i,.lam p⟩

theorem close_alphabet (z : Ctx) (a : Ty) :
    z ⊆ (close z a).subs ∧ a ∈ (close z a).subs := by
  induction z generalizing a with
  | nil => exact ⟨by simp,Ty.self_mem _⟩
  | cons x z ih =>
    obtain ⟨u,i⟩ := ih (x ⟶ a)
    have g := (close z (x ⟶ a)).closed i
    exact ⟨List.cons_subset.mpr ⟨g.1,u⟩,g.2⟩

theorem Generated.forClosure (h : Generated k z a n f) :
    Witness NF (close z a).subs k z a n f :=
  h.witness (close z a).closed (close_alphabet z a).1 (close_alphabet z a).2

end Ticket

/- Ticket/TypedSharp.lean -/

/-! The distinguishing test is a typed head applied to alternating atoms. -/
namespace Ticket.TypedSharp

def p : Ty := .atom 0
def a : Ty := .atom 1
def b : Ty := .atom 2
def c : Ty := p ⟶ p

def t (m : Nat) : Ctx := Ticket.Sharp.alt a b (m - 1)
def pairs (n : Nat) : Ctx := Ticket.Sharp.pairs a b n

def H (m : Nat) : Ty := (t m).reverse.foldr (· ⟶ ·) c

def source (m : Nat) : Ctx := pairs (m - 1) ++ t m ++ [H m] ++ pairs m
def target (m : Nat) : Ctx := pairs (m - 1) ++ [H m] ++ pairs m

def chain_tags : Ctx → Ty → Ctx
  | [], _ => []
  | x :: xs, base => base :: chain_tags xs (x ⟶ base)

def rdepth : Ty → Nat
  | .atom _ => 0
  | .arr _ b => rdepth b + 1

theorem alt_mem (n : Nat) : Ticket.Sharp.alt a b n ⊆ [a,b] := by
  exact (Ticket.Sharp.binary a b n).1

theorem pairs_mem (n : Nat) : pairs n ⊆ [a,b] := by
  exact (Ticket.Sharp.binary a b n).2

theorem depth_fold (z : Ctx) : rdepth (z.foldr (· ⟶ ·) c) = z.length + 1 := by
  induction z with
  | nil => rfl
  | cons _ _ ih => simp [rdepth,ih]

theorem H_ne (m : Nat) : H m ≠ a ∧ H m ≠ b := by
  constructor <;> intro e <;>
    have g := congrArg rdepth e <;>
    simp only [H,depth_fold,a,b,rdepth,Nat.succ_ne_zero] at g

theorem not_marker {m : Nat} {xs : Ctx} (h : xs ⊆ [a,b]) :
    ∀ q ∈ xs, q ≠ H m := by
  intro q i e
  have j := h i
  rw [e] at j
  simp [H_ne] at j

theorem sublist_append_split {u x y : Ctx} (h : u.Sublist (x ++ y)) :
    ∃ u₁ u₂, u = u₁ ++ u₂ ∧ u₁.Sublist x ∧ u₂.Sublist y := by
  induction x generalizing u with
  | nil =>
    simp only [List.nil_append] at h
    exact ⟨[], u, by simp, List.nil_sublist _, h⟩
  | cons z x ih =>
    cases h with
    | cons _ h =>
      obtain ⟨u₁,u₂,e,h₁,h₂⟩ := ih h
      exact ⟨u₁,u₂,e,.cons z h₁,h₂⟩
    | cons_cons _ h =>
      obtain ⟨u₁,u₂,e,h₁,h₂⟩ := ih h
      refine ⟨z :: u₁,u₂,?_,.cons_cons z h₁,h₂⟩
      simp [e, List.cons_append]

theorem append_insert_sublist (l ins r : Ctx) :
    (l ++ r).Sublist (l ++ ins ++ r) := by
  induction l with
  | nil => exact List.sublist_append_right ins r
  | cons z l ih =>
    exact .cons_cons z ih

theorem target_sublist_source (m : Nat) : (target m).Sublist (source m) := by
  unfold target source
  simpa only [List.append_assoc] using
    (append_insert_sublist (pairs (m - 1)) (t m) ([H m] ++ pairs m))

theorem source_ext_target {m : Nat} (hm : 1 ≤ m) : Ext m (source m) (target m) := by
  intro u hu hsub
  have hleft : pairs (m - 1) ++ t m ⊆ [a,b] := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact pairs_mem _ hz
    · exact alt_mem _ hz
  have hsource : source m =
      (pairs (m - 1) ++ t m) ++ ([H m] ++ pairs m) := by
    simp [source, List.append_assoc]
  rw [hsource] at hsub
  obtain ⟨u₀,u' , eu, hu₀, hu'⟩ := sublist_append_split hsub
  obtain ⟨u₁,u₂,eu',hu₁,hu₂⟩ := sublist_append_split hu'
  cases u₁ with
  | nil =>
    have eu₂ : u' = u₂ := by simpa using eu'
    have eu0 : u = u₀ ++ u₂ := by simpa [eu₂] using eu
    have hmem : u ⊆ [a,b] := by
      intro z hz
      rw [eu0] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hleft (hu₀.mem hz)
      · exact pairs_mem _ (hu₂.mem hz)
    have hp := Ticket.Sharp.any_binary a b m (by simpa [eu0] using hu) hmem
    have ht : (pairs m).Sublist ((pairs (m - 1) ++ [H m]) ++ pairs m) :=
      List.sublist_append_right _ _
    exact hp.trans ht
  | cons z zs =>
    have eu₁ : z :: zs = [H m] := by
      cases hu₁ with
      | cons _ h => cases h
      | cons_cons _ h => cases h; rfl
    have ez : z = H m := by simpa using congrArg List.head? eu₁
    have ezs : zs = [] := by simpa using congrArg List.tail eu₁
    subst z
    subst zs
    have eu'': u = u₀ ++ [H m] ++ u₂ := by
      simpa [eu', List.append_assoc] using eu
    have hlen₀ : u₀.length ≤ m - 1 := by
      rw [eu''] at hu
      simp only [List.length_append, List.length_cons, List.length_nil] at hu
      omega
    have hlen₂ : u₂.length ≤ m := by
      rw [eu''] at hu
      simp only [List.length_append, List.length_cons, List.length_nil] at hu
      omega
    have hmem₀ : u₀ ⊆ [a,b] := by
      intro q hq
      exact hleft (hu₀.mem hq)
    have hmem₂ : u₂ ⊆ [a,b] := by
      intro q hq
      exact pairs_mem _ (hu₂.mem hq)
    have hs₀ := Ticket.Sharp.any_binary a b (m - 1) hlen₀ hmem₀
    have hs₂ := Ticket.Sharp.any_binary a b m hlen₂ hmem₂
    have hpre : (u₀ ++ [H m]).Sublist (pairs (m - 1) ++ [H m]) :=
      hs₀.append (.refl _)
    have hall : ((u₀ ++ [H m]) ++ u₂).Sublist
        ((pairs (m - 1) ++ [H m]) ++ pairs m) := hpre.append hs₂
    simpa [eu'', List.append_assoc, target] using hall

theorem target_ext_source {m : Nat} : Ext m (target m) (source m) := by
  intro u _ h
  exact h.trans (target_sublist_source m)

theorem equal_profiles {m : Nat} (hm : 1 ≤ m) :
    Ext m (source m) (target m) ∧ Ext m (target m) (source m) :=
  ⟨source_ext_target hm, target_ext_source⟩

theorem marker_prefix {x : Ty} {u v z : Ctx}
    (hu : ∀ q ∈ u, q ≠ x) (hv : ∀ q ∈ v, q ≠ x) (hz : ∀ q ∈ z, q ≠ x)
    (h : (u ++ [x]).Sublist (v ++ [x] ++ z)) : u.Sublist v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => exact List.nil_sublist _
    | cons q u =>
      simp only [List.cons_append, List.nil_append] at h
      cases h with
      | cons _ h =>
        have hmem : x ∈ (q :: u) ++ [x] := by simp
        exact (hz x (h.mem hmem) rfl).elim
      | cons_cons _ h =>
        exact (hu x (by simp) rfl).elim
  | cons q v ih =>
    cases u with
    | nil => exact List.nil_sublist _
    | cons r u =>
      simp only [List.cons_append, List.append_assoc] at h
      cases h with
      | cons _ h =>
        have hh : ((r :: u) ++ [x]).Sublist (v ++ [x] ++ z) := by
          simpa [List.append_assoc] using h
        exact .cons q (ih (u := r :: u) hu (by
          intro y hy
          exact hv y (by simp [hy])) hh)
      | cons_cons _ h =>
        have hh : (u ++ [x]).Sublist (v ++ [x] ++ z) := by
          simpa [List.append_assoc] using h
        exact .cons_cons q (ih (u := u) (by
          intro y hy
          exact hu y (by simp [hy])) (by
            intro y hy
            exact hv y (by simp [hy])) hh)

theorem test_not_target (m : Nat) {xs : Ctx} (hs : ∀ q ∈ xs, q ≠ H m) :
    ¬ (t m ++ [H m]).Sublist (target m ++ xs) := by
  intro h
  have last : ∀ q ∈ pairs m ++ xs, q ≠ H m := by
    intro q i
    exact (List.mem_append.mp i).elim (not_marker (pairs_mem m) q) (hs q)
  have i := marker_prefix (not_marker (alt_mem (m-1))) (not_marker (pairs_mem (m-1)))
    last (by simpa only [target,List.append_assoc,t] using h)
  exact Sharp.no_alt a b _ (by decide) i

theorem reduced_test {m : Nat} (_hm : 1 ≤ m) :
    Reduced (t m ++ [H m]) := by
  have hne : a ≠ b := by
    intro e
    simp [a, b] at e
  have hr : Reduced (t m) := Ticket.Sharp.alt_reduced a b (m - 1) hne
  have hmem : ∀ q ∈ t m, q ≠ H m := not_marker (alt_mem _)
  have reduced_append : ∀ xs : Ctx, Reduced xs →
      (∀ q ∈ xs, q ≠ H m) → Reduced (xs ++ [H m]) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _
      change none ≠ some (H m) ∧ True
      constructor
      · intro e; cases e
      · trivial
    | cons q qs ih =>
      cases qs with
      | nil =>
        intro _ hmem'
        simp only [List.cons_append, List.nil_append, Reduced, List.head?_cons]
        refine ⟨?_, by simp⟩
        intro e
        exact hmem' q (by simp) (Option.some.inj e).symm
      | cons r rs =>
        intro hr hmem'
        have hq : r ≠ q := by simpa [Reduced] using hr.1
        have hrest : Reduced (r :: rs) := hr.2
        have hmemrest : ∀ z ∈ r :: rs, z ≠ H m := by
          intro z hz
          exact hmem' z (by simp [hz])
        have hi : Reduced ((r :: rs) ++ [H m]) := ih hrest hmemrest
        refine ⟨?_, hi⟩
        intro e
        apply hq
        exact Option.some.inj (by simpa using e)
  exact reduced_append (t m) hr hmem

def chain_forest : Ctx → Ty → F
  | [], base => .leaf base
  | x :: xs, base => .node base (chain_forest xs (x ⟶ base)) (.leaf x)

theorem chain_tags_length (xs : Ctx) (base : Ty) :
    (chain_tags xs base).length = xs.length := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => simp [chain_tags, ih]

theorem chain_tags_lower (xs : Ctx) (base lo q : Ty)
    (hlo : rdepth lo < rdepth base)
    (hq : q ∈ chain_tags xs base) : rdepth lo < rdepth q := by
  induction xs generalizing base lo with
  | nil => cases hq
  | cons x xs ih =>
    simp only [chain_tags, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hlo
    · have hb : rdepth base < rdepth (x ⟶ base) := by simp [rdepth]
      exact Nat.lt_trans hlo (ih (base := x ⟶ base) (lo := base) hb hq)

theorem chain_tags_nodup (xs : Ctx) (base : Ty) :
    (chain_tags xs base).Nodup := by
  induction xs generalizing base with
  | nil => simp [chain_tags]
  | cons x xs ih =>
    simp only [chain_tags, List.nodup_cons]
    refine ⟨?_, ih (base := x ⟶ base)⟩
    intro hq
    have hb : rdepth base < rdepth (x ⟶ base) := by simp [rdepth]
    have hq' := chain_tags_lower xs (x ⟶ base) base _ hb hq
    exact (Nat.ne_of_lt hq') rfl

theorem chain_tags_tags (xs : Ctx) (base : Ty) :
    Tags (chain_tags xs base) (chain_forest xs base) := by
  induction xs generalizing base with
  | nil =>
    intro _ _ _ h
    cases h
  | cons x xs ih =>
    intro c u v h
    cases h with
    | here => simp [chain_tags]
    | nl h => exact List.mem_cons_of_mem _ (ih (x ⟶ base) h)
    | nr h => cases h

theorem chain_run_squeeze (xs : Ctx) (base : Ty)
    (nd : (chain_tags xs base).Nodup) {u : Ctx}
    (h : Run (chain_forest xs base) u) :
    Squeeze (xs ++ [xs.reverse.foldr (· ⟶ ·) base]) u := by
  induction xs generalizing base u with
  | nil =>
    cases h
    exact .refl _
  | cons x xs ih =>
    have nd' : (chain_tags xs (x ⟶ base)).Nodup := by
      exact (List.nodup_cons.mp nd).2
    cases h with
    | node under l r rm =>
      cases under with
      | nl j =>
        have hj : base ∈ chain_tags xs (x ⟶ base) :=
          chain_tags_tags xs (x ⟶ base) j
        exact ((List.nodup_cons.mp nd).1 hj).elim
      | nr j => cases j
      | here =>
        cases r
        cases rm with
        | right d =>
          rw [← d.nilR]
          apply Squeeze.keep
          simpa [List.reverse_cons, List.foldr, List.append_assoc] using
            (ih (x ⟶ base) nd' l)
        | both d =>
          rw [← d.nilR]
          apply Squeeze.share
          simpa [List.reverse_cons, List.foldr, List.append_assoc] using
            (ih (x ⟶ base) nd' l)

theorem chain_run_rigid {m : Nat} (hm : 1 ≤ m) {u : Ctx}
    (h : Run (chain_forest (t m) c) u) :
    u = t m ++ [H m] := by
  exact (Reduced.rigid (reduced_test hm)
    (chain_run_squeeze (t m) c (chain_tags_nodup _ _ ) h)).symm

theorem chain_generated (xs : Ctx) (base : Ty) :
    ∃ n, Generated true (xs ++ [xs.reverse.foldr (· ⟶ ·) base]) base n
      (chain_forest xs base) := by
  induction xs generalizing base with
  | nil => exact ⟨1, .var⟩
  | cons x xs ih =>
    obtain ⟨n, h⟩ := ih (base := x ⟶ base)
    refine ⟨n + 2 + 1, ?_⟩
    simpa [chain_forest, List.reverse_cons, List.foldr, List.append_assoc] using
      (Generated.app h (.neu .var) (.right (Merge.empty _)))

theorem typed_chain (hm : 1 ≤ m) :
    ∃ (ts : Ctx) (f : F) (n : Nat),
      ts.Nodup ∧ ts.length = m ∧ c ∈ ts ∧ Tags ts f ∧
      Generated true (t m ++ [H m]) c n f ∧
      (∀ u, Run f u → u = t m ++ [H m]) := by
  let ts := chain_tags (t m) c
  let f := chain_forest (t m) c
  obtain ⟨n, hn⟩ := chain_generated (t m) c
  refine ⟨ts, f, n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact chain_tags_nodup _ _
  · have htlen : (t m).length = m := by
      simp only [t, Ticket.Sharp.alt_length]
      omega
    simp [ts, chain_tags_length, htlen]
  · have h : (t m).length = m := by
      simp only [t,Sharp.alt_length]
      omega
    unfold ts
    cases e : t m with
    | nil => rw [e] at h; simp at h; omega
    | cons => simp [chain_tags]
  · exact chain_tags_tags _ _
  · simpa [f, H]
      using hn
  · intro u hu
    exact chain_run_rigid hm hu

end Ticket.TypedSharp

/- Ticket/TypedWitness.lean -/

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

/- Ticket/Inhabitants.lean -/

/-! Variable occurrences carry de Bruijn levels. At depth d the next binder
gets level d. Closed terms therefore identify alpha-renamings. The erasure
forgets inferred types and mode changes but keeps each occurrence. -/
namespace Ticket.Boundary

inductive Term where
  | var (i : Nat)
  | app (t u : Term)
  | lam (t : Term)
  deriving DecidableEq, Repr

def Term.size : Term → Nat
  | .var _ => 1
  | .app t u => t.size + u.size + 1
  | .lam t => t.size + 1

abbrev Scope := List (Nat × Ty)

def types (s : Scope) := s.map Prod.snd

/-- Every position goes left, right, or to both with identical level and type. -/
inductive Split : Scope → Scope → Scope → Prop where
  | nil : Split [] [] []
  | left {x l r z} : Split l r z → Split (x::l) r (x::z)
  | right {x l r z} : Split l r z → Split l (x::r) (x::z)
  | both {x l r z} : Split l r z → Split (x::l) (x::r) (x::z)

inductive Ordered : Scope → Scope → Scope → Prop where
  | nil : Ordered [] [] []
  | right {x l r z} : Split l r z → Ordered l (x::r) (x::z)
  | both {x l r z} : Split l r z → Ordered (x::l) (x::r) (x::z)

variable {l r z : Scope} {q s w : Ctx}

theorem Split.project (e : Split l r z) : Merge (types l) (types r) (types z) := by
  induction e with
  | nil => exact .nil
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | both _ ih => exact .both ih

theorem Ordered.project (e : Ordered l r z) : RMerge (types l) (types r) (types z) := by
  cases e with
  | nil => exact .nil
  | right h => exact .right h.project
  | both h => exact .both h.project

theorem split_exists (e : Merge q s w) (h : types z = w) :
    ∃ l r, Split l r z ∧ types l = q ∧ types r = s := by
  induction e generalizing z with
  | nil =>
    cases z with
    | nil => exact ⟨_,_,.nil,rfl,rfl⟩
    | cons => contradiction
  | left _ ih | right _ ih | both _ ih =>
    cases z with
    | nil => contradiction
    | cons x z =>
      obtain ⟨rfl,hz⟩ := List.cons.inj h
      obtain ⟨l,r,i,rfl,rfl⟩ := ih hz
      first
      | exact ⟨_,_,.left i,rfl,rfl⟩
      | exact ⟨_,_,.right i,rfl,rfl⟩
      | exact ⟨_,_,.both i,rfl,rfl⟩

theorem ordered_exists (e : RMerge q s w) (h : types z = w) :
    ∃ l r, Ordered l r z ∧ types l = q ∧ types r = s := by
  cases e with
  | nil =>
    cases z with
    | nil => exact ⟨_,_,.nil,rfl,rfl⟩
    | cons => contradiction
  | right e | both e =>
    cases z with
    | nil => contradiction
    | cons x z =>
      obtain ⟨rfl,hz⟩ := List.cons.inj h
      obtain ⟨l,r,i,rfl,rfl⟩ := split_exists e hz
      first
      | exact ⟨_,_,.right i,rfl,rfl⟩
      | exact ⟨_,_,.both i,rfl,rfl⟩

inductive Has : Nat → Term → Bool → Scope → Ty → Prop where
  | var {d i a} : Has d (.var i) true [(i,a)] a
  | app {d t u l r z a b} : Has d t true l (a ⟶ b) → Has d u false r a →
      Ordered l r z → Has d (.app t u) true z b
  | neu {d t z a} : Has d t true z a → Has d t false z a
  | lam {d t z a b} : Has (d+1) t false ((d,a)::z) b → Has d (.lam t) false z (a ⟶ b)

def Inhabitant (a : Ty) (t : Term) := Has 0 t false [] a

variable {d n : Nat} {k : Bool} {a : Ty} {t : Term}

theorem Has.normal (p : Has d t k z a) :
    ∃ n, NF k (types z) a n ∧ t.size ≤ n ∧ n + (if k then 1 else 0) ≤ 2*t.size := by
  induction p with
  | var => exact ⟨_,.var,Nat.le_refl _,Nat.le_refl _⟩
  | app _ _ e ih jh =>
    obtain ⟨_,u,i,j⟩ := ih
    obtain ⟨_,v,k,l⟩ := jh
    simp only [Term.size,ite_true,Bool.false_eq_true,ite_false] at *
    exact ⟨_,.app u v e.project,by omega,by omega⟩
  | neu _ ih =>
    obtain ⟨_,u,i,j⟩ := ih
    exact ⟨_,.neu u,by omega,by simpa using j⟩
  | lam _ ih =>
    obtain ⟨_,u,i,j⟩ := ih
    simp only [Term.size,Bool.false_eq_true,ite_false] at *
    exact ⟨_,.lam u,by omega,by omega⟩

theorem assign (p : NF k w a n) (h : types z = w) (d : Nat) :
    ∃ t, Has d t k z a ∧ n + (if k then 1 else 0) ≤ 2*t.size := by
  induction p generalizing d z with
  | var =>
    cases z with
    | nil => contradiction
    | cons x z =>
      obtain ⟨rfl,j⟩ := List.cons.inj h
      cases z with
      | nil => exact ⟨_,.var,Nat.le_refl _⟩
      | cons => contradiction
  | app _ _ e ih jh =>
    obtain ⟨_,_,i,j,k⟩ := ordered_exists e h
    obtain ⟨_,f,g⟩ := ih j d
    obtain ⟨_,p,q⟩ := jh k d
    refine ⟨_,.app f p i,?_⟩
    simp only [Term.size,ite_true,Bool.false_eq_true,ite_false] at *
    omega
  | neu _ ih =>
    obtain ⟨_,g,i⟩ := ih h d
    exact ⟨_,.neu g,by simpa using i⟩
  | @lam _ x _ _ _ ih =>
    obtain ⟨_,g,i⟩ := ih (z := (d,x)::z) (congrArg (List.cons x) h) (d+1)
    exact ⟨_,.lam g,by simp [Term.size] at *; omega⟩

theorem inhabitant_iff (a : Ty) : (∃ t, Inhabitant a t) ↔ Prov a := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨_,p,_⟩ := Has.normal h
    exact p.sound
  · intro h
    obtain ⟨_,p⟩ := h.normal
    obtain ⟨t,g,_⟩ := assign p (z := []) rfl 0
    exact ⟨t,g⟩

theorem Ordered.subsets (e : Ordered l r z) : l ⊆ z ∧ r ⊆ z := by
  have h : Split l r z := by
    cases e with
    | nil => exact .nil
    | right j => exact .right j
    | both j => exact .both j
  clear e
  induction h with
  | nil => exact ⟨List.Subset.refl _,List.Subset.refl _⟩
  | left _ ih => exact ⟨List.cons_subset_cons _ ih.1,List.subset_cons_of_subset _ ih.2⟩
  | right _ ih => exact ⟨List.subset_cons_of_subset _ ih.1,List.cons_subset_cons _ ih.2⟩
  | both _ ih => exact ⟨List.cons_subset_cons _ ih.1,List.cons_subset_cons _ ih.2⟩

def terms : Nat → Nat → List Term
  | 0, _ => []
  | n+1, d =>
    (List.range d).map Term.var ++
    (terms n (d+1)).map Term.lam ++
    (terms n d).flatMap (fun u => (terms n d).map (Term.app u))

theorem Has.mem (p : Has d t k z a) (h : ∀ x ∈ z, x.1 < d) (b : t.size ≤ n) :
    t ∈ terms n d := by
  induction p generalizing n with
  | var =>
    cases n with
    | zero => simp [Term.size] at b
    | succ n =>
      apply List.mem_append.mpr ∘ Or.inl ∘ List.mem_append.mpr ∘ Or.inl
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr (h _ List.mem_cons_self),rfl⟩
  | neu _ ih => exact ih h b
  | lam _ ih =>
    rw [Term.size] at b
    cases n with
    | zero => omega
    | succ n =>
      rw [terms]
      refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨_,ih ?_ (Nat.le_of_succ_le_succ b),rfl⟩))))
      intro x i
      rcases List.mem_cons.mp i with rfl|j
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h _ j)
  | app _ _ e ih jh =>
    rw [Term.size] at b
    cases n with
    | zero => omega
    | succ n =>
      rw [terms]
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨_,ih (fun _ i => h _ (e.subsets.1 i)) (by omega),
          List.mem_map.mpr ⟨_,jh (fun _ i => h _ (e.subsets.2 i)) (by omega),rfl⟩⟩))

theorem finite_inhabitants (a : Ty) : Listed (Inhabitant a) ↔ Bounded a := by
  constructor
  · rintro ⟨ts,h⟩
    obtain ⟨m,i⟩ := list_bound ts Term.size
    refine ⟨2*m,?_⟩
    intro n p
    obtain ⟨t,g,l⟩ := assign p (z := []) rfl 0
    have j := i t (h t g)
    omega
  · rintro ⟨m,h⟩
    refine ⟨terms m 0,?_⟩
    intro t g
    obtain ⟨n,p,i,_⟩ := Has.normal g
    exact Has.mem g (by simp) (Nat.le_trans i (h n p))

theorem projection_finite {α : Type} (o : Ty → α) (a : Ty) :
    Listed (Inhabitant a) ↔ Listed (Language o a) :=
  (finite_inhabitants a).trans (listed_iff o a).symm

theorem classify_inhabitants (a : Ty) (low : a.order ≤ 2) :
    ((answers a).1 = true ↔ ∃ t, Inhabitant a t) ∧
    ((answers a).2 = true ↔ ¬ Listed (Inhabitant a)) := by
  rw [inhabitant_iff,projection_finite id]
  exact answers_iff id low

end Ticket.Boundary

/- Ticket/Outer.lean -/

/-! A bounded certificate may assume that the outer abstractions are present.
Adding missing arguments in this way does not require an eta rule in Prov. -/
namespace Ticket.Boundary

def result : Ty → Ty
  | .atom i => .atom i
  | .arr _ b => result b

theorem result_atomic (x : Ty) : (result x).order = 0 := by
  induction x with
  | atom => rfl
  | arr _ _ _ ih => exact ih

variable {α : Type} {o : Ty → α} {z : Ctx} {a b : Ty} {t : Shape α}

theorem open_one (h : Builds o t false z (a ⟶ b)) :
    ∃ u, Builds o u false (a::z) b ∧
      t.height ≤ u.height+1 ∧ u.height+1 ≤ t.height+3 := by
  cases h with
  | lam h => exact ⟨_,h,by simp [Shape.height],by rw [Shape.height]; omega⟩
  | @neu _ _ s h =>
    have pos := s.positive
    refine ⟨_,.neu (.app h (.neu .var) (.right (Merge.empty z))),?_,?_⟩
    · simp only [Shape.height]; omega
    · simp only [Shape.height]; omega

theorem open_outer (h : Builds o t false z a) :
    ∃ u, Builds o u false (binders a ++ z) (result a) ∧
      t.height ≤ u.height + (binders a).length ∧
      u.height + (binders a).length ≤ t.height + 3 * (binders a).length := by
  induction a generalizing z t with
  | atom => exact ⟨_,h,Nat.le_refl _,Nat.le_refl _⟩
  | arr a b _ ih =>
    obtain ⟨u,g,i,j⟩ := open_one h
    obtain ⟨v,f,k,l⟩ := ih g
    simp only [binders,result,List.append_assoc,List.singleton_append,List.length_append,
      List.length_singleton]
    exact ⟨_,f,by omega,by omega⟩

theorem close_outer (h : Builds o t false (binders a ++ z) (result a)) :
    ∃ u, Builds o u false z a ∧ u.height = t.height + (binders a).length := by
  induction a generalizing z with
  | atom => exact ⟨_,h,rfl⟩
  | arr x y _ ih =>
    simp only [binders,result,List.append_assoc,List.singleton_append] at h
    obtain ⟨u,g,i⟩ := ih h
    exact ⟨_,.lam g,by simp [Shape.height,i,binders,Nat.add_assoc]⟩

def Body (o : Ty → α) (a : Ty) (lo : Nat) : Prop :=
  ∃ t, Builds o t false (binders a) (result a) ∧
    lo < t.height + (binders a).length ∧
    t.height + (binders a).length ≤ 2 * heightLimit a + 3 * (binders a).length

theorem open_bound (o : Ty → α) {lo : Nat} (e : lo ≤ heightLimit a)
    (p : window (heightLimit a + lo) (goalOf a) lo = true) : Body o a lo := by
  obtain ⟨t,h,i,j⟩ := window_sound o p
  change Builds o t false [] a at h
  obtain ⟨u,g,k,l⟩ := open_outer h
  rw [List.append_nil] at g
  exact ⟨_,g,by omega,by omega⟩

theorem close_bound {lo : Nat} (h : Body o a lo) :
    ∃ t, Language o a t ∧ lo < t.height := by
  obtain ⟨t,g,i,_⟩ := h
  obtain ⟨u,p,j⟩ := close_outer (a := a) (z := []) (by simpa using g)
  exact ⟨_,p,by omega⟩

theorem body_iff (o : Ty → α) (low : a.order ≤ 2) :
    (Body o a 0 ↔ Prov a) ∧ (Body o a (heightLimit a) ↔ ¬ Listed (Language o a)) := by
  constructor
  · constructor
    · intro h
      obtain ⟨_,p,_⟩ := close_bound h
      exact (language_iff o _).mp ⟨_,p⟩
    · intro p
      exact open_bound o (Nat.zero_le _) ((inhabitedLow_iff low).mpr p)
  · constructor
    · intro h f
      obtain ⟨t,p,i⟩ := close_bound h
      exact Nat.not_lt_of_ge ((listed_height o low).mp f t p) i
    · intro p
      exact open_bound o (Nat.le_refl _) ((infiniteLow_iff o low).mpr p)

end Ticket.Boundary

/- Ticket/Positions.lean -/

/-! In an atomic body at order two, no inner binder can occur.
A sibling may use any subset of the outer positions. Its newest position
suffices to test the order constraint at the parent. -/
namespace Ticket.Boundary

variable {l r u z : Scope} {a b : Ty} {k : Bool} {t : Term} {d : Nat}
  {x y : Nat × Ty}

def Descending (z : Scope) := z.Pairwise (fun a b => a.1 > b.1)

theorem Split.members (h : Split l r u) (p : Nat × Ty) : p ∈ u ↔ p ∈ l ∨ p ∈ r := by
  induction h with
  | nil => simp
  | left _ ih | right _ ih | both _ ih => simp only [List.mem_cons,ih]; grind

theorem join_positions (i : l.Sublist z) (j : r.Sublist z) :
    ∃ u, u.Sublist z ∧ Split l r u := by
  induction z generalizing l r with
  | nil => cases i; cases j; exact ⟨_,.slnil,.nil⟩
  | cons p z ih =>
    cases i with
    | cons _ i =>
      cases j with
      | cons _ j =>
        obtain ⟨_,g,h⟩ := ih i j
        exact ⟨_,g.cons _,h⟩
      | cons_cons _ j =>
        obtain ⟨_,g,h⟩ := ih i j
        exact ⟨_,g.cons_cons _,.right h⟩
    | cons_cons _ i =>
      cases j with
      | cons _ j =>
        obtain ⟨_,g,h⟩ := ih i j
        exact ⟨_,g.cons_cons _,.left h⟩
      | cons_cons _ j =>
        obtain ⟨_,g,h⟩ := ih i j
        exact ⟨_,g.cons_cons _,.both h⟩

theorem Ordered.members (h : Ordered l r u) (p : Nat × Ty) : p ∈ u ↔ p ∈ l ∨ p ∈ r := by
  apply Split.members
  cases h with
  | nil => exact .nil
  | right e => exact .right e
  | both e => exact .both e

theorem Ordered.newest (h : Ordered l (y::r) u) : u.head? = some y := by
  cases h <;> rfl

theorem newest_iff (dec : Descending z) (i : (x::l).Sublist z) (j : (y::r).Sublist z) :
    x.1 ≤ y.1 ↔ ∃ u, u.Sublist z ∧ Ordered (x::l) (y::r) u := by
  constructor
  · intro le
    obtain ⟨u,s,h⟩ := join_positions i j
    have d := List.Pairwise.sublist s dec
    refine ⟨_,s,?_⟩
    cases h with
    | both e => exact .both e
    | right e => exact .right e
    | left e =>
      have g := (e.members y).mpr (.inr List.mem_cons_self)
      exact False.elim (Nat.not_lt_of_ge le ((List.pairwise_cons.mp d).1 _ g))
  · rintro ⟨_,s,h⟩
    have d := List.Pairwise.sublist s dec
    cases h with
    | both => exact Nat.le_refl _
    | right e =>
      have g := (e.members x).mpr (.inl List.mem_cons_self)
      exact Nat.le_of_lt ((List.pairwise_cons.mp d).1 _ g)

def Term.binderFree : Term → Prop
  | .var _ => True
  | .lam _ => False
  | .app t u => t.binderFree ∧ u.binderFree

theorem Has.binderFree (p : Has d t k z a) (h : ∀ i ∈ z, i.2.order ≤ 1)
    (g : k = true ∨ a.order = 0) : t.binderFree ∧ z ≠ [] := by
  induction p with
  | var => exact ⟨trivial,by simp⟩
  | neu _ ih => exact ih h (.inl rfl)
  | lam => simp [Ty.order] at g
  | app f _ e ih jh =>
    have left := fun i m => h i (e.subsets.1 m)
    have right := fun i m => h i (e.subsets.2 m)
    obtain ⟨_,i,j⟩ := f.normal
    obtain ⟨_,m,s⟩ := i.head rfl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
    have low := Nat.le_trans (spine_order s) (left v hv)
    rw [Ty.order] at low
    refine ⟨⟨(ih left (.inl rfl)).1,(jh right (.inr (by omega))).1⟩,?_⟩
    have mem := e.subsets.1 hv
    intro emp
    rw [emp] at mem
    exact List.not_mem_nil mem

theorem Split.sublists (e : Split l r u) : l.Sublist u ∧ r.Sublist u := by
  induction e with
  | nil => exact ⟨.slnil,.slnil⟩
  | left _ ih => exact ⟨ih.1.cons_cons _,ih.2.cons _⟩
  | right _ ih => exact ⟨ih.1.cons _,ih.2.cons_cons _⟩
  | both _ ih => exact ⟨ih.1.cons_cons _,ih.2.cons_cons _⟩

theorem Ordered.sublists (e : Ordered l r u) : l.Sublist u ∧ r.Sublist u := by
  cases e with
  | nil => exact ⟨.slnil,.slnil⟩
  | right h => exact (Split.right h).sublists
  | both h => exact (Split.both h).sublists

/-- Starting at a closed goal, follow any sequence of premises. -/
inductive Reach : Nat → Scope → Prop where
  | root : Reach 0 []
  | lam {d : Nat} {u : Scope} {a : Ty} : Reach d u → Reach (d+1) ((d,a)::u)
  | left {d : Nat} {u l r : Scope} : Reach d u → Ordered l r u → Reach d l
  | right {d : Nat} {u l r : Scope} : Reach d u → Ordered l r u → Reach d r

theorem Reach.valid (h : Reach d z) : Descending z ∧ ∀ p ∈ z, p.1 < d := by
  induction h with
  | root => simp [Descending]
  | lam _ ih =>
    refine ⟨List.pairwise_cons.mpr ⟨ih.2,ih.1⟩,?_⟩
    intro p i
    rcases List.mem_cons.mp i with rfl | i
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih.2 p i)
  | left _ e ih =>
    exact ⟨List.Pairwise.sublist e.sublists.1 ih.1,fun p i => ih.2 p (e.subsets.1 i)⟩
  | right _ e ih =>
    exact ⟨List.Pairwise.sublist e.sublists.2 ih.1,fun p i => ih.2 p (e.subsets.2 i)⟩

/-- Combine any two witnesses from the same outer scope. All of their
positions survive and the newest one is determined by the right child. -/
theorem plug {v : Term} (dec : Descending z)
    (i : (x::l).Sublist z) (j : (y::r).Sublist z) (le : x.1 ≤ y.1)
    (f : Has d t true (x::l) (a ⟶ b)) (g : Has d v false (y::r) a) :
    ∃ u, u.Sublist z ∧ u.head? = some y ∧ Has d (.app t v) true u b ∧
      ∀ p, p ∈ u ↔ p ∈ x::l ∨ p ∈ y::r := by
  obtain ⟨u,h,e⟩ := (newest_iff dec i j).mp le
  exact ⟨u,h,e.newest,.app f g e,e.members⟩

end Ticket.Boundary

/- Ticket/Use.lean -/

/-! In a binder-free body every variable occurrence is a position in the
outer list. Keep every occurrence, including repetitions. -/
namespace Ticket.Body
variable {ι : Type} [DecidableEq ι]

def Fits (env l r : List ι) : Prop :=
  ∀ x ∈ l, ∃ y ∈ r, env.idxOf y ≤ env.idxOf x

inductive Use (env : List ι) (ty : ι → Ty) : Ty → List ι → Prop where
  | var {x} : x ∈ env → Use env ty (ty x) [x]
  | app {a b l r} : Use env ty (a ⟶ b) l → Use env ty a r → Fits env l r →
      Use env ty b (l ++ r)

def Covers (env : List ι) (ty : ι → Ty) (a : Ty) :=
  ∃ w, Use env ty a w ∧ env ⊆ w

end Ticket.Body

/- Ticket/UseBridge.lean -/

/-! Bridge the occurrence-sensitive atomic-body formulation to closed
implicational provability.  The numbered scope remembers which occurrence of
an equal-typed variable is being used. -/
namespace Ticket.Body

open Ticket.Boundary

variable {ι : Type} [DecidableEq ι]

def mark (env : List ι) (ty : ι → Ty) (x : ι) : Nat × Ty :=
  (env.length - env.idxOf x, ty x)

def full (env : List ι) (ty : ι → Ty) : Scope :=
  env.map (mark env ty)

def marks (env : List ι) (ty : ι → Ty) (w : List ι) : Scope :=
  w.map (mark env ty)

def support (env : List ι) (ty : ι → Ty) (w : List ι) : Scope :=
  (full env ty).filter (fun q => decide (q ∈ marks env ty w))

theorem beq_false_of_ne {x y : ι} (hxy : x ≠ y) : (x == y) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hxy (beq_iff_eq.mp h)

theorem mark_mem_full {env : List ι} {ty : ι → Ty} {x : ι}
    (hx : x ∈ env) : mark env ty x ∈ full env ty := by
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

theorem mark_idx_le {env : List ι} {ty : ι → Ty} {x y : ι}
    (_hx : x ∈ env) (_hy : y ∈ env)
    (h : env.idxOf y ≤ env.idxOf x) :
    (mark env ty x).1 ≤ (mark env ty y).1 := by
  exact Nat.sub_le_sub_left h _

theorem mark_idx_of_level {env : List ι} {ty : ι → Ty} {x y : ι}
    (hx : x ∈ env) (hy : y ∈ env)
    (h : (mark env ty x).1 ≤ (mark env ty y).1) :
    env.idxOf y ≤ env.idxOf x := by
  have hx' := List.idxOf_lt_length_of_mem hx
  have hy' := List.idxOf_lt_length_of_mem hy
  dsimp [mark] at h
  omega

theorem mark_cons_of_ne {env : List ι} {ty : ι → Ty} {x y : ι}
    (hxy : x ≠ y) :
    mark (x :: env) ty y = mark env ty y := by
  simp [mark, List.idxOf_cons, beq_false_of_ne hxy]

theorem map_mark_cons {env : List ι} {ty : ι → Ty} {x : ι}
    (nd : (x :: env).Nodup) :
    List.map (mark (x :: env) ty) env = List.map (mark env ty) env := by
  apply List.map_congr_left
  intro y hy
  apply mark_cons_of_ne
  intro e
  subst y
  exact (List.nodup_cons.mp nd).1 hy

theorem full_desc {env : List ι} {ty : ι → Ty} (nd : env.Nodup) :
    Descending (full env ty) := by
  induction env with
  | nil => simp [full, Descending]
  | cons x env ih =>
      have nd' : env.Nodup := nd.tail
      rw [full, List.map]
      apply List.pairwise_cons.mpr
      constructor
      · intro q hq
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
        have hxy : x ≠ y := by
          intro e
          subst y
          exact (List.nodup_cons.mp nd).1 hy
        have hy' := List.idxOf_lt_length_of_mem hy
        simp [mark, List.idxOf_cons, beq_false_of_ne hxy]
        omega
      · rw [map_mark_cons nd]
        exact ih nd'

theorem descending_nodup {z : Scope} (h : Descending z) : z.Nodup := by
  induction z with
  | nil => simp
  | cons q z ih =>
      apply List.nodup_cons.mpr
      constructor
      · intro hq
        exact Nat.lt_irrefl _ ((List.pairwise_cons.mp h).1 _ hq)
      · exact ih (List.pairwise_cons.mp h).2

theorem full_nodup {env : List ι} {ty : ι → Ty} (nd : env.Nodup) :
    (full env ty).Nodup := descending_nodup (full_desc nd)

theorem filter_eq_nil_of_not_mem {α : Type} [DecidableEq α]
    {xs : List α} {a : α} (h : a ∉ xs) :
    xs.filter (fun q => decide (q = a)) = [] := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      have hb : b ≠ a := by
        intro e
        exact h (by simp [e])
      have htail : a ∉ xs := by
        intro ha
        exact h (by simp [ha])
      rw [List.filter_cons_of_neg]
      · exact ih htail
      · simp only [decide_eq_true_eq]
        exact hb

theorem filter_eq_singleton_of_nodup {α : Type} [DecidableEq α]
    {xs : List α} {a : α} (nd : xs.Nodup) (ha : a ∈ xs) :
    xs.filter (fun q => decide (q = a)) = [a] := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
      by_cases e : b = a
      · subst b
        rw [List.filter_cons_of_pos]
        · simp only [List.cons.injEq, true_and]
          exact filter_eq_nil_of_not_mem (List.nodup_cons.mp nd).1
        · simp only [decide_eq_true_eq]
      · have htail : a ∈ xs := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact False.elim (e rfl)
          · exact h
        have ndtail := (List.nodup_cons.mp nd).2
        rw [List.filter_cons_of_neg]
        · exact ih ndtail htail
        · simp only [decide_eq_true_eq]
          exact e

theorem support_mem {env : List ι} {ty : ι → Ty} {w : List ι} {q : Nat × Ty} :
    q ∈ support env ty w ↔ q ∈ full env ty ∧ q ∈ marks env ty w := by
  simp [support, decide_eq_true_eq]

theorem support_sublist_full {env : List ι} {ty : ι → Ty} {w : List ι} :
    (support env ty w).Sublist (full env ty) := by
  exact List.filter_sublist

theorem support_desc {env : List ι} {ty : ι → Ty} {w : List ι}
    (nd : env.Nodup) : Descending (support env ty w) := by
  exact List.Pairwise.filter _ (full_desc nd)

theorem filter_mono_sublist {α : Type} {p q : α → Bool} {xs : List α}
    (h : ∀ x, p x = true → q x = true) :
    (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
      by_cases hp : p x = true
      · have hq : q x = true := h x hp
        simpa [List.filter, hp, hq] using (List.Sublist.cons_cons x ih)
      · by_cases hq : q x = true
        · simpa [List.filter, hp, hq] using (List.Sublist.cons x ih)
        · simpa [List.filter, hp, hq] using ih

theorem support_sublist_of_subset {env : List ι} {ty : ι → Ty}
    {w v : List ι} (h : w ⊆ v) :
    (support env ty w).Sublist (support env ty v) := by
  unfold support
  apply filter_mono_sublist
  intro q hq
  simp only [decide_eq_true_eq] at hq ⊢
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact List.mem_map.mpr ⟨x, h hx, rfl⟩

theorem support_eq_full_of_subset {env : List ι} {ty : ι → Ty}
    {w : List ι} (h : env ⊆ w) : support env ty w = full env ty := by
  apply List.filter_eq_self.mpr
  intro q hq
  simp only [decide_eq_true_eq]
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact List.mem_map.mpr ⟨x, h hx, rfl⟩

theorem types_full {env : List ι} {ty : ι → Ty} :
    types (full env ty) = env.map ty := by
  simp [full, types, mark]

theorem support_singleton {env : List ι} {ty : ι → Ty} {x : ι}
    (nd : env.Nodup) (hx : x ∈ env) :
    support env ty [x] = [mark env ty x] := by
  unfold support marks
  simp only [List.map, List.mem_singleton]
  exact filter_eq_singleton_of_nodup (full_nodup nd) (mark_mem_full hx)

theorem Use.nonempty {env : List ι} {ty : ι → Ty} {a : Ty} {w : List ι}
    (h : Use env ty a w) : w ≠ [] := by
  induction h with
  | var => simp
  | app _ _ _ ih jh => simp [ih, jh]

theorem Use.env_mem {env : List ι} {ty : ι → Ty} {a : Ty} {w : List ι}
    (h : Use env ty a w) : ∀ x ∈ w, x ∈ env := by
  induction h with
  | var hx =>
      intro y hy
      simp only [List.mem_singleton] at hy
      subst y
      exact hx
  | app _ _ _ ih jh =>
      intro x hx
      simp only [List.mem_append] at hx
      cases hx with
      | inl hx => exact ih x hx
      | inr hx => exact jh x hx

theorem Use.support_nonempty {env : List ι} {ty : ι → Ty} {a : Ty} {w : List ι}
    (h : Use env ty a w) : support env ty w ≠ [] := by
  obtain ⟨x, hx, rfl⟩ := List.exists_cons_of_ne_nil h.nonempty
  have hxenv : x ∈ env := h.env_mem x (by simp)
  apply List.ne_nil_of_mem
  apply support_mem.mpr
  constructor
  · exact mark_mem_full hxenv
  · exact List.mem_map.mpr ⟨x, by simp, rfl⟩

theorem descending_head_le {q : Nat × Ty} {z : Scope}
    (h : Descending (q :: z)) {p : Nat × Ty} (hp : p ∈ q :: z) :
    p.1 ≤ q.1 := by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_cons.mp h).1 _ hp)

theorem support_level_le_head_right {env : List ι} {ty : ι → Ty}
    {l r : List ι} {q qr : Nat × Ty} {zr : Scope}
    (fit : Fits env l r)
    (nd : env.Nodup)
    (hl : ∀ x ∈ l, x ∈ env) (hr : ∀ x ∈ r, x ∈ env)
    (hqr : qr :: zr = support env ty r)
    (hq : q ∈ support env ty l) : q.1 ≤ qr.1 := by
  obtain ⟨x, hxl, hqx⟩ := List.mem_map.mp (support_mem.mp hq).2
  obtain ⟨y, hyr, hxy⟩ := fit x hxl
  have hxenv := hl x hxl
  have hyenv := hr y hyr
  have hqy : mark env ty y ∈ support env ty r := support_mem.mpr ⟨
    mark_mem_full hyenv, List.mem_map.mpr ⟨y, hyr, rfl⟩⟩
  have hqle : q.1 ≤ (mark env ty y).1 := by
    rw [← hqx]
    exact mark_idx_le hxenv hyenv hxy
  have hdesc : Descending (qr :: zr) := by
    rw [hqr]
    exact support_desc nd
  have hmem : mark env ty y ∈ qr :: zr := by
    rw [hqr]
    exact hqy
  have hhead : (mark env ty y).1 ≤ qr.1 := descending_head_le hdesc hmem
  exact Nat.le_trans hqle hhead

theorem sublist_cons_of_mem {α : Type} [DecidableEq α]
    {a : α} {z u : List α} (nd : (a :: z).Nodup)
    (hsub : u.Sublist (a :: z)) (ha : a ∈ u) :
    ∃ v, u = a :: v ∧ v.Sublist z := by
  cases hsub with
  | cons b h =>
      have hnot : a ∉ z := (List.nodup_cons.mp nd).1
      exact False.elim (hnot (h.subset ha))
  | cons_cons b h => exact ⟨_, rfl, h⟩

theorem sublist_eq_of_subset {α : Type} [DecidableEq α]
    {z u : List α} (nd : z.Nodup) (hsub : u.Sublist z) (hmem : z ⊆ u) :
    u = z := by
  induction z generalizing u with
  | nil =>
      cases hsub
      rfl
  | cons a z ih =>
      obtain ⟨v, rfl, hv⟩ := sublist_cons_of_mem nd hsub
        (hmem List.mem_cons_self)
      have hz : z.Nodup := (List.nodup_cons.mp nd).2
      have hztail : z ⊆ v := by
        intro x hx
        have hxu := hmem (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hxu with rfl | hxu
        · exact False.elim ((List.nodup_cons.mp nd).1 hx)
        · exact hxu
      have heq := ih hz hv hztail
      simp [heq]

theorem support_union_mem {env : List ι} {ty : ι → Ty}
    {l r : List ι} {q : Nat × Ty}
    (hq : q ∈ support env ty (l ++ r)) :
    q ∈ support env ty l ∨ q ∈ support env ty r := by
  have hfull := (support_mem.mp hq).1
  obtain ⟨x, hx, hqx⟩ := List.mem_map.mp (support_mem.mp hq).2
  rcases List.mem_append.mp hx with hx | hx
  · exact Or.inl (support_mem.mpr ⟨hfull, List.mem_map.mpr ⟨x, hx, hqx⟩⟩)
  · exact Or.inr (support_mem.mpr ⟨hfull, List.mem_map.mpr ⟨x, hx, hqx⟩⟩)

theorem use_has {env : List ι} {ty : ι → Ty} {a : Ty} {w : List ι}
    (nd : env.Nodup) (h : Use env ty a w) :
    ∃ t, Boundary.Has env.length t true (support env ty w) a := by
  induction h with
  | @var x hx =>
      refine ⟨.var (mark env ty x).1, ?_⟩
      rw [support_singleton nd hx]
      exact .var
  | @app a b l r f g fit ihf ihg =>
      obtain ⟨tf, hf⟩ := ihf
      obtain ⟨tg, hg⟩ := ihg
      obtain ⟨xl, zl, hzl⟩ := List.exists_cons_of_ne_nil f.support_nonempty
      obtain ⟨xr, zr, hzr⟩ := List.exists_cons_of_ne_nil g.support_nonempty
      rw [hzl] at hf
      rw [hzr] at hg
      have il : (xl :: zl).Sublist (support env ty (l ++ r)) := by
        rw [← hzl]
        exact support_sublist_of_subset (by
          intro x hx
          exact List.mem_append.mpr (.inl hx))
      have ir : (xr :: zr).Sublist (support env ty (l ++ r)) := by
        rw [← hzr]
        exact support_sublist_of_subset (by
          intro x hx
          exact List.mem_append.mpr (.inr hx))
      have lev := support_level_le_head_right (env := env) (ty := ty)
        (l := l) (r := r) (q := xl) (qr := xr) (zr := zr)
        fit nd f.env_mem g.env_mem hzr.symm (by
        rw [hzl]
        simp)
      obtain ⟨u, hu, e⟩ :=
        (newest_iff (support_desc nd) il ir).mp lev
      have parent_mem : support env ty (l ++ r) ⊆ u := by
        intro q hq
        rcases support_union_mem hq with hq | hq
        · apply (e.members q).mpr
          exact .inl (by rw [← hzl]; exact hq)
        · apply (e.members q).mpr
          exact .inr (by rw [← hzr]; exact hq)
      have eu : u = support env ty (l ++ r) :=
        sublist_eq_of_subset (descending_nodup (support_desc nd)) hu parent_mem
      refine ⟨Boundary.Term.app tf tg, ?_⟩
      rw [← eu]
      exact .app hf (.neu hg) e

theorem Use.toNF {env : List ι} {ty : ι → Ty} {a : Ty} {w : List ι}
    (nd : env.Nodup) (h : Use env ty a w) :
    ∃ t n, Boundary.Has env.length t true (support env ty w) a ∧
      NF true (types (support env ty w)) a n ∧
      t.size ≤ n ∧ n + 1 ≤ 2 * t.size := by
  obtain ⟨t, ht⟩ := use_has nd h
  obtain ⟨n, hn, hsize, hbound⟩ := ht.normal
  exact ⟨t, n, ht, hn, hsize, by simpa using hbound⟩

theorem covers_prov {env : List ι} {ty : ι → Ty} {p : Nat}
    (nd : env.Nodup) (h : Covers env ty (.atom p)) :
    Prov (close (env.map ty) (.atom p)) := by
  obtain ⟨w, hw, hsub⟩ := h
  obtain ⟨t, ht⟩ := use_has nd hw
  obtain ⟨n, pn, _, _⟩ := (Boundary.Has.neu ht).normal
  rw [support_eq_full_of_subset hsub, types_full] at pn
  exact pn.sound

omit [DecidableEq ι] in
theorem binders_close {env : List ι} {ty : ι → Ty} {p : Nat} :
    Boundary.binders (close (env.map ty) (.atom p)) = env.map ty := by
  have aux : ∀ (xs : List ι) (a : Ty),
      Boundary.binders (close (xs.map ty) a) =
        Boundary.binders a ++ xs.map ty := by
    intro xs
    induction xs with
    | nil => intro a; simp [close]
    | cons x xs ih =>
        intro a
        simp only [List.map, close]
        rw [ih]
        simp [Boundary.binders, List.append_assoc]
  simpa [Boundary.binders] using aux env (.atom p)

omit [DecidableEq ι] in
theorem result_close {env : List ι} {ty : ι → Ty} {p : Nat} :
    Boundary.result (close (env.map ty) (.atom p)) = .atom p := by
  have aux : ∀ (xs : List ι) (a : Ty),
      Boundary.result (close (xs.map ty) a) = Boundary.result a := by
    intro xs
    induction xs with
    | nil => intro a; rfl
    | cons x xs ih =>
        intro a
        simp only [List.map, close]
        exact ih (ty x ⟶ a)
  simpa [Boundary.result] using aux env (.atom p)

theorem full_low {env : List ι} {ty : ι → Ty}
    (lo : ∀ x ∈ env, (ty x).order ≤ 1) :
    ∀ q ∈ full env ty, q.2.order ≤ 1 := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact lo x hx

theorem idxOf_inj_of_nodup {env : List ι} (nd : env.Nodup)
    {x y : ι} (hx : x ∈ env) (hy : y ∈ env)
    (h : env.idxOf x = env.idxOf y) : x = y := by
  induction env generalizing x y with
  | nil => contradiction
  | cons z env ih =>
      have nd' := (List.nodup_cons.mp nd).2
      by_cases hzx : z = x
      · by_cases hzy : z = y
        · exact hzx.symm.trans hzy
        · have hzero : (z :: env).idxOf x = 0 := by simp [hzx]
          have hpos : (z :: env).idxOf y = env.idxOf y + 1 := by
            simp [List.idxOf_cons, beq_false_of_ne hzy]
          omega
      · by_cases hzy : z = y
        · have hzero : (z :: env).idxOf y = 0 := by simp [hzy]
          have hpos : (z :: env).idxOf x = env.idxOf x + 1 := by
            simp [List.idxOf_cons, beq_false_of_ne hzx]
          omega
        · apply ih nd'
          · rcases List.mem_cons.mp hx with h | h
            · exact False.elim (hzx h.symm)
            · exact h
          · rcases List.mem_cons.mp hy with h | h
            · exact False.elim (hzy h.symm)
            · exact h
          · simpa [List.idxOf_cons, hzx, hzy,
              beq_false_of_ne hzx, beq_false_of_ne hzy] using h

theorem ordered_left_level {l r z : Scope} (e : Ordered l r z)
    (dec : Descending z) {q : Nat × Ty} (hq : q ∈ l) :
    ∃ p ∈ r, q.1 ≤ p.1 := by
  cases e with
  | nil => contradiction
  | @right x l r z s =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      have hq' := s.sublists.1.subset hq
      exact Nat.le_of_lt ((List.pairwise_cons.mp dec).1 _ hq')
  | @both x l r z s =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · have hq' := s.sublists.1.subset hq
        exact Nat.le_of_lt ((List.pairwise_cons.mp dec).1 _ hq')

theorem has_to_use {env : List ι} {ty : ι → Ty}
    (nd : env.Nodup)
    {d : Nat} {t : Boundary.Term} {k : Bool} {z : Scope} {a : Ty}
    (h : Boundary.Has d t k z a) (free : Boundary.Term.binderFree t)
    (zsub : z.Sublist (full env ty)) :
    ∃ w, Use env ty a w ∧
      (∀ q ∈ z, ∃ x ∈ w, mark env ty x = q) ∧
      (∀ x ∈ w, mark env ty x ∈ z) := by
  induction h with
  | @var d i a =>
      have hq : (i, a) ∈ full env ty := zsub.subset (by simp)
      obtain ⟨x, hx, hmark⟩ := List.mem_map.mp hq
      have hty : ty x = a := congrArg Prod.snd hmark
      subst a
      refine ⟨[x], .var hx, ?_, ?_⟩
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst q
        exact ⟨x, by simp, hmark⟩
      · intro y hy
        simp only [List.mem_singleton] at hy
        subst y
        exact hmark ▸ List.mem_cons_self
  | @app d t u l r z a b f g e ihf ihg =>
      rcases free with ⟨fFree, gFree⟩
      obtain ⟨wl, ul, hzl, hwl⟩ := ihf fFree (e.sublists.1.trans zsub)
      obtain ⟨wr, ur, hzr, hwr⟩ := ihg gFree (e.sublists.2.trans zsub)
      have dec : Descending z := List.Pairwise.sublist zsub (full_desc nd)
      have fit : Fits env wl wr := by
        intro x hx
        have hmx := hwl x hx
        obtain ⟨q, hq, hlev⟩ := ordered_left_level e dec hmx
        obtain ⟨y, hy, hmy⟩ := hzr q hq
        have hxenv := (ul.env_mem) x hx
        have hyenv := (ur.env_mem) y hy
        refine ⟨y, hy, ?_⟩
        apply mark_idx_of_level hxenv hyenv
        rw [hmy]
        exact hlev
      refine ⟨wl ++ wr, .app ul ur fit, ?_, ?_⟩
      · intro q hq
        rcases (e.members q).mp hq with hq | hq
        · obtain ⟨x, hx, hqx⟩ := hzl q hq
          exact ⟨x, List.mem_append.mpr (.inl hx), hqx⟩
        · obtain ⟨x, hx, hqx⟩ := hzr q hq
          exact ⟨x, List.mem_append.mpr (.inr hx), hqx⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact e.sublists.1.subset (hwl x hx)
        · exact e.sublists.2.subset (hwr x hx)
  | @neu d t z a h ih =>
      exact ih free zsub
  | @lam d t z a b h ih =>
      simp [Boundary.Term.binderFree] at free

theorem prov_covers {env : List ι} {ty : ι → Ty} {p : Nat}
    (nd : env.Nodup) (lo : ∀ x ∈ env, (ty x).order ≤ 1)
    (h : Prov (close (env.map ty) (.atom p))) :
    Covers env ty (.atom p) := by
  obtain ⟨n, nf⟩ := h.normal
  obtain ⟨s, hs, _⟩ := Boundary.from_normal id nf
  obtain ⟨u, hu, _, _⟩ := Boundary.open_outer hs
  have nfu := Boundary.Builds.normal hu
  rw [result_close, binders_close] at nfu
  simp only [List.append_nil] at nfu
  obtain ⟨term, ht, _⟩ := Boundary.assign nfu (z := full env ty) types_full env.length
  have free := ht.binderFree (full_low lo) (.inr rfl)
  obtain ⟨w, hw, hq, _⟩ := has_to_use nd ht free.1 (List.Sublist.refl _)
  refine ⟨w, hw, ?_⟩
  intro x hx
  obtain ⟨y, hy, hmark⟩ := hq (mark env ty x) (mark_mem_full hx)
  have hyenv := hw.env_mem y hy
  have hxidx := List.idxOf_lt_length_of_mem hx
  have hyidx := List.idxOf_lt_length_of_mem hyenv
  have hlevel : (mark env ty x).1 = (mark env ty y).1 :=
    congrArg Prod.fst hmark.symm
  dsimp [mark] at hlevel
  have hidx : env.idxOf x = env.idxOf y := by omega
  have hxy : x = y := idxOf_inj_of_nodup nd hx hyenv hidx
  exact hxy ▸ hy

theorem covers_iff {env : List ι} {ty : ι → Ty} {p : Nat}
    (nd : env.Nodup) (lo : ∀ x ∈ env, (ty x).order ≤ 1) :
    Covers env ty (.atom p) ↔ Prov (close (env.map ty) (.atom p)) := by
  constructor
  · exact covers_prov nd
  · exact prov_covers nd lo

end Ticket.Body

/- Ticket/Claims.lean -/

/-! Height-indexed certificates for the atomic body of an order-two type.
A claim gives a newest position and a list of positions that MUST occur.
It need not list the other positions that occur. -/
namespace Ticket.Certificate
open Boundary

abbrev Pos := Nat × Ty

def number : Ctx → Scope
  | [] => []
  | x :: xs => (xs.length,x) :: number xs

def outer (a : Ty) := number (binders a)

theorem number_types (z : Ctx) : types (number z) = z := by
  induction z with
  | nil => rfl
  | cons x z ih => exact congrArg (List.cons x) ih

theorem number_reach (z : Ctx) : Reach z.length (number z) := by
  induction z with
  | nil => exact .root
  | cons _ _ ih => exact .lam ih

theorem number_length (z : Ctx) : (number z).length = z.length := by
  rw [← List.length_map (f := Prod.snd),show (number z).map Prod.snd = z from number_types z]

theorem descending (a : Ty) : Descending (outer a) := (number_reach _).valid.1

theorem desc_nodup {z : Scope} (h : Descending z) : z.Nodup := by
  apply List.Pairwise.imp _ h
  intro x y i e
  subst y
  exact Nat.lt_irrefl _ i

def limit (a : Ty) := 2 * heightLimit a + 3 * (binders a).length

structure Claim where
  k : Bool
  ty : Ty
  top : Pos
  ht : Nat
  need : Scope
  deriving DecidableEq, Repr

abbrev Book := List Claim

def Base (e : Scope) (q : Claim) : Prop :=
  q.k = true ∧ q.ty = q.top.2 ∧ q.ht = 1 ∧ q.top ∈ e ∧ q.need ⊆ [q.top]

def Up (q l : Claim) : Prop :=
  q.k = false ∧ l.k = true ∧ q.ty = l.ty ∧ q.top = l.top ∧
  q.ht = l.ht + 1 ∧ q.need ⊆ l.need

def Join (q l r : Claim) : Prop :=
  q.k = true ∧ l.k = true ∧ r.k = false ∧ l.ty = (r.ty ⟶ q.ty) ∧
  l.top.1 ≤ r.top.1 ∧ q.top = r.top ∧ q.ht = max l.ht r.ht + 1 ∧
  q.need ⊆ l.need ++ r.need

def Step (e : Scope) (db : Book) (q : Claim) : Prop :=
  Base e q ∨ (∃ l ∈ db, Up q l) ∨ ∃ l ∈ db, ∃ r ∈ db, Join q l r

def GoalRow (a : Ty) (lo : Nat) (q : Claim) : Prop :=
  q.k = false ∧ q.ty = result a ∧ outer a ⊆ q.need ∧
  lo < q.ht + (binders a).length ∧ q.ht + (binders a).length ≤ limit a

def Accepts (a : Ty) (lo : Nat) (db : Book) : Prop :=
  (∀ q ∈ db, Step (outer a) db q) ∧ ∃ q ∈ db, GoalRow a lo q

instance (e : Scope) (q : Claim) : Decidable (Base e q) := by unfold Base; infer_instance
instance (q l : Claim) : Decidable (Up q l) := by unfold Up; infer_instance
instance (q l r : Claim) : Decidable (Join q l r) := by unfold Join; infer_instance
instance (e : Scope) (db : Book) (q : Claim) : Decidable (Step e db q) := by
  unfold Step; infer_instance
instance (a : Ty) (lo : Nat) (q : Claim) : Decidable (GoalRow a lo q) := by
  unfold GoalRow; infer_instance
instance (a : Ty) (lo : Nat) (db : Book) : Decidable (Accepts a lo db) := by
  unfold Accepts; infer_instance

/-- Local verification, without any recursive search. -/
def check (a : Ty) (lo : Nat) (db : Book) := decide (Accepts a lo db)

variable {e : Scope} {db db' : Book} {q : Claim} {a : Ty} {lo : Nat}

theorem Step.grow (h : Step e db q) (i : db ⊆ db') : Step e db' q := by
  rcases h with h|⟨l,j,t⟩|⟨l,j,r,k,t⟩
  · exact .inl h
  · exact .inr (.inl ⟨l,i j,t⟩)
  · exact .inr (.inr ⟨l,i j,r,i k,t⟩)

def Real (e : Scope) (q : Claim) : Prop :=
  ∃ (s : Scope) (t : Shape Ty), (q.top :: s).Sublist e ∧ q.need ⊆ q.top :: s ∧
    Builds id t q.k (types (q.top::s)) q.ty ∧ t.height = q.ht

theorem step_real (d : Descending e) (h : Step e db q)
    (ih : ∀ l ∈ db, l.ht < q.ht → Real e l) : Real e q := by
  rcases h with ⟨k,y,j,i,g⟩|⟨l,a,k,v,y,x,j,g⟩|⟨l,a,r,b,k,v,w,y,z,x,j,g⟩
  · unfold Real
    rw [k,y,j]
    exact ⟨[],_,List.singleton_sublist.mpr i,g,.var,rfl⟩
  · obtain ⟨s,t,i,m,p,h⟩ := ih l a (by omega)
    rw [v] at p
    unfold Real
    rw [k,x,y,j,← h]
    exact ⟨s,_,i,List.Subset.trans g m,.neu p,rfl⟩
  · obtain ⟨s,t,i,m,p,h⟩ := ih l a (by omega)
    obtain ⟨u,f,o,n,b',h'⟩ := ih r b (by omega)
    rw [v,y] at p
    rw [w] at b'
    obtain ⟨_,sub,joint⟩ := (newest_iff d i o).mp z
    obtain ⟨u',eq⟩ := List.head?_eq_some_iff.mp joint.newest
    subst_vars
    unfold Real
    rw [k,x,j,← h,← h']
    refine ⟨u',_,sub,?_,.app p b' joint.project,rfl⟩
    intro u i
    apply (joint.members u).mpr
    exact (List.mem_append.mp (g i)).imp (fun h => m h) (fun h => n h)

theorem real (d : Descending e) (h : ∀ r ∈ db, Step e db r) (i : q ∈ db) :
    Real e q := by
  induction q using (measure Claim.ht).wf.induction with
  | h q ih => exact step_real d (h _ i) (fun _ j lt => ih _ lt j)

theorem check_sound (h : check a lo db = true) : Boundary.Body id a lo := by
  obtain ⟨c,q,j,k,b,g,s,l⟩ := of_decide_eq_true h
  obtain ⟨z,t,sub,u,p,ht⟩ := real (descending a) c j
  have i := (desc_nodup (descending a)).length_le_of_subset (List.Subset.trans g u)
  have eq := sub.eq_of_length (Nat.le_antisymm sub.length_le i)
  rw [eq,outer,number_types,k,b] at p
  exact ⟨t,p,ht.symm ▸ s,ht.symm ▸ l⟩

end Ticket.Certificate

/- Ticket/Pack.lean -/

/-! A marked occurrence is charged at most once at each depth.
Unmarked rows will be shared, including repetitions at different branches. -/
namespace Ticket.Certificate
open Boundary

variable {a b : Ty} {q l r : Claim} {db es : Book} {s z : Scope} {x : Pos}

def BoundedRow (a : Ty) (q : Claim) : Prop :=
  q.ty ∈ a.subs ∧ q.top ∈ outer a ∧ q.ht ≤ limit a ∧ q.need.Sublist (outer a)

def Supported (a : Ty) (db es : Book) : Prop :=
  ∀ q ∈ db, BoundedRow a q ∧ Step (outer a) db q ∧ (q.need = [] ∨ q ∈ es)

def Packed (a : Ty) (q : Claim) : Prop :=
  ∃ db es, q ∈ db ∧ Supported a db es ∧ es.length ≤ q.ht * q.need.length

theorem Supported.append {db' es' : Book} (p : Supported a db es)
    (t : Supported a db' es') : Supported a (db ++ db') (es ++ es') := by
  intro q i
  rcases List.mem_append.mp i with i|i
  · obtain ⟨u,v,g⟩ := p q i
    exact ⟨u,v.grow (List.subset_append_left _ _),
      g.imp_right (fun j => List.mem_append.mpr (.inl j))⟩
  · obtain ⟨u,v,g⟩ := t q i
    exact ⟨u,v.grow (List.subset_append_right _ _),
      g.imp_right (fun j => List.mem_append.mpr (.inr j))⟩

theorem insert (p : Supported a db es) (u : BoundedRow a q) (v : Step (outer a) db q)
    (lim : es.length + q.need.length ≤ q.ht * q.need.length) : Packed a q := by
  let ys := if q.need = [] then es else q::es
  have sub : es ⊆ ys := by unfold ys; split <;> simp
  have size : ys.length ≤ q.ht * q.need.length := by
    unfold ys
    split
    · omega
    · have pos : 0 < q.need.length := Nat.pos_of_ne_zero (fun eq => (show q.need ≠ [] by assumption) (List.eq_nil_of_length_eq_zero eq))
      rw [List.length_cons]
      omega
  refine ⟨q::db,ys,List.mem_cons_self,?_,size⟩
  intro r i
  rcases List.mem_cons.mp i with rfl|i
  · refine ⟨u,v.grow (List.subset_cons_of_subset _ (List.Subset.refl _)),?_⟩
    unfold ys
    split <;> simp_all
  · obtain ⟨w,f,g⟩ := p _ i
    exact ⟨w,f.grow (List.subset_cons_of_subset _ (List.Subset.refl _)),
      g.imp_right (fun i => sub i)⟩

theorem pack_base (u : BoundedRow a q) (v : Base (outer a) q) : Packed a q := by
  apply insert (db := []) (es := []) (by simp [Supported]) u (.inl v)
  simp [v.2.2.1]

theorem pack_up (u : BoundedRow a q) (v : Up q l) (h : l.need = q.need)
    (p : Packed a l) : Packed a q := by
  obtain ⟨db,es,i,c,k⟩ := p
  apply insert c u (.inr (.inl ⟨l,i,v⟩))
  rw [h] at k
  rw [v.2.2.2.2.1,Nat.succ_mul]
  omega

theorem pack_join (u : BoundedRow a q) (v : Join q l r)
    (len : l.need.length + r.need.length = q.need.length)
    (p : Packed a l) (t : Packed a r) : Packed a q := by
  obtain ⟨d,e,i,c,k⟩ := p
  obtain ⟨d',e',j,c',k'⟩ := t
  apply insert (c.append c') u (.inr (.inr ⟨l,List.mem_append.mpr (.inl i),
    r,List.mem_append.mpr (.inr j),v⟩))
  rw [List.length_append,v.2.2.2.2.2.2.1,Nat.succ_mul,← len,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans k (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
    (Nat.le_trans k' (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))) (Nat.le_refl _)

theorem distribute {u l r : Scope} (m : s.Sublist u) (e : Ordered l r u) :
    ∃ l' r' : Scope, l'.Sublist l ∧ r'.Sublist r ∧ s ⊆ l' ++ r' ∧
      l'.length + r'.length = s.length := by
  have aux : ∀ {u l r s : Scope}, Split l r u → s.Sublist u →
      ∃ l' r' : Scope, l'.Sublist l ∧ r'.Sublist r ∧ s ⊆ l' ++ r' ∧
        l'.length + r'.length = s.length := by
    intro u l r s t
    induction t generalizing s with
    | nil => intro i; cases i; exact ⟨[],[],.slnil,.slnil,List.Subset.refl _,rfl⟩
    | @left p _ _ _ f ih | @both p _ _ _ f ih | @right p _ _ _ f ih =>
      intro i
      cases i with
      | cons _ h =>
        obtain ⟨a,b,ha,hb,c,d⟩ := ih h
        refine ⟨a,b,?_,?_,c,d⟩ <;> first | assumption | exact .cons _ ha | exact .cons _ hb
      | cons_cons _ h =>
        obtain ⟨a,b,ha,hb,c,d⟩ := ih h
        first
        | exact ⟨p::a,b,ha.cons_cons _,hb,List.cons_subset_cons _ c,by simp only [List.length_cons]; omega⟩
        | exact ⟨p::a,b,ha.cons_cons _,hb.cons _,List.cons_subset_cons _ c,
            by simp only [List.length_cons]; omega⟩
        | refine ⟨a,p::b,ha,hb.cons_cons _,?_,by simp only [List.length_cons]; omega⟩
          intro x i
          rcases List.mem_cons.mp i with rfl|i
          · simp
          · exact List.mem_append.mpr ((List.mem_append.mp (c i)).imp_right (List.mem_cons_of_mem _))
  exact aux (by cases e with
    | nil => exact .nil
    | right t => exact .right t
    | both t => exact .both t) m

end Ticket.Certificate

/- Ticket/Compile.lean -/

/-! Compile an actual bounded proof into a checked book. Unmarked claims
with the same key are interchangeable. The proof may be much larger. -/
namespace Ticket.Certificate
open Boundary

variable {a b : Ty} {k : Bool} {z : Ctx} {e s : Scope} {x : Pos}
   {t : Shape Ty} {lo : Nat}

theorem root_small (a : Ty) : Small a ⟨false,binders a,result a⟩ := by
  have aux (b : Ty) : result b ∈ b.spine := by
    induction b with
    | atom => exact Ty.mem_spine _
    | arr u v _ ih => exact List.mem_cons_of_mem _ ih
  have nil : binders (result a) = [] := by
    have i := result_atomic a
    cases he : result a with
    | atom => rfl
    | arr => rw [he,Ty.order] at i; omega
  refine ⟨spine_sub a.self_mem (aux a),?_⟩
  simp [nil]

theorem assemble (low : a.order ≤ 2) (p : Builds id t k z b)
    (ok : Small a ⟨k,z,b⟩) (body : k = true ∨ b.order = 0)
    (h : types e = z) (sub : e.Sublist (outer a)) (need : s.Sublist e)
    (ht : t.height ≤ limit a) :
    ∃ x, e.head? = some x ∧ Packed a ⟨k,b,x,t.height,s⟩ := by
  induction p generalizing e s with
  | @var y =>
    match e with
    | [] => contradiction
    | x :: xs =>
      have g := List.cons.inj h
      have eq : xs = [] := by
        have i : types xs = [] := g.2
        simpa [types] using i
      subst xs
      have v := sub.mem List.mem_cons_self
      exact ⟨x,rfl,pack_base ⟨ok.1,v,ht,need.trans sub⟩
        ⟨rfl,g.1.symm,rfl,v,need.subset⟩⟩
  | lam => simp [Ty.order] at body
  | @neu _ y t p ih =>
    rw [Shape.height] at ht
    obtain ⟨x,i,j⟩ := ih ok.neu (.inl rfl) h sub need (by omega)
    exact ⟨x,i,pack_up (l := ⟨true,y,x,t.height,s⟩) ⟨ok.1,sub.mem (List.mem_of_mem_head? (by simp [i])),ht,need.trans sub⟩
      ⟨rfl,rfl,rfl,rfl,rfl,List.Subset.refl _⟩ rfl j⟩
  | @app u v l r w t f fn arg cover ih jh =>
    rw [Shape.height] at ht
    obtain ⟨lf,rg⟩ := ok.app low fn.normal cover
    obtain ⟨l',r',split,hl,hr⟩ := ordered_exists cover h
    obtain ⟨ds,es,il,ir,both,len⟩ := distribute need split
    have ua : u.order = 0 := by
      obtain ⟨y,o,j⟩ := fn.normal.head rfl
      have ord := Nat.le_trans (spine_order j) (binder_low low (lf.context.mem o))
      rw [Ty.order] at ord
      omega
    obtain ⟨x,i,p⟩ := ih lf (.inl rfl) hl (split.sublists.1.trans sub) il (by omega)
    obtain ⟨y,j,q⟩ := jh rg (.inr ua) hr (split.sublists.2.trans sub) ir (by omega)
    obtain ⟨l₁,rfl⟩ := List.head?_eq_some_iff.mp i
    obtain ⟨r₁,rfl⟩ := List.head?_eq_some_iff.mp j
    have le := (newest_iff (descending a) (split.sublists.1.trans sub)
      (split.sublists.2.trans sub)).mpr ⟨_,sub,split⟩
    have m := (split.sublists.2.trans sub).mem List.mem_cons_self
    exact ⟨y,split.newest,pack_join (l := ⟨true,u ⟶ v,x,t.height,ds⟩)
      (r := ⟨false,u,y,f.height,es⟩) ⟨ok.1,m,ht,need.trans sub⟩
      ⟨rfl,rfl,rfl,rfl,le,rfl,rfl,both⟩ len p q⟩

end Ticket.Certificate

/- Ticket/Compress.lean -/

/-! Only the four fields of an unmarked row matter. Intersect the
polynomial universe of these rows and the charged rows with the book.
No requirements or justifications change under this operation. -/
namespace Ticket.Certificate
open Boundary

def keys (a : Ty) : Book :=
  a.subs.flatMap (fun b => (outer a).flatMap (fun x =>
    (List.range (limit a + 1)).flatMap (fun h =>
      [⟨true,b,x,h,[]⟩,⟨false,b,x,h,[]⟩])))

def budget (a : Ty) :=
  a.subs.length * ((binders a).length * ((limit a + 1) * 2)) +
    limit a * (binders a).length

variable {a : Ty} {q : Claim} {db es : Book} {lo : Nat}

theorem keys_length (a : Ty) : (keys a).length =
    a.subs.length * ((binders a).length * ((limit a + 1) * 2)) := by
  have h : (keys a).length =
      a.subs.length * ((outer a).length * ((List.range (limit a+1)).length * 2)) := by
    unfold keys
    apply flat_length
    intro b
    apply flat_length
    intro x
    apply flat_length
    intro n
    rfl
  simpa only [outer,number_length,List.length_range] using h

theorem in_keys (h : BoundedRow a q) (g : q.need = []) : q ∈ keys a := by
  obtain ⟨k,b,x,t,l⟩ := q
  change l = [] at g
  subst l
  refine List.mem_flatMap.mpr ⟨b,h.1,List.mem_flatMap.mpr ⟨x,h.2.1,
    List.mem_flatMap.mpr ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le h.2.2.1),?_⟩⟩⟩
  cases k <;> simp

theorem compress (p : Packed a q) :
    ∃ db, q ∈ db ∧ db.length ≤ budget a ∧
      ∀ r ∈ db, BoundedRow a r ∧ Step (outer a) db r := by
  obtain ⟨ds,es,i,c,g⟩ := p
  let xs := (keys a ++ es).filter (fun y => decide (y ∈ ds))
  have eq : ds ⊆ xs := by
    intro v j
    obtain ⟨u,_,d⟩ := c _ j
    exact List.mem_filter.mpr
      ⟨List.mem_append.mpr (d.imp_left (in_keys u)),decide_eq_true j⟩
  refine ⟨xs,eq i,?_,?_⟩
  · obtain ⟨_,_,lt,sub⟩ := (c _ i).1
    have b := sub.length_le
    rw [outer,number_length] at b
    apply Nat.le_trans (List.length_filter_le _ _)
    rw [List.length_append,keys_length,budget]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.le_trans g (Nat.mul_le_mul lt b))
  · intro r j
    obtain ⟨h,l,_⟩ := c r (of_decide_eq_true (List.mem_filter.mp j).2)
    exact ⟨h,l.grow eq⟩

theorem check_complete (low : a.order ≤ 2) (h : Boundary.Body id a lo) :
    ∃ db : Book, db.length ≤ budget a ∧ (∀ q ∈ db, BoundedRow a q) ∧
      check a lo db = true := by
  obtain ⟨t,p,i,j⟩ := h
  obtain ⟨x,_,d⟩ := assemble (s := outer a) low p (root_small a)
    (.inr (result_atomic a)) (number_types _) (.refl _) (.refl _)
    (Nat.le_trans (Nat.le_add_right _ _) j)
  obtain ⟨db,m,k,u⟩ := compress d
  exact ⟨db,k,fun r v => (u r v).1,decide_eq_true
    ⟨fun r v => (u r v).2,_,m,rfl,rfl,List.Subset.refl _,i,j⟩⟩

def Certified (a : Ty) (lo : Nat) :=
  ∃ db : Book, db.length ≤ budget a ∧ (∀ q ∈ db, BoundedRow a q) ∧ check a lo db = true

theorem certified_iff (low : a.order ≤ 2) : Certified a lo ↔ Boundary.Body id a lo := by
  constructor
  · rintro ⟨_,_,_,i⟩
    exact check_sound i
  · exact check_complete low

theorem certificates (low : a.order ≤ 2) :
    (Certified a 0 ↔ Prov a) ∧ (Certified a (heightLimit a) ↔ ¬ Listed (Inhabitant a)) := by
  rw [certified_iff low,certified_iff low,projection_finite id]
  exact body_iff id low

end Ticket.Certificate

/- Ticket/Slots.lean -/

/-! A Boolean relational representation of the bounded certificate.
The same requirement bits may serve several rows. Soundness never
requires that the guessed relation describe a function. -/
namespace Ticket.Certificate
open Boundary

abbrev Cell := Nat × Claim
abbrev Address := Sum Cell (Nat × Pos)
abbrev Guess := Address → Bool

def cells (a : Ty) := (List.range (budget a)).flatMap fun i => (keys a).map fun q => (i,q)

def readRow (a : Ty) (g : Guess) (c : Cell) : Claim :=
  { c.2 with need := (outer a).filter (fun p => g (.inr (c.1,p))) }

def readBook (a : Ty) (g : Guess) : Book :=
  ((cells a).filter fun c => g (.inl c)).map (readRow a g)

def encode (db : Book) : Guess
  | .inl c => decide (∃ q ∈ db, db.idxOf q = c.1 ∧ { q with need := [] } = c.2)
  | .inr j => decide (∃ q ∈ db, db.idxOf q = j.1 ∧ j.2 ∈ q.need)

variable {a : Ty} {q r : Claim} {db : Book} {c : Cell} {g : Guess} {lo : Nat}

theorem readBook_mem : q ∈ readBook a g ↔
    ∃ c ∈ cells a, g (.inl c) = true ∧ readRow a g c = q := by
  simp only [readBook,List.mem_map,List.mem_filter,and_assoc]

theorem same_index (i : q ∈ db) (j : r ∈ db) (e : db.idxOf q = db.idxOf r) : q = r := by
  have h := List.idxOf_lt_length_of_mem i
  have t := List.idxOf_lt_length_of_mem j
  have p := congrArg (fun n => db[n]?) e
  simpa only [List.getElem?_eq_getElem h,List.getElem?_eq_getElem t,
    List.getElem_idxOf,Option.some.injEq] using p

theorem recover (i : q ∈ db) (b : BoundedRow a q) :
    readRow a (encode db) (db.idxOf q,{ q with need := [] }) = q := by
  let p : Pos → Bool := fun x => encode db (.inr (db.idxOf q,x))
  have hp (x : Pos) : p x = true ↔ x ∈ q.need := by
    simp only [p,encode,decide_eq_true_eq]
    constructor
    · rintro ⟨r,j,e,m⟩; rwa [← same_index j i e]
    · intro m; exact ⟨q,i,rfl,m⟩
  have e : (outer a).filter p = q.need := by
    have s := b.2.2.2.filter p
    rw [List.filter_eq_self.mpr (fun x j => (hp x).mpr j)] at s
    have sub : (outer a).filter p ⊆ q.need := fun {x} m =>
      (hp x).mp (List.mem_filter.mp m).2
    exact (s.eq_of_length (Nat.le_antisymm s.length_le
      (List.Nodup.length_le_of_subset ((desc_nodup (descending a)).filter p) sub))).symm
  change { q with need := (outer a).filter p } = q
  rw [e]

theorem round_trip (n : db.length ≤ budget a) (b : ∀ q ∈ db, BoundedRow a q) :
    q ∈ readBook a (encode db) ↔ q ∈ db := by
  rw [readBook_mem]
  constructor
  · rintro ⟨⟨i,r⟩,_,h,e⟩
    simp only [encode,decide_eq_true_eq] at h
    obtain ⟨t,j,rfl,rfl⟩ := h
    rw [recover j (b t j)] at e
    exact e ▸ j
  · intro i
    have u := b q i
    refine ⟨(db.idxOf q,{q with need := []}),?_,?_,recover i u⟩
    · exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr
        (Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem i) n),
        List.mem_map.mpr ⟨_,in_keys (q := { q with need := [] })
          ⟨u.1,u.2.1,u.2.2.1,List.nil_sublist _⟩ rfl,rfl⟩⟩
    · exact decide_eq_true ⟨q,i,rfl,rfl⟩

theorem relational (low : a.order ≤ 2) :
    (∃ g, Accepts a lo (readBook a g)) ↔ Boundary.Body id a lo := by
  constructor
  · rintro ⟨g,h⟩
    exact check_sound (db := readBook a g) (decide_eq_true h)
  · intro h
    obtain ⟨db,n,b,c⟩ := check_complete low h
    obtain ⟨s,q,i,t⟩ := of_decide_eq_true c
    have u : db ⊆ readBook a (encode db) := fun _ i => (round_trip n b).mpr i
    exact ⟨encode db,fun r j => (s r ((round_trip n b).mp j)).grow u,q,u i,t⟩

end Ticket.Certificate

/- Ticket/Algebra.lean -/

/-! A closed algebra of finite data and list programs. Counters are unary.
Only type atoms have binary identifiers. There is no instruction turning
a binary identifier into a counter. -/
namespace Ticket.Complexity

open Boundary Certificate

class inductive Data : Type → Type 1 where
  | nat : Data Nat
  | bool : Data Bool
  | ty : Data Ty
  | claim : Data Claim
  | prod {A B : Type} : Data A → Data B → Data (A × B)
  | sum {A B : Type} : Data A → Data B → Data (Sum A B)
  | list {A : Type} : Data A → Data (List A)

attribute [instance] Data.nat Data.bool Data.ty Data.claim
instance {A B : Type} [a : Data A] [b : Data B] : Data (A × B) := .prod a b
instance {A B : Type} [a : Data A] [b : Data B] : Data (Sum A B) := .sum a b
instance {A : Type} [a : Data A] : Data (List A) := .list a

def bits : Ty → Nat
  | .atom n => n.log2 + 2
  | .arr a b => bits a + bits b + 1

def volume {A : Type} (w : A → Nat) (xs : List A) :=
  (xs.map (fun x => w x + 1)).sum

def weight : {A : Type} → [Data A] → A → Nat
  | _, .nat, n => n
  | _, .bool, _ => 1
  | _, .ty, a => bits a
  | _, .claim, q => bits q.ty + (q.top.1 + bits q.top.2 + 1) + q.ht + 4 +
      volume (fun p : Pos => p.1 + bits p.2 + 1) q.need
  | _, .prod a b, x => @weight _ a x.1 + @weight _ b x.2 + 1
  | _, .sum a b, x => Sum.elim (@weight _ a) (@weight _ b) x + 1
  | _, .list a, xs => volume (@weight _ a) xs

/-- The instruction set is closed. Equality denotes structural comparison.
The result of an instruction depends only on its displayed operands. -/
inductive Op : {A B : Type} → [Data A] → [Data B] → (A → B) → Prop where
  | fst {A B : Type} [Data A] [Data B] : Op (@Prod.fst A B)
  | snd {A B : Type} [Data A] [Data B] : Op (@Prod.snd A B)
  | inl {A B : Type} [Data A] [Data B] : Op (@Sum.inl A B)
  | inr {A B : Type} [Data A] [Data B] : Op (@Sum.inr A B)
  | eq {A : Type} [Data A] [DecidableEq A] :
      Op (fun p : A × A => decide (p.1 = p.2))
  | ite {A : Type} [Data A] :
      Op (fun p : Bool × A × A => if p.1 then p.2.1 else p.2.2)
  | le : Op (fun p : Nat × Nat => decide (p.1 ≤ p.2))
  | lt : Op (fun p : Nat × Nat => decide (p.1 < p.2))
  | add : Op (fun p : Nat × Nat => p.1 + p.2)
  | sub : Op (fun p : Nat × Nat => p.1 - p.2)
  | mul : Op (fun p : Nat × Nat => p.1 * p.2)
  | half : Op (fun n : Nat => n / 2)
  | parity : Op (fun n : Nat => n % 2)
  | len {A : Type} [Data A] : Op (@List.length A)
  | range : Op List.range
  | cons {A : Type} [Data A] : Op (fun p : A × List A => p.1 :: p.2)
  | append {A : Type} [Data A] : Op (fun p : List A × List A => p.1 ++ p.2)
  | atD {A : Type} [Data A] :
      Op (fun p : List A × Nat × A => (p.1[p.2.1]?).getD p.2.2)
  | index {A : Type} [Data A] [BEq A] [LawfulBEq A] :
      Op (fun p : List A × A => p.1.idxOf p.2)
  | atom : Op Ty.atom
  | arr : Op (fun p : Ty × Ty => p.1 ⟶ p.2)
  | order : Op Ty.order
  | subs : Op Ty.subs
  | spine : Op binders
  | finalTy : Op result
  | number : Op Certificate.number
  | close : Op (fun p : Ctx × Ty => Ticket.close p.1 p.2)
  | arrows : Op (fun p : Ctx × Ty => p.1.foldr Ty.arr p.2)
  | row : Op (fun p : Bool × Ty × Pos × Nat =>
      Claim.mk p.1 p.2.1 p.2.2.1 p.2.2.2 [])
  | mode : Op Claim.k
  | label : Op Claim.ty
  | newest : Op Claim.top
  | height : Op Claim.ht

/-- Bounded iteration always reads a previously computed list. The body
sees the original input and a single element, never an accumulator. -/
inductive Program : {A B : Type} → [Data A] → [Data B] → (A → B) → Type 1 where
  | input {A : Type} [Data A] : Program (fun x : A => x)
  | lit {A B : Type} [Data A] [Data B] (y : B) : Program (fun _ : A => y)
  | prim {A B : Type} [Data A] [Data B] {f : A → B} : Op f → Program f
  | pair {A B C : Type} [Data A] [Data B] [Data C] {f : A → B} {g : A → C} :
      Program f → Program g → Program (fun x => (f x, g x))
  | seq {A B C : Type} [Data A] [Data B] [Data C] {g : B → C} {f : A → B} :
      Program g → Program f → Program (fun x => g (f x))
  | split {A B C : Type} [Data A] [Data B] [Data C] {f : A → C} {g : B → C} :
      Program f → Program g → Program (Sum.elim f g)
  | flat {A B C : Type} [Data A] [Data B] [Data C]
      {xs : A → List B} {f : A → B → List C} :
      Program xs → Program (fun p : A × B => f p.1 p.2) →
      Program (fun x => (xs x).flatMap (f x))

def P {A B : Type} [Data A] [Data B] (f : A → B) := Nonempty (Program f)

end Ticket.Complexity

/- Ticket/Combinators.lean -/

/-! Derived typing rules for the program algebra. -/
namespace Ticket.Complexity.P
open Boundary Certificate
variable {X Y Z : Type} [Data X] [Data Y] [Data Z]

theorem input : P (fun x : X => x) := ⟨.input⟩

theorem lit {y : Y} : P (fun _ : X => y) := ⟨.lit y⟩

theorem prim {f : X → Y} (h : Op f) : P f := ⟨.prim h⟩

theorem pair {f : X → Y} {g : X → Z} (h : P f) (i : P g) :
    P (fun x => (f x,g x)) := by
  obtain ⟨h⟩ := h
  obtain ⟨i⟩ := i
  exact ⟨.pair h i⟩

theorem comp {g : Y → Z} {f : X → Y} (h : P g) (i : P f) :
    P (fun x => g (f x)) := by
  obtain ⟨h⟩ := h
  obtain ⟨i⟩ := i
  exact ⟨.seq h i⟩

theorem split {f : X → Z} {g : Y → Z} (h : P f) (i : P g) :
    P (Sum.elim f g) := by
  obtain ⟨h⟩ := h
  obtain ⟨i⟩ := i
  exact ⟨.split h i⟩

theorem flat {xs : X → List Y} {f : X → Y → List Z} (h : P xs)
    (i : P (fun p : X × Y => f p.1 p.2)) :
    P (fun x => (xs x).flatMap (f x)) := by
  obtain ⟨h⟩ := h
  obtain ⟨i⟩ := i
  exact ⟨.flat h i⟩

theorem fst {a : X → Y × Z} (h : P a) :
    P (fun x => (a x).1) := comp (prim .fst) h

theorem snd {a : X → Y × Z} (h : P a) :
    P (fun x => (a x).2) := comp (prim .snd) h

theorem inl {a : X → Y} (h : P a) :
    P (fun x => @Sum.inl Y Z (a x)) := comp (prim .inl) h

theorem inr {a : X → Z} (h : P a) :
    P (fun x => @Sum.inr Y Z (a x)) := comp (prim .inr) h

theorem half {a : X → Nat} (h : P a) :
    P (fun x => a x / 2) := comp (prim .half) h

theorem parity {a : X → Nat} (h : P a) :
    P (fun x => a x % 2) := comp (prim .parity) h

theorem len {a : X → List Y} (h : P a) :
    P (fun x => (a x).length) := comp (prim .len) h

theorem range {a : X → Nat} (h : P a) :
    P (fun x => List.range (a x)) := comp (prim .range) h

theorem atom {a : X → Nat} (h : P a) :
    P (fun x => Ty.atom (a x)) := comp (prim .atom) h

theorem order {a : X → Ty} (h : P a) :
    P (fun x => (a x).order) := comp (prim .order) h

theorem subs {a : X → Ty} (h : P a) :
    P (fun x => (a x).subs) := comp (prim .subs) h

theorem spine {a : X → Ty} (h : P a) :
    P (fun x => binders (a x)) := comp (prim .spine) h

theorem finalTy {a : X → Ty} (h : P a) :
    P (fun x => result (a x)) := comp (prim .finalTy) h

theorem number {a : X → Ctx} (h : P a) :
    P (fun x => Certificate.number (a x)) := comp (prim .number) h

theorem mode {a : X → Claim} (h : P a) :
    P (fun x => (a x).k) := comp (prim .mode) h

theorem label {a : X → Claim} (h : P a) :
    P (fun x => (a x).ty) := comp (prim .label) h

theorem newest {a : X → Claim} (h : P a) :
    P (fun x => (a x).top) := comp (prim .newest) h

theorem height {a : X → Claim} (h : P a) :
    P (fun x => (a x).ht) := comp (prim .height) h

theorem eq [DecidableEq Y] {a : X → Y} {b : X → Y} (h : P a) (i : P b) :
    P (fun x => decide (a x = b x)) := comp (prim .eq) (pair h i)

theorem le {a : X → Nat} {b : X → Nat} (h : P a) (i : P b) :
    P (fun x => decide (a x ≤ b x)) := comp (prim .le) (pair h i)

theorem lt {a : X → Nat} {b : X → Nat} (h : P a) (i : P b) :
    P (fun x => decide (a x < b x)) := comp (prim .lt) (pair h i)

theorem add {a : X → Nat} {b : X → Nat} (h : P a) (i : P b) :
    P (fun x => a x + b x) := comp (prim .add) (pair h i)

theorem sub {a : X → Nat} {b : X → Nat} (h : P a) (i : P b) :
    P (fun x => a x - b x) := comp (prim .sub) (pair h i)

theorem mul {a : X → Nat} {b : X → Nat} (h : P a) (i : P b) :
    P (fun x => a x * b x) := comp (prim .mul) (pair h i)

theorem cons {a : X → Y} {b : X → List Y} (h : P a) (i : P b) :
    P (fun x => a x :: b x) := comp (prim .cons) (pair h i)

theorem append {a : X → List Y} {b : X → List Y} (h : P a) (i : P b) :
    P (fun x => a x ++ b x) := comp (prim .append) (pair h i)

theorem index [BEq Y] [LawfulBEq Y] {a : X → List Y} {b : X → Y} (h : P a) (i : P b) :
    P (fun x => (a x).idxOf (b x)) := comp (prim .index) (pair h i)

theorem arr {a : X → Ty} {b : X → Ty} (h : P a) (i : P b) :
    P (fun x => a x ⟶ b x) := comp (prim .arr) (pair h i)

theorem close {a : X → Ctx} {b : X → Ty} (h : P a) (i : P b) :
    P (fun x => Ticket.close (a x) (b x)) := comp (prim .close) (pair h i)

theorem arrows {a : X → Ctx} {b : X → Ty} (h : P a) (i : P b) :
    P (fun x => (a x).foldr Ty.arr (b x)) := comp (prim .arrows) (pair h i)

theorem atD {l : X → List Y} {a : X → Nat} {d : X → Y} (h : P l) (i : P a) (j : P d) :
    P (fun x => ((l x)[a x]?).getD (d x)) := comp (prim .atD) (pair h (pair i j))

theorem row {k : X → Bool} {a : X → Ty} {p : X → Pos} {n : X → Nat}
    (h : P k) (i : P a) (j : P p) (l : P n) :
    P (fun x => Claim.mk (k x) (a x) (p x) (n x) []) :=
  comp (prim .row) (pair h (pair i (pair j l)))

theorem mux {b : X → Bool} {l r : X → Y} (h : P b) (i : P l) (j : P r) :
    P (fun x => if b x then l x else r x) := comp (prim .ite) (pair h (pair i j))

theorem branch {b : X → Prop} [DecidablePred b] {l r : X → Y}
    (h : P (fun x => decide (b x))) (i : P l) (j : P r) :
    P (fun x => if b x then l x else r x) := by
  simpa only [decide_eq_true_eq] using mux h i j

theorem map {xs : X → List Y} {f : X → Y → Z} (h : P xs)
    (i : P (fun p : X × Y => f p.1 p.2)) :
    P (fun x => (xs x).map (f x)) := by
  have e (x : X) (l : List Y) : l.map (f x) = l.flatMap (fun y => [f x y]) := by
    induction l <;> simp_all
  simp only [e]
  exact flat h (cons i lit)

theorem filter {xs : X → List Y} {f : X → Y → Bool} (h : P xs)
    (i : P (fun p : X × Y => f p.1 p.2)) :
    P (fun x => (xs x).filter (f x)) := by
  have e (x : X) (l : List Y) :
      l.filter (f x) = l.flatMap (fun y => if f x y then [y] else []) := by
    induction l with
    | nil => rfl
    | cons y l ih => cases t : f x y <;> simp [t,ih]
  simp only [e]
  exact flat h (mux i (cons (snd input) lit) lit)

theorem maximum {a b : X → Nat} (h : P a) (i : P b) :
    P (fun x => max (a x) (b x)) := by
  have t : (fun x => max (a x) (b x)) = (fun x => if a x ≤ b x then b x else a x) := by
    funext x
    split <;> omega
  rw [t]
  exact branch (le h i) i h

end Ticket.Complexity.P

/- Ticket/Weights.lean -/

/-! Polynomial bounds for every instruction, in the stated tree encoding. -/
namespace Ticket.Complexity
open Certificate Boundary

variable {X Y : Type} [Data X] [Data Y]

@[simp] theorem wNat (n : Nat) : weight n = n := rfl
@[simp] theorem wBool (b : Bool) : weight b = 1 := rfl
@[simp] theorem wTy (a : Ty) : weight a = bits a := rfl
@[simp] theorem wClaim (q : Claim) : weight q =
    bits q.ty + (q.top.1 + bits q.top.2 + 1) + q.ht + 4 +
      volume (fun p : Pos => p.1 + bits p.2 + 1) q.need := rfl
@[simp] theorem wPair (x : X) (y : Y) : weight (x,y) = weight x + weight y + 1 := rfl
@[simp] theorem wInl (x : X) : weight (@Sum.inl X Y x) = weight x + 1 := rfl
@[simp] theorem wInr (y : Y) : weight (@Sum.inr X Y y) = weight y + 1 := rfl
theorem wList (l : List X) : weight l = volume weight l := rfl

@[simp] theorem wNil : weight ([] : List X) = 0 := rfl
@[simp] theorem wCons (x : X) (l : List X) : weight (x::l) = weight x + 1 + weight l := by
  simp only [wList, volume, List.map_cons, List.sum_cons]

@[simp] theorem wAppend (l r : List X) : weight (l ++ r) = weight l + weight r := by
  simp only [wList,volume,List.map_append,List.sum_append]

theorem wLength (l : List X) : l.length ≤ weight l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih => rw [List.length_cons,wCons]; omega

theorem wMem {x : X} {l : List X} (i : x ∈ l) : weight x ≤ weight l := by
  induction l with
  | nil => cases i
  | cons y l ih =>
    rw [wCons]
    rcases List.mem_cons.mp i with h|h
    · subst x; omega
    · have := ih h; omega

theorem wEach {l : List X} {m : Nat} (h : ∀ x ∈ l, weight x ≤ m) :
    weight l ≤ l.length * (m+1) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have i := h y (.head _)
    have j := ih (fun x u => h x (.tail _ u))
    rw [wCons,List.length_cons,Nat.succ_mul]
    omega

theorem wSubs (a : Ty) : a.subs.length ≤ bits a ∧ ∀ b ∈ a.subs, bits b ≤ bits a := by
  induction a with
  | atom n => simp [bits,Ty.subs]
  | arr a b ih jh =>
    simp only [bits, Ty.subs, List.length_cons, List.length_append]
    constructor
    · omega
    · intro t i
      rcases List.mem_cons.mp i with rfl|i
      · rw [bits]; exact Nat.le_refl _
      · rcases List.mem_append.mp i with i|i
        · have := ih.2 _ i; omega
        · have := jh.2 _ i; omega

theorem wSpine (a : Ty) : a.order ≤ bits a ∧ weight (binders a) + bits (result a) = bits a := by
  induction a with
  | atom => simp [Ty.order,binders,result]
  | arr a b ih jh =>
    simp only [Ty.order,bits,binders,wAppend,wCons,wTy,wNil,result]
    omega

theorem wNumber (z : Ctx) (p : Pos) (i : p ∈ number z) :
    weight p ≤ weight z * 2 + 1 := by
  induction z with
  | nil => cases i
  | cons x z ih =>
    rw [wCons]
    rcases List.mem_cons.mp i with rfl|i
    · rw [wPair,wNat]
      have := wLength z
      omega
    · have := ih i; omega

theorem wClose (z : Ctx) (a : Ty) : bits (close z a) = weight z + bits a ∧
    bits (z.foldr Ty.arr a) = weight z + bits a := by
  induction z generalizing a with
  | nil => simp [close]
  | cons x z ih =>
    rw [close,List.foldr_cons,(ih _).1,bits,bits,(ih _).2,wCons,wTy]
    omega

def square (n : Nat) := (n+4) * (2*n+4)

theorem small_square (n : Nat) : 2*n+4 ≤ square n :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem wProduct (p : X × Y) : weight p = weight p.1 + weight p.2 + 1 := rfl

set_option maxHeartbeats 800000 in
theorem Op.size {f : X → Y} (h : Op f) (x : X) :
    weight (f x) ≤ square (weight x) := by
  cases h with
  | mul =>
    obtain ⟨a,b⟩ := x
    simp only [wPair,wNat,square]
    apply Nat.mul_le_mul <;> omega
  | range =>
    apply Nat.le_trans (wEach (m := x) (fun y i => by
      rw [wNat]; exact Nat.le_of_lt (List.mem_range.mp i)))
    rw [List.length_range,wNat,square]
    apply Nat.mul_le_mul <;> omega
  | subs =>
    apply Nat.le_trans (wEach (m := bits x) (wSubs x).2)
    rw [wTy,square]
    have := (wSubs x).1
    apply Nat.mul_le_mul <;> omega
  | number =>
    apply Nat.le_trans (wEach (wNumber x))
    rw [number_length,square]
    have := wLength x
    apply Nat.mul_le_mul <;> omega
  | index =>
    exact Nat.le_trans List.idxOf_le_length (Nat.le_trans (wLength x.1)
      (Nat.le_trans (by rw [wProduct]; omega) (small_square _)))
  | len => exact Nat.le_trans (wLength _) (Nat.le_trans (by omega) (small_square _))
  | atD =>
    obtain ⟨l,i,y⟩ := x
    apply Nat.le_trans _ (small_square _)
    simp only [wPair]
    cases h : l[i]? with
    | none => change weight y ≤ _; omega
    | some t =>
      have := wMem (List.mem_of_getElem? h)
      change weight t ≤ _
      omega
  | atom =>
    apply Nat.le_trans _ (small_square _)
    simp only [wTy,bits,wNat]
    have := Nat.log2_le_self x
    omega
  | order | spine | finalTy =>
    have := wSpine x
    apply Nat.le_trans _ (small_square _)
    simp only [wTy,wNat]
    omega
  | ite =>
    apply Nat.le_trans _ (small_square _)
    simp only [wProduct,wBool]
    split <;> omega
  | _ =>
    apply Nat.le_trans _ (small_square _)
    simp only [wClaim,wProduct,wTy,wBool,wNat,wInl,wInr,wCons,wAppend,bits,
      (wClose _ _).1,(wClose _ _).2,volume,List.map_nil,List.sum_nil]
    omega

end Ticket.Complexity

/- Ticket/Time.lean -/

/-! An operational cost for tree programs. Charge copies at inputs and
literals, a cubic allowance per primitive, constant work to link pairs
and branch, and one visit per list cell plus the work of each body.
Concatenating a newly returned list can reuse its owned spine. -/
namespace Ticket.Complexity

inductive Poly where
  | arg
  | lit (n : Nat)
  | add (p q : Poly)
  | mul (p q : Poly)
  | comp (p q : Poly)

def Poly.run : Poly → Nat → Nat
  | .arg, n => n
  | .lit i, _ => i
  | .add p q, n => p.run n + q.run n
  | .mul p q, n => p.run n * q.run n
  | .comp p q, n => p.run (q.run n)

theorem Poly.mono (p : Poly) {m n : Nat} (l : m ≤ n) : p.run m ≤ p.run n := by
  induction p generalizing m n with
  | arg => exact l
  | lit _ => exact .refl
  | add _ _ ih jh => exact Nat.add_le_add (ih l) (jh l)
  | mul _ _ ih jh => exact Nat.mul_le_mul (ih l) (jh l)
  | comp _ _ ih jh => exact ih (jh l)

def cube (n : Nat) := square n * (n+4)

def ticks : {X Y : Type} → [Data X] → [Data Y] → {f : X → Y} → Program f → X → Nat
  | _, _, _, _, _, @Program.input X i, x => @weight X i x + 1
  | _, _, _, _, _, @Program.lit _ Y _ i y, _ => @weight Y i y + 1
  | _, _, _, _, _, @Program.prim X _ i _ _ _, x => cube (@weight X i x)
  | _, _, _, _, _, @Program.pair _ _ _ _ _ _ _ _ l r, x => ticks l x + ticks r x + 1
  | _, _, _, _, _, @Program.seq _ _ _ _ _ _ _ f p q, x => ticks q x + ticks p (f x) + 1
  | _, _, _, _, _, @Program.split _ _ _ _ _ _ _ _ p q, x => Sum.elim (ticks p) (ticks q) x + 1
  | _, _, _, _, _, @Program.flat _ _ _ _ _ _ xs _ p q, x =>
    ticks p x + volume (fun y => ticks q (x,y)) (xs x) + 1

variable {X Y : Type} [Data X] [Data Y] {f : X → Y}

omit [Data X] in
theorem flat_bound (xs : List X) (t : X → Nat) (g : X → List Y)
    (n : Nat) (b : ∀ x ∈ xs, t x + weight (g x) ≤ n) :
    volume t xs + weight (xs.flatMap g) ≤ xs.length * (n+1) := by
  induction xs with
  | nil => simp [volume]
  | cons x xs ih =>
    have i := b x (.head _)
    have j := ih (fun y h => b y (.tail _ h))
    rw [show volume t (x::xs) = t x + 1 + volume t xs by simp [volume],
      List.flatMap_cons,wAppend,List.length_cons,Nat.succ_mul]
    omega

open Poly in
theorem polynomial (p : Program f) :
    ∃ q : Poly, ∀ x, ticks p x + weight (f x) ≤ q.run (weight x) := by
  induction p with
  | input =>
    refine ⟨add (add arg arg) (lit 1),?_⟩
    intro x; rw [ticks]; simp only [run]; omega
  | lit y =>
    refine ⟨lit (weight y + 1 + weight y),?_⟩
    intro x; rw [ticks,run]; exact Nat.le_refl _
  | prim h =>
    let s := mul (add arg (lit 4)) (add (mul (lit 2) arg) (lit 4))
    refine ⟨add (mul s (add arg (lit 4))) s,?_⟩
    intro x; rw [ticks]
    exact Nat.add_le_add (Nat.le_refl _) (h.size x)
  | pair _ _ ih jh =>
    obtain ⟨l,i⟩ := ih
    obtain ⟨r,j⟩ := jh
    refine ⟨add (add l r) (lit 2),?_⟩
    intro x
    have := i x
    have := j x
    rw [ticks,wPair]; simp only [run]; omega
  | @seq _ _ _ _ _ _ g f _ _ ih jh =>
    obtain ⟨l,i⟩ := ih
    obtain ⟨r,j⟩ := jh
    refine ⟨add (add r (comp l r)) (lit 1),?_⟩
    intro x
    have a := j x
    have b := Nat.le_trans (i (f x)) (l.mono (show weight (f x) ≤ r.run (weight x) by omega))
    rw [ticks]; simp only [run]; omega
  | split _ _ ih jh =>
    obtain ⟨l,i⟩ := ih
    obtain ⟨r,j⟩ := jh
    refine ⟨add (add l r) (lit 1),?_⟩
    intro x; rw [ticks]
    cases x with
    | inl x =>
      have := Nat.le_trans (i x) (l.mono (show weight x ≤ weight x + 1 by omega))
      simp only [Sum.elim_inl,wInl,run]; omega
    | inr x =>
      have := Nat.le_trans (j x) (r.mono (show weight x ≤ weight x + 1 by omega))
      simp only [Sum.elim_inr,wInr,run]; omega
  | @flat _ _ _ _ _ _ xs g p t ih jh =>
    obtain ⟨l,i⟩ := ih
    obtain ⟨r,j⟩ := jh
    let inner := comp r (add (add arg l) (lit 1))
    refine ⟨add (add l (mul l (add inner (lit 1)))) (lit 1),?_⟩
    intro x
    have a := i x
    have b : (xs x).length ≤ l.run (weight x) := Nat.le_trans (wLength _) (by omega)
    have c := flat_bound (xs x) (fun y => ticks t (x,y)) (g x) (inner.run (weight x))
      (fun y e => Nat.le_trans (j (x,y)) (r.mono (show weight (x,y) ≤
        weight x + l.run (weight x) + 1 by rw [wPair]; have := wMem e; omega)))
    have := Nat.le_trans c (Nat.mul_le_mul_right _ b)
    rw [ticks]; simp only [run]; omega

theorem P.bound (h : P f) :
    ∃ p : Program f, ∃ q : Poly, ∀ x, ticks p x + weight (f x) ≤ q.run (weight x) := by
  obtain ⟨p⟩ := h
  exact ⟨p, polynomial p⟩

end Ticket.Complexity

/- Ticket/Logic.lean -/

/-! A descriptive model of NP. A fixed formula queries a guessed Boolean
relation. All quantifier domains and query addresses are computed solely
from the input and the bound variables by finite list programs. -/
namespace Ticket.Complexity

abbrev Test (X V : Type) := X → (V → Bool) → Prop

inductive FO (V : Type) [Data V] : {X : Type} → [Data X] → Test X V → Prop where
  | pure {X : Type} [Data X] {p : X → Bool} (h : P p) : FO V (fun x _ => p x = true)
  | bit {X : Type} [Data X] {a : X → V} (h : P a) : FO V (fun x g => g (a x) = true)
  | neg {X : Type} [Data X] {R : Test X V} (h : FO V R) : FO V (fun x g => ¬ R x g)
  | disj {X : Type} [Data X] {R S : Test X V} (h : FO V R) (i : FO V S) :
      FO V (fun x g => R x g ∨ S x g)
  | ex {X Y : Type} [Data X] [Data Y] {xs : X → List Y} {R : X → Y → (V → Bool) → Prop}
      (h : P xs) (i : FO V (fun p : X × Y => R p.1 p.2)) :
      FO V (fun x g => ∃ y ∈ xs x, R x y g)

variable {X Y Z V : Type} [Data X] [Data Y] [Data Z] [Data V]

def NP (L : X → Prop) : Prop :=
  ∃ (V : Type) (d : Data V) (R : Test X V),
    @FO V d X _ R ∧ ∀ x, L x ↔ ∃ g, R x g

def coNP (L : X → Prop) := NP (fun x => ¬ L x)

def Reduces (L : X → Prop) (M : Y → Prop) : Prop :=
  ∃ f : X → Y, P f ∧ ∀ x, L x ↔ M (f x)

def Complete (C : {A : Type} → [Data A] → (A → Prop) → Prop) (L : X → Prop) :=
  C L ∧ ∀ (Y : Type) [Data Y] (M : Y → Prop), C M → Reduces M L

theorem Reduces.trans {L : X → Prop} {M : Y → Prop} {N : Z → Prop}
    (h : Reduces L M) (i : Reduces M N) : Reduces L N := by
  obtain ⟨f,p,a⟩ := h
  obtain ⟨g,q,b⟩ := i
  exact ⟨_,q.comp p,fun x => (a x).trans (b _)⟩

theorem Reduces.resources {L : X → Prop} {M : Y → Prop} (h : Reduces L M) :
    ∃ (f : X → Y) (t : Program f) (p : Poly),
      (∀ x, ticks t x + weight (f x) ≤ p.run (weight x)) ∧ ∀ x, L x ↔ M (f x) := by
  obtain ⟨f,q,b⟩ := h
  obtain ⟨t,p,i⟩ := q.bound
  exact ⟨f,t,p,i,b⟩

namespace FO
variable {R S : Test X V}

theorem equiv (h : FO V R) (e : ∀ x g, R x g ↔ S x g) : FO V S :=
  (show R = S by funext x g; exact propext (e x g)) ▸ h

theorem test {p : X → Prop} [DecidablePred p] (h : P (fun x => decide (p x))) :
    FO V (fun x _ => p x) := (pure h).equiv fun _ _ => decide_eq_true_iff

theorem conj (h : FO V R) (i : FO V S) : FO V (fun x g => R x g ∧ S x g) :=
  (neg (disj (neg h) (neg i))).equiv fun _ _ => by simp

theorem imp (h : FO V R) (i : FO V S) : FO V (fun x g => R x g → S x g) :=
  (disj (neg h) i).equiv fun _ _ => by apply Iff.intro <;> grind

theorem all {xs : X → List Y} {T : X → Y → (V → Bool) → Prop}
    (h : P xs) (i : FO V (fun p : X × Y => T p.1 p.2)) :
    FO V (fun x g => ∀ y ∈ xs x, T x y g) :=
  (neg (ex (R := fun x y g => ¬ T x y g) h (neg i))).equiv fun _ _ => by simp

end FO
end Ticket.Complexity

/- Ticket/Clauses.lean -/

/-! Gates as clauses, including the empty disjunction. Sign true means
positive. Auxiliary wires occupy the right side of a disjoint sum. -/
namespace Ticket.Complexity

abbrev Clause (V : Type) := List (V × Bool)
abbrev CNF (V : Type) := List (Clause V)
variable {V W A B X : Type}

def Holds (g : V → Bool) (c : Clause V) := ∃ t ∈ c, g t.1 = t.2
def Models (g : V → Bool) (s : CNF V) := ∀ c ∈ s, Holds g c
def Satisfies (s : CNF V) := ∃ g, Models g s

def wire (a : V) (c : Clause V) : CNF V :=
  ((a,false)::c) :: c.map (fun t => [(a,true),(t.1,!t.2)])

def rename (f : V → W) (s : CNF V) : CNF W :=
  s.map (fun c => c.map (fun t => (f t.1,t.2)))

@[simp] theorem holds_cons (g : V → Bool) (a : V) (b : Bool) (c : Clause V) :
    Holds g ((a,b)::c) ↔ g a = b ∨ Holds g c := by simp [Holds]

@[simp] theorem holds_nil (g : V → Bool) : ¬ Holds g [] := by simp [Holds]

@[simp] theorem models_cons (g : V → Bool) (c : Clause V) (s : CNF V) :
    Models g (c::s) ↔ Holds g c ∧ Models g s := by simp [Models]

@[simp] theorem models_append (g : V → Bool) (s t : CNF V) :
    Models g (s ++ t) ↔ Models g s ∧ Models g t := by simp [Models]; grind

@[simp] theorem models_nil (g : V → Bool) : Models g [] := by simp [Models]

@[simp] theorem models_flat {Y : Type} (g : V → Bool) (ys : List Y) (f : Y → CNF V) :
    Models g (ys.flatMap f) ↔ ∀ y ∈ ys, Models g (f y) := by simp [Models]; grind

theorem models_rename (f : V → W) (g : W → Bool) (s : CNF V) :
    Models g (rename f s) ↔ Models (fun v => g (f v)) s := by
  simp only [Models,Holds,rename,List.forall_mem_map]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  constructor
  · rintro ⟨t,i,h⟩
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp i
    exact ⟨p,m,h⟩
  · rintro ⟨p,m,h⟩
    exact ⟨_,List.mem_map.mpr ⟨p,m,rfl⟩,h⟩

theorem models_wire (a : V) (c : Clause V) (g : V → Bool) :
    Models g (wire a c) ↔ (g a = true ↔ Holds g c) := by
  rw [wire,models_cons,holds_cons]
  simp only [Models,List.forall_mem_map,holds_cons,holds_nil,or_false]
  cases h : g a with
  | true => simp
  | false =>
    simp only [true_or,true_and,Bool.false_eq_true,false_or,false_iff,Holds,
      not_exists,not_and]
    apply forall_congr'
    intro t
    apply forall_congr'
    intro _
    cases g t.1 <;> cases t.2 <;> simp

def liftName (f : A → B) : Sum V A → Sum V B := Sum.elim Sum.inl (fun a => .inr (f a))

theorem models_lift (f : A → B) (g : V → Bool) (h : B → Bool) (s : CNF (Sum V A)) :
    Models (Sum.elim g h) (rename (liftName f) s) ↔
    Models (Sum.elim g (fun a => h (f a))) s := by
  rw [models_rename]
  apply Iff.of_eq
  apply congrArg (fun k => Models k s)
  funext x
  cases x <;> rfl

variable [Data V] [Data W] [Data A] [Data B] [Data X]

theorem P.wire {a : X → V} {c : X → Clause V} (i : P a) (j : P c) :
    P (fun x => wire (a x) (c x)) := by
  unfold Complexity.wire
  apply P.cons (P.cons (i.pair P.lit) j)
  apply P.map j
  apply P.cons (P.pair (i.comp P.input.fst) P.lit)
  apply P.cons _ P.lit
  apply P.pair P.input.snd.fst
  have e : (fun p : X × V × Bool => !p.2.2) =
      (fun p => if p.2.2 then false else true) := by
    funext p; cases k : p.2.2 <;> rfl
  rw [e]
  exact P.mux P.input.snd.snd P.lit P.lit

theorem P.rename {f : V → W} {s : X → CNF V} (h : P f) (i : P s) :
    P (fun x => rename f (s x)) := by
  unfold Complexity.rename
  apply P.map i
  apply P.map P.input.snd
  exact P.pair (h.comp P.input.snd.fst) P.input.snd.snd

theorem P.liftName {f : A → B} (h : P f) : P (liftName (V := V) f) :=
  P.split P.input.inl h.inr

end Ticket.Complexity

/- Ticket/Circuit.lean -/

/-! Tseitin translation. Each gate name includes its entire environment.
The extension invariant is simultaneous over all environments, so even
coincident names in a bounded quantification cause no conflict. -/
namespace Ticket.Complexity

variable {X V A B Y : Type} [Data X] [Data V] [Data A] [Data B] [Data Y]

structure Circuit (V A : Type) [Data V] [Data A] (R : Test X V) where
  out : X → A
  rules : X → CNF (Sum V A)
  address : P out
  generate : P rules
  read : ∀ x g h, Models (Sum.elim g h) (rules x) → (h (out x) = true ↔ R x g)
  extend : ∀ g, ∃ h, ∀ x, Models (Sum.elim g h) (rules x)

namespace Circuit

variable {R S : Test X V}

def test {p : X → Bool} (h : P p) : Circuit V X (fun x _ => p x = true) where
  out x := x
  rules x := [[(.inr x,p x)]]
  address := .input
  generate := .cons (.cons (.pair (.inr .input) h) .lit) .lit
  read := by intro x g k i; simp at i; rw [i]
  extend := by intro g; exact ⟨p,fun x => by simp⟩

def bit {a : X → V} (h : P a) : Circuit V X (fun x g => g (a x) = true) where
  out x := x
  rules x := wire (.inr x) [(.inl (a x),true)]
  address := .input
  generate := .wire (.inr .input) (.cons (.pair (.inl h) .lit) .lit)
  read := by intro x g k i; simpa [models_wire] using i
  extend := by intro g; exact ⟨fun x => g (a x),fun x => by simp [models_wire]⟩

def neg (c : Circuit V A R) : Circuit V (Sum X A) (fun x g => ¬ R x g) where
  out x := .inl x
  rules x := rename (liftName Sum.inr) (c.rules x) ++
    wire (.inr (.inl x)) [(.inr (.inr (c.out x)),false)]
  address := .inl .input
  generate := by
    apply P.append
    · exact .rename (.liftName (.inr .input)) c.generate
    · apply P.wire
      · exact .inr (.inl .input)
      · apply P.cons
        · exact .pair c.address.inr.inr .lit
        · exact .lit
  read := by
    intro x g k i
    simp only [models_append,models_lift,models_wire,holds_cons,holds_nil,or_false,
      Sum.elim_inr] at i
    rw [i.2,← c.read x g _ i.1]
    simp
  extend := by
    intro g
    obtain ⟨k,i⟩ := c.extend g
    refine ⟨Sum.elim (fun x => !k (c.out x)) k,fun x => ?_⟩
    simp [models_lift,models_wire,i]

def disj (c : Circuit V A R) (d : Circuit V B S) :
    Circuit V (Sum X (Sum A B)) (fun x g => R x g ∨ S x g) where
  out x := .inl x
  rules x := rename (liftName (fun a => .inr (.inl a))) (c.rules x) ++
    rename (liftName (fun b => .inr (.inr b))) (d.rules x) ++
    wire (.inr (.inl x)) [(.inr (.inr (.inl (c.out x))),true),
      (.inr (.inr (.inr (d.out x))),true)]
  address := .inl .input
  generate := by
    apply P.append
    · apply P.append
      · exact .rename (.liftName (.inr (.inl .input))) c.generate
      · exact .rename (.liftName (.inr (.inr .input))) d.generate
    · apply P.wire
      · exact .inr (.inl .input)
      · apply P.cons
        · exact .pair c.address.inl.inr.inr .lit
        · apply P.cons
          · exact .pair d.address.inr.inr.inr .lit
          · exact .lit
  read := by
    intro x g k i
    simp only [models_append,models_lift,models_wire,holds_cons,holds_nil,or_false,
      Sum.elim_inr] at i
    rw [i.2,← c.read x g _ i.1.1,← d.read x g _ i.1.2]
  extend := by
    intro g
    obtain ⟨k,i⟩ := c.extend g
    obtain ⟨l,j⟩ := d.extend g
    refine ⟨Sum.elim (fun x => k (c.out x) || l (d.out x)) (Sum.elim k l),fun x => ?_⟩
    simp [models_lift,models_wire,i,j]

def ex {xs : X → List Y} {T : X → Y → (V → Bool) → Prop} (h : P xs)
    (c : Circuit V A (fun p : X × Y => T p.1 p.2)) :
    Circuit V (Sum X A) (fun x g => ∃ y ∈ xs x, T x y g) where
  out x := .inl x
  rules x := (xs x).flatMap (fun y => rename (liftName Sum.inr) (c.rules (x,y))) ++
    wire (.inr (.inl x)) ((xs x).map (fun y => (.inr (.inr (c.out (x,y))),true)))
  address := .inl .input
  generate := by
    apply P.append
    · apply P.flat h
      exact .rename (.liftName (.inr .input)) c.generate
    · apply P.wire (.inr (.inl .input))
      apply P.map h
      exact .pair c.address.inr.inr .lit
  read := by
    intro x g k i
    simp only [models_append,models_flat,models_lift,models_wire,Sum.elim_inr] at i
    rw [i.2]
    constructor
    · rintro ⟨p,m,b⟩
      obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
      exact ⟨y,j,(c.read (x,y) g _ (i.1 y j)).mp b⟩
    · rintro ⟨y,j,b⟩
      exact ⟨_,List.mem_map.mpr ⟨y,j,rfl⟩,(c.read (x,y) g _ (i.1 y j)).mpr b⟩
  extend := by
    intro g
    obtain ⟨k,i⟩ := c.extend g
    refine ⟨Sum.elim (fun x => (xs x).any (fun y => k (c.out (x,y)))) k,fun x => ?_⟩
    simp only [models_append,models_flat,models_lift,models_wire,Sum.elim_inr,Sum.elim_inl,List.any_eq_true]
    refine ⟨fun y _ => i (x,y),?_⟩
    constructor
    · rintro ⟨y,j,b⟩
      exact ⟨_,List.mem_map.mpr ⟨y,j,rfl⟩,b⟩
    · rintro ⟨p,m,b⟩
      obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
      exact ⟨y,j,b⟩

end Circuit

end Ticket.Complexity

/- Ticket/Satisfiability.lean -/

/-! Source completeness in the descriptive model, without taking a
satisfiability theorem as a hypothesis. -/
namespace Ticket.Complexity

variable {X V A : Type} [Data X] [Data V] [Data A] {R : Test X V}

theorem FO.compile (r : FO V R) :
    ∃ (A : Type) (d : Data A), Nonempty (@Circuit X _ V A _ d R) := by
  induction r with
  | pure i => exact ⟨_,_,⟨Circuit.test i⟩⟩
  | bit i => exact ⟨_,_,⟨Circuit.bit i⟩⟩
  | neg _ ih =>
    obtain ⟨A,d,⟨c⟩⟩ := ih
    exact ⟨_,_,⟨c.neg⟩⟩
  | disj _ _ ih jh =>
    obtain ⟨A,d,⟨c⟩⟩ := ih
    obtain ⟨B,e,⟨b⟩⟩ := jh
    exact ⟨_,_,⟨c.disj b⟩⟩
  | ex h _ ih =>
    obtain ⟨A,d,⟨c⟩⟩ := ih
    exact ⟨_,_,⟨c.ex h⟩⟩

def Circuit.query (c : Circuit V A R) (x : X) : CNF (Sum V A) :=
  [(.inr (c.out x),true)] :: c.rules x

theorem Circuit.queryP (c : Circuit V A R) : P c.query := by
  unfold query
  apply P.cons _ c.generate
  exact P.cons (P.pair c.address.inr P.lit) P.lit

theorem Circuit.correct (c : Circuit V A R) (x : X) :
    (∃ g, R x g) ↔ Satisfies (c.query x) := by
  constructor
  · rintro ⟨g,b⟩
    obtain ⟨h,m⟩ := c.extend g
    exact ⟨Sum.elim g h,(models_cons _ _ _).mpr
      ⟨⟨_,.head _,(c.read x g h (m x)).mpr b⟩,m x⟩⟩
  · rintro ⟨a,h⟩
    let g := fun v => a (.inl v)
    let t := fun y => a (.inr y)
    have e : a = Sum.elim g t := by funext v; cases v <;> rfl
    rw [e] at h
    simp only [query,models_cons,holds_cons,holds_nil,or_false,Sum.elim_inr] at h
    exact ⟨g,(c.read x g t h.2).mp h.1⟩

theorem NP.toCNF {L : X → Prop} (h : NP L) :
    ∃ (W : Type) (d : Data W), @Reduces X (CNF W) _ (.list (.list (.prod d .bool)))
      L Satisfies := by
  obtain ⟨V,v,R,r,e⟩ := h
  obtain ⟨A,d,⟨c⟩⟩ := r.compile
  exact ⟨_,.sum v d,c.query,c.queryP,fun x => (e x).trans (c.correct x)⟩

theorem satisfies_np (V : Type) [Data V] : NP (@Satisfies V) := by
  refine ⟨V,inferInstance,fun s g => Models g s,?_,fun _ => Iff.rfl⟩
  unfold Models Holds
  apply FO.all P.input
  apply FO.ex P.input.snd
  have p : FO V (fun q : (CNF V × Clause V) × V × Bool =>
      fun g => g q.2.1 = true) := .bit P.input.snd.fst
  have t : FO V (fun q : (CNF V × Clause V) × V × Bool =>
      fun _ => q.2.2 = true) := .pure P.input.snd.snd
  apply ((p.conj t).disj (p.neg.conj t.neg)).equiv
  intro q g
  cases g q.2.1 <;> cases q.2.2 <;> simp

end Ticket.Complexity

/- Ticket/Names.lean -/

/-! Compress arbitrary wire names to unary indices of literal occurrences.
The first occurrence is canonical even with repeated names or clauses. -/
namespace Ticket.Complexity
variable {V : Type}

def names (s : CNF V) : List V := s.flatMap (fun c => c.map Prod.fst)

theorem named {s : CNF V} {c : Clause V} {l : V × Bool} (i : c ∈ s) (m : l ∈ c) :
    l.1 ∈ names s := List.mem_flatMap.mpr ⟨c,i,List.mem_map.mpr ⟨l,m,rfl⟩⟩

theorem namesP [Data V] : P (@names V) := by
  unfold names
  apply P.flat P.input
  apply P.map P.input.snd
  exact P.input.snd.fst

section
variable [BEq V] [LawfulBEq V]

def indexed (s : CNF V) := rename (names s).idxOf s

theorem indexedP [Data V] : P (@indexed V _) := by
  unfold indexed rename
  apply P.map P.input
  apply P.map P.input.snd
  apply P.pair _ P.input.snd.snd
  exact P.index (namesP.comp P.input.fst.fst) P.input.snd.fst

theorem indexed_iff (s : CNF V) : Satisfies s ↔ Satisfies (indexed s) := by
  unfold indexed Satisfies
  simp only [models_rename]
  constructor
  · rintro ⟨g,m⟩
    refine ⟨fun i => ((names s)[i]?.map g).getD false,?_⟩
    intro c k
    obtain ⟨l,j,b⟩ := m c k
    have t := List.idxOf_lt_length_of_mem (named k j)
    refine ⟨l,j,?_⟩
    simp only [List.getElem?_eq_getElem t,List.getElem_idxOf t]
    exact b
  · rintro ⟨g,m⟩
    exact ⟨_,m⟩

theorem indices_in_range {s : CNF V} {c : Clause Nat} {l : Nat × Bool}
    (i : c ∈ indexed s) (m : l ∈ c) : l.1 < (names s).length := by
  obtain ⟨c',j,rfl⟩ := List.mem_map.mp i
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
  exact List.idxOf_lt_length_of_mem (named j k)

end

/-- A single source problem for all input sorts and all witness sorts. -/
theorem cnf_complete : Complete NP (@Satisfies Nat) := by
  refine ⟨satisfies_np Nat,?_⟩
  intro X d L h
  obtain ⟨V,v,i⟩ := h.toCNF
  classical
  exact i.trans ⟨indexed,indexedP,indexed_iff⟩

end Ticket.Complexity

/- Ticket/Verifier.lean -/

/-! An operational upper bound. A finite Boolean word suffices even when
the logical presentation quantifies over a relation on an infinite sort. -/
namespace Ticket.Complexity

abbrev CertificateWord := List Bool

def lookup (w : CertificateWord) (i : Nat) : Bool := (w[i]?).getD false

def misses (w : CertificateWord) (c : Clause Nat) :=
  decide ((c.filter (fun l => decide (lookup w l.1 = l.2))).length = 0)

def verifyWord (x : CNF Nat × CertificateWord) :=
  decide (((indexed x.1).filter (misses x.2)).length = 0)

theorem verifierP : P verifyWord := by
  unfold verifyWord misses lookup
  apply P.eq _ P.lit
  apply P.len
  apply P.filter (indexedP.comp P.input.fst)
  apply P.eq _ P.lit
  apply P.len
  apply P.filter P.input.snd
  exact P.eq (P.atD P.input.fst.fst.snd P.input.snd.fst P.lit) P.input.snd.snd

theorem verified (s : CNF Nat) (w : CertificateWord) :
    verifyWord (s,w) = true ↔ Models (lookup w) (indexed s) := by
  simp only [verifyWord,decide_eq_true_eq,List.length_eq_zero_iff,
    List.filter_eq_nil_iff,misses,Models,Holds,
    Classical.not_forall,exists_prop,Classical.not_not]

theorem word_iff (s : CNF Nat) :
    Satisfies s ↔ ∃ w : CertificateWord, w.length ≤ (names s).length ∧ verifyWord (s,w) = true := by
  rw [indexed_iff s]
  constructor
  · rintro ⟨g,m⟩
    let w := (List.range (names s).length).map g
    refine ⟨w,by simp [w],(verified s w).mpr ?_⟩
    intro c h
    obtain ⟨l,j,b⟩ := m c h
    have i := indices_in_range h j
    have r : l.1 < w.length := by simpa [w] using i
    exact ⟨l,j,by rw [lookup,List.getElem?_eq_getElem r]; simpa [w] using b⟩
  · rintro ⟨w,_,v⟩
    exact ⟨_,(verified s w).mp v⟩

theorem word_weight (w : CertificateWord) : weight w = 2 * w.length := by
  induction w with
  | nil => simp
  | cons x w ih => rw [wCons,wBool,ih,List.length_cons]; omega

/-- The same program works on all inputs. Both bounds depend only on
the input weight, even for rejected guesses within the length bound. -/
def ShortVerifier {X : Type} [Data X] (L : X → Prop) :=
  ∃ (f : X × CertificateWord → Bool) (v : Program f) (r t : Poly),
    (∀ x, L x ↔ ∃ w : CertificateWord, w.length ≤ r.run (weight x) ∧ f (x,w) = true) ∧
    ∀ x w, w.length ≤ r.run (weight x) → ticks v (x,w) ≤ t.run (weight x)

theorem NP.short {X : Type} [Data X] {L : X → Prop} (h : NP L) : ShortVerifier L := by
  obtain ⟨f,p,e⟩ := cnf_complete.2 X L h
  obtain ⟨_,r,i⟩ := (namesP.len.comp p).bound
  have v : P (fun x : X × CertificateWord => verifyWord (f x.1,x.2)) :=
    verifierP.comp ((p.comp P.input.fst).pair P.input.snd)
  obtain ⟨d,t,j⟩ := v.bound
  refine ⟨_,d,r,.comp t (.add (.add .arg (.mul (.lit 2) r)) (.lit 1)),?_,?_⟩
  · intro x
    rw [e,word_iff]
    constructor
    · rintro ⟨w,b,a⟩
      have l := i x
      rw [wNat] at l
      exact ⟨w,by omega,a⟩
    · rintro ⟨w,_,a⟩
      exact (word_iff _).mp ((indexed_iff _).mpr ⟨_,(verified _ w).mp a⟩)
  · intro x w b
    have k := Nat.le_trans (Nat.le_add_right _ _) (j (x,w))
    apply Nat.le_trans k (t.mono _)
    simp only [wPair,word_weight,Poly.run]
    omega

end Ticket.Complexity

/- Ticket/SatDefs.lean -/

/-! A finite set-cover presentation of the order-two hardness family.

The environment is numbered newest first.  Its entries are positions, not
types: two positions may have the same type but still remain distinct. -/
namespace Ticket.Sat

open Ticket
open Ticket.Body

abbrev Hit := Nat → Bool → List Nat

def ValidHit (n k : Nat) (hit : Hit) : Prop :=
  ∀ i, i < n → ∀ s, ∀ j ∈ hit i s, j < k

def Satisfiable (n k : Nat) (hit : Hit) : Prop :=
  ∃ assignment : Nat → Bool,
    ∀ j, j < k → ∃ i, i < n ∧ j ∈ hit i (assignment i)

def atomR : Nat := 0
def atomD : Nat := 1
def atomY : Nat := 2
def atomZ : Nat := 3
def atomS (i : Nat) : Nat := 4 + i
def atomC (n j : Nat) : Nat := 4 + n + j
def atomL (n k j : Nat) : Nat := 4 + n + k + j

def rId (n k : Nat) : Nat := 3 * k + 4 + 2 * n
def gId (n k : Nat) : Nat := 3 * k + 3 + 2 * n
def fId (_n k i : Nat) (s : Bool) : Nat :=
  3 * k + 3 + 2 * i + (if s then 1 else 0)
def oId (_n k j : Nat) : Nat := 2 * k + 3 + j
def dId (_n k j : Nat) : Nat := k + 3 + j
def cId (_n _k j : Nat) : Nat := j + 1
def y0Id (_n k : Nat) : Nat := k + 2
def zId (_n k : Nat) : Nat := k + 1
def y1Id (_n _k : Nat) : Nat := 0

def env (n k : Nat) : List Nat := List.range (3 * k + 5 + 2 * n)

def arrowList (xs : List Ty) (r : Ty) : Ty :=
  xs.foldr (fun x y => x ⟶ y) r

def rTy (n : Nat) : Ty :=
  .atom atomD ⟶
    arrowList ((List.range n).map (fun i => .atom (atomS i)))
      (.atom atomY ⟶ .atom atomR)

def gArgs (n : Nat) : List Ty :=
  (List.range n).flatMap (fun i => [.atom (atomS i), .atom (atomS i)])

def gTy (n : Nat) : Ty :=
  arrowList (gArgs n) (.atom atomZ ⟶ .atom atomD)

def fTy (n k : Nat) (hit : Hit) (i : Nat) (s : Bool) : Ty :=
  arrowList ((hit i s).map (fun j => .atom (atomL n k j)))
    (.atom atomY ⟶ .atom (atomS i))

def oTy (n k j : Nat) : Ty :=
  .atom (atomC n j) ⟶ .atom atomY ⟶ .atom (atomL n k j)

def ty (n k : Nat) (hit : Hit) (x : Nat) : Ty :=
  if x = y1Id n k then .atom atomY
  else if x < k + 1 then .atom (atomC n (x - 1))
  else if x = zId n k then .atom atomZ
  else if x = y0Id n k then .atom atomY
  else if x < 2 * k + 3 then .atom (atomC n (x - (k + 3)))
  else if x < 3 * k + 3 then oTy n k (x - (2 * k + 3))
  else if x < 3 * k + 3 + 2 * n then
    fTy n k hit ((x - (3 * k + 3)) / 2) ((x - (3 * k + 3)) % 2 = 1)
  else if x = gId n k then gTy n
  else rTy n

def result : Ty := .atom atomR

theorem env_nodup (n k : Nat) : (env n k).Nodup := by
  exact List.nodup_range

theorem y1_mem (n k : Nat) : y1Id n k ∈ env n k := by
  simp [env, y1Id]
  omega

theorem c_mem (n k j : Nat) (hj : j < k) : cId n k j ∈ env n k := by
  simp only [cId, env, List.mem_range]
  omega

theorem z_mem (n k : Nat) : zId n k ∈ env n k := by
  simp only [zId, env, List.mem_range]
  omega

theorem y0_mem (n k : Nat) : y0Id n k ∈ env n k := by
  simp only [y0Id, env, List.mem_range]
  omega

theorem d_mem (n k j : Nat) (hj : j < k) : dId n k j ∈ env n k := by
  simp only [dId, env, List.mem_range]
  omega

theorem o_mem (n k j : Nat) (hj : j < k) : oId n k j ∈ env n k := by
  simp only [oId, env, List.mem_range]
  omega

theorem f_mem (n k i : Nat) (hi : i < n) (s : Bool) :
    fId n k i s ∈ env n k := by
  simp only [fId, env, List.mem_range]
  cases s <;> simp <;> omega

theorem g_mem (n k : Nat) : gId n k ∈ env n k := by
  simp only [gId, env, List.mem_range]
  omega

theorem r_mem (n k : Nat) : rId n k ∈ env n k := by
  simp only [rId, env, List.mem_range]
  omega

theorem ty_y1 (n k : Nat) : ty n k hit (y1Id n k) = .atom atomY := by
  simp [ty, y1Id]

theorem ty_c (n k : Nat) (hit : Hit) (j : Nat) (hj : j < k) :
    ty n k hit (cId n k j) = .atom (atomC n j) := by
  simp only [ty, cId, y1Id]
  have h : j + 1 < k + 1 := by omega
  simp [h]

theorem ty_z (n k : Nat) (hit : Hit) :
    ty n k hit (zId n k) = .atom atomZ := by
  simp only [ty, zId, y1Id]
  have h₁ : ¬(k + 1 = 0) := by omega
  have h₂ : ¬(k + 1 < k + 1) := by omega
  simp [h₂]

theorem ty_y0 (n k : Nat) (hit : Hit) :
    ty n k hit (y0Id n k) = .atom atomY := by
  simp only [ty, y0Id, zId, y1Id]
  have h₁ : ¬(k + 2 = 0) := by omega
  have h₂ : ¬(k + 2 < k + 1) := by omega
  simp [h₂]

theorem ty_d (n k : Nat) (hit : Hit) (j : Nat) (hj : j < k) :
    ty n k hit (dId n k j) = .atom (atomC n j) := by
  simp only [ty, dId, y1Id, zId, y0Id]
  have h₁ : ¬(k + 3 + j = 0) := by omega
  have h₂ : ¬(k + 3 + j < k + 1) := by omega
  have h₃ : ¬(k + 3 + j = k + 1) := by omega
  have h₄ : ¬(k + 3 + j = k + 2) := by omega
  have h₅ : k + 3 + j < 2 * k + 3 := by omega
  simp [h₂, h₃, h₄, h₅]

theorem ty_o (n k : Nat) (hit : Hit) (j : Nat) (hj : j < k) :
    ty n k hit (oId n k j) = oTy n k j := by
  simp only [ty, oId, y1Id, zId, y0Id]
  have h₁ : ¬(2 * k + 3 + j = 0) := by omega
  have h₂ : ¬(2 * k + 3 + j < k + 1) := by omega
  have h₃ : ¬(2 * k + 3 + j = k + 1) := by omega
  have h₄ : ¬(2 * k + 3 + j = k + 2) := by omega
  have h₅ : ¬(2 * k + 3 + j < 2 * k + 3) := by omega
  have h₆ : 2 * k + 3 + j < 3 * k + 3 := by omega
  simp [h₂, h₃, h₄, h₅, h₆]

theorem ty_f (n k : Nat) (hit : Hit) (i : Nat) (hi : i < n) (s : Bool) :
    ty n k hit (fId n k i s) = fTy n k hit i s := by
  simp only [ty, fId, y1Id, zId, y0Id]
  have h₁ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) = 0) := by
    cases s <;> omega
  have h₂ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) < k + 1) := by
    cases s <;> omega
  have h₃ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) = k + 1) := by
    cases s <;> omega
  have h₄ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) = k + 2) := by
    cases s <;> omega
  have h₅ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) < 2 * k + 3) := by
    cases s <;> omega
  have h₆ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) < 3 * k + 3) := by
    cases s <;> omega
  have h₇ : 3 * k + 3 + 2 * i + (if s then 1 else 0) < 3 * k + 3 + 2 * n := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      omega
  have hd :
      (3 * k + 3 + 2 * i + (if s then 1 else 0) - (3 * k + 3)) / 2 = i := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hsub : 3 * k + 3 + 2 * i - (3 * k + 3) = 2 * i := by omega
      rw [hsub]
      omega
    · simp only [↓reduceIte]
      have hsub : 3 * k + 3 + 2 * i + 1 - (3 * k + 3) = 2 * i + 1 := by omega
      rw [hsub]
      omega
  have hs :
      ((3 * k + 3 + 2 * i + (if s then 1 else 0) - (3 * k + 3)) % 2 = 1) = (s = true) := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hsub : 3 * k + 3 + 2 * i - (3 * k + 3) = 2 * i := by omega
      rw [hsub]
      simp
    · simp only [↓reduceIte]
      have hsub : 3 * k + 3 + 2 * i + 1 - (3 * k + 3) = 2 * i + 1 := by omega
      rw [hsub]
      simp
  simp [h₂, h₃, h₄, h₅, h₆, h₇, hd, hs, fTy]

theorem ty_g (n k : Nat) (hit : Hit) :
    ty n k hit (gId n k) = gTy n := by
  simp only [ty, gId, y1Id, zId, y0Id]
  have h₁ : ¬(3 * k + 3 + 2 * n = 0) := by omega
  have h₂ : ¬(3 * k + 3 + 2 * n < k + 1) := by omega
  have h₃ : ¬(3 * k + 3 + 2 * n = k + 1) := by omega
  have h₄ : ¬(3 * k + 3 + 2 * n = k + 2) := by omega
  have h₅ : ¬(3 * k + 3 + 2 * n < 2 * k + 3) := by omega
  have h₆ : ¬(3 * k + 3 + 2 * n < 3 * k + 3) := by omega
  have h₇ : ¬(3 * k + 3 + 2 * n < 3 * k + 3 + 2 * n) := by omega
  simp [h₂, h₃, h₄, h₅, h₆, h₇, gTy]

theorem ty_r (n k : Nat) (hit : Hit) :
    ty n k hit (rId n k) = rTy n := by
  simp only [ty, rId, gId, y1Id, zId, y0Id]
  have h₁ : ¬(3 * k + 4 + 2 * n = 0) := by omega
  have h₂ : ¬(3 * k + 4 + 2 * n < k + 1) := by omega
  have h₃ : ¬(3 * k + 4 + 2 * n = k + 1) := by omega
  have h₄ : ¬(3 * k + 4 + 2 * n = k + 2) := by omega
  have h₅ : ¬(3 * k + 4 + 2 * n < 2 * k + 3) := by omega
  have h₆ : ¬(3 * k + 4 + 2 * n < 3 * k + 3) := by omega
  have h₇ : ¬(3 * k + 4 + 2 * n < 3 * k + 3 + 2 * n) := by omega
  have h₈ : ¬(3 * k + 4 + 2 * n = 3 * k + 3 + 2 * n) := by omega
  simp [h₂, h₃, h₄, h₅, h₆, h₇, rTy]

end Ticket.Sat

/- Ticket/Sat.lean -/

/-! Small structural lemmas used by the SAT reduction.  The environment is
numbered newest first, and every entry has order at most one. -/
namespace Ticket.Sat

open Ticket
open Ticket.Body

theorem env_decomp {n k : Nat} {x : Nat} (hx : x ∈ env n k) :
    x = y1Id n k ∨
    (∃ j, j < k ∧ x = cId n k j) ∨
    x = zId n k ∨
    x = y0Id n k ∨
    (∃ j, j < k ∧ x = dId n k j) ∨
    (∃ j, j < k ∧ x = oId n k j) ∨
    (∃ i, i < n ∧ ∃ s : Bool, x = fId n k i s) ∨
    x = gId n k ∨
    x = rId n k := by
  have hxlt : x < 3 * k + 5 + 2 * n := by
    simpa [env] using (List.mem_range.mp hx)
  by_cases h0 : x = 0
  · exact .inl (by simpa [y1Id] using h0)
  by_cases h1 : x < k + 1
  · right; left
    refine ⟨x - 1, by omega, ?_⟩
    dsimp [cId]
    omega
  by_cases h2 : x = k + 1
  · exact .inr (.inr (.inl (by simpa [zId] using h2)))
  by_cases h3 : x = k + 2
  · exact .inr (.inr (.inr (.inl (by simpa [y0Id] using h3))))
  by_cases h4 : x < 2 * k + 3
  · right; right; right; right; left
    refine ⟨x - (k + 3), by omega, ?_⟩
    dsimp [dId]
    omega
  by_cases h5 : x < 3 * k + 3
  · right; right; right; right; right; left
    refine ⟨x - (2 * k + 3), by omega, ?_⟩
    dsimp [oId]
    omega
  by_cases h6 : x < 3 * k + 3 + 2 * n
  · right; right; right; right; right; right; left
    let q := (x - (3 * k + 3)) / 2
    let rem := (x - (3 * k + 3)) % 2
    have hq : q < n := by
      dsimp [q]
      omega
    have hrem : rem < 2 := by
      dsimp [rem]
      exact Nat.mod_lt _ (by omega)
    have hdecomp : x - (3 * k + 3) = 2 * q + rem := by
      dsimp [q, rem]
      omega
    by_cases hr : rem = 0
    · refine ⟨q, hq, false, ?_⟩
      dsimp [fId]
      omega
    · have hr1 : rem = 1 := by omega
      refine ⟨q, hq, true, ?_⟩
      dsimp [fId]
      omega
  by_cases h7 : x = 3 * k + 3 + 2 * n
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by simpa [gId] using h7))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by simpa [rId] using (by omega)))))))))

theorem arrowList_order_le_one {xs : List Ty} {r : Ty}
    (hx : ∀ x ∈ xs, x.order = 0) (hr : r.order ≤ 1) :
    (arrowList xs r).order ≤ 1 := by
  induction xs generalizing r with
  | nil => simpa [arrowList] using hr
  | cons x xs ih =>
    rw [arrowList, List.foldr]
    rw [Ty.order]
    have hx0 : x.order = 0 := hx x List.mem_cons_self
    rw [hx0]
    simp only [Nat.zero_add]
    have hx1 : 0 + 1 ≤ 1 := by omega
    have ht := ih (fun y hy => hx y (List.mem_cons_of_mem x hy)) hr
    exact Nat.max_le.mpr ⟨hx1, ht⟩

theorem all_order_le_one {n k : Nat} (hit : Hit) {x : Nat}
    (hx : x ∈ env n k) : (ty n k hit x).order ≤ 1 := by
  rcases env_decomp hx with h0 | ⟨j, hj, hjx⟩ | h2 | h3 | ⟨j, hj, hjx⟩ |
      ⟨j, hj, hjx⟩ | ⟨i, hi, s, hix⟩ | h7 | h8
  · rw [h0, ty_y1]
    simp [Ty.order]
  · rw [hjx, ty_c n k hit j hj]
    simp [Ty.order]
  · rw [h2, ty_z]
    simp [Ty.order]
  · rw [h3, ty_y0]
    simp [Ty.order]
  · rw [hjx, ty_d n k hit j hj]
    simp [Ty.order]
  · rw [hjx, ty_o n k hit j hj]
    simp [oTy, Ty.order]
  · rw [hix, ty_f n k hit i hi s]
    apply arrowList_order_le_one
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      rfl
    · simp [Ty.order]
  · rw [h7, ty_g]
    apply arrowList_order_le_one
    · intro a ha
      obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
      have ha' : a = .atom (atomS i) := by simpa using ha
      rw [ha']
      rfl
    · simp [Ty.order]
  · rw [h8, ty_r]
    unfold rTy
    rw [Ty.order]
    have hfirst : (Ty.atom atomD).order + 1 ≤ 1 := by simp [Ty.order]
    have htail :
        (arrowList ((List.range n).map (fun i => .atom (atomS i)))
          (.atom atomY ⟶ .atom atomR)).order ≤ 1 := by
      apply arrowList_order_le_one
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        rfl
      · simp [Ty.order]
    exact Nat.max_le.mpr ⟨hfirst, htail⟩

end Ticket.Sat

/- Ticket/Realize.lean -/

/-! Build a body from an assignment. A supply records a lower bound
on the indices of occurrences and a set of positions certainly used. -/
namespace Ticket.Sat
open Ticket.Body

def Supply (n k : Nat) (hit : Hit) (a : Ty) (m : Nat) (A : Nat → Prop) :=
  ∃ w, Use (env n k) (ty n k hit) a w ∧
    (∀ x ∈ w, m ≤ (env n k).idxOf x) ∧ ∀ x, A x → x ∈ w

variable {n k m t : Nat} {hit : Hit} {a b : Ty} {A B : Nat → Prop}

theorem env_index {x : Nat} (i : x ∈ env n k) : (env n k).idxOf x = x := by
  have l := List.idxOf_lt_length_of_mem i
  simpa only [env,List.getElem_range] using List.getElem_idxOf l

theorem Supply.var {x : Nat} (i : x ∈ env n k) (e : ty n k hit x = a) (l : m ≤ x) :
    Supply n k hit a m (fun y => y = x) := by
  subst a
  refine ⟨[x],.var i,?_,by simp⟩
  intro y j
  obtain rfl := List.mem_singleton.mp j
  rwa [env_index i]

theorem Supply.weaken (s : Supply n k hit a m A) (l : t ≤ m) (i : ∀ x, B x → A x) :
    Supply n k hit a t B := by
  obtain ⟨w,h,j,c⟩ := s
  exact ⟨w,h,fun x b => Nat.le_trans l (j x b),fun x b => c x (i x b)⟩

theorem Supply.app (f : Supply n k hit (a ⟶ b) m A) (g : Supply n k hit a m B)
    (e : m ∈ env n k) (u : B m) :
    Supply n k hit b m (fun x => A x ∨ B x) := by
  obtain ⟨l,p,i,c⟩ := f
  obtain ⟨r,q,j,d⟩ := g
  refine ⟨l ++ r,.app p q ?_,?_,fun x b => List.mem_append.mpr (b.imp (c x) (d x))⟩
  · exact fun x b => ⟨m,d _ u,by rw [env_index e]; exact i x b⟩
  · exact fun x b => (List.mem_append.mp b).elim (i x) (j x)

theorem Supply.many {I : Type} {xs : List I} {arg : I → Ty} {C : I → Nat → Prop}
    (f : Supply n k hit (arrowList (xs.map arg) b) m A)
    (g : ∀ i ∈ xs, Supply n k hit (arg i) m (C i))
    (e : m ∈ env n k) (u : ∀ i ∈ xs, C i m) :
    Supply n k hit b m (fun x => A x ∨ ∃ i ∈ xs, C i x) := by
  induction xs generalizing A with
  | nil => simpa [arrowList] using f
  | cons i xs ih =>
    have p := Supply.app (a := arg i) (b := arrowList (xs.map arg) b) f
      (g i (.head _)) e (u i (.head _))
    have q := ih p (fun j h => g j (.tail _ h)) (fun j h => u j (.tail _ h))
    apply q.weaken (Nat.le_refl _)
    rintro x (h|⟨j,v,h⟩)
    · exact .inl (.inl h)
    · rcases List.mem_cons.mp v with rfl|v
      · exact .inl (.inr h)
      · exact .inr ⟨j,v,h⟩

def SignUses (n k : Nat) (hit : Hit) (y : Nat) (c : Nat → Nat) (i : Nat) (s : Bool)
    (x : Nat) :=
  x = fId n k i s ∨ x = y ∨ ∃ j ∈ hit i s, x = oId n k j ∨ x = c j

theorem fill_sign {i y : Nat} {s : Bool} {c : Nat → Nat}
    (valid : ValidHit n k hit) (hi : i < n)
    (ym : y ∈ env n k) (yt : ty n k hit y = .atom atomY) (yl : y ≤ k + 2)
    (ct : ∀ j, j < k → c j ∈ env n k ∧ ty n k hit (c j) = .atom (atomC n j) ∧
      y ≤ c j ∧ c j ≤ oId n k j) :
    Supply n k hit (.atom (atomS i)) y (SignUses n k hit y c i s) := by
  let L j x := x = oId n k j ∨ x = c j ∨ x = y
  have item (j : Nat) (m : j ∈ hit i s) :
      Supply n k hit (.atom (atomL n k j)) y (L j) := by
    have h := valid i hi s j m
    obtain ⟨cm,cj,yc,co⟩ := ct j h
    have t := Supply.var (m := c j) (o_mem n k j h) (ty_o n k hit j h) co
    have p := t.app (Supply.var cm cj (Nat.le_refl _)) cm rfl
    have u := p.weaken yc (fun _ z => z)
    have v := u.app (Supply.var ym yt (Nat.le_refl _)) ym rfl
    exact v.weaken (Nat.le_refl _) (fun _ b => or_assoc.mpr b)
  have hd := Supply.var (m := y) (f_mem n k i hi s) (ty_f n k hit i hi s)
    (by unfold fId; omega)
  have p := Supply.many (xs := hit i s) (arg := fun j => .atom (atomL n k j))
    (C := L) (b := .atom atomY ⟶ .atom (atomS i)) hd item ym (fun _ _ => .inr (.inr rfl))
  apply (p.app (Supply.var ym yt (Nat.le_refl _)) ym rfl).weaken (Nat.le_refl _)
  rintro x (h|h|⟨j,b,h⟩)
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr ⟨j,b,h.imp_right Or.inl⟩)

end Ticket.Sat

/- Ticket/Assignment.lean -/

/-! Fill both signs in the auxiliary group and the selected sign in
each principal slot. A spare variable is enough for the empty CNF. -/
namespace Ticket.Sat

variable {n k : Nat} {hit : Hit}

def bothSigns (n : Nat) :=
  (List.range n).flatMap (fun i => [(i,false),(i,true)])

theorem signs_iff (i : Nat) (s : Bool) : (i,s) ∈ bothSigns n ↔ i < n := by
  cases s <;> simp [bothSigns]

theorem signs_args (n : Nat) :
    (bothSigns n).map (fun p => Ty.atom (atomS p.1)) = gArgs n := by
  simp [bothSigns,gArgs,List.map_flatMap]

def AuxUse (n k : Nat) (hit : Hit) (x : Nat) :=
  (x = gId n k ∨ ∃ p ∈ bothSigns n,
    SignUses n k hit (y0Id n k) (dId n k) p.1 p.2 x) ∨ x = zId n k

theorem auxiliary (valid : ValidHit n k hit) :
    Supply n k hit (.atom atomD) (zId n k) (AuxUse n k hit) := by
  let S := fun p : Nat × Bool => SignUses n k hit (y0Id n k) (dId n k) p.1 p.2
  have arg (p : Nat × Bool) (i : p ∈ bothSigns n) :
      Supply n k hit (.atom (atomS p.1)) (y0Id n k) (S p) := by
    apply fill_sign valid ((signs_iff p.1 p.2).mp i)
      (y0_mem n k) (ty_y0 n k hit) (Nat.le_refl _)
    intro j h
    exact ⟨d_mem n k j h,ty_d n k hit j h,
      by unfold y0Id dId; omega,by unfold dId oId; omega⟩
  have hd := Supply.var (m := y0Id n k) (g_mem n k) (ty_g n k hit)
    (by unfold gId y0Id; omega)
  unfold gTy at hd
  rw [← signs_args] at hd
  have p := Supply.many (C := S) hd arg (y0_mem n k) (fun _ _ => .inr (.inl rfl))
  have u := p.weaken (t := zId n k) (by unfold y0Id zId; omega) (fun _ h => h)
  exact u.app (Supply.var (z_mem n k) (ty_z n k hit) (Nat.le_refl _)) (z_mem n k) rfl

theorem construct (pos : 0 < n) (valid : ValidHit n k hit) (sat : Satisfiable n k hit) :
    Ticket.Body.Covers (env n k) (ty n k hit) result := by
  obtain ⟨g,m⟩ := sat
  let S := fun i => SignUses n k hit (y1Id n k) (cId n k) i (g i)
  have arg (i : Nat) (b : i ∈ List.range n) :
      Supply n k hit (.atom (atomS i)) (y1Id n k) (S i) := by
    apply fill_sign valid (List.mem_range.mp b) (y1_mem n k) (ty_y1 n k) (Nat.zero_le _)
    intro j h
    exact ⟨c_mem n k j h,ty_c n k hit j h,Nat.zero_le _,by unfold cId oId; omega⟩
  have hd := Supply.var (m := zId n k) (r_mem n k) (ty_r n k hit)
    (by unfold rId zId; omega)
  have f := hd.app (auxiliary valid) (z_mem n k) (.inr rfl)
  have p := f.weaken (t := y1Id n k) (Nat.zero_le _) (fun _ h => h)
  have q := Supply.many (C := S) p arg (y1_mem n k) (fun _ _ => .inr (.inl rfl))
  obtain ⟨w,b,_,c⟩ := q.app (Supply.var (y1_mem n k) (ty_y1 n k) (Nat.le_refl _))
    (y1_mem n k) rfl
  refine ⟨w,b,?_⟩
  intro x e
  apply c
  rcases env_decomp e with rfl|⟨j,h,rfl⟩|rfl|rfl|⟨j,h,rfl⟩|⟨j,h,rfl⟩|⟨i,h,s,rfl⟩|rfl|rfl
  · exact .inr rfl
  · obtain ⟨i,t,l⟩ := m j h
    exact .inl (.inr ⟨i,List.mem_range.mpr t,.inr (.inr ⟨j,l,.inr rfl⟩)⟩)
  · exact .inl (.inl (.inr (.inr rfl)))
  · exact .inl (.inl (.inr (.inl (.inr ⟨(0,false),(signs_iff _ _).mpr pos,.inr (.inl rfl)⟩))))
  · obtain ⟨i,t,l⟩ := m j h
    exact .inl (.inl (.inr (.inl (.inr ⟨(i,g i),(signs_iff _ _).mpr t,
      .inr (.inr ⟨j,l,.inr rfl⟩)⟩))))
  · obtain ⟨i,t,l⟩ := m j h
    exact .inl (.inl (.inr (.inl (.inr ⟨(i,g i),(signs_iff _ _).mpr t,
      .inr (.inr ⟨j,l,.inl rfl⟩)⟩))))
  · exact .inl (.inl (.inr (.inl (.inr ⟨(i,s),(signs_iff _ _).mpr h,.inl rfl⟩))))
  · exact .inl (.inl (.inr (.inl (.inl rfl))))
  · exact .inl (.inl (.inl rfl))

end Ticket.Sat

/- Ticket/Interpret.lean -/

/-! A compositional proof of the hard direction. Interpret an atom as a
condition on occurrences of the newer clause positions. At an arrow require
preservation of the condition on every admissible application. -/
namespace Ticket.Sat.Interpret
open Ticket.Body

def Tracks (n k : Nat) (w : List Nat) (P : Nat → Prop) :=
  ∀ j, j < k → cId n k j ∈ w → P j

def Meaning (n k : Nat) (h : Hit) (p : Nat) (w : List Nat) : Prop :=
  if p = atomR then ∃ g : Nat → Bool, Tracks n k w (fun j => ∃ i, i < n ∧ j ∈ h i (g i))
  else if p = atomD ∨ p = atomY then Tracks n k w (fun _ => False)
  else if p = atomZ then w = [zId n k]
  else if p < 4+n then ∃ s, Tracks n k w (fun j => j ∈ h (p-4) s)
  else Tracks n k w (fun j => j = if p < 4+n+k then p-(4+n) else p-(4+n+k))

def Sem (n k : Nat) (h : Hit) : Ty → List Nat → Prop
  | .atom p, w => Meaning n k h p w
  | .arr a b, w => ∀ v, Sem n k h a v → Fits (env n k) w v → Sem n k h b (w ++ v)

variable {n k : Nat} {h : Hit} {w v : List Nat} {i j : Nat} {P : Nat → Prop}

theorem sign (b : i < n) : Sem n k h (.atom (atomS i)) w ↔
    ∃ s, Tracks n k w (fun j => j ∈ h i s) := by
  simp [Sem,Meaning,atomS,atomR,atomD,atomY,atomZ,b]
  rw [if_neg (by omega),if_neg (by omega)]

theorem clause (b : j < k) : Sem n k h (.atom (atomC n j)) w ↔
    Tracks n k w (fun l => l = j) := by
  have a : ¬ 4+n+j < 4+n := by omega
  simp [Sem,Meaning,atomC,atomR,atomD,atomY,atomZ,a,b]
  rw [if_neg (by omega),if_neg (by omega)]

theorem link : Sem n k h (.atom (atomL n k j)) w ↔ Tracks n k w (fun l => l = j) := by
  have a : ¬ 4+n+k+j < 4+n := by omega
  simp [Sem,Meaning,atomL,atomR,atomD,atomY,atomZ,a,show ¬4+n+k+j < 4+n+k by omega]
  rw [if_neg (by omega),if_neg (by omega)]

theorem Tracks.add (s : Tracks n k w P) (t : Tracks n k v P) : Tracks n k (w ++ v) P :=
  fun j b m => (List.mem_append.mp m).elim (s j b) (t j b)

theorem Tracks.skip (s : Tracks n k w P) (t : Tracks n k v (fun _ => False)) :
    Tracks n k (w ++ v) P := s.add (fun j b m => (t j b m).elim)

theorem clean {x : Nat} (l : x = 0 ∨ k < x) : Tracks n k [x] P := by
  intro j b a
  simp only [List.mem_singleton,cId] at a
  omega

theorem g_sem (xs : List Ty) (w : List Nat) :
    Sem n k h (arrowList xs (.atom atomZ ⟶ .atom atomD)) w := by
  induction xs generalizing w with
  | cons a xs ih =>
    change Sem _ _ _ (a ⟶ arrowList xs _) w
    rw [Sem]
    exact fun v _ _ => ih _
  | nil =>
    change Sem _ _ _ (.atom atomZ ⟶ .atom atomD) w
    rw [Sem]
    intro v t u
    change v = [zId n k] at t
    subst v
    change Tracks n k (w ++ [zId n k]) (fun _ => False)
    refine Tracks.add ?_ (clean (.inr (by unfold zId; omega)))
    intro j b i
    obtain ⟨y,m,l⟩ := u _ i
    obtain rfl := List.mem_singleton.mp m
    rw [env_index (z_mem n k),env_index (c_mem n k j b)] at l
    unfold cId zId at l
    omega

theorem f_sem (b : i < n) (s : Bool) (xs : List Nat) (sub : xs ⊆ h i s)
    (t : Tracks n k w (fun j => j ∈ h i s)) :
    Sem n k h (arrowList (xs.map (fun j => .atom (atomL n k j)))
      (.atom atomY ⟶ .atom (atomS i))) w := by
  induction xs generalizing w with
  | nil =>
    change Sem _ _ _ (.atom atomY ⟶ .atom (atomS i)) w
    rw [Sem]
    intro v u _
    exact (sign b).mpr ⟨s,t.skip u⟩
  | cons j xs ih =>
    simp only [List.map_cons,arrowList,List.foldr_cons,Sem]
    intro v u _
    apply ih (fun _ m => sub (.tail _ m))
    apply t.add
    intro l k' m
    rw [(link.mp u) l k' m]
    exact sub (.head _)

theorem r_sem (xs : List Nat) (b : ∀ i ∈ xs, i < n) (d : xs.Nodup) (g : Nat → Bool)
    (t : Tracks n k w (fun j => ∃ i, i < n ∧ i ∉ xs ∧ j ∈ h i (g i))) :
    Sem n k h (arrowList (xs.map (fun i => .atom (atomS i)))
      (.atom atomY ⟶ .atom atomR)) w := by
  induction xs generalizing w g with
  | nil =>
    change Sem _ _ _ (.atom atomY ⟶ .atom atomR) w
    rw [Sem]
    intro v u _
    refine ⟨g,?_⟩
    intro j hj m
    obtain ⟨i,hi,_,l⟩ := t.skip u j hj m
    exact ⟨i,hi,l⟩
  | cons i xs ih =>
    simp only [List.map_cons,arrowList,List.foldr_cons,Sem]
    intro v u _
    have bi := b i (.head _)
    obtain ⟨s,l⟩ := (sign bi).mp u
    obtain ⟨ne,dd⟩ := List.nodup_cons.mp d
    apply ih (fun j a => b j (.tail _ a)) dd (fun j => if j = i then s else g j)
    apply Tracks.add
    · intro j hj m
      obtain ⟨r,br,er,a⟩ := t j hj m
      simp only [List.mem_cons,not_or] at er
      exact ⟨r,br,er.2,by simpa only [if_neg er.1] using a⟩
    · exact fun j hj m => ⟨i,bi,ne,by simpa using l j hj m⟩

theorem variables {x : Nat} (i : x ∈ env n k) : Sem n k h (ty n k h x) [x] := by
  rcases env_decomp i with rfl|⟨j,b,rfl⟩|rfl|rfl|⟨j,b,rfl⟩|⟨j,b,rfl⟩|⟨l,b,s,rfl⟩|rfl|rfl
  · rw [ty_y1]
    change Tracks n k [y1Id n k] (fun _ => False)
    exact clean (.inl rfl)
  · rw [ty_c n k h j b,clause b]
    intro t _ e
    simpa [cId] using e
  · rw [ty_z]
    exact rfl
  · rw [ty_y0]
    change Tracks n k [y0Id n k] (fun _ => False)
    exact clean (.inr (by unfold y0Id; omega))
  · rw [ty_d n k h j b,clause b]
    exact clean (.inr (by unfold dId; omega))
  · rw [ty_o n k h j b,oTy,Sem]
    intro v u _
    rw [Sem]
    intro t z _
    rw [link]
    exact ((clean (.inr (by unfold oId; omega))).add ((clause b).mp u)).skip z
  · rw [ty_f n k h l b s]
    exact f_sem b s _ (List.Subset.refl _) (clean (.inr (by unfold fId; omega)))
  · rw [ty_g]
    exact g_sem _ _
  · rw [ty_r,rTy,Sem]
    intro v t _
    apply r_sem _ (fun _ a => List.mem_range.mp a) List.nodup_range (fun _ => false)
    exact (clean (.inr (by unfold rId; omega))).skip t

theorem evaluate {a : Ty} (p : Use (env n k) (ty n k h) a w) : Sem n k h a w := by
  induction p with
  | var i => exact variables i
  | app _ _ e ih jh =>
    rw [Sem] at ih
    exact ih _ jh e

theorem extract (p : Covers (env n k) (ty n k h) result) : Satisfiable n k h := by
  obtain ⟨w,u,c⟩ := p
  have s := evaluate u
  change ∃ g : Nat → Bool, Tracks n k w (fun j => ∃ i, i < n ∧ j ∈ h i (g i)) at s
  obtain ⟨g,v⟩ := s
  exact ⟨g,fun j b => v _ b (c (c_mem n k j b))⟩

end Ticket.Sat.Interpret

/- Ticket/Incidence.lean -/

/-! Boolean clauses as a signed incidence table. -/
namespace Ticket.Complexity

abbrev Instance := CNF Nat

/-- A spare position keeps the auxiliary group nonempty even for the empty CNF. -/
def vars (s : Instance) := (names s).length + 1
def count (s : Instance) := (indexed s).length

def hits (s : Instance) (i : Nat) (b : Bool) : List Nat :=
  (List.range (count s)).filter fun j =>
    let c := ((indexed s)[j]?).getD []
    decide (c.idxOf (i,b) < c.length)

theorem valid_hits (s : Instance) : Sat.ValidHit (vars s) (count s) (hits s) := by
  intro i _ b j h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem hit_iff {s : Instance} {j : Nat} (hj : j < count s) (i : Nat) (b : Bool) :
    j ∈ hits s i b ↔ (i,b) ∈ (indexed s)[j] := by
  simp [hits,hj,List.getElem?_eq_getElem hj,List.idxOf_lt_length_iff]

theorem incidence (s : Instance) : Satisfies s ↔ Sat.Satisfiable (vars s) (count s) (hits s) := by
  rw [indexed_iff s]
  constructor
  · rintro ⟨g,m⟩
    refine ⟨g,?_⟩
    intro j hj
    have v := List.getElem_mem (l := indexed s) (n := j) hj
    obtain ⟨⟨i,b⟩,h,e⟩ := m _ v
    refine ⟨i,Nat.lt_succ_of_lt (indices_in_range v h),?_⟩
    exact (hit_iff hj i (g i)).mpr (by change g i = b at e; rwa [e])
  · rintro ⟨g,m⟩
    refine ⟨g,?_⟩
    intro c h
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    obtain ⟨i,_,b⟩ := m j hj
    exact ⟨_,(hit_iff (s := s) hj _ _).mp b,rfl⟩

theorem varsP : P vars := P.add namesP.len (P.lit (y := 1))
theorem countP : P count := indexedP.len

theorem hitsP {X : Type} [Data X] {s : X → Instance} {i : X → Nat} {b : X → Bool}
    (p : P s) (q : P i) (r : P b) : P (fun x => hits (s x) (i x) (b x)) := by
  unfold hits
  apply P.filter (countP.comp p).range
  have t : P (fun z : X × Nat => ((indexed (s z.1))[z.2]?).getD []) :=
    P.atD (indexedP.comp (p.comp P.input.fst)) P.input.snd P.lit
  exact P.lt (P.index t ((q.pair r).comp P.input.fst)) t.len

end Ticket.Complexity

/- Ticket/Generator.lean -/

/-! An actual list program for the ticket type. -/
namespace Ticket.Complexity
open Sat

theorem P.succ {X : Type} [Data X] {f : X → Nat} (h : P f) : P (fun x => (f x).succ) :=
  P.add h (P.lit (y := 1))

macro "list_program" : tactic =>
  `(tactic| repeat' with_reducible first
    | assumption
    | apply P.input
    | apply P.lit
    | apply P.fst
    | apply P.snd
    | apply P.comp countP
    | apply P.comp varsP
    | apply P.mode
    | apply P.newest
    | apply P.height
    | apply P.label
    | apply P.spine
    | apply P.finalTy
    | apply P.len
    | apply P.order
    | apply P.subs
    | apply P.range
    | apply P.number
    | apply P.atom
    | apply P.arr
    | apply P.inl
    | apply P.inr
    | apply P.pair
    | apply P.cons
    | apply P.add
    | apply P.succ
    | apply P.sub
    | apply P.mul
    | apply P.half
    | apply P.parity
    | apply P.maximum
    | apply P.le
    | apply P.lt
    | apply P.eq
    | apply P.row
    | apply P.arrows
    | apply P.close
    | apply P.branch
    | apply P.mux
    | apply P.map
    | apply P.flat
    | apply P.append
    | apply hitsP
    | apply P.index)

def target (s : Instance) :=
  close ((env (vars s) (count s)).map (ty (vars s) (count s) (hits s))) Sat.result

theorem targetP : P target := by
  unfold target env ty oTy fTy gTy rTy gArgs arrowList y1Id zId y0Id gId atomL atomS atomC
  list_program

end Ticket.Complexity

/- Ticket/Formula.lean -/

/-! The local verifier as a fixed bounded formula over guessed bits. -/
namespace Ticket.Complexity
open Certificate Boundary

theorem cellsP : P cells := by
  unfold cells budget keys limit heightLimit outer
  list_program

theorem scopeP : P outer := by unfold outer; list_program
theorem limitP : P limit := by unfold limit heightLimit; list_program
theorem threshP : P heightLimit := by unfold heightLimit; list_program

theorem all_rows {a : Ty} {g : Guess} {R : Claim → Prop} :
    (∀ q ∈ readBook a g, R q) ↔
    ∀ c ∈ cells a, g (.inl c) = true → R (readRow a g c) := by
  simp only [readBook,List.forall_mem_map,List.mem_filter,and_imp]

theorem some_row {a : Ty} {g : Guess} {R : Claim → Prop} :
    (∃ q ∈ readBook a g, R q) ↔
    ∃ c ∈ cells a, g (.inl c) = true ∧ R (readRow a g c) := by
  constructor
  · rintro ⟨q,i,h⟩
    obtain ⟨c,j,k,rfl⟩ := readBook_mem.mp i
    exact ⟨c,j,k,h⟩
  · rintro ⟨c,j,k,h⟩
    exact ⟨_,readBook_mem.mpr ⟨c,j,k,rfl⟩,h⟩

section
variable {X V Y : Type} [Data X] [Data V] [Data Y]

theorem FO.equal [DecidableEq Y] {a b : X → Y} (h : P a) (j : P b) :
    FO V (fun x _ => a x = b x) := FO.test (h.eq j)

theorem FO.le {a b : X → Nat} (h : P a) (j : P b) :
    FO V (fun x _ => a x ≤ b x) := FO.test (h.le j)

theorem FO.lt {a b : X → Nat} (h : P a) (j : P b) :
    FO V (fun x _ => a x < b x) := FO.test (h.lt j)

theorem FO.mem [DecidableEq Y] {a : X → Y} {xs : X → List Y} (h : P a) (j : P xs) :
    FO V (fun x _ => a x ∈ xs x) := by
  have k : FO V (fun x g => ∃ y ∈ xs x, (fun _ : V → Bool => y = a x) g) := by
    apply FO.ex j
    exact FO.equal P.input.snd (h.comp P.input.fst)
  exact k.equiv fun _ _ => by simp

end

macro "bounded_formula" : tactic =>
  `(tactic| (repeat' with_reducible first
    | apply FO.all
    | apply FO.ex
    | apply FO.conj
    | apply FO.disj
    | apply FO.imp
    | apply FO.bit
    | apply FO.equal
    | apply FO.mem
    | apply FO.le
    | apply FO.lt
    | apply P.comp cellsP
    | apply P.comp scopeP
    | apply P.comp limitP
    | apply P.comp threshP)
    <;> list_program)

set_option maxHeartbeats 1200000 in
theorem acceptsFO {lo : Ty → Nat} (hl : P lo) :
    FO Address (fun a g => Accepts a (lo a) (readBook a g)) := by
  simp only [Accepts,Certificate.Step,all_rows,some_row,Certificate.Base,Certificate.Up,Certificate.Join,GoalRow,readRow,List.subset_def,
    List.mem_filter,List.mem_append,List.mem_singleton,and_imp]
  bounded_formula
  all_goals exact hl.comp P.input.fst

end Ticket.Complexity

/- Ticket/Loop.lean -/

/-! An order-preserving transfer at every order at least two.
The reverse direction is simply modus ponens with I. -/
namespace Ticket.Boundary

def loop (a : Ty) := (result a ⟶ result a) ⟶ a

theorem loop_order (a : Ty) : (loop a).order = max 2 a.order := by
  rw [loop,Ty.order,Ty.order,result_atomic]
  rfl

private theorem last_merge (u : Ty) (z : Ctx) : Merge [u] z (z ++ [u]) := by
  induction z with
  | nil => exact .left .nil
  | cons _ _ ih => exact .right ih

private theorem wrap_first (u : Ty) {z : Ctx} (ne : z ≠ []) :
    RMerge [u] z (z ++ [u]) := by
  cases z with
  | nil => contradiction
  | cons _ _ => exact .right (last_merge _ _)

private theorem wrap_more (u : Ty) (z : Ctx) :
    RMerge [u] (z ++ [u]) (z ++ [u]) := by
  cases z with
  | nil => exact .both .nil
  | cons x z =>
    exact .right (Merge.absorb (List.singleton_sublist.mpr
      (List.mem_append.mpr (.inr (.head _))))).swap

theorem loop_unbounded {a : Ty} (p : Prov a) (n : Nat) :
    ∃ t, Language id (loop a) t ∧ n < t.height := by
  obtain ⟨t,h⟩ := (language_iff id a).mpr p
  obtain ⟨s,g,_⟩ := open_outer h
  rw [List.append_nil] at g
  have ne : binders a ≠ [] := by
    have f := g.normal
    intro i
    rw [i] at f
    have k := result_atomic a
    generalize result a = r at f k
    cases r with
    | arr => simp [Ty.order] at k
    | atom =>
      generalize s.nodes = m at f
      cases f with
      | neu v =>
        obtain ⟨_,m,_⟩ := v.head rfl
        cases m
  have tall (m : Nat) : ∃ u, Builds id u false (binders (loop a)) (result (loop a)) ∧
      m < u.height := by
    simp only [loop,binders,result]
    induction m with
    | zero => exact ⟨_,.neu (.app .var g (wrap_first _ ne)),Shape.positive _⟩
    | succ m ih =>
      obtain ⟨u,j,b⟩ := ih
      exact ⟨_,.neu (.app .var j (wrap_more _ _)),by simp only [Shape.height]; omega⟩
  obtain ⟨u,j,b⟩ := tall n
  obtain ⟨v,h,k⟩ := close_outer (a := loop a) (z := []) (by simpa using j)
  exact ⟨_,h,by omega⟩

theorem loop_iff (a : Ty) : Prov a ↔ ¬ Listed (Inhabitant (loop a)) := by
  rw [projection_finite id]
  constructor
  · rintro p ⟨l,i⟩
    obtain ⟨n,k⟩ := list_bound l Shape.height
    obtain ⟨t,h,b⟩ := loop_unbounded p n
    exact Nat.not_lt_of_ge (k t (i t h)) b
  · intro u
    have v : ∃ t, Language id (loop a) t := by
      apply Classical.byContradiction
      intro h
      exact u ⟨[],fun t i => False.elim (h ⟨t,i⟩)⟩
    exact Prov.mp ((language_iff id (loop a)).mp v) .i

end Ticket.Boundary

/- Ticket/Membership.lean -/

/-! All three languages reject out-of-range types. -/
namespace Ticket.Complexity
open Certificate Boundary

def LowProv (a : Ty) := a.order ≤ 2 ∧ Prov a
def LowInfinite (a : Ty) := a.order ≤ 2 ∧ ¬ Listed (Inhabitant a)
def LowFinite (a : Ty) := a.order ≤ 2 ∧ Listed (Inhabitant a)

theorem lowFO : FO Address (fun a : Ty => fun _ => a.order ≤ 2) :=
  FO.le P.input.order P.lit

theorem prov_np : NP LowProv := by
  refine ⟨Address,inferInstance,_,lowFO.conj (acceptsFO (lo := fun _ => 0) P.lit),?_⟩
  intro a
  by_cases l : a.order ≤ 2
  · simp only [LowProv,l,true_and,relational l,(body_iff id l).1]
  · simp [LowProv,l]

theorem infinite_np : NP LowInfinite := by
  refine ⟨Address,inferInstance,_,lowFO.conj (acceptsFO threshP),?_⟩
  intro a
  by_cases l : a.order ≤ 2
  · simp only [LowInfinite,l,true_and,relational l,(body_iff id l).2,projection_finite id]
  · simp [LowInfinite,l]

theorem finite_conp : coNP LowFinite := by
  refine ⟨Address,inferInstance,_,lowFO.neg.disj (acceptsFO threshP),?_⟩
  intro a
  by_cases l : a.order ≤ 2
  · simp only [LowFinite,l,true_and,not_true,false_or,relational l,
      (body_iff id l).2,projection_finite id]
  · simp [LowFinite,l]

theorem loopP : P loop := by unfold loop; list_program

theorem transfer : Reduces LowProv LowInfinite := by
  refine ⟨loop,loopP,?_⟩
  intro a
  simp only [LowProv,LowInfinite,← loop_iff,loop_order]
  have : max 2 a.order ≤ 2 ↔ a.order ≤ 2 := by omega
  rw [this]

end Ticket.Complexity

/- Ticket/Tableau.lean -/

/-! A direct input to the SAT compiler from polynomially clocked
nondeterministic Turing machines. One semi-infinite binary tape,
moves left (saturating at zero), right or stationary. A word is written
as 1 b₀ 1 b₁ ... 1 bₙ₋₁ followed by zeros. -/
namespace Ticket.Complexity.TM

abbrev Word := List Bool
abbrev Move := Nat × Bool × Nat × Bool × Nat

structure Machine where
  start : Nat
  accept : List Nat
  moves : List Move

structure Config where
  state : Nat
  pos : Nat
  tape : Nat → Bool

def input (w : Word) (i : Nat) :=
  if i % 2 = 0 then decide (i/2 < w.length) else (w[i/2]?).getD false

def init (M : Machine) (w : Word) : Config := ⟨M.start,0,input w⟩

def next (i d : Nat) := if d = 0 then i-1 else if d = 1 then i+1 else i

def perform (c : Config) (m : Move) : Config :=
  ⟨m.2.2.1,next c.pos m.2.2.2.2,fun j => if j = c.pos then m.2.2.2.1 else c.tape j⟩

def Step (M : Machine) (c d : Config) :=
  ∃ m ∈ M.moves, c.state = m.1 ∧ c.tape c.pos = m.2.1 ∧ d = perform c m

def Path (M : Machine) (w : Word) (l : Nat) (f : Nat → Config) :=
  f 0 = init M w ∧ ∀ t, t < l → Step M (f t) (f (t+1))

def Accept (M : Machine) (p : Poly) (w : Word) :=
  ∃ l, l ≤ p.run w.length ∧ ∃ f, Path M w l f ∧ (f l).state ∈ M.accept

def MachineNP (L : Word → Prop) := ∃ M p, ∀ w, L w ↔ Accept M p w

def states (M : Machine) := M.start :: M.moves.map (fun m => m.2.2.1)

abbrev Name := Sum (Nat × Nat × Nat) (Nat × Nat)
abbrev Marking := Name → Bool

def Local (M : Machine) (n : Nat) (g : Marking) (t : Nat) :=
  ∀ q ∈ states M, ∀ i ∈ List.range (n+1), g (.inl (t,q,i)) = true →
    ∃ m ∈ M.moves, q = m.1 ∧ g (.inr (t,i)) = m.2.1 ∧
      g (.inl (t+1,m.2.2.1,next i m.2.2.2.2)) = true ∧
      g (.inr (t+1,i)) = m.2.2.2.1 ∧
      ∀ j ∈ List.range (n+1), ¬ j = i → g (.inr (t+1,j)) = g (.inr (t,j))

def Table (M : Machine) (p : Poly) (w : Word) (g : Marking) :=
  let n := p.run w.length
  g (.inl (0,M.start,0)) = true ∧
  (∀ i ∈ List.range (n+1), g (.inr (0,i)) = input w i) ∧
  ∃ l ∈ List.range (n+1), (∀ t ∈ List.range l, Local M n g t) ∧
    ∀ q ∈ states M, ∀ i ∈ List.range (n+1), g (.inl (l,q,i)) = true → q ∈ M.accept

variable {M : Machine} {p : Poly} {w : Word} {n l : Nat} {g : Marking}

def trace (f : Nat → Config) : Marking
  | .inl (t,q,i) => decide ((f t).state = q ∧ (f t).pos = i)
  | .inr (t,i) => (f t).tape i

theorem table_of_accept (h : Accept M p w) : ∃ g, Table M p w g := by
  obtain ⟨l,b,f,⟨e,r⟩,a⟩ := h
  refine ⟨trace f,by simp [trace,e,init],fun i _ => by simp [trace,e,init],
    l,List.mem_range.mpr (Nat.lt_succ_of_le b),?_,?_⟩
  · intro t ht q _ i _ z
    simp only [trace,decide_eq_true_eq] at z
    obtain ⟨m,k,u,v,d⟩ := r t (List.mem_range.mp ht)
    obtain ⟨rfl,rfl⟩ := z
    refine ⟨m,k,u,v,by simp [trace,d,perform],by simp [trace,d,perform],?_⟩
    intro j _ ne
    simp [trace,d,perform,ne]
  · intro q _ i _ z
    simp only [trace,decide_eq_true_eq] at z
    rw [← z.1]
    exact a

def Tracks (M : Machine) (n : Nat) (g : Marking) (t : Nat) (c : Config) :=
  c.state ∈ states M ∧ c.pos ≤ t ∧ g (.inl (t,c.state,c.pos)) = true ∧
  ∀ i ∈ List.range (n+1), g (.inr (t,i)) = c.tape i

theorem advance {t : Nat} {c : Config} (b : t < n) (u : Local M n g t)
    (e : Tracks M n g t c) : ∃ d, Step M c d ∧ Tracks M n g (t+1) d := by
  obtain ⟨a,h,s,w⟩ := e
  have i : c.pos ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  obtain ⟨m,k,x,y,z,v,r⟩ := u c.state a c.pos i s
  refine ⟨perform c m,⟨m,k,x,(w _ i).symm.trans y,rfl⟩,
    .tail _ (List.mem_map.mpr ⟨m,k,rfl⟩),?_,z,?_⟩
  · simp only [perform,next]; split <;> (try split) <;> omega
  · intro j ij
    change _ = if j = c.pos then m.2.2.2.1 else c.tape j
    split
    · subst j; exact v
    · exact (r j ij (by assumption)).trans (w j ij)

/-- Extra marked states are harmless. Follow just one marked path. -/
theorem follow (b : l ≤ n) (s : g (.inl (0,M.start,0)) = true)
    (i : ∀ j ∈ List.range (n+1), g (.inr (0,j)) = input w j)
    (r : ∀ t ∈ List.range l, Local M n g t) :
    ∃ f, Path M w l f ∧ Tracks M n g l (f l) := by
  induction l with
  | zero => exact ⟨fun _ => init M w,⟨rfl,by simp⟩,.head _,Nat.le_refl _,s,i⟩
  | succ l ih =>
    obtain ⟨f,⟨e,a⟩,t⟩ := ih (by omega) (fun j u =>
      r j (List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp u))))
    obtain ⟨d,h,v⟩ := advance b (r l (List.mem_range.mpr (Nat.lt_succ_self _))) t
    let f' := fun j => if j = l+1 then d else f j
    refine ⟨f',⟨by simp [f',e],?_⟩,by simpa [f'] using v⟩
    intro j hj
    by_cases k : j = l
    · subst j; simpa [f'] using h
    · simpa [f',show j ≠ l+1 by omega,k] using a j (by omega)

theorem table_iff (M : Machine) (p : Poly) (w : Word) :
    Accept M p w ↔ ∃ g, Table M p w g := by
  refine ⟨table_of_accept,?_⟩
  rintro ⟨g,s,i,l,b,r,z⟩
  have h := Nat.le_of_lt_succ (List.mem_range.mp b)
  obtain ⟨f,d,a,t,y,_⟩ := follow h s i r
  exact ⟨l,h,f,d,z _ a _ (List.mem_range.mpr (by omega)) y⟩

end Ticket.Complexity.TM

/- Ticket/Clocked.lean -/

/-! Every polynomially clocked binary machine language belongs to the
descriptive class. This direction supplies hardness for machine NP. -/
namespace Ticket.Complexity.TM

theorem clockP (p : Poly) : P p.run := by
  induction p with
  | arg => exact P.input
  | lit _ => exact P.lit
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | comp _ _ i j => exact i.comp j

section
variable {X V : Type} [Data X] [Data V] {a b : X → V} {d : X → Bool}

theorem read_value (h : P a) (i : P d) : FO V (fun x g => g (a x) = d x) := by
  have p := FO.bit h
  have q := FO.pure (V := V) i
  apply ((p.conj q).disj (p.neg.conj q.neg)).equiv
  intro x g
  cases g (a x) <;> cases d x <;> simp

theorem same_value (h : P a) (i : P b) : FO V (fun x g => g (a x) = g (b x)) := by
  have p := FO.bit h
  have q := FO.bit i
  apply ((p.conj q).disj (p.neg.conj q.neg)).equiv
  intro x g
  cases g (a x) <;> cases g (b x) <;> simp

end

set_option maxHeartbeats 1200000 in
theorem tableFO (M : Machine) (p : Poly) : FO Name (Table M p) := by
  unfold Table Local next input
  repeat' with_reducible first
    | apply FO.all
    | apply FO.ex
    | apply FO.conj
    | apply FO.neg
    | apply FO.imp
    | apply FO.bit
    | apply same_value
    | apply read_value
    | apply FO.equal
    | apply FO.mem
  all_goals list_program
  all_goals first | apply P.comp (clockP p) | apply P.atD
  all_goals list_program

theorem machine_np {L : Word → Prop} (h : MachineNP L) : NP L := by
  obtain ⟨M,p,e⟩ := h
  exact ⟨Name,inferInstance,_,tableFO M p,fun w => (e w).trans (table_iff M p w)⟩

end Ticket.Complexity.TM

/- Ticket/Reductions.lean -/

/-! The complete signed incidence reduction, with an explicit order bound. -/
namespace Ticket.Complexity
open Boundary

theorem close_low {z : Ctx} {a : Ty} (l : a.order ≤ 2)
    (h : ∀ x ∈ z, x.order ≤ 1) : (close z a).order ≤ 2 := by
  induction z generalizing a with
  | nil => exact l
  | cons x z ih =>
    have t := h x (.head _)
    exact ih (a := x ⟶ a) (by rw [Ty.order]; omega) (fun y b => h _ (.tail _ b))

theorem target_low (s : Instance) : (target s).order ≤ 2 := by
  apply close_low (by simp [Sat.result,Ty.order])
  intro a i
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp i
  exact Sat.all_order_le_one _ m

theorem target_body (s : Instance) :
    Satisfies s ↔ Ticket.Body.Covers (Sat.env (vars s) (count s))
      (Sat.ty (vars s) (count s) (hits s)) Sat.result :=
  (incidence s).trans ⟨Sat.construct (Nat.succ_pos _) (valid_hits s),Sat.Interpret.extract⟩

theorem machine_source {L : TM.Word → Prop} (h : TM.MachineNP L) :
    Reduces L (@Satisfies Nat) :=
  cnf_complete.2 _ _ (TM.machine_np h)

theorem finite_verifiers :
    ShortVerifier LowProv ∧ ShortVerifier LowInfinite ∧ ShortVerifier (fun a => ¬ LowFinite a) :=
  ⟨prov_np.short,infinite_np.short,NP.short finite_conp⟩

end Ticket.Complexity

/- Ticket/Classification.lean -/

/-! Order-two complexity. Statements use the descriptive class, uniform
list-program reductions, and the original Hilbert and term predicates.
The last theorem gives hardness directly for clocked machines. -/
namespace Ticket.Complexity
open Boundary

theorem target_iff (s : Instance) : Satisfies s ↔ Prov (target s) := by
  rw [target_body]
  exact ⟨Ticket.Body.covers_prov (Sat.env_nodup _ _),
    Ticket.Body.prov_covers (Sat.env_nodup _ _) (fun _ i => Sat.all_order_le_one _ i)⟩

theorem loop_target (s : Instance) :
    (loop (target s)).order ≤ 2 ∧
    (Satisfies s ↔ ¬ Listed (Inhabitant (loop (target s)))) := by
  have h := target_low s
  exact ⟨by rw [loop_order]; omega,(target_iff s).trans (loop_iff _)⟩

theorem prov_complete : Complete NP LowProv := by
  refine ⟨prov_np,?_⟩
  intro X d L h
  apply (cnf_complete.2 X L h).trans
  refine ⟨target,targetP,?_⟩
  intro s
  simp only [LowProv,target_low,true_and,target_iff]

theorem infinite_complete : Complete NP LowInfinite := by
  refine ⟨infinite_np,?_⟩
  intro X d L h
  exact (prov_complete.2 X L h).trans transfer

theorem finite_complete : Complete coNP LowFinite := by
  refine ⟨finite_conp,?_⟩
  intro X d L h
  obtain ⟨f,u,v⟩ := cnf_complete.2 X (fun x => ¬ L x) h
  refine ⟨_,loopP.comp (targetP.comp u),?_⟩
  intro x
  obtain ⟨l,t⟩ := loop_target (f x)
  simp only [LowFinite,l,true_and]
  simpa only [Classical.not_not] using not_congr ((v x).trans t)

theorem classification :
    Complete NP LowProv ∧ Complete NP LowInfinite ∧ Complete coNP LowFinite :=
  ⟨prov_complete,infinite_complete,finite_complete⟩

theorem machine_hard {L : TM.Word → Prop} (h : TM.MachineNP L) :
    Reduces L LowProv ∧ Reduces L LowInfinite ∧ Reduces (fun w => ¬ L w) LowFinite := by
  have t := TM.machine_np h
  refine ⟨prov_complete.2 _ _ t,infinite_complete.2 _ _ t,finite_complete.2 _ _ ?_⟩
  simpa [coNP] using t

end Ticket.Complexity

/- Ticket/Blocks.lean -/

/-! In a fixed finite family of contexts, let each position stand for a
positive block of copies of its type. Reading from a leaf upwards, the
relation "the later context contracts onto the earlier one" is almost full.
Contraction preserves every proof node, not only existence of a proof. -/
namespace Ticket

theorem NF.squeeze {w v : Ctx} {a : Ty} {k : Bool} {n : Nat}
    (p : NF k w a n) (e : Squeeze w v) : NF k v a n := by
  induction p generalizing v with
  | var =>
    cases e with
    | keep h => cases h; exact .var
    | share h => cases h
  | neu _ ih => exact .neu (ih e)
  | lam _ ih => exact .lam (ih (.keep e))
  | app _ _ m ih jh =>
    obtain ⟨_,_,d,i,j⟩ := m.squeeze e
    exact .app (ih i) (jh j) d

namespace Blocks

variable {a : Ty} {v w z : Ctx}

theorem split (p : Squeeze w (a::v)) :
    ∃ n t, w = List.replicate (n+1) a ++ t ∧ Squeeze t v := by
  generalize e : a::v = u at p
  induction p with
  | nil => cases e
  | keep h => cases e; exact ⟨0,_,rfl,h⟩
  | share h ih =>
    obtain ⟨n,t,f,g⟩ := ih e
    cases e
    subst_vars
    exact ⟨n+1,t,by simp only [List.replicate_succ,List.cons_append],g⟩

theorem extend {i j : Nat} (le : i ≤ j) (e : Squeeze w z) :
    Squeeze (List.replicate (j+1) a ++ w) (List.replicate (i+1) a ++ z) := by
  have diag (k : Nat) : Squeeze (List.replicate k a ++ w) (List.replicate k a ++ z) := by
    induction k with
    | zero => exact e
    | succ k ih =>
      simp only [List.replicate_succ,List.cons_append]
      exact .keep ih
  induction le with
  | refl => exact diag _
  | step l ih =>
    simp only [List.replicate_succ,List.cons_append] at ih ⊢
    exact .share ih

theorem afNat : AF (fun m n : Nat => m ≤ n) := by
  intro f
  obtain ⟨i,_,b⟩ := AF.minimum (fun _ => True) f ⟨0,trivial⟩
  exact ⟨i,i+1,Nat.lt_succ_self _,b _ trivial⟩

abbrev Expansion (v : Ctx) := {w : Ctx // Squeeze w v}

theorem fixed (v : Ctx) : AF (fun i j : Expansion v => Squeeze j.val i.val) := by
  induction v with
  | nil =>
    have h (i : Expansion []) : i.val = [] := by
      obtain ⟨_,e⟩ := i; cases e; rfl
    intro f
    exact ⟨0,1,by decide,by simp only [h]; exact .nil⟩
  | cons a v ih =>
    classical
    have e (i : Expansion (a::v)) :
        ∃ n : Nat, ∃ t : Expansion v, i.val = List.replicate (n+1) a ++ t.val := by
      obtain ⟨n,t,r,h⟩ := split i.property
      exact ⟨n,⟨t,h⟩,r⟩
    let k := fun i => Classical.choose (e i)
    let t := fun i => Classical.choose (Classical.choose_spec (e i))
    have eq (i) : i.val = List.replicate (k i+1) a ++ (t i).val :=
      Classical.choose_spec (Classical.choose_spec (e i))
    apply AF.mono _ ((afNat.pull k).inter (ih.pull t))
    intro i j h
    rw [eq i,eq j]
    exact extend h.1 h.2

def Narrow (W : List Ctx) (q : Goal) := ∃ v ∈ W, Squeeze q.ctx v

def Fits (p q : Goal) := tag p = tag q ∧ Squeeze q.ctx p.ctx

theorem pair {W : List Ctx} {s : Ctx} (f : Nat → Goal)
    (b : ∀ i, (f i).ty ∈ s) (h : ∀ i, Narrow W (f i)) :
    ∃ i j, i < j ∧ Fits (f i) (f j) := by
  classical
  let v := fun i => Classical.choose (h i)
  have e (i) : v i ∈ W ∧ Squeeze (f i).ctx (v i) := Classical.choose_spec (h i)
  have tags := AF.equalOn (fun i => tag (f i)) (s.map (true, ·) ++ s.map (false, ·)) (by
    intro i
    unfold tag
    cases (f i).k with
    | true => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,b i,rfl⟩))
    | false => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,b i,rfl⟩)))
  have same := AF.equalOn v W (fun i => (e i).1)
  obtain ⟨g,m,c⟩ := (tags.inter same).homogeneous id
  have t (i) : Squeeze (f (g i)).ctx (v (g 0)) := by
    cases i with
    | zero => exact (e _).2
    | succ i =>
      rw [show v (g 0) = v (g (i+1)) from (c 0 (i+1) (Nat.succ_pos _)).2]
      exact (e _).2
  obtain ⟨i,j,l,u⟩ := fixed (v (g 0)) (fun i => ⟨_,t i⟩)
  exact ⟨g i,g j,m.strictMono _ _ l,(c i j l).1,u⟩

end Blocks
end Ticket

/- Ticket/Ascend.lean -/

/-! Search upwards from a leaf. The bound depends only on the type
alphabet and a finite set of permitted block patterns. -/
namespace Ticket.Blocks
variable {s : Ctx} {W : List Ctx} {h t : History} {q : Goal}

def palette (s : Ctx) (d : Nat) := s.flatMap fun b =>
  (words s d).flatMap fun z => [Goal.mk true z b, Goal.mk false z b]

def offers (s : Ctx) (W : List Ctx) (h : History) :=
  (palette s (2 ^ (h.length + 1))).filter fun q =>
    W.any (squeezes q.ctx) &&
    h.all (fun p => !((tag p == tag q) && squeezes q.ctx p.ctx))

theorem offered : q ∈ offers s W h ↔ q ∈ palette s (2 ^ (h.length+1)) ∧
    Narrow W q ∧ ∀ p ∈ h, ¬ Fits p q := by
  simp only [offers,List.mem_filter,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq,squeezes_iff,Narrow,Fits]

theorem eligible (o : q.ok s) (b : q.ctx.length ≤ 2 ^ (h.length+1))
    (w : Narrow W q) (ne : ∀ p ∈ h, ¬ Fits p q) : q ∈ offers s W h := by
  refine offered.mpr ⟨?_,w,ne⟩
  refine List.mem_flatMap.mpr ⟨_,o.2,List.mem_flatMap.mpr ⟨_,mem_words o.1 b,?_⟩⟩
  obtain ⟨k,z,a⟩ := q
  cases k <;> simp

def Above (s : Ctx) (W : List Ctx) (t h : History) :=
  ∃ q, t = q::h ∧ q ∈ offers s W h

theorem ends (s : Ctx) (W : List Ctx) : WellFounded (Above s W) := by
  classical
  apply WellFounded.intro
  intro h
  apply Classical.byContradiction
  intro bad
  let B := {v : History // ¬ Acc (Above s W) v}
  have step (x : B) : ∃ q, q ∈ offers s W x.val ∧ ¬ Acc (Above s W) (q::x.val) := by
    apply Classical.byContradiction
    intro hn
    apply x.property
    apply Acc.intro
    rintro _ ⟨q,rfl,u⟩
    exact Classical.byContradiction (fun a => hn ⟨q,u,a⟩)
  let advance := fun x : B => (⟨Classical.choose (step x) :: x.val,
    (Classical.choose_spec (step x)).2⟩ : B)
  let seq : Nat → B := Nat.rec (motive := fun _ => B) ⟨h,bad⟩ (fun _ => advance)
  let f := fun i => Classical.choose (step (seq i))
  have e (i) := offered.mp (Classical.choose_spec (step (seq i))).1
  have earlier (i j : Nat) (l : i < j) : f i ∈ (seq j).val := by
    induction l with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  have u (i) : (f i).ty ∈ s := by
    obtain ⟨a,m,k⟩ := List.mem_flatMap.mp (e i).1
    obtain ⟨z,_,t⟩ := List.mem_flatMap.mp k
    rcases List.mem_cons.mp t with t|t
    · change f i = _ at t; rw [t]; exact m
    · have r : f i = _ := List.mem_singleton.mp t
      rw [r]; exact m
  obtain ⟨i,j,l,d⟩ := pair f u (fun i => (e i).2.1)
  exact (e j).2.2 _ (earlier i j l) d

def high : List Nat → Nat
  | [] => 0
  | x :: xs => max x (high xs)

theorem high_ge {n : Nat} {xs : List Nat} (i : n ∈ xs) : n ≤ high xs := by
  induction xs with
  | nil => cases i
  | cons x l ih =>
    rw [high]
    rcases List.mem_cons.mp i with rfl|i
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih i) (Nat.le_max_right _ _)

def cap (s : Ctx) (W : List Ctx) (h : History) : Nat :=
  max h.length (high ((offers s W h).attach.map fun x => cap s W (x.val :: h)))
termination_by (ends s W).wrap h
decreasing_by exact (show Above s W _ _ from ⟨_,rfl,x.property⟩)

theorem cap_ge (s : Ctx) (W : List Ctx) (h : History) : h.length ≤ cap s W h := by
  rw [cap]
  exact Nat.le_max_left _ _

theorem cap_mono (i : q ∈ offers s W h) : cap s W (q::h) ≤ cap s W h := by
  conv => rhs; rw [cap]
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  exact high_ge (List.mem_map.mpr ⟨⟨q,i⟩,List.mem_attach _ _,rfl⟩)

end Ticket.Blocks

/- Ticket/BinderTest.lean -/

/-! A finite filter on binder histories. Read each path from the root,
pushing the domain at a lambda. If it equals the top, one may instead
leave that top unchanged. The saved stack must stay in the finite list W.
The bottom-up state is the set of possible starting stacks. -/
namespace Ticket.Blocks
open Boundary

def push (W us : List Ctx) (a : Ty) : List Ctx :=
  W.filter fun v => decide (a::v ∈ us ∨ v.head? = some a ∧ v ∈ us)

def both (ls rs : List Ctx) := ls.filter (fun v => decide (v ∈ rs))

def stacks (W : List Ctx) : Shape Ty → List Ctx
  | .var _ => W
  | .neu _ t => stacks W t
  | .lam a _ t => push W (stacks W t) a
  | .app _ _ t u => both (stacks W t) (stacks W u)

variable {W : List Ctx} {a b : Ty} {t u : Shape Ty} {v : Ctx} {m : Nat}

theorem stacks_sub (W : List Ctx) (t : Shape Ty) : (stacks W t).Sublist W := by
  induction t with
  | var => exact .refl _
  | neu _ _ ih => exact ih
  | lam => exact List.filter_sublist
  | app _ _ _ _ ih _ => exact List.filter_sublist.trans ih

@[simp] theorem pass_lam : v ∈ stacks W (.lam a b t) ↔ v ∈ W ∧
    (a::v ∈ stacks W t ∨ v.head? = some a ∧ v ∈ stacks W t) := by
  simp only [stacks,push,List.mem_filter,decide_eq_true_eq]

@[simp] theorem pass_app : v ∈ stacks W (.app a b t u) ↔
    v ∈ stacks W t ∧ v ∈ stacks W u := by
  simp only [stacks,both,List.mem_filter,decide_eq_true_eq]

def Slice (W : List Ctx) (a : Ty) (t : Shape Ty) := Language id a t ∧ [] ∈ stacks W t

def tester (W : List Ctx) (b : Nat) : Machine Ty (List Ctx × Nat) where
  var _ := (W,min b 1)
  neu _ x := (x.1,min b (x.2 + 1))
  lam a _ x := (push W x.1 a,min b (x.2 + 1))
  app _ _ x y := (both x.1 y.1,min b (x.2 + y.2 + 1))
  final x := decide ([] ∈ x.1 ∧ x.2 = b)

theorem tester_run (W : List Ctx) (b : Nat) (t : Shape Ty) :
    (tester W b).run t = (stacks W t,min b t.nodes) := by
  induction t <;> simp only [Machine.run,stacks,Shape.nodes, *] <;>
    simp only [tester,Prod.mk.injEq,true_and] <;> omega

def states (W : List Ctx) (b : Nat) :=
  (sublists W).flatMap (fun l => (List.range (b+1)).map fun i => (l,i))

def test (W : List Ctx) (b : Nat) := (tester W b).number (states W b) ([],0)

theorem test_ok (W : List Ctx) (b : Nat) (t : Shape Ty) :
    (test W b).final ((test W b).run t) = true ↔ [] ∈ stacks W t ∧ b ≤ t.nodes := by
  have all (s : Shape Ty) : (tester W b).run s ∈ states W b := by
    rw [tester_run]
    exact List.mem_flatMap.mpr ⟨_,mem_sublists.mpr (stacks_sub _ _),List.mem_map.mpr
      ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_left _ _)),rfl⟩⟩
  change (tester W b).final (decode (states W b) ([],0) ((test W b).run t)) = true ↔ _
  rw [test,Machine.number_run _ _ _ all,tester_run]
  simp only [tester,decide_eq_true_eq]
  apply and_congr_right
  intro _
  omega

def exceeds (W : List Ctx) (a : Ty) (b : Nat) := (test W b).meets id a

theorem exceeds_iff : exceeds W a m = true ↔ ∃ t, Slice W a t ∧ m ≤ t.nodes := by
  simp only [exceeds,Machine.meets_iff,test_ok,Slice,and_assoc]

def included (W : List Ctx) (a : Ty) := !((test W 0).complement.meets id a)

theorem included_iff : included W a = true ↔ ∀ t, Language id a t → [] ∈ stacks W t := by
  simp only [included,Bool.not_eq_true',Machine.inclusion_iff,test_ok,Nat.zero_le,and_true]

end Ticket.Blocks

/- Ticket/ChainBound.lean -/

/-! The history of an extremal proof, read from a leaf to the root.
The extra label is the index of the allowed ambient stack. -/
namespace Ticket.Boundary

theorem Builds.squeeze {t : Shape Ty} {k : Bool} {z w : Ctx} {a : Ty}
    (p : Builds id t k z a) (e : Squeeze z w) : Builds id t k w a := by
  induction p generalizing w with
  | var =>
    cases e with
    | keep h => cases h; exact .var
    | share h => cases h
  | neu _ ih => exact .neu (ih e)
  | lam _ ih => exact .lam (ih (.keep e))
  | app _ _ m ih jh =>
    obtain ⟨_,_,d,i,j⟩ := m.squeeze e
    exact .app (ih i) (jh j) d

end Ticket.Boundary
namespace Ticket.Blocks
open Boundary
variable {W : List Ctx} {a b : Ty} {k : Bool} {s v w z : Ctx} {t : Shape Ty} {m n : Nat}

theorem merge_length {l r : Ctx} (e : Merge l r z) :
    z.length ≤ l.length + r.length := by
  induction e <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem ctx_size (p : Builds id t k z a) : z.length ≤ t.nodes := by
  induction p with
  | var => exact Nat.le_refl _
  | app _ _ e ih jh => have := merge_length e.merge; rw [Shape.nodes]; omega
  | neu _ ih => rw [Shape.nodes]; omega
  | lam _ ih => rw [Shape.nodes]; rw [List.length_cons] at ih; omega

def code (W : List Ctx) (a : Ty) (v : Ctx) := a ⟶ .atom (W.idxOf v)
def alphabet (s : Ctx) (W : List Ctx) := s ++ s.flatMap (fun a => W.map (code W a))

theorem code_eq {u : Ctx} (j : v ∈ W) (l : u ∈ W)
    (e : code W a v = code W b u) : a = b ∧ v = u := by
  have d := Ty.arr.inj e
  have i := List.idxOf_lt_length_of_mem j
  have k := List.idxOf_lt_length_of_mem l
  have p := congrArg (fun n => W[n]?) (Ty.atom.inj d.2)
  exact ⟨d.1,by simpa only [List.getElem?_eq_getElem i,List.getElem?_eq_getElem k,
    List.getElem_idxOf,Option.some.injEq] using p⟩

def MaxAt (W : List Ctx) (v : Ctx) (k : Bool) (z : Ctx) (a : Ty) (n : Nat) :=
  ∀ t, Builds id t k z a → v ∈ stacks W t → t.nodes ≤ n

def Ceiling (W : List Ctx) (q : Goal) (n : Nat) :=
  ∀ a v, q.ty = code W a v → MaxAt W v q.k q.ctx a n

def Chain (s : Ctx) (W : List Ctx) (m : Nat) :=
  ∃ h : History,
    cap (alphabet s W) (W.flatMap sublists) h ≤ cap (alphabet s W) (W.flatMap sublists) [] ∧
    m < 2 ^ h.length ∧ ∀ q ∈ h, Ceiling W q m

theorem empty_chain (s : Ctx) (W : List Ctx) : Chain s W 0 :=
  ⟨[],Nat.le_refl _,by decide,by simp⟩

theorem narrow {q : Goal} (e : q.ctx.Sublist w) (d : Squeeze w v) (i : v ∈ W) :
    Narrow (W.flatMap sublists) q := by
  obtain ⟨x,y,r,_,u⟩ := (Merge.absorb e).squeeze d
  exact ⟨y,List.mem_flatMap.mpr ⟨v,i,mem_sublists.mpr r.subR⟩,u⟩

theorem extend_chain (p : Builds id t k z a) (f : v ∈ stacks W t)
    (sub : z.Sublist w) (d : Squeeze w v) (ok : (Goal.mk k z a).ok s)
    (big : MaxAt W v k z a t.nodes)
    (l : m < t.nodes) (u : t.nodes ≤ 2*m+1) (i : Chain s W m) :
    Chain s W t.nodes := by
  obtain ⟨h,r,b,g⟩ := i
  have n : t.nodes < 2 ^ (h.length+1) := by rw [Nat.pow_succ]; omega
  let q := Goal.mk k z (code W a v)
  have j : v ∈ W := (stacks_sub _ _).subset f
  have o : q.ok (alphabet s W) := by
    refine ⟨List.Subset.trans ok.1 (List.subset_append_left _ _),?_⟩
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨a,ok.2,List.mem_map.mpr ⟨v,j,rfl⟩⟩))
  have ne : ∀ y ∈ h, ¬ Fits y q := by
    rintro y e ⟨eq,sq⟩
    have ek : y.k = k := congrArg Prod.fst eq
    have ea : y.ty = code W a v := congrArg Prod.snd eq
    have c := g y e a v ea
    rw [ek] at c
    exact Nat.not_lt_of_ge (c t (p.squeeze sq) f) l
  have hq := eligible o (h := h) (Nat.le_trans (ctx_size p) (Nat.le_of_lt n))
    (narrow sub d j) ne
  refine ⟨q::h,Nat.le_trans (cap_mono hq) r,n,?_⟩
  intro y e b x eq u r w
  rcases List.mem_cons.mp e with rfl|e
  · obtain ⟨rfl,rfl⟩ := code_eq j ((stacks_sub _ _).subset w) eq
    exact big u r w
  · exact Nat.le_trans (g y e b x eq u r w) (Nat.le_of_lt l)

end Ticket.Blocks

/- Ticket/Largest.lean -/

/-! In a largest permitted proof every child is largest at its own
starting stack. Follow the child with more nodes at a binary rule. -/
namespace Ticket.Blocks
open Boundary
variable {W : List Ctx} {a b : Ty} {k : Bool} {s v w z : Ctx} {t : Shape Ty}

theorem push_step (m : v ∈ stacks W (.lam a b t)) (d : Squeeze w v) :
    ∃ u, u ∈ stacks W t ∧ Squeeze (a::w) u ∧
      ∀ r, u ∈ stacks W r → v ∈ stacks W (.lam a b r) := by
  obtain ⟨j,m⟩ := pass_lam.mp m
  rcases m with i|⟨h,i⟩
  · exact ⟨_,i,.keep d,fun _ e => pass_lam.mpr ⟨j,.inl e⟩⟩
  · obtain ⟨q,rfl⟩ := List.head?_eq_some_iff.mp h
    exact ⟨_,i,.share d,fun _ e => pass_lam.mpr ⟨j,.inr ⟨rfl,e⟩⟩⟩

theorem chain (cl : Closed s) (p : Builds id t k z a)
    (f : v ∈ stacks W t) (sub : z.Sublist w) (d : Squeeze w v)
    (ok : (Goal.mk k z a).ok s) (big : MaxAt W v k z a t.nodes) :
    Chain s W t.nodes := by
  induction p generalizing v w with
  | var =>
    exact extend_chain .var f sub d ok big (Nat.lt_succ_self _) (Nat.le_refl _) (empty_chain _ _)
  | @neu z a t p ih =>
    have u : MaxAt W v true z a t.nodes := by
      intro r g e
      exact Nat.le_of_succ_le_succ (big _ (.neu g) e)
    exact extend_chain (.neu p) f sub d ok big (Nat.lt_succ_self _)
      (by simp only [Shape.nodes]; omega) (ih f sub d ⟨ok.1,ok.2⟩ u)
  | @lam z a b t p ih =>
    obtain ⟨v',m,k,lift⟩ := push_step f d
    have u : MaxAt W v' false (a::z) b t.nodes := by
      intro r g e
      exact Nat.le_of_succ_le_succ (big _ (.lam g) (lift _ e))
    obtain ⟨i,j⟩ := cl (a := a) (b := b) ok.2
    have e : (a::z) ⊆ s := List.cons_subset.mpr ⟨i,ok.1⟩
    exact extend_chain (.lam p) f sub d ok big (Nat.lt_succ_self _)
      (by simp only [Shape.nodes]; omega) (ih m (sub.cons_cons a) k ⟨e,j⟩ u)
  | @app a b l r z t u p g e ih jh =>
    obtain ⟨x,y⟩ := pass_app.mp f
    have lz := e.merge.subL
    have rz := e.merge.subR
    have i := List.Subset.trans lz.subset ok.1
    have j := List.Subset.trans rz.subset ok.1
    have k := p.normal.target cl i rfl
    by_cases h : u.nodes ≤ t.nodes
    · have mx : MaxAt W v true l (a ⟶ b) t.nodes := by
        intro s' p' v'
        have c := big _ (.app p' g e) (pass_app.mpr ⟨v',y⟩)
        simp only [Shape.nodes] at c
        omega
      exact extend_chain (.app p g e) f sub d ok big
        (by simp only [Shape.nodes]; omega) (by simp only [Shape.nodes]; omega)
        (ih x (lz.trans sub) d ⟨i,k⟩ mx)
    · have mx : MaxAt W v false r a u.nodes := by
        intro s' g' v'
        have c := big _ (.app p g' e) (pass_app.mpr ⟨x,v'⟩)
        simp only [Shape.nodes] at c
        omega
      exact extend_chain (.app p g e) f sub d ok big
        (by simp only [Shape.nodes]; omega) (by simp only [Shape.nodes]; omega)
        (jh y (rz.trans sub) d ⟨j,(cl k).1⟩ mx)

def cutoff (a : Ty) (W : List Ctx) := 2 ^ cap (alphabet a.subs W) (W.flatMap sublists) []

theorem max_bound (p : Slice W a t) (big : ∀ r, Slice W a r → r.nodes ≤ t.nodes) :
    t.nodes < cutoff a W := by
  obtain ⟨u,m⟩ := p
  obtain ⟨h,r,l,_⟩ := chain a.closed u m (.refl _) .nil ⟨by simp,a.self_mem⟩
    (fun r d k => big r ⟨d,k⟩)
  exact Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (Nat.le_trans (cap_ge _ _ h) r))

end Ticket.Blocks

/- Ticket/Slice.lean -/

/-! Deciding finiteness for a finite set of permitted binder stacks at
any order. The unrestricted transfer checks inclusion independently. -/
namespace Ticket.Blocks
open Boundary

variable {W : List Ctx} {a : Ty}

theorem bounded_slice (h : Listed (Slice W a)) :
    ∀ t, Slice W a t → t.nodes < cutoff a W := by
  obtain ⟨ts,c⟩ := h
  obtain ⟨m,b⟩ := list_bound ts Shape.nodes
  intro t p
  obtain ⟨u,j,e⟩ := AF.minimum (Slice W a) (fun r => m - r.nodes) ⟨t,p⟩
  have big (r : Shape Ty) (i : Slice W a r) : r.nodes ≤ u.nodes := by
    have l := b r (c r i)
    have k := e r i
    omega
  exact Nat.lt_of_le_of_lt (big t p) (max_bound j big)

def finiteSlice (W : List Ctx) (a : Ty) := !(exceeds W a (cutoff a W))

theorem finiteSlice_iff (W : List Ctx) (a : Ty) :
    finiteSlice W a = true ↔ Listed (Slice W a) := by
  rw [finiteSlice,Bool.not_eq_true',← Bool.not_eq_true,exceeds_iff]
  constructor
  · intro h
    refine ⟨candidates id (cutoff a W) (goalOf a),?_⟩
    intro t p
    have i : ¬ cutoff a W ≤ t.nodes := fun b => h ⟨t,p,b⟩
    exact Builds.mem p.1 (Nat.le_trans t.height_le (by omega))
  · rintro h ⟨t,p,b⟩
    exact Nat.not_lt_of_ge b (bounded_slice h t p)

theorem restricted_infinite (i : finiteSlice W a = false) :
    ¬ Listed (Inhabitant a) := by
  intro h
  obtain ⟨ts,b⟩ := (projection_finite id _).mp h
  have t := (finiteSlice_iff W a).mpr ⟨ts,fun t p => b t p.1⟩
  rw [i] at t
  contradiction

theorem included_finite (h : included W a = true) :
    finiteSlice W a = true ↔ Listed (Inhabitant a) := by
  rw [projection_finite id,finiteSlice_iff]
  have same : Slice W a = Language id a := by
    funext t
    exact propext ⟨fun i => i.1,fun i => ⟨i,included_iff.mp h _ i⟩⟩
  rw [same]

/-- A negative result for the slice certifies unrestricted infinitude.
For a finite slice we check whether that slice contains every proof. -/
def classify (W : List Ctx) (a : Ty) : Option Bool :=
  if finiteSlice W a then
    if included W a then some true else none
  else some false

theorem classify_spec {b : Bool} (h : classify W a = some b) :
    b = true ↔ Listed (Inhabitant a) := by
  unfold classify at h
  split at h
  · split at h
    · rename_i g i
      cases h
      rw [← included_finite i,g]
    · contradiction
  · rename_i g
    cases h
    simp [restricted_infinite (Bool.eq_false_iff.mpr g)]

end Ticket.Blocks

/- Ticket/SingleInner.lean -/

/-! A syntactic fragment. After the initial abstractions, every new
binder has the same domain. Its multiplicity is unrestricted. -/
namespace Ticket.Blocks
open Boundary

def Uniform (B : Ctx) (p : Ty) :=
  ∀ x ∈ p::B, ∀ y ∈ binders x, ∀ r ∈ binders y, r = p

def family (B : Ctx) (p : Ty) := sublists B ++ (sublists B).map (p :: ·)

variable {B v z : Ctx} {p x a b : Ty} {k : Bool} {t : Shape Ty}

theorem inner_mem (h : v.Sublist B) : v ∈ family B p :=
  List.mem_append.mpr (.inl (mem_sublists.mpr h))

theorem inner_push (i : v ∈ family B p) :
    p::v ∈ family B p ∨ v.head? = some p := by
  rcases List.mem_append.mp i with i|i
  · exact .inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,i,rfl⟩)))
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
    exact .inr rfl

theorem spine_binder (i : (a ⟶ b) ∈ x.spine) : a ∈ binders x := by
  induction x with
  | atom => simp [Ty.spine] at i
  | arr x y _ ih =>
    rw [Ty.spine,List.mem_cons] at i
    rw [binders,List.mem_append]
    rcases i with h|h
    · cases h; exact .inr (.head _)
    · exact .inl (ih h)

def Phase (B : Ctx) (p : Ty) (v : Ctx) (k : Bool) (a : Ty) :=
  k = true ∨ (binders a ++ v).Sublist B ∨ ∀ r ∈ binders a, r = p

theorem passes (uniform : Uniform B p) (h : Builds id t k z a)
    (c : z ⊆ p::B) (i : v ∈ family B p) (m : Phase B p v k a) :
    v ∈ stacks (family B p) t := by
  induction h generalizing v with
  | var => exact i
  | neu _ ih => exact ih c i (.inl rfl)
  | @app a b l r z t u h _ e ih jh =>
    have j := List.Subset.trans e.merge.subL.subset c
    obtain ⟨x,o,d⟩ := h.normal.head rfl
    exact pass_app.mpr ⟨ih j i (.inl rfl),jh (List.Subset.trans e.merge.subR.subset c)
      i (.inr (.inr (uniform x (j o) a (spine_binder d))))⟩
  | @lam z a b t _ ih =>
    apply pass_lam.mpr
    refine ⟨i,?_⟩
    rcases m with h|h|h
    · contradiction
    · simp only [binders,List.append_assoc,List.singleton_append] at h
      have u := (List.sublist_append_right _ _).trans h
      have j : a ∈ B := u.subset (.head _)
      exact .inl (ih (List.cons_subset.mpr ⟨.tail _ j,c⟩) (inner_mem u) (.inr (.inl h)))
    · rw [binders] at h
      have e : a = p := h a (List.mem_append.mpr (.inr (.head _)))
      subst a
      have u : ∀ r ∈ binders b, r = p :=
        fun r k => h r (List.mem_append.mpr (.inl k))
      have l : p::z ⊆ p::B := List.cons_subset.mpr ⟨.head _,c⟩
      rcases inner_push i with j|j
      · exact .inl (ih l j (.inr (.inr u)))
      · exact .inr ⟨j,ih l i (.inr (.inr u))⟩

theorem uniform_included {a p : Ty} (h : Uniform (binders a) p) :
    included (family (binders a) p) a = true :=
  included_iff.mpr (fun _ t => passes h t (by simp) (inner_mem (List.nil_sublist _))
    (.inr (.inl (by simp))))

def single (a p : Ty) := finiteSlice (family (binders a) p) a

theorem single_iff {a p : Ty} (h : Uniform (binders a) p) :
    single a p = true ↔ Listed (Inhabitant a) :=
  included_finite (uniform_included h)

theorem counter_uniform : Uniform (binders Counter.A) Counter.p := by
  simp [Uniform,Counter.A,Counter.F,Counter.G,Counter.p,binders]

theorem beyond_two :
    Counter.A.order = 3 ∧
    (single Counter.A Counter.p = true ↔ Listed (Inhabitant Counter.A)) :=
  ⟨Counter.order_three,single_iff counter_uniform⟩

end Ticket.Blocks

/- Ticket/Alternating.lean -/

/-! A limit of bounded binder histories, at order three.
F takes an older q, then p and q, then a new two-binder body.
The newer q becomes the older q in that body. -/
namespace Ticket.Blocks.Alternating
open Boundary

def p := Ty.atom 0
def q := Ty.atom 1
def r := Ty.atom 2
def T := q ⟶ r
def H := p ⟶ T
def G := q ⟶ H
def D := H ⟶ r
def E := q ⟶ D
def J := p ⟶ E
def F := q ⟶ J
def B := G ⟶ G
def A := F ⟶ B

theorem order : A.order = 3 := rfl

/-- Three separate variable positions, even when their types coincide. -/
theorem feed {a : Ty} {z : Ctx} {n : Nat} (h : NF true z (q ⟶ p ⟶ q ⟶ a) n) :
    NF true (q::p::q::z) a (n+2+1+2+1+2+1) := by
  have x := NF.app h (.neu .var) (.right (Merge.empty _))
  have y := NF.app x (.neu .var) (.right (Merge.empty _))
  have t := NF.app y (.neu .var) (.right (Merge.empty _))
  exact t

theorem base : NF false [q,G] H 5 :=
  .neu (.app .var (.neu .var) (.right (.left .nil)))

theorem iteration (n : Nat) :
    ∃ m, n < m ∧ NF false [q,p,q,G,F] r m := by
  induction n with
  | zero =>
    have f := feed (a := D) (z := [F]) .var
    exact ⟨_,by decide,.neu (.app f base (.both (.left (.left (.right (.left .nil))))))⟩
  | succ n ih =>
    obtain ⟨m,l,h⟩ := ih
    have t : NF false [q,G,F] H (m+1+1) := .lam (.lam h)
    have f := feed (a := D) (z := [F]) .var
    exact ⟨_,by omega,.neu (.app f t (.both (.left (.left (.right (.both .nil))))))⟩

theorem infinite : ¬ Listed (Inhabitant A) := by
  rw [finite_inhabitants]
  rintro ⟨m,h⟩
  obtain ⟨n,l,g⟩ := iteration m
  have b := h _ (.lam (.lam (.lam (.lam (.lam g)))))
  omega

def pos := [A,B,G,H,T,r,p,q]
def neg := [F,J,E,D,G,H,T,r,p,q]

/-- The first bit is true when p tops the stack, the second for neutral
proofs. The two columns break different edges of the same dependency cycle. -/
def score (top mode : Bool) (a : Ty) : Nat :=
  if mode then
    if a = J ∨ a = H then 3
    else if a = E ∨ a = T then 4
    else if a = D then 5
    else if a = r then (if top then 7 else 6)
    else 1
  else
    if a = p ∨ a = q then 2
    else if a = H then (if top then 6 else 4)
    else if a = T then (if top then 5 else 8)
    else if a = r then (if top then 8 else 7)
    else if a = G then 10
    else if a = B then 11
    else 12

def posRule (t : Bool) (a : Ty) : Prop :=
  score t true a < score t false a ∧ score t false a ≤ 12 ∧
    match a with
    | .atom _ => True
    | .arr x y => x ∈ neg ∧ y ∈ pos ∧
        (t = decide (x = p) → score t false y < score t false a)

def negRule (t : Bool) (a : Ty) : Prop :=
  match a with
  | .atom _ => True
  | .arr x y => y ∈ neg ∧ x ∈ pos ∧
      score t true a < score t true y ∧ score t false x < score t true y

instance (t : Bool) (a : Ty) : Decidable (posRule t a) := by
  cases a <;> unfold posRule <;> dsimp only <;> infer_instance
instance (t : Bool) (a : Ty) : Decidable (negRule t a) := by
  cases a <;> unfold negRule <;> dsimp only <;> infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem positive (t : Bool) : ∀ a ∈ pos, posRule t a := by cases t <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem negative (t : Bool) : ∀ a ∈ neg, negRule t a := by cases t <;> decide

end Ticket.Blocks.Alternating

/- Ticket/Limit.lean -/

/-! The alternating example has unbounded proofs, yet every finite
choice of permitted stacks admits only finitely many shapes. -/
namespace Ticket.Blocks.Alternating
open Boundary

variable {W : List Ctx} {a : Ty} {z v : Ctx} {k : Bool} {t : Shape Ty}

def top (v : Ctx) := decide (v.head? = some p)

theorem neutral {n : Nat} (h : NF k z a n) (e : k = true) (c : z ⊆ neg) : a ∈ neg := by
  induction h with
  | var => exact c (.head _)
  | app _ _ m ih _ =>
    have i := ih rfl (List.Subset.trans m.merge.subL.subset c)
    exact (negative false _ i).1
  | neu | lam => contradiction

theorem height {m : Nat} (size : ∀ u ∈ W, List.length u ≤ m)
    (g : Builds id t k z a) (c : z ⊆ neg) (e : k = true ∨ a ∈ pos)
    (i : v ∈ stacks W t) :
    t.height ≤ 12 * (m - v.length) + score (top v) k a := by
  induction g generalizing v with
  | var =>
    rw [Shape.height]
    unfold score
    simp only [if_true]
    repeat' first | omega | split
  | @neu z a t g ih =>
    have u := ih c (.inl rfl) i
    have j := (positive (top v) a (e.resolve_left (by decide))).1
    rw [Shape.height]; omega
  | @app x y l r z t u g h p ih jh =>
    have i' := List.Subset.trans p.merge.subL.subset c
    have j' := List.Subset.trans p.merge.subR.subset c
    have f := neutral g.normal rfl i'
    have d : y ∈ neg ∧ x ∈ pos ∧ score (top v) true (x ⟶ y) < score (top v) true y ∧
        score (top v) false x < score (top v) true y := negative (top v) _ f
    obtain ⟨k,l⟩ := pass_app.mp i
    have a' := ih i' (.inl rfl) k
    have b' := jh j' (.inr d.2.1) l
    rw [Shape.height]; omega
  | @lam z x y u g ih =>
    have j := e.resolve_left (by decide)
    have r := positive (top v) _ j
    have d : x ∈ neg ∧ y ∈ pos ∧
        (top v = decide (x = p) → score (top v) false y < score (top v) false (x ⟶ y)) :=
      r.2.2
    have f {w : Ctx} := ih (v := w) (List.cons_subset.mpr ⟨d.1,c⟩) (.inr d.2.1)
    rw [Shape.height]
    rcases (pass_lam.mp i).2 with a|⟨b,a⟩
    · have l := size _ ((stacks_sub _ _).subset a)
      rw [List.length_cons] at l
      have n := f a
      simp only [List.length_cons,id_eq] at n
      have k := (positive (top (x::v)) _ d.2.1).2.1
      have u := r.1
      omega
    · have n := f a
      have k := d.2.2 (by simp [top,b])
      omega

theorem finite_each (W : List Ctx) : Listed (Slice W A) := by
  obtain ⟨m,size⟩ := list_bound W List.length
  refine ⟨candidates id (12*m + 12) (goalOf A),?_⟩
  rintro t ⟨g,i⟩
  exact Builds.mem g (by
    have b := height size g (by simp) (.inr (.head _)) i
    simpa only [List.length_nil,Nat.sub_zero,show score (top []) false A = 12 from rfl] using b)

theorem obstruction (W : List Ctx) :
    A.order = 3 ∧ ¬ Listed (Inhabitant A) ∧ finiteSlice W A = true ∧ classify W A = none := by
  have f := (finiteSlice_iff W A).mpr (finite_each W)
  have h : ¬ included W A = true := fun g => infinite ((included_finite g).mp f)
  exact ⟨order,infinite,f,by simp [classify,f,h]⟩

end Ticket.Blocks.Alternating

/- Ticket/Beyond.lean -/

/-! The two order-three examples differ even though both have infinitely
many normal inhabitants. One finite list of stacks suffices for all
proofs of the first. Every such list misses proofs of the second. -/
namespace Ticket.Blocks
open Boundary

instance (B : Ctx) (p : Ty) : Decidable (Uniform B p) := by
  unfold Uniform
  infer_instance

theorem counter_infinite : ¬ Listed (Inhabitant Counter.A) := by
  rw [projection_finite id]
  rintro ⟨xs,f⟩
  obtain ⟨m,h⟩ := list_bound xs Shape.nodes
  have j := Counter.family_valid_of_le id (n := m+2) (m := m+2)
    (by omega) (by omega) (Nat.le_refl _)
  have b := h _ (f _ j)
  have k (n : Nat) (t : Shape Ty) : n ≤ (Counter.wrap id n t).nodes := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => simp only [Counter.wrap,Shape.nodes]; omega
  have l := k (m+2) (Counter.spine id (m+2-1))
  simp only [Counter.family,Shape.nodes] at b
  omega

theorem nonregular_decided :
    Counter.A.order = 3 ∧ ¬ Regular (Language id Counter.A) ∧
    ¬ Listed (Inhabitant Counter.A) ∧
    Blocks.classify (family (binders Counter.A) Counter.p) Counter.A = some false := by
  have i := uniform_included counter_uniform
  have f : ¬ finiteSlice (family (binders Counter.A) Counter.p) Counter.A = true :=
    fun e => counter_infinite ((included_finite i).mp e)
  exact ⟨Counter.order_three,Counter.nonregular _,counter_infinite,by simp [Blocks.classify,f]⟩

end Ticket.Blocks

/- Ticket/Layers.lean -/

/-! Cut at the newest used variable. Each hole requests a neutral proof.
The holes share older variables by an ordinary cover, with no order test
between holes. Each application that crosses the cut uses the newest
position on the right. -/
namespace Ticket.Pump

variable {s xs ys zs l r z : Ctx} {a b c : Ty} {k i : Bool} {n m h : Nat}

/-- Neutral fillings, their exact joint support, and their total node count. -/
inductive Fill : Ctx → Ctx → Nat → Prop where
  | nil : Fill [] [] 0
  | cons {b xs l r z n m : _} : NF true l b n → Fill xs r m → Merge l r z →
      Fill (b::xs) z (n+m)

theorem Fill.join (p : Fill xs l n) (q : Fill ys r m) (e : Merge l r z) :
    Fill (xs ++ ys) z (n+m) := by
  induction p generalizing z with
  | nil => rw [← e.swap.nilR,Nat.zero_add]; exact q
  | cons p _ d ih =>
    obtain ⟨_,f,g⟩ := d.assoc e
    rw [List.cons_append,Nat.add_assoc]
    exact .cons p (ih f) g

theorem Fill.split (u : Fill (xs ++ ys) z n) :
    ∃ l r j t, Fill xs l j ∧ Fill ys r t ∧ Merge l r z ∧ n = j+t := by
  induction xs generalizing z n with
  | nil => exact ⟨[],z,0,_,.nil,u,(Merge.empty _).swap,(Nat.zero_add _).symm⟩
  | cons x xs ih =>
    cases u with
    | cons p q e =>
      obtain ⟨_,_,_,_,f,g,d,rfl⟩ := ih q
      obtain ⟨_,j,t⟩ := d.swap.assoc e.swap
      exact ⟨_,_,_,_,.cons p f j.swap,g,t.swap,(Nat.add_assoc ..).symm⟩

theorem Fill.closed (u : Fill xs [] n) : xs = [] ∧ n = 0 := by
  cases u with
  | nil => exact ⟨rfl,rfl⟩
  | cons p _ e =>
    obtain ⟨_,i,_⟩ := p.head rfl
    exact False.elim (List.not_mem_nil (e.subL.subset i))

/-- An action either passes a hole through or processes its newest position.
The flag records whether at least one hole was processed. -/
inductive Batch (P : Ty → Ctx → Nat → Prop) : Ctx → Bool → Ctx → Nat → Prop where
  | nil : Batch P [] false [] 0
  | skip {b xs i ys n : _} : Batch P xs i ys n → Batch P (b::xs) i (b::ys) n
  | hit {b xs i ys zs n m : _} : P b ys n → Batch P xs i zs m →
      Batch P (b::xs) true (ys ++ zs) (n+m)

abbrev Rel := Ty → Bool → Ty → Ctx → Nat → Prop

/-- Unfold a single layer. In the lambda case first expose the inner binder,
then process the outer position in a nonempty selection of its holes. -/
inductive Expand (s : Ctx) (P : Rel) : Rel where
  | var {a : _} : Expand s P a true a [] 1
  | neu {a b xs n : _} : P a true b xs n → Expand s P a false b xs (n+1)
  | right {a b c xs n : _} : (c ⟶ b) ∈ s → P a false c xs n →
      Expand s P a true b ((c ⟶ b)::xs) (n+1)
  | both {a b c xs ys n m : _} : (c ⟶ b) ∈ s → P a true (c ⟶ b) xs n →
      P a false c ys m → Expand s P a true b (xs ++ ys) (n+m+1)
  | lam {a b c xs ys n m : _} : P c false b xs n → Batch (P a true) xs true ys m →
      Expand s P a false (c ⟶ b) ys (n+m+1)

/-- Depth is fuel for the layer grammar. Cost counts exactly the NF nodes
outside the holes, including each mode change. -/
def Layer (s : Ctx) : Nat → Rel
  | 0 => fun _ _ _ _ _ => False
  | h+1 => Expand s (Layer s h)

variable {P Q : Rel}

theorem Batch.map {U V : Ty → Ctx → Nat → Prop} (p : Batch U xs i ys n)
    (f : ∀ ⦃b zs m⦄, U b zs m → V b zs m) : Batch V xs i ys n := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | hit u _ ih => exact .hit (f u) ih

theorem Expand.map (p : Expand s P a k b xs n)
    (f : ∀ ⦃a k b xs n⦄, P a k b xs n → Q a k b xs n) : Expand s Q a k b xs n := by
  cases p with
  | var => exact .var
  | neu u => exact .neu (f u)
  | right j u => exact .right j (f u)
  | both j u v => exact .both j (f u) (f v)
  | lam u v => exact .lam (f u) (v.map fun _ _ _ e => f e)

theorem Layer.more (p : Layer s h a k b xs n) (le : h ≤ m) : Layer s m a k b xs n := by
  induction h generalizing m a k b xs n with
  | zero => contradiction
  | succ h ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      rw [Layer] at p ⊢
      exact p.map fun _ _ _ _ _ e => ih e (Nat.le_of_succ_le_succ le)

def front (a : Ty) (i : Bool) (z : Ctx) := if i then a::z else z

theorem Batch.fill {U : Ty → Ctx → Nat → Prop} (p : Batch U xs i ys n)
    (sound : ∀ ⦃b w j z m⦄, U b w j → Fill w z m → NF true (a::z) b (j+m))
    (t : Fill ys z m) : Fill xs (front a i z) (n+m) := by
  induction p generalizing z m with
  | nil => cases t; exact .nil
  | @skip b xs i ys n _ ih =>
    cases t with
    | cons g v e =>
      rw [Nat.add_left_comm]
      cases i
      · exact .cons g (ih v) e
      · exact .cons g (ih v) (.right e)
  | @hit b xs i ys zs n m u _ ih =>
    obtain ⟨_,_,_,_,v,w,d,rfl⟩ := t.split
    rw [Nat.add_add_add_comm]
    cases i
    · exact .cons (sound u v) (ih w) (.left d)
    · exact .cons (sound u v) (ih w) (.both d)

theorem Layer.fill (p : Layer s h a k b xs n) (t : Fill xs z m) :
    NF k (a::z) b (n+m) := by
  induction h generalizing a k b xs n z m with
  | zero => contradiction
  | succ h ih =>
    rw [Layer] at p
    cases p with
    | var => cases t; exact .var
    | neu u => rw [Nat.add_right_comm]; exact .neu (ih u t)
    | right _ u =>
      cases t with
      | cons g v e =>
        rw [Nat.add_right_comm,Nat.add_left_comm]
        exact .app g (ih u v) (.right e)
    | both _ u v =>
      obtain ⟨_,_,_,_,f,g,d,rfl⟩ := t.split
      rw [Nat.add_right_comm,Nat.add_add_add_comm]
      exact .app (ih u f) (ih v g) (.both d)
    | lam u v =>
      rw [Nat.add_right_comm,Nat.add_assoc _ _ m]
      exact .lam (ih u (v.fill (fun _ _ _ _ _ e => ih e) t))

end Ticket.Pump

/- Ticket/Expose.lean -/

/-! Every use of the newest variable can be exposed. Recursion into a
lambda body first removes the new binder, then follows the actual covers
of its fillings. Equality of the two binder types has no special case. -/
namespace Ticket.Pump

variable {s xs ys z : Ctx} {a b : Ty} {k : Bool} {n m h : Nat}

def Exposed (s : Ctx) (h : Nat) (a : Ty) (k : Bool) (b : Ty) (z : Ctx) (n : Nat) :=
  ∃ xs j t, Layer s h a k b xs j ∧ Fill xs z t ∧ n = j+t

theorem Fill.expose (u : Fill xs (a::z) n) (le : n ≤ h) (ok : (a::z) ⊆ s)
    (smaller : ∀ ⦃w b m⦄, m ≤ h → (a::w) ⊆ s → b ∈ s → NF true (a::w) b m →
      Exposed s h a true b w m) (cl : Closed s) :
    ∃ ys j t, Batch (Layer s h a true) xs true ys j ∧ Fill ys z t ∧ n = j+t := by
  generalize eq : a::z = v at u
  induction u generalizing z with
  | nil => contradiction
  | @cons b xs l r u n m p q d ih =>
    subst u
    have lsub := List.Subset.trans d.subL.subset ok
    have rsub := List.Subset.trans d.subR.subset ok
    have mem := p.target cl lsub rfl
    cases d with
    | left e =>
      obtain ⟨_,_,_,g,f,rfl⟩ := smaller (by omega) lsub mem p
      have skip {ys : Ctx} : Batch (Layer s h a true) ys false ys 0 := by
        induction ys with
        | nil => exact .nil
        | cons _ _ j => exact .skip j
      exact ⟨_,_,_,.hit g skip,f.join q e,by omega⟩
    | right e =>
      obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) rsub rfl
      exact ⟨_,_,_,.skip g,.cons p f e,by omega⟩
    | both e =>
      obtain ⟨_,_,_,g,f,rfl⟩ := smaller (by omega) lsub mem p
      obtain ⟨_,_,_,j,t,rfl⟩ := ih (by omega) rsub rfl
      exact ⟨_,_,_,.hit g j,f.join t e,by omega⟩

theorem expose (cl : Closed s) (le : n ≤ h) (ok : (a::z) ⊆ s) (mem : b ∈ s)
    (p : NF k (a::z) b n) : Exposed s h a k b z n := by
  induction h generalizing k a b z n with
  | zero => cases p <;> omega
  | succ h ih =>
    unfold Exposed
    rw [Layer]
    cases p with
    | var => exact ⟨_,_,_,.var,.nil,rfl⟩
    | neu p =>
      obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) ok mem p
      exact ⟨_,_,_,.neu g,f,by omega⟩
    | app p q e =>
      have lsub := List.Subset.trans e.merge.subL.subset ok
      have rsub := List.Subset.trans e.merge.subR.subset ok
      have arrow := p.target cl lsub rfl
      cases e with
      | right d =>
        obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) rsub (cl arrow).1 q
        exact ⟨_,_,_,.right arrow g,.cons p f d,by omega⟩
      | both d =>
        obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) lsub arrow p
        obtain ⟨_,_,_,i,j,rfl⟩ := ih (by omega) rsub (cl arrow).1 q
        exact ⟨_,_,_,.both arrow g i,f.join j d,by omega⟩
    | lam p =>
      obtain ⟨x,y⟩ := cl mem
      obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) (List.cons_subset.mpr ⟨x,ok⟩) y p
      obtain ⟨_,_,_,i,j,rfl⟩ := f.expose (by omega) ok (fun _ _ _ => ih) cl
      exact ⟨_,_,_,.lam g i,j,by omega⟩

def Output (s : Ctx) (a : Ty) (k : Bool) (b : Ty) (xs : Ctx) (n : Nat) :=
  ∃ h, Layer s h a k b xs n

/-- A closed proof must bind at its root. Every remaining hole would
require a neutral proof in the empty context. -/
theorem closed_iff (cl : Closed s) (mem : b ∈ s) :
    NF false [] b n ↔ ∃ a c j, b = (a ⟶ c) ∧ n = j+1 ∧ Output s a false c [] j := by
  constructor
  · intro p
    cases p with
    | neu q =>
      obtain ⟨_,i,_⟩ := q.head rfl
      cases i
    | lam p =>
      obtain ⟨x,y⟩ := cl mem
      obtain ⟨_,_,_,g,f,rfl⟩ := expose cl (Nat.le_refl _) (List.cons_subset.mpr ⟨x, by simp⟩) y p
      obtain ⟨rfl,rfl⟩ := f.closed
      exact ⟨_,_,_,rfl,rfl,_,g⟩
  · rintro ⟨_,_,_,rfl,rfl,_,p⟩
    exact .lam (p.fill .nil)

end Ticket.Pump

/- Ticket/Cover.lean -/

/-! Increasing multiplicities without adding a new type. The comparison
is on holes only. The live contexts of NF remain ordered lists. -/
namespace Ticket.Pump

variable {s xs ys zs us vs : Ctx} {a b c : Ty} {i k : Bool} {n m h : Nat}
  {U : Ty → Ctx → Nat → Prop}

/-- All demands of the first list are met, with no new hole type. -/
def Covers (xs ys : Ctx) := ys ⊆ xs ∧ ∀ b, xs.count b ≤ ys.count b

theorem Covers.refl (xs : Ctx) : Covers xs xs := ⟨List.Subset.refl _,fun _ => .refl⟩

theorem Covers.trans (p : Covers xs ys) (q : Covers ys zs) : Covers xs zs :=
  ⟨List.Subset.trans q.1 p.1,fun b => Nat.le_trans (p.2 b) (q.2 b)⟩

theorem Covers.append (p : Covers xs ys) (q : Covers us vs) :
    Covers (xs ++ us) (ys ++ vs) := by
  refine ⟨List.append_subset.mpr ⟨List.subset_append_of_subset_left _ p.1,
    List.subset_append_of_subset_right _ q.1⟩,?_⟩
  intro b
  rw [List.count_append,List.count_append]
  exact Nat.add_le_add (p.2 b) (q.2 b)

theorem Covers.cons (a : Ty) (p : Covers xs ys) : Covers (a::xs) (a::ys) :=
  (Covers.refl [a]).append p

theorem Covers.nil (p : Covers [] ys) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons => exact False.elim (List.not_mem_nil (p.1 List.mem_cons_self))

theorem Covers.subset (p : Covers xs ys) : xs ⊆ ys :=
  fun {b} i => List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr i) (p.2 b))

theorem extra (le : ∀ b, xs.count b ≤ ys.count b) :
    ∃ zs, ys.Perm (xs ++ zs) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,.refl _⟩
  | cons b xs ih =>
    have j := le b
    rw [List.count_cons_self] at j
    have m := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (Nat.succ_pos _) j)
    have d (c : Ty) : xs.count c ≤ (ys.erase b).count c := by
      by_cases e : c = b
      · subst c; rw [List.count_erase_self]; omega
      · rw [List.count_erase_of_ne e]
        have u := le c
        rw [List.count_cons] at u
        omega
    obtain ⟨zs,r⟩ := ih d
    exact ⟨zs,(List.perm_cons_erase m).trans (r.cons b)⟩

/-- Permuting the input permutes whole actions and therefore only
permutes the output. -/
theorem Batch.permute (p : Batch U xs i ys n) (e : xs.Perm zs) :
    ∃ vs, Batch U zs i vs n ∧ ys.Perm vs := by
  induction e generalizing ys i n with
  | nil => exact ⟨_,p,.refl _⟩
  | cons b _ ih =>
    cases p with
    | skip d =>
      obtain ⟨_,g,r⟩ := ih d
      exact ⟨_,.skip g,r.cons b⟩
    | hit t d =>
      obtain ⟨_,g,r⟩ := ih d
      exact ⟨_,.hit t g,r.append_left _⟩
  | swap x y xs =>
    cases p with
    | skip d =>
      cases d with
      | skip r => exact ⟨_,.skip (.skip r),.swap ..⟩
      | hit t r => exact ⟨_,.hit t (.skip r),List.perm_middle.symm⟩
    | hit t d =>
      cases d with
      | skip r => exact ⟨_,.skip (.hit t r),List.perm_middle⟩
      | @hit _ _ _ u v j l w r =>
        rw [← Nat.add_assoc,Nat.add_comm _ j,Nat.add_assoc]
        refine ⟨_,.hit w (.hit t r),?_⟩
        rw [← List.append_assoc,← List.append_assoc]
        exact List.perm_append_comm.append_right _
  | trans _ _ ih jh =>
    obtain ⟨_,d,r⟩ := ih p
    obtain ⟨_,g,t⟩ := jh d
    exact ⟨_,g,r.trans t⟩

theorem Batch.action (p : Batch U xs i ys n) (j : b ∈ xs) :
    b ∈ ys ∨ ∃ w m, U b w m ∧ w ⊆ ys := by
  induction p with
  | nil => cases j
  | skip _ ih =>
    rcases List.mem_cons.mp j with rfl | j
    · exact .inl List.mem_cons_self
    rcases ih j with d | ⟨_,_,t,e⟩
    · exact .inl (.tail _ d)
    · exact .inr ⟨_,_,t,List.subset_cons_of_subset _ e⟩
  | hit u _ ih =>
    rcases List.mem_cons.mp j with rfl | j
    · exact .inr ⟨_,_,u,List.subset_append_left ..⟩
    rcases ih j with d | ⟨_,_,t,e⟩
    · exact .inl (List.mem_append.mpr (.inr d))
    · exact .inr ⟨_,_,t,List.subset_append_of_subset_right _ e⟩

theorem Batch.duplicate (p : Batch U xs true ys n) (e : zs ⊆ xs) :
    ∃ vs m, Batch U (zs ++ xs) true vs m ∧ Covers ys vs ∧ n ≤ m := by
  induction zs with
  | nil => exact ⟨_,_,p,.refl _,.refl⟩
  | cons b zs ih =>
    obtain ⟨j,d⟩ := List.cons_subset.mp e
    obtain ⟨_,_,g,r,l⟩ := ih d
    rcases p.action j with i | ⟨w,_,u,v⟩
    · refine ⟨_,_,.skip g,⟨List.cons_subset.mpr ⟨i,r.1⟩,?_⟩,l⟩
      intro c
      rw [List.count_cons]
      exact Nat.le_trans (r.2 c) (Nat.le_add_right ..)
    · refine ⟨_,_,.hit u g,⟨List.append_subset.mpr ⟨v,r.1⟩,?_⟩,Nat.le_trans l (Nat.le_add_left ..)⟩
      intro c
      rw [List.count_append]
      exact Nat.le_trans (r.2 c) (Nat.le_add_left ..)

/-- Extra occurrences may copy an existing action on the same type.
This works even if the only available action consumes the hole. -/
theorem Batch.grow (p : Batch U xs true ys n) (d : Covers xs zs) :
    ∃ vs m, Batch U zs true vs m ∧ Covers ys vs ∧ n ≤ m := by
  obtain ⟨w,e⟩ := extra d.2
  have sub := List.Subset.trans (List.subset_append_right xs w)
    (List.Subset.trans e.symm.subset d.1)
  obtain ⟨_,_,g,t,l⟩ := p.duplicate sub
  obtain ⟨_,f,j⟩ := g.permute (List.perm_append_comm.trans e.symm)
  exact ⟨_,_,f,t.trans ⟨j.symm.subset,fun b => Nat.le_of_eq (j.count b)⟩,l⟩

end Ticket.Pump

/- Ticket/Dickson.lean -/

/-! A computable length and size bound for the increasing-cost branch.
At a fixed input, compare hole multiplicities with equal support by
Dickson's lemma. Search only the finitely many next lists allowed by
the quadratic growth bound. -/
namespace Ticket.Pump

structure Point where
  top : Ty
  mode : Bool
  target : Ty
  holes : Ctx
  deriving DecidableEq, Repr

abbrev Trail := List Point

variable {s : Ctx} {p q : Point} {ts : Trail} {n m : Nat}

def Good (s : Ctx) (p : Point) := p.top ∈ s ∧ p.target ∈ s ∧ p.holes ⊆ s

def Fits (p q : Point) := p.top = q.top ∧ p.mode = q.mode ∧ p.target = q.target ∧
  Covers p.holes q.holes

instance (xs ys : Ctx) : Decidable (Covers xs ys) := by
  have e : Covers xs ys ↔ (∀ a ∈ ys, a ∈ xs) ∧ ∀ a ∈ xs, xs.count a ≤ ys.count a := by
    constructor
    · exact fun h => ⟨fun _ j => h.1 j,fun a _ => h.2 a⟩
    · rintro ⟨i,j⟩
      refine ⟨fun {_} e => i _ e,fun a => ?_⟩
      by_cases k : a ∈ xs
      · exact j a k
      · rw [List.count_eq_zero.mpr k]; exact Nat.zero_le _
  exact decidable_of_iff' _ e

instance (p q : Point) : Decidable (Fits p q) := by unfold Fits; infer_instance

theorem counts (s : Ctx) :
    AF (fun xs ys : Ctx => ∀ b ∈ s, xs.count b ≤ ys.count b) := by
  induction s with
  | nil => exact fun _ => ⟨0,1,by decide,by simp⟩
  | cons b s ih =>
    apply AF.mono _ ((Blocks.afNat.pull (fun xs : Ctx => xs.count b)).inter ih)
    rintro _ _ ⟨u,v⟩ c j
    rcases List.mem_cons.mp j with rfl | j
    · exact u
    · exact v _ j

theorem pair (f : Nat → Point) (h : ∀ i, Good s (f i)) :
    ∃ i j, i < j ∧ Fits (f i) (f j) := by
  have a := AF.equalOn (fun i => (f i).top) s (fun i => (h i).1)
  have b := AF.equalOn (fun i => (f i).mode) [true,false] (by
    intro i; cases (f i).mode <;> simp)
  have c := AF.equalOn (fun i => (f i).target) s (fun i => (h i).2.1)
  have d := AF.finitelyManyTests s (fun i x => x ∉ (f i).holes)
  have e := (counts s).pull (fun i => (f i).holes)
  obtain ⟨i,j,l,u,v,w,g,t⟩ := (a.inter (b.inter (c.inter (d.inter e)))) id
  refine ⟨i,j,l,u,v,w,?_,?_⟩
  · intro x z
    exact Classical.byContradiction fun ne => g x ((h j).2.2 z) ne z
  · intro x
    by_cases z : x ∈ (f i).holes
    · exact t x ((h i).2.2 z)
    · rw [List.count_eq_zero.mpr z]; exact Nat.zero_le _

/-- One step up from a child of largest cost. -/
def rise (n : Nat) := (n+1)*(n+1)

theorem rise_mono (i : m ≤ n) : rise m ≤ rise n :=
  Nat.mul_le_mul (Nat.succ_le_succ i) (Nat.succ_le_succ i)

def pool (s : Ctx) (n : Nat) : Trail := s.flatMap fun a => s.flatMap fun b =>
  (words s n).flatMap fun xs => [⟨a,true,b,xs⟩, ⟨a,false,b,xs⟩]

def offers (s : Ctx) (n : Nat) (ts : Trail) :=
  (pool s (rise n)).filter fun q => ts.all fun p => !decide (Fits p q)

theorem admissible (g : Good s q) (l : q.holes.length ≤ rise n)
    (u : ∀ p ∈ ts, ¬ Fits p q) : q ∈ offers s n ts := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨_,g.1,List.mem_flatMap.mpr ⟨_,g.2.1,
    List.mem_flatMap.mpr ⟨_,mem_words g.2.2 l,?_⟩⟩⟩,?_⟩
  · obtain ⟨_,k,_,_⟩ := q
    cases k <;> simp
  · simpa [List.all_eq_true] using u

/-- Over-approximate offers for well-foundedness. Membership of the hole
letters is only needed for the multiplicity comparison. -/
def Adjoin (s : Ctx) (v u : Trail) :=
  ∃ n q, v = q::u ∧ q ∈ offers s n u

theorem words_letters {xs : Ctx} (i : xs ∈ words s n) : xs ⊆ s := by
  induction n generalizing xs with
  | zero => simp [words] at i; simp [i]
  | succ n ih =>
    rcases List.mem_cons.mp i with rfl | i
    · simp
    obtain ⟨a,j,d⟩ := List.mem_flatMap.mp i
    obtain ⟨_,e,rfl⟩ := List.mem_map.mp d
    exact List.cons_subset.mpr ⟨j,ih e⟩

theorem pool_good (i : q ∈ pool s n) : Good s q := by
  obtain ⟨a,j,d⟩ := List.mem_flatMap.mp i
  obtain ⟨b,k,d⟩ := List.mem_flatMap.mp d
  obtain ⟨xs,t,d⟩ := List.mem_flatMap.mp d
  simp only [List.mem_cons,List.not_mem_nil,or_false] at d
  rcases d with rfl|rfl <;> exact ⟨j,k,words_letters t⟩

theorem ends (s : Ctx) : WellFounded (Adjoin s) := by
  classical
  apply WellFounded.intro
  intro ts
  apply Classical.byContradiction
  intro bad
  let B := {v : Trail // ¬ Acc (Adjoin s) v}
  have step (x : B) :
      ∃ q, (∃ n, q ∈ offers s n x.val) ∧ ¬ Acc (Adjoin s) (q::x.val) := by
    apply Classical.byContradiction
    intro no
    apply x.property
    apply Acc.intro
    rintro _ ⟨n,q,rfl,i⟩
    exact Classical.byContradiction fun g => no ⟨q,⟨n,i⟩,g⟩
  let advance := fun x : B => (⟨Classical.choose (step x) :: x.val,
    (Classical.choose_spec (step x)).2⟩ : B)
  let seq : Nat → B := Nat.rec (motive := fun _ => B) ⟨ts,bad⟩ (fun _ => advance)
  let f := fun i => Classical.choose (step (seq i))
  have info (i) : Good s (f i) ∧ ∀ p ∈ (seq i).val, ¬ Fits p (f i) := by
    obtain ⟨_,u⟩ := (Classical.choose_spec (step (seq i))).1
    obtain ⟨j,k⟩ := List.mem_filter.mp u
    exact ⟨pool_good j,by simpa [List.all_eq_true,f] using k⟩
  have earlier (i j : Nat) (l : i < j) : f i ∈ (seq j).val := by
    induction l with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  obtain ⟨i,j,l,d⟩ := pair f (fun i => (info i).1)
  exact (info j).2 _ (earlier i j l) d

def cap (s : Ctx) (n : Nat) (ts : Trail) : Nat :=
  max n (Blocks.high ((offers s n ts).attach.map fun x => cap s (rise n) (x.val::ts)))
termination_by (ends s).wrap ts
decreasing_by exact (show Adjoin s _ _ from ⟨n,_,rfl,x.property⟩)

theorem cap_ge (s : Ctx) (n : Nat) (ts : Trail) : n ≤ cap s n ts := by
  rw [cap]; exact Nat.le_max_left _ _

theorem cap_mono (e : q ∈ offers s n ts) :
    cap s (rise n) (q::ts) ≤ cap s n ts := by
  conv => rhs; rw [cap]
  exact Nat.le_trans (Blocks.high_ge
    (List.mem_map.mpr ⟨⟨q,e⟩,List.mem_attach _ _,rfl⟩)) (Nat.le_max_right _ _)

end Ticket.Pump

/- Ticket/Edges.lean -/

/-! Finite one-hole contexts in the layer grammar. An edge points from
a distinguished child to its parent. All other children have finite
witnesses, even if the edge goes through a selected continuation. -/
namespace Ticket.Pump

variable {s xs ys zs : Ctx} {a b c : Ty} {i k : Bool} {n m h : Nat} {p q : Point}

theorem Layer.output (d : Layer s h a k b xs n) : Output s a k b xs n := ⟨_,d⟩

theorem Batch.output (d : Batch (Layer s h a true) xs i ys n) :
    Batch (Output s a true) xs i ys n := d.map fun _ _ _ p => p.output

theorem Batch.fuel (d : Batch (Output s a true) xs i ys n) :
    ∃ h, Batch (Layer s h a true) xs i ys n := by
  induction d with
  | nil => exact ⟨0,.nil⟩
  | skip _ ih => obtain ⟨_,u⟩ := ih; exact ⟨_,.skip u⟩
  | hit p _ ih =>
    obtain ⟨h,u⟩ := p
    obtain ⟨j,v⟩ := ih
    exact ⟨max h j,.hit (u.more (Nat.le_max_left ..))
      (v.map fun _ _ _ t => t.more (Nat.le_max_right ..))⟩

theorem Expand.output (d : Expand s (Output s) a k b xs n) : Output s a k b xs n := by
  cases d with
  | var => exact ⟨1,Expand.var⟩
  | neu p => obtain ⟨h,u⟩ := p; exact ⟨h+1,Expand.neu u⟩
  | right j p => obtain ⟨h,u⟩ := p; exact ⟨h+1,Expand.right j u⟩
  | both e p q =>
    obtain ⟨h,u⟩ := p
    obtain ⟨j,v⟩ := q
    exact ⟨max h j + 1,Expand.both e (u.more (Nat.le_max_left ..))
      (v.more (Nat.le_max_right ..))⟩
  | lam p q =>
    obtain ⟨h,u⟩ := p
    obtain ⟨j,v⟩ := q.fuel
    exact ⟨max h j + 1,Expand.lam (u.more (Nat.le_max_left ..))
      (v.map fun _ _ _ t => t.more (Nat.le_max_right ..))⟩

theorem Batch.info {U : Ty → Ctx → Nat → Prop} (d : Batch U xs i ys m)
    (sub : xs ⊆ s) (ih : ∀ ⦃b zs n⦄, b ∈ s → U b zs n → zs ⊆ s ∧ zs.length ≤ n) :
    ys ⊆ s ∧ ys.length ≤ xs.length + m := by
  induction d with
  | nil => exact ⟨sub,.refl⟩
  | skip _ j =>
    obtain ⟨l,r⟩ := List.cons_subset.mp sub
    obtain ⟨v,w⟩ := j r
    exact ⟨List.cons_subset.mpr ⟨l,v⟩,by simp only [List.length_cons]; omega⟩
  | hit g _ j =>
    obtain ⟨l,r⟩ := List.cons_subset.mp sub
    obtain ⟨v,w⟩ := j r
    obtain ⟨e,f⟩ := ih l g
    exact ⟨List.append_subset.mpr ⟨e,v⟩,by rw [List.length_append,List.length_cons]; omega⟩

theorem Layer.info (d : Layer s h a k b xs n) (cl : Closed s) (mem : b ∈ s) :
    xs ⊆ s ∧ xs.length ≤ n := by
  induction h generalizing a k b xs n with
  | zero => contradiction
  | succ h ih =>
    rw [Layer] at d
    cases d with
    | var => simp
    | neu p =>
      obtain ⟨i,l⟩ := ih p mem
      exact ⟨i,Nat.le_succ_of_le l⟩
    | right e p =>
      obtain ⟨i,l⟩ := ih p (cl e).1
      exact ⟨List.cons_subset.mpr ⟨e,i⟩,Nat.succ_le_succ l⟩
    | both e p q =>
      obtain ⟨i,l⟩ := ih p e
      obtain ⟨j,r⟩ := ih q (cl e).1
      exact ⟨List.append_subset.mpr ⟨i,j⟩,by rw [List.length_append]; omega⟩
    | lam p q =>
      obtain ⟨i,l⟩ := ih p (cl mem).2
      obtain ⟨j,r⟩ := q.info i (fun _ _ _ e d => ih d e)
      exact ⟨j,by omega⟩

def Gives (s : Ctx) (q : Point) (n : Nat) :=
  ∃ xs, Covers q.holes xs ∧ Output s q.top q.mode q.target xs n

/-- A strict lift, applicable at every larger multiplicity of the same
support. The intermediate lists need not be in any canonical order. -/
def Lift (s : Ctx) (p q : Point) :=
  ∀ n, Gives s p n → ∃ m, n < m ∧ Gives s q m

/-- A batch with exactly one distinguished selection, of type b and
with list of outputs zs. No witness for that selection is assumed. -/
inductive Slot (s : Ctx) (a b : Ty) (zs : Ctx) : Ctx → Ctx → Prop where
  | here {xs i ys m : _} : Batch (Output s a true) xs i ys m →
      Slot s a b zs (b::xs) (zs ++ ys)
  | skip {c xs ys : _} : Slot s a b zs xs ys → Slot s a b zs (c::xs) (c::ys)
  | hit {c xs us ys j : _} : Output s a true c us j → Slot s a b zs xs ys →
      Slot s a b zs (c::xs) (us ++ ys)

theorem Slot.replace (d : Slot s a b zs xs ys) (g : Gives s ⟨a,true,b,zs⟩ n) :
    ∃ vs l, Batch (Output s a true) xs true vs l ∧ Covers ys vs ∧ n ≤ l := by
  obtain ⟨_,c,r⟩ := g
  induction d with
  | here u => exact ⟨_,_,.hit r u,c.append (.refl _),Nat.le_add_right ..⟩
  | skip _ ih =>
    obtain ⟨_,_,d,f,l⟩ := ih
    exact ⟨_,_,.skip d,f.cons _,l⟩
  | hit u _ ih =>
    obtain ⟨_,_,d,f,l⟩ := ih
    exact ⟨_,_,.hit u d,(Covers.refl _).append f,Nat.le_trans l (Nat.le_add_left ..)⟩

inductive Edge (s : Ctx) : Point → Point → Prop where
  | neu {a b xs : _} : Edge s ⟨a,true,b,xs⟩ ⟨a,false,b,xs⟩
  | right {a b c xs : _} : (c ⟶ b) ∈ s →
      Edge s ⟨a,false,c,xs⟩ ⟨a,true,b,(c ⟶ b)::xs⟩
  | leftBoth {a b c xs ys m : _} : (c ⟶ b) ∈ s → Output s a false c ys m →
      Edge s ⟨a,true,c ⟶ b,xs⟩ ⟨a,true,b,xs ++ ys⟩
  | rightBoth {a b c xs ys n : _} : (c ⟶ b) ∈ s → Output s a true (c ⟶ b) xs n →
      Edge s ⟨a,false,c,ys⟩ ⟨a,true,b,xs ++ ys⟩
  | base {a b c xs ys m : _} : Batch (Output s a true) xs true ys m →
      Edge s ⟨c,false,b,xs⟩ ⟨a,false,c ⟶ b,ys⟩
  | slot {a b c t xs ys zs n : _} : Output s c false b xs n → Slot s a t zs xs ys →
      Edge s ⟨a,true,t,zs⟩ ⟨a,false,c ⟶ b,ys⟩

theorem Edge.lift (d : Edge s p q) : Lift s p q := by
  intro n g
  cases d with
  | neu =>
    obtain ⟨_,c,r⟩ := g
    exact ⟨_,Nat.lt_succ_self _,_,c,(Expand.neu r).output⟩
  | right e =>
    obtain ⟨_,c,r⟩ := g
    exact ⟨_,Nat.lt_succ_self _,_,c.cons _,(Expand.right e r).output⟩
  | @leftBoth _ _ _ _ _ l e r =>
    obtain ⟨_,c,f⟩ := g
    exact ⟨n+l+1,by omega,_,c.append (.refl _),(Expand.both e f r).output⟩
  | @rightBoth _ _ _ _ _ j e r =>
    obtain ⟨_,c,f⟩ := g
    exact ⟨j+n+1,by omega,_,(Covers.refl _).append c,(Expand.both e r f).output⟩
  | base r =>
    obtain ⟨_,u,f⟩ := g
    obtain ⟨_,m,t,e,_⟩ := r.grow u
    exact ⟨n+m+1,by omega,_,e,(Expand.lam f t).output⟩
  | @slot _ _ _ _ _ _ _ j r f =>
    obtain ⟨_,m,t,e,le⟩ := f.replace g
    exact ⟨j+m+1,by omega,_,e,(Expand.lam r t).output⟩

/-- A nonempty finite sequence of layer contexts. -/
inductive Path (s : Ctx) : Point → Point → Prop where
  | one {p q : _} : Edge s p q → Path s p q
  | next {p q r : _} : Path s p q → Edge s q r → Path s p r

theorem Path.lift (d : Path s p q) : Lift s p q := by
  induction d with
  | one e => exact e.lift
  | next _ e ih =>
    intro n g
    obtain ⟨_,i,f⟩ := ih n g
    obtain ⟨_,j,d⟩ := e.lift _ f
    exact ⟨_,Nat.lt_trans i j,d⟩

end Ticket.Pump

/- Ticket/Heavy.lean -/

/-! Follow a child with maximum layer cost. A larger output at that child
lifts through the step, with strictly more nodes than the replacement.
Only a lambda can have more than two children. -/
namespace Ticket.Pump

variable {s xs ys zs : Ctx} {a b c : Ty} {i k : Bool} {n m h : Nat} {p q : Point}

theorem Batch.heavy (d : Batch (Layer s h a true) xs i ys m) (base : Nat) :
    ∃ t, base ≤ t ∧ t ≤ max base m ∧ m ≤ xs.length * t ∧
      (t = base ∨ ∃ b ∈ xs, ∃ zs, Layer s h a true b zs t ∧
        i = true ∧ Slot s a b zs xs ys) := by
  induction d with
  | nil => exact ⟨base,.refl,Nat.le_max_left ..,Nat.zero_le _,.inl rfl⟩
  | @skip b xs i ys m _ ih =>
    obtain ⟨t,u,v,w,g⟩ := ih
    refine ⟨t,u,v,by rw [List.length_cons,Nat.succ_mul]; omega,?_⟩
    rcases g with e | ⟨_,j,_,d,f⟩
    · exact .inl e
    exact .inr ⟨_,.tail _ j,_,d,f.1,.skip f.2⟩
  | @hit b xs i ys zs n m p d ih =>
    obtain ⟨t,u,v,w,g⟩ := ih
    refine ⟨max n t,by omega,by omega,?_,?_⟩
    · have := Nat.mul_le_mul_left xs.length (Nat.le_max_right n t)
      rw [List.length_cons,Nat.succ_mul]
      omega
    by_cases e : t ≤ n
    · rw [Nat.max_eq_left e]
      exact .inr ⟨b,List.mem_cons_self,_,p,rfl,.here d.output⟩
    rw [Nat.max_eq_right (by omega : n ≤ t)]
    rcases g with e | ⟨_,j,_,q,f⟩
    · exact .inl e
    exact .inr ⟨_,.tail _ j,_,q,rfl,.hit p.output f.2⟩

def At (s : Ctx) (h : Nat) (p : Point) (n : Nat) :=
  Layer s h p.top p.mode p.target p.holes n

theorem heavy (d : At s (h+1) q n) (cl : Closed s) (x : q.top ∈ s) (y : q.target ∈ s) :
    n = 1 ∨ ∃ p t, At s h p t ∧ p.top ∈ s ∧ p.target ∈ s ∧
      t < n ∧ n ≤ rise t ∧ Edge s p q := by
  obtain ⟨a,k,b,xs⟩ := q
  change a ∈ s at x
  change b ∈ s at y
  change Expand s (Layer s h) a k b xs n at d
  cases d with
  | var => exact .inl rfl
  | @neu _ _ _ j p =>
    refine .inr ⟨⟨_,_,_,_⟩,_,p,x,y,Nat.lt_succ_self _,?_,?_⟩
    · unfold rise; rw [Nat.mul_succ]; omega
    exact .neu
  | @right _ _ _ _ j e p =>
    refine .inr ⟨⟨_,_,_,_⟩,_,p,x,(cl e).1,Nat.lt_succ_self _,?_,?_⟩
    · unfold rise; rw [Nat.mul_succ]; omega
    exact .right e
  | @both _ _ _ _ _ j l e p r =>
    have bnd : j+l+1 ≤ rise (max j l) := by
      unfold rise; rw [Nat.mul_succ,Nat.succ_mul]; omega
    by_cases i : l ≤ j
    · rw [Nat.max_eq_left i] at bnd
      refine .inr ⟨⟨_,_,_,_⟩,_,p,x,e,by omega,bnd,?_⟩
      exact .leftBoth e r.output
    rw [Nat.max_eq_right (by omega : j ≤ l)] at bnd
    refine .inr ⟨⟨_,_,_,_⟩,_,r,x,(cl e).1,by omega,bnd,?_⟩
    exact .rightBoth e p.output
  | @lam _ b c us _ j l p r =>
    obtain ⟨i,z⟩ := cl y
    obtain ⟨sub,lim⟩ := p.info cl z
    obtain ⟨t,u,v,w,e⟩ := r.heavy j
    have bnd : j+l+1 ≤ rise t := by
      have := Nat.mul_le_mul_right t (Nat.le_trans lim u)
      unfold rise; rw [Nat.mul_succ,Nat.succ_mul]; omega
    rcases e with rfl | ⟨d,jd,_,q,f⟩
    · refine .inr ⟨⟨_,_,_,_⟩,_,p,i,z,by omega,bnd,?_⟩
      exact .base r.output
    · refine .inr ⟨⟨_,_,_,_⟩,_,q,x,sub jd,by omega,bnd,?_⟩
      exact .slot p.output f.2

end Ticket.Pump

/- Ticket/Pumping.lean -/

/-! A self-lift can be iterated. Conversely, in a derivation without
such a lift the branch obtained by following maximum costs from a leaf
upwards must fit in the controlled search tree. -/
namespace Ticket.Pump
open Boundary

variable {s : Ctx} {p q r : Point} {a b : Ty} {t n h : Nat}

theorem Gives.weaken (d : Gives s q n) (f : Fits p q) : Gives s p n := by
  obtain ⟨xs,c,u⟩ := d
  exact ⟨_,f.2.2.2.trans c,by rw [f.1,f.2.1,f.2.2.1]; exact u⟩

/-- A finite pump certificate consists of an exact starting derivation,
a nonempty path to a point with the same input and greater or equal
hole counts at the same support, and a possibly empty path to the root. -/
def Pumps (s : Ctx) (q : Point) :=
  ∃ p r n, Output s p.top p.mode p.target p.holes n ∧
    Path s p r ∧ Fits p r ∧ (r = q ∨ Path s r q)

theorem Pumps.lift (d : Pumps s p) (e : Edge s p q) : Pumps s q := by
  obtain ⟨t,r,n,g,h,f,v⟩ := d
  refine ⟨t,r,n,g,h,f,.inr ?_⟩
  rcases v with rfl | v
  · exact .one e
  · exact .next v e

theorem Pumps.unbounded (d : Pumps s q) (b : Nat) : ∃ n, b < n ∧ Gives s q n := by
  obtain ⟨p,r,n,g,u,f,v⟩ := d
  suffices t : ∃ m, b ≤ m ∧ Gives s p m by
    obtain ⟨_,l,z⟩ := t
    obtain ⟨_,e,j⟩ := u.lift _ z
    rcases v with rfl|v
    · exact ⟨_,Nat.lt_of_le_of_lt l e,j⟩
    obtain ⟨_,k,y⟩ := v.lift _ j
    exact ⟨_,Nat.lt_of_le_of_lt l (Nat.lt_trans e k),y⟩
  induction b with
  | zero => exact ⟨n,Nat.zero_le _,_,.refl _,g⟩
  | succ b ih =>
    obtain ⟨_,l,z⟩ := ih
    obtain ⟨_,e,j⟩ := u.lift _ z
    exact ⟨_,Nat.lt_of_le_of_lt l e,j.weaken f⟩

def Chain (s : Ctx) (q : Point) (n : Nat) :=
  ∃ t ts, n ≤ t ∧ cap s t ts ≤ cap s 0 [] ∧
    ∀ p ∈ ts, (∃ m, Output s p.top p.mode p.target p.holes m) ∧ (p = q ∨ Path s p q)

theorem extend (d : At s h q n) (cl : Closed s) (x : q.top ∈ s) (y : q.target ∈ s)
    (no : ¬ Pumps s q) (bnd : n ≤ rise t) {ts : Trail} (le : cap s t ts ≤ cap s 0 [])
    (old : ∀ p ∈ ts, (∃ m, Output s p.top p.mode p.target p.holes m) ∧ Path s p q) : Chain s q n := by
  have u : Layer s h q.top q.mode q.target q.holes n := d
  obtain ⟨sub,len⟩ := u.info cl y
  have bad (p) (i : p ∈ ts) (f : Fits p q) : False := by
    obtain ⟨⟨_,g⟩,v⟩ := old p i
    exact no ⟨p,q,_,g,v,f,.inl rfl⟩
  have i := admissible (q := q) ⟨x,y,sub⟩ (Nat.le_trans len bnd) bad
  refine ⟨_,q::ts,bnd,Nat.le_trans (cap_mono i) le,?_⟩
  intro p j
  rcases List.mem_cons.mp j with rfl|j
  · exact ⟨⟨_,u.output⟩,.inl rfl⟩
  · exact ⟨(old p j).1,.inr (old p j).2⟩

theorem chain (d : At s h q n) (cl : Closed s) (x : q.top ∈ s) (y : q.target ∈ s)
    (no : ¬ Pumps s q) : Chain s q n := by
  induction h generalizing q n with
  | zero => contradiction
  | succ h ih =>
    rcases heavy d cl x y with rfl | ⟨p,t,f,i,j,_,l,e⟩
    · exact extend d cl x y no (t := 0) (by decide) (ts := []) .refl (by simp)
    obtain ⟨m,ts,w,b,g⟩ := ih f i j (fun u => no (u.lift e))
    refine extend d cl x y no (Nat.le_trans l (rise_mono w)) b ?_
    intro r z
    obtain ⟨v,u⟩ := g r z
    refine ⟨v,?_⟩
    rcases u with rfl|u
    · exact .one e
    · exact .next u e

theorem large (cl : Closed s) (x : q.top ∈ s) (y : q.target ∈ s)
    (p : Output s q.top q.mode q.target q.holes n) (l : cap s 0 [] < n) : Pumps s q := by
  obtain ⟨h,d⟩ := p
  apply Classical.byContradiction
  intro no
  obtain ⟨t,ts,w,b,_⟩ := chain (q := q) (n := n) (h := h) d cl x y no
  exact Nat.not_lt_of_ge (Nat.le_trans w (Nat.le_trans (cap_ge s t ts) b)) l

/-- Only the root abstraction is outside the layer cost. -/
def cutoff (a : Ty) := cap a.subs 0 [] + 1

def RootPump (a : Ty) := ∃ x b, a = (x ⟶ b) ∧ Pumps a.subs ⟨x,false,b,[]⟩

theorem root_pump_iff (a : Ty) :
    RootPump a ↔ ∃ n, cutoff a < n ∧ NF false [] a n := by
  constructor
  · rintro ⟨x,b,e,u⟩
    obtain ⟨_,l,_,c,p⟩ := u.unbounded (cap a.subs 0 [])
    rw [c.nil] at p
    exact ⟨_,Nat.succ_lt_succ l,(closed_iff a.closed a.self_mem).mpr ⟨_,_,_,e,rfl,p⟩⟩
  · rintro ⟨n,l,f⟩
    obtain ⟨x,b,j,e,rfl,d⟩ := (closed_iff a.closed a.self_mem).mp f
    have g : (x ⟶ b) ∈ a.subs := e ▸ a.self_mem
    obtain ⟨i,h⟩ := a.closed g
    exact ⟨x,b,e,large a.closed i h d (Nat.lt_of_succ_lt_succ l)⟩

theorem pumping (a : Ty) : ¬ Listed (Inhabitant a) ↔ RootPump a := by
  rw [finite_inhabitants]
  constructor
  · intro inf
    apply (root_pump_iff a).mpr
    apply Classical.byContradiction
    intro no
    exact inf ⟨cutoff a,fun n f => Nat.le_of_not_gt fun l => no ⟨n,l,f⟩⟩
  · rintro ⟨x,b,e,u⟩ ⟨m,f⟩
    obtain ⟨j,l,_,c,p⟩ := u.unbounded m
    rw [c.nil] at p
    have g := f (j+1) ((closed_iff a.closed a.self_mem).mpr ⟨_,_,_,e,rfl,p⟩)
    omega

theorem threshold (a : Ty) :
    ¬ Listed (Inhabitant a) ↔ ∃ n, cutoff a < n ∧ NF false [] a n :=
  (pumping a).trans (root_pump_iff a)

def finite (a : Ty) := boundCheck a (cutoff a)

theorem finite_iff (a : Ty) : finite a = true ↔ Listed (Inhabitant a) := by
  rw [finite,boundCheck_iff]
  constructor
  · intro h
    exact (finite_inhabitants _).mpr ⟨_,h⟩
  · intro f n g
    exact Nat.le_of_not_gt fun l => (threshold _).mpr ⟨_,l,g⟩ f

theorem infinite_iff (a : Ty) : finite a = false ↔ ¬ Listed (Inhabitant a) := by
  rw [← Bool.not_eq_true,finite_iff]

theorem finite_shapes {α : Type} (o : Ty → α) (a : Ty) :
    finite a = true ↔ Listed (Language o a) :=
  (finite_iff a).trans (projection_finite o a)

def decision (a : Ty) : Decidable (Listed (Inhabitant a)) :=
  if h : finite a = true then isTrue ((finite_iff a).mp h)
  else isFalse fun p => h ((finite_iff a).mpr p)

/-- A concrete certificate for λf x. f^k x, k ≥ 1.
Each trip adds one neutral hole. The final abstraction fills them all. -/
theorem iterator_pump (a : Ty) : RootPump ((a ⟶ a) ⟶ a ⟶ a) := by
  let f := a ⟶ a
  let s := (f ⟶ f).subs
  have mem : (a ⟶ a) ∈ s := ((f ⟶ f).closed (f ⟶ f).self_mem).1
  have seed : Output s a false a [f] 4 :=
    ⟨4,Expand.neu (Expand.right mem (Expand.neu Expand.var))⟩
  have step : Path s ⟨a,false,a,[f]⟩ ⟨a,false,a,[f,f]⟩ :=
    .next (.one (.right mem)) .neu
  have cover : Covers [f] [f,f] := by
    refine ⟨by simp,fun b => ?_⟩
    simp only [List.count_cons]
    omega
  have useF : Output s f true f [] 1 := ⟨1,Expand.var⟩
  have finish : Path s ⟨a,false,a,[f,f]⟩ ⟨f,false,f,[]⟩ :=
    .one (.base (.hit useF (.hit useF .nil)))
  exact ⟨f,f,rfl,_,_,_,seed,step,⟨rfl,rfl,rfl,cover⟩,.inr finish⟩

end Ticket.Pump

/- Ticket/Vectors.lean -/

/-! Comprehensive expansive reachability for ordinary branching vector
addition systems, following Schmitz. A deduction starts at the root and
must finish in a specified leaf state at zero. The predicate on rules
records exactly the rules used at least once. Expansion is structural. -/
namespace Ticket.BV

inductive Rule where
  | inc (q i r : Nat)
  | dec (q i r : Nat)
  | fork (q r t : Nat)
  deriving DecidableEq, Repr

abbrev Vec := Nat → Nat
abbrev Used := Rule → Prop

def zero : Vec := fun _ => 0
def plus (v w : Vec) : Vec := fun j => v j + w j
def up (i : Nat) (v : Vec) : Vec := fun j => v j + if i = j then 1 else 0
def empty : Used := fun _ => False
def union (u w : Used) : Used := fun t => u t ∨ w t
def add (r : Rule) (u : Used) : Used := fun t => t = r ∨ u t
def support (rs : List Rule) : Used := fun t => t ∈ rs

inductive Run (leaf : Nat) : Nat → Vec → Used → Prop where
  | finish : Run leaf leaf zero empty
  | inc {q i r v u : _} : Run leaf r (up i v) u → Run leaf q v (add (.inc q i r) u)
  | dec {q i r v u : _} : Run leaf r v u → Run leaf q (up i v) (add (.dec q i r) u)
  | fork {q r t v w u y : _} : Run leaf r v u → Run leaf t w y →
      Run leaf q (plus v w) (add (.fork q r t) (union u y))
  | expand {q i v u : _} : Run leaf q (up i (up i v)) u → Run leaf q (up i v) u

def Comprehensive (rs : List Rule) (root leaf : Nat) :=
  Run leaf root zero (support rs)

/-- State atoms, counter atoms and the marker inhabit disjoint ranges. -/
def state (q : Nat) := Ty.atom (2*q+1)
def token (i : Nat) := Ty.atom (2*i+2)
def mark := Ty.atom 0
def pack := mark ⟶ mark ⟶ mark
def stop (leaf : Nat) := mark ⟶ state leaf

def code : Rule → Ty
  | .inc q i r => (token i ⟶ mark ⟶ state r) ⟶ state q
  | .dec q i r => token i ⟶ state r ⟶ state q
  | .fork q r t => state r ⟶ state t ⟶ state q

/-- Heads precede all variables carrying counters and markers.
The newest position is listed first. -/
def environment (rs : List Rule) (leaf : Nat) :=
  mark :: pack :: stop leaf :: rs.map code

def target (rs : List Rule) (root leaf : Nat) :=
  close (environment rs leaf) (state root)

variable {q i j r t leaf : Nat} {v w : Vec} {u y : Used} {a : Ty} {z : Ctx}
  {f g : Rule}

@[simp] theorem token_eq : token i = token j ↔ i = j := by
  simp only [token,Ty.atom.injEq]; omega

@[simp] theorem code_eq : code f = code g ↔ f = g := by
  cases f <;> cases g <;> simp [code,token,state,mark] <;> omega

@[simp] theorem code_mark : code f ≠ mark := by cases f <;> simp [code,mark]
@[simp] theorem code_token : code f ≠ token i := by cases f <;> simp [code,token]
@[simp] theorem code_pack : code f ≠ pack := by cases f <;> simp [code,pack,mark,token,state]
@[simp] theorem code_stop : code f ≠ stop leaf := by cases f <;> simp [code,stop,mark,token,state]

theorem up_comm (i j : Nat) (v : Vec) : up i (up j v) = up j (up i v) := by
  funext t; simp only [up]; omega

@[simp] theorem plus_zero (v : Vec) : plus v zero = v := by funext j; simp [plus,zero]
@[simp] theorem zero_plus (v : Vec) : plus zero v = v := by funext j; simp [plus,zero]

@[simp] theorem plus_up (i : Nat) (v w : Vec) :
    plus v (up i w) = up i (plus v w) := by funext j; simp [plus,up,Nat.add_assoc]

@[simp] theorem up_plus (i : Nat) (v w : Vec) :
    plus (up i v) w = up i (plus v w) := by funext j; simp only [plus,up]; omega

@[simp] theorem empty_union (u : Used) : union empty u = u := by
  funext f; simp [empty,union]

@[simp] theorem union_empty (u : Used) : union u empty = u := by
  funext f; simp [empty,union]

@[simp] theorem add_union (f : Rule) (u y : Used) :
    union (add f u) y = add f (union u y) := by funext g; simp [union,add,or_assoc]

def counts (z : Ctx) : Vec := fun i => z.count (token i)
def uses (z : Ctx) : Used := fun f => code f ∈ z

@[simp] theorem counts_nil : counts [] = zero := by funext i; simp [counts,zero]
@[simp] theorem uses_nil : uses [] = empty := by funext f; simp [uses,empty]

@[simp] theorem counts_mark (z : Ctx) : counts (mark::z) = counts z := by
  funext i; simp [counts,mark,token]

@[simp] theorem counts_token (i : Nat) (z : Ctx) :
    counts (token i::z) = up i (counts z) := by
  funext j; simp [counts,List.count_cons,up]

@[simp] theorem counts_arrow (a b : Ty) (z : Ctx) :
    counts ((a ⟶ b)::z) = counts z := by funext i; simp [counts,token]

@[simp] theorem counts_code (f : Rule) (z : Ctx) :
    counts (code f::z) = counts z := by cases f <;> simp [code]

@[simp] theorem uses_mark (z : Ctx) : uses (mark::z) = uses z := by funext f; simp [uses]
@[simp] theorem uses_token (i : Nat) (z : Ctx) : uses (token i::z) = uses z := by
  funext f; simp [uses]
@[simp] theorem uses_stop (leaf : Nat) (z : Ctx) : uses (stop leaf::z) = uses z := by
  funext f; simp [uses]
@[simp] theorem uses_pack (z : Ctx) : uses (pack::z) = uses z := by funext f; simp [uses]
@[simp] theorem uses_code (f : Rule) (z : Ctx) : uses (code f::z) = add f (uses z) := by
  funext g; simp [uses,add]

theorem counts_env (rs : List Rule) (leaf : Nat) :
    counts (environment rs leaf) = zero := by
  suffices h : counts (rs.map code) = zero by
    unfold environment; rw [counts_mark]; unfold pack stop; simp [h]
  induction rs <;> simp_all

theorem uses_env (rs : List Rule) (leaf : Nat) :
    uses (environment rs leaf) = support rs := by
  simp only [environment,uses_mark,uses_pack,uses_stop]
  funext f
  simp [uses,support]

/-- In reverse proof search a shared counter is expanded before a rule. -/
inductive Drop : Vec → Vec → Prop where
  | refl (v : Vec) : Drop v v
  | share (i : Nat) (v : Vec) : Drop (up i (up i v)) (up i v)
  | trans {v w z : Vec} : Drop v w → Drop w z → Drop v z

theorem Drop.plus (h : Drop v w) (z : Vec) : Drop (BV.plus v z) (BV.plus w z) := by
  induction h with
  | refl => exact .refl _
  | share => simp only [up_plus]; exact .share ..
  | trans _ _ ih jh => exact .trans ih jh

theorem Drop.up (h : Drop v w) (i : Nat) : Drop (BV.up i v) (BV.up i w) := by
  simpa using h.plus (BV.up i zero)

theorem Drop.run (h : Drop v w) (p : Run leaf q v u) : Run leaf q w u := by
  induction h with
  | refl => exact p
  | share => exact .expand p
  | trans _ _ ih jh => exact jh (ih p)

theorem counted {l r z : Ctx} (e : Merge l r z) :
    Drop (plus (counts l) (counts r)) (counts z) := by
  have no (a : Ty) (t : Ctx) (h : ¬ ∃ i, a = token i) : counts (a::t) = counts t := by
    funext i
    simp [counts,show a ≠ token i from fun e => h ⟨i,e⟩]
  induction e with
  | nil => rw [counts_nil,plus_zero]; exact .refl _
  | @left l r z a _ ih | @right l r z a _ ih =>
    by_cases d : ∃ i, a = token i
    · obtain ⟨i,rfl⟩ := d
      simp only [counts_token,up_plus,plus_up]
      exact ih.up i
    · simp only [fun t => no a t d]; exact ih
  | @both l r z a _ ih =>
    by_cases d : ∃ i, a = token i
    · obtain ⟨i,rfl⟩ := d
      rw [counts_token,counts_token,counts_token,up_plus,plus_up]
      exact .trans (.share ..) (ih.up i)
    · simp only [fun t => no a t d]; exact ih

theorem used {l r z : Ctx} (e : Merge l r z) :
    uses z = union (uses l) (uses r) := by
  funext f
  simp only [uses,union]
  induction e <;> simp_all only [List.mem_cons,List.not_mem_nil] <;> grind

end Ticket.BV

/- Ticket/Decode.lean -/

/-! From ticket proofs to comprehensive deductions. The interpretation
of an arrow adds the resources of its argument. Shared counter positions
are recovered by expansion, and the rule set is the union of uses. -/
namespace Ticket.BV
open Boundary

variable {q i j r t leaf n : Nat} {v w : Vec} {u y : Used} {a b : Ty} {z : Ctx}
  {f : Rule} {k : Bool}

theorem Drop.small (d : Drop v w) (lim : ∀ i, v i ≤ 1) : w = v := by
  induction d with
  | refl => rfl
  | share i _ => have := lim i; simp [BV.up] at this
  | trans _ _ ih jh =>
    obtain rfl := ih lim
    exact jh lim

def Atomic (leaf j : Nat) (v : Vec) (u : Used) :=
  (j = 0 → v = zero ∧ u = empty) ∧
  (∀ q, j = 2*q+1 → Run leaf q v u) ∧
  (∀ i, j = 2*i+2 → v = up i zero ∧ u = empty)

def Means (leaf : Nat) : Ty → Vec → Used → Prop
  | .atom j => Atomic leaf j
  | .arr a b => fun v u => ∀ w y, Means leaf a w y → Means leaf b (plus v w) (union u y)

@[simp] theorem state_iff : Means leaf (state q) v u ↔ Run leaf q v u := by
  simp only [Means,state,Atomic]
  constructor
  · exact fun h => h.2.1 q rfl
  · exact fun h => ⟨by omega,fun r e => by rw [show r = q by omega]; exact h,by omega⟩

@[simp] theorem token_iff : Means leaf (token i) v u ↔ v = up i zero ∧ u = empty := by
  simp only [Means,token,Atomic]
  constructor
  · exact fun h => h.2.2 i rfl
  · exact fun h => ⟨by omega,by omega,fun r e => by rw [show r = i by omega]; exact h⟩

@[simp] theorem mark_iff : Means leaf mark v u ↔ v = zero ∧ u = empty := by
  simp only [Means,mark,Atomic]
  exact ⟨fun h => h.1 trivial,fun h => ⟨fun _ => h,by omega,by omega⟩⟩

theorem Means.drop (p : Means leaf a v u) (d : Drop v w) : Means leaf a w u := by
  induction a generalizing v w u with
  | atom j =>
    obtain ⟨g,h,l⟩ := p
    refine ⟨?_,fun q e => d.run (h q e),?_⟩
    · intro e
      obtain ⟨rfl,rfl⟩ := g e
      exact ⟨d.small (fun _ => Nat.zero_le _),rfl⟩
    · intro i e
      obtain ⟨rfl,rfl⟩ := l i e
      exact ⟨d.small (by intro j; simp [up,zero]; split <;> decide),rfl⟩
  | arr a b _ ih =>
    intro z y g
    exact ih (p _ _ g) (d.plus z)

/-- The marker carries no counters or rules. -/
theorem means_pack : Means leaf pack zero empty := by
  intro v u g w y h
  obtain ⟨rfl,rfl⟩ := mark_iff.mp g
  obtain ⟨rfl,rfl⟩ := mark_iff.mp h
  simp

theorem means_stop (leaf : Nat) : Means leaf (stop leaf) zero empty := by
  intro v u g
  obtain ⟨rfl,rfl⟩ := mark_iff.mp g
  simpa using (Run.finish (leaf := leaf))

theorem means_code (f : Rule) : Means leaf (code f) zero (add f empty) := by
  cases f with
  | inc q i r =>
    intro v u g
    have d := g _ _ (token_iff.mpr ⟨rfl,rfl⟩) _ _ (mark_iff.mpr ⟨rfl,rfl⟩)
    simp only [plus_zero,plus_up,union_empty,state_iff] at d
    simpa using (Run.inc (q := q) d)
  | dec q i r =>
    intro v u g w y h
    obtain ⟨rfl,rfl⟩ := token_iff.mp g
    simpa using (Run.dec (i := i) (q := q) (state_iff.mp h))
  | fork q r t =>
    intro v u g w y h
    simpa using (Run.fork (q := q) (state_iff.mp g) (state_iff.mp h))

/-- Only marker and counter types may be introduced inside the body. -/
def Inner (a : Ty) := a = mark ∨ ∃ i, a = token i

def Positive : Ty → Prop
  | .atom _ => True
  | .arr x y => Inner x ∧ Positive y

def Context (leaf : Nat) (z : Ctx) :=
  ∀ a ∈ z, Means leaf a (counts [a]) (uses [a]) ∧
    ∀ x y, (x ⟶ y) ∈ a.spine → Positive x

theorem inner_ok (h : Inner a) :
    Means leaf a (counts [a]) (uses [a]) ∧ ∀ x y, (x ⟶ y) ∈ a.spine → Positive x := by
  rcases h with rfl | ⟨i,rfl⟩
  · refine ⟨by simp,by simp [mark,Ty.spine]⟩
  · refine ⟨by simp,by simp [token,Ty.spine]⟩

theorem ctx_env (rs : List Rule) (leaf : Nat) : Context leaf (environment rs leaf) := by
  intro a i
  simp only [environment,List.mem_cons,List.mem_map] at i
  rcases i with rfl|rfl|rfl|⟨r,_,rfl⟩
  · exact inner_ok (.inl rfl)
  · refine ⟨?_,?_⟩
    · rw [uses_pack,uses_nil,show counts [pack] = zero by simp [pack]]
      exact means_pack
    · simp [pack,mark,Ty.spine]
      rintro _ _ (⟨rfl,_⟩|⟨rfl,_⟩) <;> trivial
  · refine ⟨?_,?_⟩
    · rw [uses_stop,uses_nil,show counts [stop leaf] = zero by simp [stop]]
      exact means_stop leaf
    · simp [stop,mark,state,Ty.spine,Positive]
  · refine ⟨by simpa only [counts_code,counts_nil,uses_code,uses_nil] using
      (means_code (leaf := leaf) r),?_⟩
    cases r <;> simp [code,token,state,mark,Ty.spine,Positive,Inner]
    · exact ⟨_,rfl⟩
    all_goals rintro _ _ (⟨rfl,_⟩|⟨rfl,_⟩) <;> trivial

theorem interpret (p : NF k z a n) (ctx : Context leaf z) (ok : k = true ∨ Positive a) :
    Means leaf a (counts z) (uses z) := by
  induction p with
  | var => exact (ctx _ List.mem_cons_self).1
  | neu _ ih => exact ih ctx (.inl rfl)
  | @app x b l r z _ _ p _ e ih jh =>
    have i := e.merge.subL.subset
    have j := e.merge.subR.subset
    obtain ⟨t,m,h⟩ := p.head rfl
    have g := ih (fun a u => ctx _ (i u)) (.inl rfl)
    have d := jh (fun a u => ctx _ (j u)) (.inr ((ctx _ (i m)).2 x b h))
    rw [used e.merge]
    exact (g _ _ d).drop (counted e.merge)
  | @lam z x b _ _ ih =>
    obtain ⟨l,r⟩ := (ok.resolve_left (by decide) : Inner x ∧ Positive b)
    have c : Context leaf (x::z) := by
      intro a j
      rcases List.mem_cons.mp j with rfl | j
      · exact inner_ok l
      · exact ctx a j
    have v := ih c (.inr r)
    intro w y g
    rcases l with rfl|⟨i,rfl⟩
    · obtain ⟨rfl,rfl⟩ := mark_iff.mp g
      simpa using v
    · obtain ⟨rfl,rfl⟩ := token_iff.mp g
      simpa using v

theorem opened (z : Ctx) (q : Nat) :
    binders (close z (state q)) = z ∧ result (close z (state q)) = state q := by
  suffices h : ∀ a, binders (close z a) = binders a ++ z ∧ result (close z a) = result a by
    simpa [state,binders,result] using h (state q)
  induction z with
  | nil => simp [close]
  | cons x z ih =>
    intro a
    simpa [close,binders,result,List.append_assoc] using ih (x ⟶ a)

theorem decode {rs : List Rule} (h : Prov (target rs q leaf)) :
    Comprehensive rs q leaf := by
  obtain ⟨_,d⟩ := (language_iff id _).mpr h
  obtain ⟨_,g,_⟩ := open_outer d
  obtain ⟨i,j⟩ := opened (environment rs leaf) q
  unfold target at g
  rw [List.append_nil,i,j] at g
  have t := interpret g.normal (ctx_env _ leaf) (.inr trivial)
  rwa [counts_env,uses_env,state_iff] at t

end Ticket.BV

/- Ticket/Stock.lean -/

/-! Distribute counter positions without reordering them. The rule heads
form a separate, older suffix. Their exact list is a filter of a fixed
enumeration by the set used in the current deduction. -/
namespace Ticket.BV

variable {z l r w : Ctx} {a : Ty} {v x y : Vec} {i : Nat} {f : Rule}
  {u t : Used} {rs : List Rule}

theorem append_merge (h : Merge l r z) {a b c : Ctx} (g : Merge a b c) :
    Merge (l ++ a) (r ++ b) (z ++ c) := by
  induction h with
  | nil => exact g
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | both _ ih => exact .both ih

theorem self (z : Ctx) : Merge z z z := Merge.absorb (.refl _)

noncomputable def heads (rs : List Rule) (u : Used) : Ctx := by
  classical
  exact (rs.filter fun r => decide (u r)).map code

theorem merge_heads (rs : List Rule) (u t : Used) :
    Merge (heads rs u) (heads rs t) (heads rs (union u t)) := by
  classical
  induction rs with
  | nil => exact .nil
  | cons a rs ih =>
    unfold heads at *
    by_cases j : u a <;> by_cases k : t a <;>
      simp only [List.filter_cons,union,decide_eq_true_eq,j,k,or_true,true_or,
        false_or,if_true,if_false,List.map_cons] <;>
      first | exact .both ih | exact .left ih | exact .right ih | exact ih

theorem one_head (nd : rs.Nodup) (i : f ∈ rs) : heads rs (add f empty) = [code f] := by
  classical
  unfold heads
  suffices g : (rs.filter fun a => decide (add f empty a)) = [f] by rw [g]; rfl
  induction rs with
  | nil => cases i
  | cons a rs ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    simp only [List.filter_cons,decide_eq_true_eq]
    rcases List.mem_cons.mp i with rfl|i
    · rw [if_pos (show add f empty f from .inl rfl)]
      have h : (rs.filter fun a => decide (add f empty a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a j
        simpa [add,empty] using (show a ≠ f from fun e => ne (e ▸ j))
      rw [h]
    · rw [if_neg (show ¬ add f empty a from fun h => (h.elim (fun e => ne (e ▸ i)) id))]
      exact ih d i

theorem add_merge (nd : rs.Nodup) (i : f ∈ rs) (t : Used) :
    Merge [code f] (heads rs t) (heads rs (add f t)) := by
  simpa only [one_head nd i,add_union,empty_union] using merge_heads rs (add f empty) t

theorem heads_all (rs : List Rule) : heads rs (support rs) = rs.map code := by
  classical
  unfold heads
  apply congrArg (List.map code)
  exact List.filter_eq_self.mpr (fun _ j => by simp only [decide_eq_true_eq]; exact j)

theorem heads_empty (rs : List Rule) : heads rs empty = [] := by
  classical
  simp only [heads,List.map_eq_nil_iff,List.filter_eq_nil_iff]
  intro _ _
  simp only [decide_eq_true_eq]
  exact fun e => e

def Stock (z : Ctx) := ∀ a ∈ z, Inner a

theorem Stock.cons (d : Stock z) (i : Inner a) : Stock (a::z) := by
  intro b j
  rcases List.mem_cons.mp j with rfl|j
  · exact i
  · exact d b j

theorem Stock.sub (d : Stock z) (h : l ⊆ z) : Stock l := fun a i => d a (h i)

theorem up_inj (e : up i x = up i y) : x = y := by
  funext j
  have := congrFun e j
  simp only [up] at this
  omega

theorem up_mem (e : counts z = up i v) : token i ∈ z := by
  apply List.count_pos_iff.mp
  change 0 < counts z i
  rw [e]; simp [up]

theorem remove (e : counts z = up i v) :
    ∃ l, Merge [token i] l z ∧ counts l = v := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (up_mem e)
  have j : Merge [token i] (a ++ b) (a ++ token i::b) := by
    simpa only [List.nil_append] using
      append_merge (Merge.empty a).swap (Merge.left (a := token i) (Merge.empty b).swap)
  refine ⟨_,j,up_inj (i := i) ?_⟩
  rw [← e]
  funext k
  simp only [up,counts,List.count_append,List.count_cons,beq_iff_eq,token_eq]
  omega

theorem duplicate (e : counts z = up i v) :
    ∃ l, Squeeze l z ∧ counts l = up i (up i v) ∧ l ⊆ z := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (up_mem e)
  refine ⟨a ++ token i :: token i :: b,?_,?_,?_⟩
  · clear e
    induction a with
    | nil => exact .share (.refl _)
    | cons _ _ ih => exact .keep ih
  · rw [← e]
    funext k
    simp only [up,counts,List.count_append,List.count_cons,beq_iff_eq,token_eq]
    omega
  · intro t j
    simp only [List.mem_append,List.mem_cons] at *
    grind

theorem pred {v : Vec} (h : 0 < v i) : ∃ w, v = up i w := by
  refine ⟨fun j => v j - (if i = j then 1 else 0),?_⟩
  funext j
  by_cases e : i = j
  · subst j; simp [up]; omega
  · simp [up,e]

theorem distribute (d : Stock z) (e : counts z = plus x y) :
    ∃ l r, Merge l r z ∧ counts l = x ∧ counts r = y := by
  induction z generalizing x y with
  | nil =>
    rw [counts_nil] at e
    refine ⟨_,_,.nil,?_,?_⟩ <;> rw [counts_nil] <;> funext i <;>
      have h := congrFun e i <;> simp only [plus,zero] at * <;> omega
  | cons a z ih =>
    have sub := d.sub (List.subset_cons_of_subset a (List.Subset.refl z))
    rcases d a List.mem_cons_self with rfl|⟨i,rfl⟩
    · rw [counts_mark] at e
      obtain ⟨_,_,p,j,k⟩ := ih sub e
      exact ⟨_,_,.both p,by rw [counts_mark,j],by rw [counts_mark,k]⟩
    rw [counts_token] at e
    have g := congrFun e i
    simp only [up,plus,if_true] at g
    by_cases j : 0 < x i
    · obtain ⟨w,rfl⟩ := pred j
      rw [up_plus] at e
      obtain ⟨_,_,p,t,u⟩ := ih sub (up_inj e)
      exact ⟨_,_,.left p,by rw [counts_token,t],u⟩
    · obtain ⟨w,rfl⟩ := pred (v := y) (i := i) (by omega)
      rw [plus_up] at e
      obtain ⟨_,_,p,t,u⟩ := ih sub (up_inj e)
      exact ⟨_,_,.right p,t,by rw [counts_token,u]⟩

end Ticket.BV

/- Ticket/Encode.lean -/

/-! From comprehensive deductions to arbitrarily large ticket proofs.
At each state the newest marker is used. At a split it occurs on both
sides. A decrement takes its counter before its state argument. -/
namespace Ticket.BV
open Boundary

variable {z l r : Ctx} {u y : Used} {v : Vec} {leaf q i m n : Nat}
  {rs : List Rule} {f : Rule}

noncomputable def tail (rs : List Rule) (leaf : Nat) (z : Ctx) (u : Used) :=
  (z ++ [pack,stop leaf]) ++ heads rs u

theorem head_merge (d : rs.Nodup) (j : f ∈ rs) (z : Ctx) (u : Used) :
    Merge [code f] (tail rs leaf z u) (tail rs leaf z (add f u)) :=
  append_merge (Merge.empty _).swap (add_merge d j u)

theorem forks (rs : List Rule) (d : Merge l r z) (u y : Used) :
    Merge (tail rs leaf l u) (tail rs leaf r y) (tail rs leaf z (union u y)) :=
  append_merge (append_merge d (self _)) (merge_heads _ _ _)

theorem dec_merge (nd : rs.Nodup) (j : f ∈ rs) (d : Merge [token i] l z) (u : Used) :
    Merge [token i,code f] (tail rs leaf l u) (tail rs leaf z (add f u)) := by
  exact append_merge (append_merge d (Merge.empty _).swap) (add_merge nd j u)

/-- Pack a nonempty list of markers, using the oldest marker at least
twice so the packing head occurs even on a leaf with a single marker. -/
theorem more_marks (p : NF false (mark::z ++ [pack]) mark n) :
    ∃ t, n < t ∧ NF false (mark::z ++ [pack]) mark t := by
  have i : [pack].Sublist (z ++ [pack]) := List.sublist_append_right ..
  have g := NF.app (a := mark) (b := mark ⟶ mark) .var p
    (.right (Merge.absorb i).swap)
  have h := NF.app g (.neu .var) (.both (Merge.empty _))
  exact ⟨_,by omega,.neu h⟩

theorem markers (z : Ctx) (d : Stock z) (e : counts z = zero) (b : Nat) :
    ∃ n, b < n ∧ NF false (mark::z ++ [pack]) mark n := by
  induction z with
  | nil =>
    have p := NF.app (a := mark) (b := mark ⟶ mark) .var (.neu .var) (.right (.left .nil))
    have g := NF.neu (NF.app p (.neu .var) (.both (.left .nil)))
    clear d e
    induction b with
    | zero => exact ⟨_,by decide,g⟩
    | succ b ih =>
      obtain ⟨_,l,h⟩ := ih
      obtain ⟨_,i,u⟩ := more_marks (z := []) h
      exact ⟨_,by omega,u⟩
  | cons a z ih =>
    have sub := d.sub (List.subset_cons_of_subset a (List.Subset.refl z))
    rcases d _ List.mem_cons_self with rfl|⟨i,rfl⟩
    · obtain ⟨_,l,h⟩ := ih sub (by simpa using e)
      have i : [pack].Sublist (z ++ [pack]) := List.sublist_append_right ..
      have g := NF.app (a := mark) (b := mark ⟶ mark) .var h
        (.right (Merge.absorb i).swap)
      exact ⟨_,by omega,.neu (.app g (.neu .var) (.right (Merge.empty _)))⟩
    · rw [counts_token] at e
      have := congrFun e i
      simp [up,zero] at this

theorem leaf_proof (d : Stock z) (e : counts z = zero) (b : Nat) :
    ∃ n, b < n ∧ NF false (mark :: tail rs leaf z empty) (state leaf) n := by
  obtain ⟨_,l,h⟩ := markers z d e b
  have g : Merge [stop leaf] (z ++ [pack]) (z ++ [pack,stop leaf]) := by
    have p : Merge [stop leaf] [pack] [pack,stop leaf] := .right (.left .nil)
    simpa only [List.nil_append] using append_merge (Merge.empty z).swap p
  rw [tail,heads_empty,List.append_nil]
  exact ⟨_,by omega,.neu (.app .var h (.right g))⟩

theorem Run.realize (p : Run leaf q v u) (nd : rs.Nodup)
    (sub : ∀ f, u f → f ∈ rs) (d : Stock z) (e : counts z = v) (b : Nat) :
    ∃ n, b < n ∧ NF false (mark :: tail rs leaf z u) (state q) n := by
  induction p generalizing z with
  | finish => exact leaf_proof d e b
  | @inc q i r v u _ ih =>
    have j := sub _ (.inl rfl)
    have k : Stock (token i::mark::z) := (d.cons (.inl rfl)).cons (.inr ⟨_,rfl⟩)
    obtain ⟨n,l,h⟩ := ih (fun _ m => sub _ (.inr m)) k (by simp [e])
    have g : NF false (mark :: tail rs leaf z u) (token i ⟶ mark ⟶ state r) (n+1+1) :=
      .lam (.lam h)
    have t := head_merge (leaf := leaf) nd j z u
    exact ⟨_,by omega,.neu (.app .var g (.right t))⟩
  | @dec q i r v u _ ih =>
    have j := sub _ (.inl rfl)
    obtain ⟨w,x,c⟩ := remove e
    obtain ⟨_,l,h⟩ := ih (fun _ m => sub _ (.inr m)) (d.sub x.subR.subset) c
    have g : NF true [token i,code (.dec q i r)] (state r ⟶ state q) 4 :=
      .app .var (.neu .var) (.right (.left .nil))
    exact ⟨_,by omega,.neu (.app g h (.right (dec_merge nd j x u)))⟩
  | @fork q r t v w u y _ _ ih jh =>
    have j := sub _ (.inl rfl)
    obtain ⟨l,_,g,c,k⟩ := distribute d e
    obtain ⟨n,lt,p⟩ := ih (fun _ m => sub _ (.inr (.inl m))) (d.sub g.subL.subset) c
    obtain ⟨_,_,h⟩ := jh (fun _ m => sub _ (.inr (.inr m))) (d.sub g.subR.subset) k
    have x : NF true (mark :: tail rs leaf l (add (.fork q r t) u))
        (state t ⟶ state q) (1+n+1) := .app .var p (.right (head_merge nd j l u))
    have m := forks (leaf := leaf) rs g (add (.fork q r t) u) y
    rw [add_union] at m
    exact ⟨_,by omega,.neu (.app x h (.both m))⟩
  | @expand q i v u _ ih =>
    obtain ⟨_,g,c,j⟩ := duplicate e
    obtain ⟨_,l,h⟩ := ih sub (d.sub j) c
    have lift {w z : Ctx} (g : Squeeze w z) (r : Ctx) :
        Squeeze (w ++ r) (z ++ r) := by
      induction g with
      | nil => exact .refl _
      | keep _ ih => exact .keep ih
      | share _ ih => exact .share ih
    exact ⟨_,l,h.squeeze (.keep (lift (lift g _) _))⟩

theorem encode (nd : rs.Nodup) (p : Comprehensive rs q leaf) (b : Nat) :
    ∃ n, b < n ∧ NF false [] (target rs q leaf) n := by
  obtain ⟨_,l,h⟩ := Run.realize p nd (fun _ i => i) (z := []) (by simp [Stock]) counts_nil b
  rw [tail,heads_all] at h
  suffices u : ∀ (z : Ctx) (a : Ty) n, b < n → NF false z a n →
      ∃ j, b < j ∧ NF false [] (close z a) j from u (environment rs leaf) _ _ l h
  intro z
  induction z with
  | nil => exact fun _ _ l h => ⟨_,l,h⟩
  | cons x z ih => exact fun _ _ l h => ih _ _ (Nat.lt_succ_of_lt l) (.lam h)

theorem reduction (nd : rs.Nodup) (q leaf : Nat) :
    (Comprehensive rs q leaf ↔ Prov (target rs q leaf)) ∧
    (Comprehensive rs q leaf ↔ ¬ Listed (Inhabitant (target rs q leaf))) := by
  have i : Comprehensive rs q leaf → ¬ Listed (Inhabitant (target rs q leaf)) := by
    rw [finite_inhabitants]
    rintro p ⟨m,g⟩
    obtain ⟨_,l,h⟩ := encode nd p m
    exact Nat.not_lt_of_ge (g _ h) l
  have g : ¬ Listed (Inhabitant (target rs q leaf)) → Prov (target rs q leaf) := by
    intro inf
    apply (inhabitant_iff _).mp
    exact Classical.byContradiction fun h => inf ⟨[],fun t x => False.elim (h ⟨t,x⟩)⟩
  exact ⟨⟨fun p => g (i p),decode⟩,⟨i,fun p => decode (g p)⟩⟩

theorem order (rs : List Rule) (q leaf : Nat) : (target rs q leaf).order ≤ 3 := by
  have le : ∀ a ∈ environment rs leaf, Ty.order a ≤ 2 := by
    intro a i
    simp only [environment,List.mem_cons,List.mem_map] at i
    rcases i with rfl|rfl|rfl|⟨r,_,rfl⟩
    · decide
    · decide
    · simp [stop,mark,state,Ty.order]
    · cases r <;> simp [code,state,mark,token,Ty.order]
  suffices g : ∀ (z : Ctx) (a : Ty), (∀ t ∈ z, Ty.order t ≤ 2) → a.order ≤ 3 →
      (close z a).order ≤ 3 from g _ _ le (by simp [state,Ty.order])
  intro z
  induction z with
  | nil => exact fun _ _ h => h
  | cons x z ih =>
    intro a f h
    exact ih _ (fun _ j => f _ (.tail _ j)) (by have := f x (.head _); rw [Ty.order]; omega)

end Ticket.BV

/- Ticket/EncodingSize.lean -/

/-! Compare explicit binary input weights. Each source record has a
tag and three binary identifiers. Atom names are neither unary integers
nor unit-cost symbols in the target weight. -/
namespace Ticket.BV
open Ticket.Complexity

def recordBits : Rule → Nat
  | .inc q i r | .dec q i r | .fork q i r => q.log2 + i.log2 + r.log2 + 5

def inputBits (rs : List Rule) (root leaf : Nat) :=
  (rs.map recordBits).sum + root.log2 + leaf.log2 + 2

theorem name_bound (i j : Nat) (l : 0 < j) (h : j ≤ 2*i+2) :
    j.log2 ≤ i.log2 + 2 := by
  have g := @Nat.lt_log2_self i
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt (by omega),Nat.pow_succ _ (i.log2+2),Nat.pow_succ _ (i.log2+1)]
  omega

theorem record_bound (f : Rule) : Complexity.bits (code f) + 1 ≤ 4 * recordBits f := by
  have a (q : Nat) := name_bound q (2*q+1) (by omega) (by omega)
  have b (q : Nat) := name_bound q (2*q+2) (by omega) (Nat.le_refl _)
  have z : Nat.log2 0 = 0 := rfl
  cases f with
  | inc q i r | dec q i r | fork q i r =>
    have := a q
    have := a i
    have := b i
    have := a r
    simp only [code,Complexity.bits,recordBits,state,token,mark,z] <;> omega

theorem size_bound (rs : List Rule) (root leaf : Nat) :
    Complexity.bits (target rs root leaf) ≤ 4 * inputBits rs root leaf + 20 := by
  have hs : weight (rs.map code) ≤ 4 * (rs.map recordBits).sum := by
    induction rs with
    | nil => simp
    | cons f rs ih =>
      have := record_bound f
      simp only [List.map_cons,wCons,wTy,List.sum_cons]; omega
  have := name_bound root (2*root+1) (by omega) (by omega)
  have := name_bound leaf (2*leaf+1) (by omega) (by omega)
  have z : Nat.log2 0 = 0 := rfl
  rw [target,(wClose ..).1]
  simp only [environment,pack,stop,state,mark,wCons,wTy,Complexity.bits,inputBits,z]
  omega

theorem exact_order {rs : List Rule} (root leaf : Nat)
    {q i r : Nat} (h : Rule.inc q i r ∈ rs) : (target rs root leaf).order = 3 := by
  have mem : code (.inc q i r) ∈ Boundary.binders (target rs root leaf) := by
    rw [target,(opened ..).1]
    exact .tail _ (.tail _ (.tail _ (List.mem_map.mpr ⟨_,h,rfl⟩)))
  apply Nat.le_antisymm (order _ _ _)
  apply Nat.le_of_not_gt
  intro g
  have := Boundary.binder_low (Nat.le_of_lt_succ g) mem
  simp [code,token,mark,state,Ty.order] at this

end Ticket.BV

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

/-! Projected proof shapes, regular constraints and the low-order procedure. -/
open Ticket.Boundary

example {α : Type} (o : Ty → α) (a : Ty) :
    (∃ t, Language o a t) ↔ Prov a := language_iff o a
example (a : Ty) (h : a.order ≤ 2) : Regular (Language id a) := regular_low id h
example (a : Ty) (h : a.order ≤ 2) : Regular (Language (fun _ => ()) a) :=
  regular_low _ h
example (a : Ty) {d : Nat} (M : Machine Ty (Fin d)) :
    M.meets id a = true ↔ ∃ t, Language id a t ∧ M.final (M.run t) = true :=
  M.meets_iff id a
example (a : Ty) (h : a.order ≤ 2) :
    Listed (Language id a) ↔ ∀ t, Language id a t → t.height ≤ heightLimit a :=
  listed_height id h
example (a : Ty) (h : a.order ≤ 2) :
    ((answers a).1 = true ↔ Prov a) ∧
    ((answers a).2 = true ↔ ¬ Listed (Language (fun _ => ()) a)) :=
  answers_iff _ h

#print axioms Ticket.Boundary.language_iff
#print axioms Ticket.Boundary.recognizer_iff
#print axioms Ticket.Boundary.regular_low
#print axioms Ticket.Boundary.numbered_iff
#print axioms Ticket.Boundary.Machine.meets_iff
#print axioms Ticket.Boundary.Machine.inclusion_iff
#print axioms Ticket.Boundary.Machine.minimum
#print axioms Ticket.Boundary.pool_length
#print axioms Ticket.Boundary.state_bound
#print axioms Ticket.Boundary.extreme_height
#print axioms Ticket.Boundary.extreme_nodes
#print axioms Ticket.Boundary.bounded_height
#print axioms Ticket.Boundary.listed_iff
#print axioms Ticket.Boundary.listed_height
#print axioms Ticket.Boundary.finite_semidecision
#print axioms Ticket.Boundary.window_sound
#print axioms Ticket.Boundary.window_complete
#print axioms Ticket.Boundary.shorten
#print axioms Ticket.Boundary.inhabitedLow_iff
#print axioms Ticket.Boundary.infiniteLow_iff
#print axioms Ticket.Boundary.rows_spec
#print axioms Ticket.Boundary.answers_iff
#print axioms Ticket.Boundary.classify_spec
#print axioms Ticket.Boundary.volume_bound

/-! The order cutoffs and the distinction between terms and projections. -/
example : Counter.A.order = 3 := Counter.order_three
example : ¬ Regular (Language (fun _ => ()) Counter.A) := Counter.nonregular _
example : ¬ Regular (Language id Counter.A) := Counter.nonregular _
example {n m : Nat} (h : 1 ≤ n) (g : 2 ≤ m) :
    Language (fun _ => ()) Counter.A (Counter.family (fun _ => ()) n m) ↔ n ≤ m :=
  Counter.family_valid_iff _ h g
example (a : Ty) : (∃ t, Inhabitant a t) ↔ Prov a := inhabitant_iff a
example (a : Ty) (h : a.order ≤ 2) :
    ((answers a).1 = true ↔ ∃ t, Inhabitant a t) ∧
    ((answers a).2 = true ↔ ¬ Listed (Inhabitant a)) := classify_inhabitants a h
example (m : Nat) :
    ∃ u z x, (close u x).order ≤ 2 ∧ TypedSharp.Separates m u z x :=
  TypedSharp.all_sizes m
example {m : Nat} {u v : Ctx} {a : Ty} (h : 1 ≤ m) (d : TypedSharp.Separates m u v a) :
    2 ≤ (close u a).order := TypedSharp.least_order h d
example (m : Nat) (h : 2 ≤ m) :
    ∃ (ts : Ctx) (f : F) (n : Nat), ts.Nodup ∧ ts.length = m ∧ Tags ts f ∧
      Generated false (TypedSharp.w m) TypedSharp.c n f ∧
      Witness NF (close (TypedSharp.w m) TypedSharp.c).subs false (TypedSharp.w m) TypedSharp.c n f ∧
      (∀ u, Run f u → ¬ u.Sublist (TypedSharp.v m)) ∧
      (∀ us, Tags us f → m ≤ us.length) := (TypedSharp.typed_sharp h).2.2.2.2

#print axioms Ticket.Boundary.Counter.family_valid_iff
#print axioms Ticket.Boundary.Counter.states_needed
#print axioms Ticket.Boundary.Counter.nonregular
#print axioms Ticket.Boundary.order_boundary
#print axioms Ticket.Generated.normal
#print axioms Ticket.Generated.forClosure
#print axioms Ticket.TypedSharp.equal_profiles
#print axioms Ticket.TypedSharp.test_not_target
#print axioms Ticket.TypedSharp.typed_chain
#print axioms Ticket.TypedSharp.typed_sharp
#print axioms Ticket.TypedSharp.source_order
#print axioms Ticket.TypedSharp.all_sizes
#print axioms Ticket.TypedSharp.least_order
#print axioms Ticket.Boundary.open_outer
#print axioms Ticket.Boundary.body_iff
#print axioms Ticket.Boundary.inhabitant_iff
#print axioms Ticket.Boundary.finite_inhabitants
#print axioms Ticket.Boundary.projection_finite
#print axioms Ticket.Boundary.classify_inhabitants

example {x y : Nat × Ty} {l r z : Scope} (dz : Descending z)
    (i : (x::l).Sublist z) (j : (y::r).Sublist z) :
    x.1 ≤ y.1 ↔ ∃ u, u.Sublist z ∧ Ordered (x::l) (y::r) u := newest_iff dz i j

#print axioms Ticket.Boundary.Ordered.members
#print axioms Ticket.Boundary.Ordered.newest
#print axioms Ticket.Boundary.newest_iff
#print axioms Ticket.Boundary.Has.binderFree

example {m : Nat} (h : 1 ≤ m) :
    ∃ (u z : Ctx) (x : Ty) (f : F) (n : Nat) (ts : Ctx),
      (close u x).order = 2 ∧ Prov (close u x) ∧ Ext m u z ∧ Ext m z u ∧
      Generated false u x n f ∧ Witness NF (close u x).subs false u x n f ∧
      ts.Nodup ∧ ts.length = m ∧ (∀ b, b ∈ ts ↔ ∃ l r, Under b l r f) ∧
      (∀ v, Run f v → ¬ v.Sublist z) ∧ (∀ us : Ctx, us.length < m → Transfers us u z) :=
  TypedSharp.exact_two h

#print axioms Ticket.TypedSharp.exact_labels
#print axioms Ticket.TypedSharp.exact_two
#print axioms Ticket.Boundary.Ordered.sublists
#print axioms Ticket.Boundary.Reach.valid
#print axioms Ticket.Boundary.plug

/-! Polynomial certificates, clocked machines and both reductions. -/
section
open Ticket.Complexity

example (a : Ty) (l : a.order ≤ 2) :
    (Certificate.Certified a 0 ↔ Prov a) ∧
    (Certificate.Certified a (heightLimit a) ↔ ¬ Listed (Inhabitant a)) :=
  Certificate.certificates l

example (a : Ty) : Prov a ↔ ¬ Listed (Inhabitant (loop a)) := loop_iff a

example (s : CNF Nat) : Satisfies s ↔ Prov (target s) := target_iff s

example : Complete NP (fun a => a.order ≤ 2 ∧ Prov a) ∧
    Complete NP (fun a => a.order ≤ 2 ∧ ¬ Listed (Inhabitant a)) ∧
    Complete coNP (fun a => a.order ≤ 2 ∧ Listed (Inhabitant a)) := classification

example {L : TM.Word → Prop} (h : TM.MachineNP L) :
    Reduces L LowProv ∧ Reduces L LowInfinite ∧ Reduces (fun w => ¬ L w) LowFinite :=
  machine_hard h

example : ShortVerifier LowProv ∧ ShortVerifier LowInfinite ∧
    ShortVerifier (fun a => ¬ LowFinite a) := finite_verifiers

end

#print axioms Ticket.Certificate.check_sound
#print axioms Ticket.Certificate.check_complete
#print axioms Ticket.Certificate.keys_length
#print axioms Ticket.Certificate.certificates
#print axioms Ticket.Certificate.relational
#print axioms Ticket.Body.covers_iff
#print axioms Ticket.Boundary.loop_order
#print axioms Ticket.Boundary.loop_iff
#print axioms Ticket.Sat.construct
#print axioms Ticket.Sat.Interpret.extract
#print axioms Ticket.Complexity.Op.size
#print axioms Ticket.Complexity.polynomial
#print axioms Ticket.Complexity.P.bound
#print axioms Ticket.Complexity.Reduces.resources
#print axioms Ticket.Complexity.FO.compile
#print axioms Ticket.Complexity.Circuit.correct
#print axioms Ticket.Complexity.cnf_complete
#print axioms Ticket.Complexity.NP.short
#print axioms Ticket.Complexity.TM.table_iff
#print axioms Ticket.Complexity.TM.machine_np
#print axioms Ticket.Complexity.acceptsFO
#print axioms Ticket.Complexity.targetP
#print axioms Ticket.Complexity.target_low
#print axioms Ticket.Complexity.target_body
#print axioms Ticket.Complexity.target_iff
#print axioms Ticket.Complexity.transfer
#print axioms Ticket.Complexity.classification
#print axioms Ticket.Complexity.finite_verifiers
#print axioms Ticket.Complexity.machine_hard

/-! Finiteness with a finite set of permitted binder stacks. -/
example (a : Ty) (W : List Ctx) :
    Blocks.finiteSlice W a = true ↔
      Listed (fun t => Language id a t ∧ [] ∈ Blocks.stacks W t) :=
  Blocks.finiteSlice_iff W a

example {a : Ty} {W : List Ctx} (h : Blocks.included W a = true) :
    Blocks.finiteSlice W a = true ↔ Listed (Inhabitant a) :=
  Blocks.included_finite h

example {a p : Ty} (h : ∀ x ∈ p::binders a, ∀ y ∈ binders x, ∀ r ∈ binders y, r = p) :
    Blocks.single a p = true ↔ Listed (Inhabitant a) := Blocks.single_iff h

example (W : List Ctx) :
    Blocks.Alternating.A.order = 3 ∧ ¬ Listed (Inhabitant Blocks.Alternating.A) ∧
    Blocks.finiteSlice W Blocks.Alternating.A = true ∧
    Blocks.classify W Blocks.Alternating.A = none := Blocks.Alternating.obstruction W

#print axioms Ticket.NF.squeeze
#print axioms Ticket.Boundary.Builds.squeeze
#print axioms Ticket.Blocks.fixed
#print axioms Ticket.Blocks.pair
#print axioms Ticket.Blocks.ends
#print axioms Ticket.Blocks.cap_mono
#print axioms Ticket.Blocks.exceeds_iff
#print axioms Ticket.Blocks.included_iff
#print axioms Ticket.Blocks.chain
#print axioms Ticket.Blocks.max_bound
#print axioms Ticket.Blocks.bounded_slice
#print axioms Ticket.Blocks.finiteSlice_iff
#print axioms Ticket.Blocks.restricted_infinite
#print axioms Ticket.Blocks.included_finite
#print axioms Ticket.Blocks.classify_spec
#print axioms Ticket.Blocks.uniform_included
#print axioms Ticket.Blocks.single_iff
#print axioms Ticket.Blocks.nonregular_decided
#print axioms Ticket.Blocks.Alternating.infinite
#print axioms Ticket.Blocks.Alternating.height
#print axioms Ticket.Blocks.Alternating.finite_each
#print axioms Ticket.Blocks.Alternating.obstruction

/-! All-order pumping, including a nonempty path of layer contexts. -/
example (a : Ty) : ¬ Listed (Inhabitant a) ↔
    ∃ x b, a = (x ⟶ b) ∧ ∃ p r n,
      Pump.Output a.subs p.top p.mode p.target p.holes n ∧
      Pump.Path a.subs p r ∧ Pump.Fits p r ∧
      (r = ⟨x,false,b,[]⟩ ∨ Pump.Path a.subs r ⟨x,false,b,[]⟩) :=
  Pump.pumping a

example (a : Ty) : ¬ Listed (Inhabitant a) ↔
    ∃ n, Pump.cap a.subs 0 [] + 1 < n ∧ NF false [] a n := Pump.threshold a

example (a : Ty) : Pump.finite a = true ↔ Listed (Inhabitant a) := Pump.finite_iff a
example (a : Ty) : Pump.finite a = false ↔ ¬ Listed (Inhabitant a) := Pump.infinite_iff a
example (a : Ty) : Decidable (Listed (Inhabitant a)) := Pump.decision a
example {α : Type} (o : Ty → α) (a : Ty) :
    Pump.finite a = true ↔ Listed (Language o a) := Pump.finite_shapes o a

example : Pump.finite Blocks.Alternating.A = false :=
  (Pump.infinite_iff _).mpr Blocks.Alternating.infinite

example (a : Ty) : Pump.RootPump ((a ⟶ a) ⟶ a ⟶ a) := Pump.iterator_pump a

#print axioms Ticket.Pump.Layer.fill
#print axioms Ticket.Pump.expose
#print axioms Ticket.Pump.closed_iff
#print axioms Ticket.Pump.Batch.grow
#print axioms Ticket.Pump.pair
#print axioms Ticket.Pump.ends
#print axioms Ticket.Pump.cap_mono
#print axioms Ticket.Pump.Layer.info
#print axioms Ticket.Pump.Slot.replace
#print axioms Ticket.Pump.Edge.lift
#print axioms Ticket.Pump.Path.lift
#print axioms Ticket.Pump.heavy
#print axioms Ticket.Pump.Pumps.unbounded
#print axioms Ticket.Pump.chain
#print axioms Ticket.Pump.large
#print axioms Ticket.Pump.root_pump_iff
#print axioms Ticket.Pump.pumping
#print axioms Ticket.Pump.threshold
#print axioms Ticket.Pump.finite
#print axioms Ticket.Pump.finite_iff
#print axioms Ticket.Pump.infinite_iff
#print axioms Ticket.Pump.finite_shapes
#print axioms Ticket.Pump.decision
#print axioms Ticket.Pump.iterator_pump

/-! Comprehensive expansive ordinary BVASS, with a duplicate-free rule list. -/
example (rs : List BV.Rule) (nd : rs.Nodup) (q leaf : Nat) :
    (BV.Run leaf q BV.zero (fun r => r ∈ rs) ↔ Prov (BV.target rs q leaf)) ∧
    (BV.Run leaf q BV.zero (fun r => r ∈ rs) ↔ ¬ Listed (Inhabitant (BV.target rs q leaf))) :=
  BV.reduction nd q leaf

example (rs : List BV.Rule) (q leaf : Nat) : (BV.target rs q leaf).order ≤ 3 :=
  BV.order rs q leaf
example (rs : List BV.Rule) (root leaf q i r : Nat) (h : BV.Rule.inc q i r ∈ rs) :
    (BV.target rs root leaf).order = 3 := BV.exact_order root leaf h
example (rs : List BV.Rule) (q leaf : Nat) :
    Complexity.bits (BV.target rs q leaf) ≤
      4 * ((rs.map BV.recordBits).sum + q.log2 + leaf.log2 + 2) + 20 :=
  BV.size_bound rs q leaf

#print axioms Ticket.BV.code_eq
#print axioms Ticket.BV.counted
#print axioms Ticket.BV.interpret
#print axioms Ticket.BV.decode
#print axioms Ticket.BV.distribute
#print axioms Ticket.BV.Run.realize
#print axioms Ticket.BV.encode
#print axioms Ticket.BV.reduction
#print axioms Ticket.BV.order
#print axioms Ticket.BV.exact_order
#print axioms Ticket.BV.size_bound
