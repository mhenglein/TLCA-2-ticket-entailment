import Ticket.Merge
import Ticket.Basic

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
