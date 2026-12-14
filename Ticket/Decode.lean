import Ticket.Vectors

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
