import Ticket.Circuit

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
