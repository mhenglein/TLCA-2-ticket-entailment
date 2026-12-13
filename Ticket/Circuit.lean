import Ticket.Clauses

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
