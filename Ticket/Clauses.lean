import Ticket.Logic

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
