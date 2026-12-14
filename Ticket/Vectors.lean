import Ticket.Loop
import Ticket.Blocks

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
