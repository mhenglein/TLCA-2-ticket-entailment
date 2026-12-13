import Ticket.Largest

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
