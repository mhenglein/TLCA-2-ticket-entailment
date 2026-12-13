import Ticket.Interpret
import Ticket.Assignment
import Ticket.Membership
import Ticket.Clocked
import Ticket.Verifier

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
