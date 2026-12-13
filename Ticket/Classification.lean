import Ticket.Reductions
import Ticket.UseBridge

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
