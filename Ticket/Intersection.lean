import Ticket.Shapes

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
