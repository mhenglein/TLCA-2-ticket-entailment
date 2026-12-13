import Ticket.Small

/-! A bottom-up recognizer. Each state lists exactly those possible goals
in a finite pool that are supported by the observed subtree and its premises. -/
namespace Ticket.Boundary

variable {α : Type} [DecidableEq α] {o : Ty → α} {root : Ty} {q : Goal}
  {t : Shape α} {k : Bool} {z : Ctx} {a : Ty}

def lamTest (o : Ty → α) (x y : α) (ps : List Goal) : Goal → Bool
  | ⟨false,z,.arr a b⟩ => decide (o a = x ∧ o b = y ∧ (⟨false,a::z,b⟩ : Goal) ∈ ps)
  | _ => false

def recognizer (o : Ty → α) (root : Ty) : Machine α (List Goal) where
  var x := (pool root).filter fun q => decide ([] ∈ rules q ∧ o q.ty = x)
  neu x ps := (pool root).filter fun q =>
    decide (q.k = false ∧ o q.ty = x ∧ (⟨true,q.ctx,q.ty⟩ : Goal) ∈ ps)
  lam x y ps := (pool root).filter (lamTest o x y ps)
  app x y ps rs := (pool root).filter fun q => ps.any fun p => rs.any fun r =>
    decide ([p,r] ∈ rules q ∧ o r.ty = x ∧ o q.ty = y)
  final ps := decide (goalOf root ∈ ps)

theorem run_mem (o : Ty → α) (root : Ty) (t : Shape α) :
    (recognizer o root).run t ∈ sublists (pool root) := by
  apply mem_sublists.mpr
  cases t <;> exact List.filter_sublist

theorem recognizer_sound (h : q ∈ (recognizer o root).run t) :
    Builds o t q.k q.ctx q.ty := by
  induction t generalizing q with
  | var x =>
    obtain ⟨r,e⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    obtain ⟨a,rfl⟩ := rule_zero r
    subst x
    exact .var
  | neu x t ih =>
    obtain ⟨r,e,v⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    subst x
    rw [r]
    exact .neu (ih v)
  | lam x y t ih =>
    have m := (List.mem_filter.mp h).2
    rcases q with ⟨(_|_),z,(_|⟨a,b⟩)⟩ <;> simp only [lamTest,decide_eq_true_eq,Bool.false_eq_true] at m
    obtain ⟨rfl,rfl,v⟩ := m
    exact .lam (ih v)
  | app x y t u ih jh =>
    obtain ⟨p,i,v⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
    obtain ⟨r,j,m⟩ := List.any_eq_true.mp v
    obtain ⟨g,e,d⟩ := of_decide_eq_true m
    obtain ⟨l,r',w,a,b,rfl,rfl,rfl,mg⟩ := rule_two g
    subst x y
    exact .app (ih i) (jh j) mg

theorem recognizer_complete (low : root.order ≤ 2) (p : Builds o t k z a)
    (sm : Small root ⟨k,z,a⟩) : (⟨k,z,a⟩ : Goal) ∈ (recognizer o root).run t := by
  induction p with
  | var => exact List.mem_filter.mpr ⟨sm.mem,decide_eq_true ⟨rule_var _,rfl⟩⟩
  | neu _ ih => exact List.mem_filter.mpr ⟨sm.mem,decide_eq_true ⟨rfl,rfl,ih sm.neu⟩⟩
  | lam _ ih => exact List.mem_filter.mpr ⟨sm.mem,decide_eq_true ⟨rfl,rfl,ih sm.lam⟩⟩
  | app f _ e ih jh =>
    obtain ⟨s,r⟩ := sm.app low f.normal e
    exact List.mem_filter.mpr ⟨sm.mem,List.any_eq_true.mpr ⟨_,ih s,
      List.any_eq_true.mpr ⟨_,jh r,decide_eq_true ⟨rule_app f.normal e,rfl,rfl⟩⟩⟩⟩

theorem recognizer_iff (o : Ty → α) (low : root.order ≤ 2) (t : Shape α) :
    Language o root t ↔ (recognizer o root).final ((recognizer o root).run t) = true := by
  change _ ↔ decide (goalOf root ∈ _) = true
  rw [decide_eq_true_eq]
  exact ⟨fun p => recognizer_complete low p (small_root root),fun h => recognizer_sound h⟩

theorem regular_low {β : Type} (obs : Ty → β) (low : root.order ≤ 2) :
    Regular (Language obs root) := by
  classical
  exact ⟨List Goal,recognizer obs root,sublists (pool root),run_mem obs root,recognizer_iff obs low⟩

theorem state_bound (root : Ty) :
    (sublists (pool root)).length = 2 ^ (2 ^ (binders root).length * (root.subs.length * 2)) := by
  rw [sublists_length,pool_length]

end Ticket.Boundary
