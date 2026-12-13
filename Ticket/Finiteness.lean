import Ticket.Height
import Ticket.Intersection

/-! Finiteness concerns all valid proof trees. Finite means that a finite
list covers the language, including when several proofs look identical. -/
namespace Ticket.Boundary

variable {α : Type} {o : Ty → α} {t : Shape α} {k : Bool} {z : Ctx} {a root : Ty}
  {m n : Nat}

def Listed {β : Type} (L : β → Prop) : Prop := ∃ xs : List β, ∀ x, L x → x ∈ xs

/-- A finite cover. The proof only uses completeness of this enumeration. -/
def candidates (o : Ty → α) : Nat → Goal → List (Shape α)
  | 0, _ => []
  | n+1, q => (rules q).flatMap fun ps =>
    match ps with
    | [] => [.var (o q.ty)]
    | [p] => if p.k then (candidates o n p).map (.neu (o q.ty))
      else match q.ty with
      | .atom _ => []
      | .arr a b => (candidates o n p).map (.lam (o a) (o b))
    | [p,r] => (candidates o n p).flatMap fun t =>
      (candidates o n r).map (.app (o r.ty) (o q.ty) t)
    | _ => []

theorem Shape.positive (t : Shape α) : 0 < t.height := by
  cases t <;> exact Nat.succ_pos _

theorem Builds.mem (p : Builds o t k z a) (lim : t.height ≤ n) :
    t ∈ candidates o n ⟨k,z,a⟩ := by
  induction p generalizing n with
  | var =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_of_ge lim (Shape.positive _))
    | succ n => rw [candidates]; exact List.mem_flatMap.mpr ⟨_,rule_var _,List.mem_cons_self⟩
  | neu _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_of_ge lim (Shape.positive _))
    | succ n =>
      rw [candidates]
      exact List.mem_flatMap.mpr ⟨_,rule_neu _ _,List.mem_map.mpr
        ⟨_,ih (Nat.le_of_succ_le_succ lim),rfl⟩⟩
  | lam _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_of_ge lim (Shape.positive _))
    | succ n =>
      rw [candidates]
      exact List.mem_flatMap.mpr ⟨_,rule_lam _ _ _,List.mem_map.mpr
        ⟨_,ih (Nat.le_of_succ_le_succ lim),rfl⟩⟩
  | app f _ e ih jh =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_of_ge lim (Shape.positive _))
    | succ n =>
      rw [Shape.height] at lim
      rw [candidates]
      have le := Nat.le_of_succ_le_succ lim
      have i := Nat.le_trans (Nat.le_max_left _ _) le
      have j := Nat.le_trans (Nat.le_max_right _ _) le
      exact List.mem_flatMap.mpr ⟨_,rule_app f.normal e,
        List.mem_flatMap.mpr ⟨_,ih i,List.mem_map.mpr ⟨_,jh j,rfl⟩⟩⟩

theorem list_bound {β : Type} (xs : List β) (size : β → Nat) :
    ∃ m, ∀ x ∈ xs, size x ≤ m := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,h⟩ := ih
    exact ⟨max (size x) m,fun y i => (List.mem_cons.mp i).elim
      (fun e => by rw [e]; exact Nat.le_max_left _ _)
      (fun g => Nat.le_trans (h y g) (Nat.le_max_right _ _))⟩

def Bounded (a : Ty) : Prop := ∃ m, ∀ n, NF false [] a n → n ≤ m

theorem listed_iff (o : Ty → α) (a : Ty) : Listed (Language o a) ↔ Bounded a := by
  constructor
  · rintro ⟨ts,h⟩
    obtain ⟨n,u⟩ := list_bound ts Shape.nodes
    refine ⟨n,fun m p => ?_⟩
    obtain ⟨t,g,rfl⟩ := from_normal o p
    exact u t (h _ g)
  · rintro ⟨n,h⟩
    exact ⟨candidates o n (goalOf a),fun t p =>
      Builds.mem p (Nat.le_trans t.height_le (h _ (Builds.normal p)))⟩

theorem listed_height (o : Ty → α) (low : root.order ≤ 2) :
    Listed (Language o root) ↔ ∀ t, Language o root t → t.height ≤ heightLimit root := by
  constructor
  · intro fin
    obtain ⟨_,bd⟩ := (listed_iff o _).mp fin
    exact fun _ h => bounded_height low bd h
  · intro h
    exact ⟨candidates o (heightLimit root) (goalOf root),fun t p => Builds.mem p (h t p)⟩

/-- For all orders, one can test a proposed global bound. -/
def nodeTest (b : Nat) : Machine Unit (Fin (b+1)) where
  var _ := ⟨min b 1, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  neu _ i := ⟨min b (i.val+1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  lam _ _ i := ⟨min b (i.val+1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  app _ _ i j := ⟨min b (i.val+j.val+1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  final i := i.val == b

theorem run_nodeTest (b : Nat) (t : Shape Unit) :
    ((nodeTest b).run t).val = min b t.nodes := by
  induction t with
  | var => rfl
  | neu _ t ih | lam _ _ t ih =>
    change min b (((nodeTest b).run t).val+1) = min b (t.nodes+1)
    rw [ih]; omega
  | app _ _ t u ih jh =>
    change min b (((nodeTest b).run t).val+((nodeTest b).run u).val+1) =
      min b (t.nodes+u.nodes+1)
    rw [ih,jh]; omega

def boundCheck (a : Ty) (m : Nat) := !((nodeTest (m+1)).meets (fun _ => ()) a)

theorem boundCheck_iff (a : Ty) (m : Nat) :
    boundCheck a m = true ↔ ∀ n, NF false [] a n → n ≤ m := by
  rw [boundCheck,Bool.not_eq_true',← Bool.not_eq_true,Machine.meets_iff]
  constructor
  · intro h n p
    obtain ⟨t,g,rfl⟩ := from_normal (fun _ => ()) p
    apply Nat.le_of_not_gt
    intro lt
    apply h
    refine ⟨t,g,?_⟩
    change (((nodeTest (m+1)).run t).val == m+1) = true
    rw [beq_iff_eq,run_nodeTest]
    omega
  · rintro h ⟨t,p,g⟩
    have le := h _ (Builds.normal p)
    change (((nodeTest (m+1)).run t).val == m+1) = true at g
    rw [beq_iff_eq,run_nodeTest] at g
    omega

theorem finite_semidecision (o : Ty → α) (a : Ty) :
    Listed (Language o a) ↔ ∃ m, boundCheck a m = true := by
  rw [listed_iff,Bounded]
  exact exists_congr fun m => (boundCheck_iff a m).symm

end Ticket.Boundary
