import Ticket.Table

/-! A structural cost bound for a whole table pass. It counts rule lists
including duplicate entries. It does not charge one time unit per list. -/
namespace Ticket.Boundary

theorem spine_weight {a b : Ty} (j : b ∈ a.spine) : b.weight ≤ a.weight := by
  induction a with
  | atom => simp [Ty.spine] at j; rw [j]; exact Nat.le_refl _
  | arr x y _ ih =>
    rw [Ty.spine,List.mem_cons] at j
    rcases j with rfl|j
    · exact .refl
    · have := ih j; rw [Ty.weight]; omega

theorem self_domain_empty (b : Ty) : domains [b] b = [] := by
  cases e : domains [b] b with
  | nil => rfl
  | cons a xs =>
    have h : a ∈ domains [b] b := e.symm ▸ List.mem_cons_self
    obtain ⟨x,i,j⟩ := domain_spine h
    rw [List.mem_singleton] at i
    subst x
    have := spine_weight j
    rw [Ty.weight] at this
    omega

theorem one_domain (x b : Ty) : (domains [x] b).length ≤ 1 := by
  induction x with
  | atom => simp [domains,Ty.spine]
  | arr a y _ ih =>
    by_cases h : y = b
    · subst y
      have e := self_domain_empty b
      simp only [domains,List.flatMap_cons,List.flatMap_nil,List.append_nil] at e ⊢
      rw [Ty.spine,List.filterMap_cons]
      rw [e]
      simp
    · simp only [domains,List.flatMap_cons,List.flatMap_nil,List.append_nil] at ih ⊢
      rw [Ty.spine,List.filterMap_cons]
      simpa [h] using ih

theorem domains_length (z : Ctx) (b : Ty) : (domains z b).length ≤ z.length := by
  induction z with
  | nil => simp [domains]
  | cons a z ih =>
    have e : domains (a::z) b = domains [a] b ++ domains z b := by
      simp [domains,List.filterMap_append]
    rw [e,List.length_cons,List.length_append]
    have := one_domain a b
    omega

theorem splits_length (z : Ctx) : (splits z).length = 3 ^ z.length := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    rw [splits,flat_length _ _ 3 (by rintro ⟨_,_⟩; rfl),ih,List.length_cons,Nat.pow_succ]

theorem rsplits_bound (z : Ctx) : (rsplits z).length ≤ 3 ^ z.length := by
  cases z with
  | nil => exact Nat.le_refl _
  | cons a z =>
    rw [rsplits,flat_length _ _ 2 (by rintro ⟨_,_⟩; rfl),splits_length,
      List.length_cons,Nat.pow_succ]
    omega

theorem flat_le {α β : Type} (xs : List α) (f : α → List β) (d : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ d) : (xs.flatMap f).length ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have j := h x List.mem_cons_self
    have k := ih (fun y i => h y (List.mem_cons_of_mem _ i))
    omega

theorem neutral_bound (z : Ctx) (b : Ty) :
    (rules ⟨true,z,b⟩).length ≤ 1 + 3 ^ z.length * z.length := by
  rw [rules,List.length_append]
  apply Nat.add_le_add
  · split <;> decide
  · refine Nat.le_trans (flat_le _ _ z.length ?_) (Nat.mul_le_mul_right _ (rsplits_bound z))
    rintro ⟨l,r⟩ i
    rw [List.length_map]
    exact Nat.le_trans (domains_length _ _) (mem_rsplits.mp i).merge.subL.length_le

def volume (qs : List Goal) := (qs.flatMap rules).length

theorem block_bound (s z : Ctx) (d : Nat) (h : z.length ≤ d) :
    volume (s.flatMap fun b => [⟨true,z,b⟩,⟨false,z,b⟩]) ≤
      s.length * (3 + 3 ^ z.length * d) := by
  rw [volume,List.flatMap_assoc]
  apply flat_le
  intro b _
  have f : (rules ⟨false,z,b⟩).length ≤ 2 := by cases b <;> simp [rules]
  have g := neutral_bound z b
  have j := Nat.mul_le_mul_left (3 ^ z.length) h
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil]
  omega

def mass (zs : List Ctx) := (zs.map fun z => 3 ^ z.length).sum

theorem mass_sublists (z : Ctx) : mass (sublists z) = 4 ^ z.length := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    have step (xs : List Ctx) : mass (xs.map (a :: ·)) = mass xs * 3 := by
      induction xs with
      | nil => rfl
      | cons x xs jh =>
        simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.pow_succ,
          Nat.add_mul] at jh ⊢
        rw [jh]
    rw [sublists,List.length_cons,Nat.pow_succ]
    change mass (sublists z ++ _) = _
    have add (u v : List Ctx) : mass (u ++ v) = mass u + mass v := by
      simp [mass,List.sum_append]
    rw [add,step,ih]
    omega

theorem volume_bound_aux (s : Ctx) (zs : List Ctx) (d : Nat) (h : ∀ z ∈ zs, z.length ≤ d) :
    volume (zs.flatMap fun z => s.flatMap fun b => [⟨true,z,b⟩,⟨false,z,b⟩]) ≤
      s.length * (3 * zs.length + mass zs * d) := by
  induction zs with
  | nil => simp [mass,volume]
  | cons z zs ih =>
    have p := block_bound s z d (h z List.mem_cons_self)
    have g := ih (fun x i => h x (List.mem_cons_of_mem _ i))
    have add (x y : List Goal) : volume (x ++ y) = volume x + volume y := by
      simp [volume,List.flatMap_append]
    have cons : mass (z :: zs) = 3 ^ z.length + mass zs := by simp [mass]
    rw [List.flatMap_cons,add,cons,List.length_cons,Nat.mul_succ,Nat.add_mul]
    apply Nat.le_trans (Nat.add_le_add p g)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    omega

/-- Maximum number of rule instances enumerated by one complete pass. -/
theorem volume_bound (a : Ty) : volume (pool a) ≤
    a.subs.length * (3 * 2 ^ (binders a).length + 4 ^ (binders a).length * (binders a).length) := by
  have h := volume_bound_aux a.subs (sublists (binders a)) (binders a).length
    (fun _ i => (mem_sublists.mp i).length_le)
  rw [sublists_length,mass_sublists] at h
  exact h

end Ticket.Boundary
