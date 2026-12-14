import Ticket.Expose

/-! Increasing multiplicities without adding a new type. The comparison
is on holes only. The live contexts of NF remain ordered lists. -/
namespace Ticket.Pump

variable {s xs ys zs us vs : Ctx} {a b c : Ty} {i k : Bool} {n m h : Nat}
  {U : Ty → Ctx → Nat → Prop}

/-- All demands of the first list are met, with no new hole type. -/
def Covers (xs ys : Ctx) := ys ⊆ xs ∧ ∀ b, xs.count b ≤ ys.count b

theorem Covers.refl (xs : Ctx) : Covers xs xs := ⟨List.Subset.refl _,fun _ => .refl⟩

theorem Covers.trans (p : Covers xs ys) (q : Covers ys zs) : Covers xs zs :=
  ⟨List.Subset.trans q.1 p.1,fun b => Nat.le_trans (p.2 b) (q.2 b)⟩

theorem Covers.append (p : Covers xs ys) (q : Covers us vs) :
    Covers (xs ++ us) (ys ++ vs) := by
  refine ⟨List.append_subset.mpr ⟨List.subset_append_of_subset_left _ p.1,
    List.subset_append_of_subset_right _ q.1⟩,?_⟩
  intro b
  rw [List.count_append,List.count_append]
  exact Nat.add_le_add (p.2 b) (q.2 b)

theorem Covers.cons (a : Ty) (p : Covers xs ys) : Covers (a::xs) (a::ys) :=
  (Covers.refl [a]).append p

theorem Covers.nil (p : Covers [] ys) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons => exact False.elim (List.not_mem_nil (p.1 List.mem_cons_self))

theorem Covers.subset (p : Covers xs ys) : xs ⊆ ys :=
  fun {b} i => List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr i) (p.2 b))

theorem extra (le : ∀ b, xs.count b ≤ ys.count b) :
    ∃ zs, ys.Perm (xs ++ zs) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,.refl _⟩
  | cons b xs ih =>
    have j := le b
    rw [List.count_cons_self] at j
    have m := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (Nat.succ_pos _) j)
    have d (c : Ty) : xs.count c ≤ (ys.erase b).count c := by
      by_cases e : c = b
      · subst c; rw [List.count_erase_self]; omega
      · rw [List.count_erase_of_ne e]
        have u := le c
        rw [List.count_cons] at u
        omega
    obtain ⟨zs,r⟩ := ih d
    exact ⟨zs,(List.perm_cons_erase m).trans (r.cons b)⟩

/-- Permuting the input permutes whole actions and therefore only
permutes the output. -/
theorem Batch.permute (p : Batch U xs i ys n) (e : xs.Perm zs) :
    ∃ vs, Batch U zs i vs n ∧ ys.Perm vs := by
  induction e generalizing ys i n with
  | nil => exact ⟨_,p,.refl _⟩
  | cons b _ ih =>
    cases p with
    | skip d =>
      obtain ⟨_,g,r⟩ := ih d
      exact ⟨_,.skip g,r.cons b⟩
    | hit t d =>
      obtain ⟨_,g,r⟩ := ih d
      exact ⟨_,.hit t g,r.append_left _⟩
  | swap x y xs =>
    cases p with
    | skip d =>
      cases d with
      | skip r => exact ⟨_,.skip (.skip r),.swap ..⟩
      | hit t r => exact ⟨_,.hit t (.skip r),List.perm_middle.symm⟩
    | hit t d =>
      cases d with
      | skip r => exact ⟨_,.skip (.hit t r),List.perm_middle⟩
      | @hit _ _ _ u v j l w r =>
        rw [← Nat.add_assoc,Nat.add_comm _ j,Nat.add_assoc]
        refine ⟨_,.hit w (.hit t r),?_⟩
        rw [← List.append_assoc,← List.append_assoc]
        exact List.perm_append_comm.append_right _
  | trans _ _ ih jh =>
    obtain ⟨_,d,r⟩ := ih p
    obtain ⟨_,g,t⟩ := jh d
    exact ⟨_,g,r.trans t⟩

theorem Batch.action (p : Batch U xs i ys n) (j : b ∈ xs) :
    b ∈ ys ∨ ∃ w m, U b w m ∧ w ⊆ ys := by
  induction p with
  | nil => cases j
  | skip _ ih =>
    rcases List.mem_cons.mp j with rfl | j
    · exact .inl List.mem_cons_self
    rcases ih j with d | ⟨_,_,t,e⟩
    · exact .inl (.tail _ d)
    · exact .inr ⟨_,_,t,List.subset_cons_of_subset _ e⟩
  | hit u _ ih =>
    rcases List.mem_cons.mp j with rfl | j
    · exact .inr ⟨_,_,u,List.subset_append_left ..⟩
    rcases ih j with d | ⟨_,_,t,e⟩
    · exact .inl (List.mem_append.mpr (.inr d))
    · exact .inr ⟨_,_,t,List.subset_append_of_subset_right _ e⟩

theorem Batch.duplicate (p : Batch U xs true ys n) (e : zs ⊆ xs) :
    ∃ vs m, Batch U (zs ++ xs) true vs m ∧ Covers ys vs ∧ n ≤ m := by
  induction zs with
  | nil => exact ⟨_,_,p,.refl _,.refl⟩
  | cons b zs ih =>
    obtain ⟨j,d⟩ := List.cons_subset.mp e
    obtain ⟨_,_,g,r,l⟩ := ih d
    rcases p.action j with i | ⟨w,_,u,v⟩
    · refine ⟨_,_,.skip g,⟨List.cons_subset.mpr ⟨i,r.1⟩,?_⟩,l⟩
      intro c
      rw [List.count_cons]
      exact Nat.le_trans (r.2 c) (Nat.le_add_right ..)
    · refine ⟨_,_,.hit u g,⟨List.append_subset.mpr ⟨v,r.1⟩,?_⟩,Nat.le_trans l (Nat.le_add_left ..)⟩
      intro c
      rw [List.count_append]
      exact Nat.le_trans (r.2 c) (Nat.le_add_left ..)

/-- Extra occurrences may copy an existing action on the same type.
This works even if the only available action consumes the hole. -/
theorem Batch.grow (p : Batch U xs true ys n) (d : Covers xs zs) :
    ∃ vs m, Batch U zs true vs m ∧ Covers ys vs ∧ n ≤ m := by
  obtain ⟨w,e⟩ := extra d.2
  have sub := List.Subset.trans (List.subset_append_right xs w)
    (List.Subset.trans e.symm.subset d.1)
  obtain ⟨_,_,g,t,l⟩ := p.duplicate sub
  obtain ⟨_,f,j⟩ := g.permute (List.perm_append_comm.trans e.symm)
  exact ⟨_,_,f,t.trans ⟨j.symm.subset,fun b => Nat.le_of_eq (j.count b)⟩,l⟩

end Ticket.Pump
