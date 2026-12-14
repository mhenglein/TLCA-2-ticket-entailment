import Ticket.Decode

/-! Distribute counter positions without reordering them. The rule heads
form a separate, older suffix. Their exact list is a filter of a fixed
enumeration by the set used in the current deduction. -/
namespace Ticket.BV

variable {z l r w : Ctx} {a : Ty} {v x y : Vec} {i : Nat} {f : Rule}
  {u t : Used} {rs : List Rule}

theorem append_merge (h : Merge l r z) {a b c : Ctx} (g : Merge a b c) :
    Merge (l ++ a) (r ++ b) (z ++ c) := by
  induction h with
  | nil => exact g
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | both _ ih => exact .both ih

theorem self (z : Ctx) : Merge z z z := Merge.absorb (.refl _)

noncomputable def heads (rs : List Rule) (u : Used) : Ctx := by
  classical
  exact (rs.filter fun r => decide (u r)).map code

theorem merge_heads (rs : List Rule) (u t : Used) :
    Merge (heads rs u) (heads rs t) (heads rs (union u t)) := by
  classical
  induction rs with
  | nil => exact .nil
  | cons a rs ih =>
    unfold heads at *
    by_cases j : u a <;> by_cases k : t a <;>
      simp only [List.filter_cons,union,decide_eq_true_eq,j,k,or_true,true_or,
        false_or,if_true,if_false,List.map_cons] <;>
      first | exact .both ih | exact .left ih | exact .right ih | exact ih

theorem one_head (nd : rs.Nodup) (i : f ∈ rs) : heads rs (add f empty) = [code f] := by
  classical
  unfold heads
  suffices g : (rs.filter fun a => decide (add f empty a)) = [f] by rw [g]; rfl
  induction rs with
  | nil => cases i
  | cons a rs ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    simp only [List.filter_cons,decide_eq_true_eq]
    rcases List.mem_cons.mp i with rfl|i
    · rw [if_pos (show add f empty f from .inl rfl)]
      have h : (rs.filter fun a => decide (add f empty a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a j
        simpa [add,empty] using (show a ≠ f from fun e => ne (e ▸ j))
      rw [h]
    · rw [if_neg (show ¬ add f empty a from fun h => (h.elim (fun e => ne (e ▸ i)) id))]
      exact ih d i

theorem add_merge (nd : rs.Nodup) (i : f ∈ rs) (t : Used) :
    Merge [code f] (heads rs t) (heads rs (add f t)) := by
  simpa only [one_head nd i,add_union,empty_union] using merge_heads rs (add f empty) t

theorem heads_all (rs : List Rule) : heads rs (support rs) = rs.map code := by
  classical
  unfold heads
  apply congrArg (List.map code)
  exact List.filter_eq_self.mpr (fun _ j => by simp only [decide_eq_true_eq]; exact j)

theorem heads_empty (rs : List Rule) : heads rs empty = [] := by
  classical
  simp only [heads,List.map_eq_nil_iff,List.filter_eq_nil_iff]
  intro _ _
  simp only [decide_eq_true_eq]
  exact fun e => e

def Stock (z : Ctx) := ∀ a ∈ z, Inner a

theorem Stock.cons (d : Stock z) (i : Inner a) : Stock (a::z) := by
  intro b j
  rcases List.mem_cons.mp j with rfl|j
  · exact i
  · exact d b j

theorem Stock.sub (d : Stock z) (h : l ⊆ z) : Stock l := fun a i => d a (h i)

theorem up_inj (e : up i x = up i y) : x = y := by
  funext j
  have := congrFun e j
  simp only [up] at this
  omega

theorem up_mem (e : counts z = up i v) : token i ∈ z := by
  apply List.count_pos_iff.mp
  change 0 < counts z i
  rw [e]; simp [up]

theorem remove (e : counts z = up i v) :
    ∃ l, Merge [token i] l z ∧ counts l = v := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (up_mem e)
  have j : Merge [token i] (a ++ b) (a ++ token i::b) := by
    simpa only [List.nil_append] using
      append_merge (Merge.empty a).swap (Merge.left (a := token i) (Merge.empty b).swap)
  refine ⟨_,j,up_inj (i := i) ?_⟩
  rw [← e]
  funext k
  simp only [up,counts,List.count_append,List.count_cons,beq_iff_eq,token_eq]
  omega

theorem duplicate (e : counts z = up i v) :
    ∃ l, Squeeze l z ∧ counts l = up i (up i v) ∧ l ⊆ z := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (up_mem e)
  refine ⟨a ++ token i :: token i :: b,?_,?_,?_⟩
  · clear e
    induction a with
    | nil => exact .share (.refl _)
    | cons _ _ ih => exact .keep ih
  · rw [← e]
    funext k
    simp only [up,counts,List.count_append,List.count_cons,beq_iff_eq,token_eq]
    omega
  · intro t j
    simp only [List.mem_append,List.mem_cons] at *
    grind

theorem pred {v : Vec} (h : 0 < v i) : ∃ w, v = up i w := by
  refine ⟨fun j => v j - (if i = j then 1 else 0),?_⟩
  funext j
  by_cases e : i = j
  · subst j; simp [up]; omega
  · simp [up,e]

theorem distribute (d : Stock z) (e : counts z = plus x y) :
    ∃ l r, Merge l r z ∧ counts l = x ∧ counts r = y := by
  induction z generalizing x y with
  | nil =>
    rw [counts_nil] at e
    refine ⟨_,_,.nil,?_,?_⟩ <;> rw [counts_nil] <;> funext i <;>
      have h := congrFun e i <;> simp only [plus,zero] at * <;> omega
  | cons a z ih =>
    have sub := d.sub (List.subset_cons_of_subset a (List.Subset.refl z))
    rcases d a List.mem_cons_self with rfl|⟨i,rfl⟩
    · rw [counts_mark] at e
      obtain ⟨_,_,p,j,k⟩ := ih sub e
      exact ⟨_,_,.both p,by rw [counts_mark,j],by rw [counts_mark,k]⟩
    rw [counts_token] at e
    have g := congrFun e i
    simp only [up,plus,if_true] at g
    by_cases j : 0 < x i
    · obtain ⟨w,rfl⟩ := pred j
      rw [up_plus] at e
      obtain ⟨_,_,p,t,u⟩ := ih sub (up_inj e)
      exact ⟨_,_,.left p,by rw [counts_token,t],u⟩
    · obtain ⟨w,rfl⟩ := pred (v := y) (i := i) (by omega)
      rw [plus_up] at e
      obtain ⟨_,_,p,t,u⟩ := ih sub (up_inj e)
      exact ⟨_,_,.right p,t,by rw [counts_token,u]⟩

end Ticket.BV
