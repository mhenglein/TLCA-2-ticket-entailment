import Ticket.Nonregular
import Ticket.Regular

/-! Even machines that only work up to a specified number of wrappers
need at least that many states. -/
namespace Ticket.Boundary
variable {α σ : Type}

private theorem distinct_bound (k : Nat) (s : List σ) (f : Nat → σ)
    (mem : ∀ i < k, f i ∈ s)
    (inj : ∀ i j, i < k → j < k → f i = f j → i = j) : k ≤ s.length := by
  classical
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have top := mem k (Nat.lt_succ_self _)
    have h := ih (s.erase (f k)) (by
      intro i hi
      have hlt := Nat.lt_succ_of_lt hi
      have ne : f i ≠ f k := fun eq => Nat.ne_of_lt hi (inj i k hlt (Nat.lt_succ_self _) eq)
      exact (List.mem_erase_of_ne ne).mpr (mem i hlt))
      (fun i j u v => inj i j (Nat.lt_succ_of_lt u) (Nat.lt_succ_of_lt v))
    rw [List.length_erase_of_mem top] at h
    have := List.length_pos_of_mem top
    omega

namespace Counter

theorem order_three : A.order = 3 := rfl

theorem wrap_congr (o : Ty → α) (M : Machine α σ) (n : Nat) {t u : Shape α}
    (e : M.run t = M.run u) : M.run (wrap o n t) = M.run (wrap o n u) := by
  induction n with
  | zero => exact e
  | succ _ ih => simp only [wrap,Machine.run,ih]

/-- The first k diagonal tests and the mismatching pairs force k states. -/
theorem states_needed (o : Ty → α) (M : Machine α σ) (ss : List σ)
    (cover : ∀ t, M.run t ∈ ss) (k : Nat)
    (correct : ∀ i j, i < k → j < k →
      (M.final (M.run (family o (i+2) (j+2))) = true ↔ i ≤ j)) :
    k ≤ ss.length := by
  apply distinct_bound k ss (fun i => M.run (spine o (i+1))) (fun _ _ => cover _)
  intro i j u v e
  have eq (n : Nat) :
      M.run (family o n (i+2)) = M.run (family o n (j+2)) := by
    exact congrArg (fun q => M.lam (o F) (o (G ⟶ p)) (M.lam (o G) (o p) q))
      (wrap_congr o M n e)
  apply Nat.le_antisymm
  · apply (correct i j u v).mp
    rw [← eq]
    exact (correct i i u u).mpr (Nat.le_refl _)
  · apply (correct j i v u).mp
    rw [eq]
    exact (correct j j v v).mpr (Nat.le_refl _)

theorem nonregular (o : Ty → α) : ¬ Regular (Language o A) := by
  rintro ⟨σ,M,ss,cover,spec⟩
  apply Nat.not_succ_le_self ss.length
  refine states_needed o M ss cover (ss.length+1) ?_
  intro i j _ _
  rw [← spec,family_valid_iff o (by omega) (by omega)]
  omega

end Counter

theorem order_boundary (o : Ty → α) :
    (∀ a : Ty, a.order ≤ 2 → Regular (Language o a)) ∧
    (∃ a : Ty, a.order = 3 ∧ ¬ Regular (Language o a)) :=
  ⟨fun _ h => regular_low o h,Counter.A,Counter.order_three,Counter.nonregular o⟩

end Ticket.Boundary
