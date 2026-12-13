import Ticket.SatDefs

/-! Small structural lemmas used by the SAT reduction.  The environment is
numbered newest first, and every entry has order at most one. -/
namespace Ticket.Sat

open Ticket
open Ticket.Body

theorem env_decomp {n k : Nat} {x : Nat} (hx : x ∈ env n k) :
    x = y1Id n k ∨
    (∃ j, j < k ∧ x = cId n k j) ∨
    x = zId n k ∨
    x = y0Id n k ∨
    (∃ j, j < k ∧ x = dId n k j) ∨
    (∃ j, j < k ∧ x = oId n k j) ∨
    (∃ i, i < n ∧ ∃ s : Bool, x = fId n k i s) ∨
    x = gId n k ∨
    x = rId n k := by
  have hxlt : x < 3 * k + 5 + 2 * n := by
    simpa [env] using (List.mem_range.mp hx)
  by_cases h0 : x = 0
  · exact .inl (by simpa [y1Id] using h0)
  by_cases h1 : x < k + 1
  · right; left
    refine ⟨x - 1, by omega, ?_⟩
    dsimp [cId]
    omega
  by_cases h2 : x = k + 1
  · exact .inr (.inr (.inl (by simpa [zId] using h2)))
  by_cases h3 : x = k + 2
  · exact .inr (.inr (.inr (.inl (by simpa [y0Id] using h3))))
  by_cases h4 : x < 2 * k + 3
  · right; right; right; right; left
    refine ⟨x - (k + 3), by omega, ?_⟩
    dsimp [dId]
    omega
  by_cases h5 : x < 3 * k + 3
  · right; right; right; right; right; left
    refine ⟨x - (2 * k + 3), by omega, ?_⟩
    dsimp [oId]
    omega
  by_cases h6 : x < 3 * k + 3 + 2 * n
  · right; right; right; right; right; right; left
    let q := (x - (3 * k + 3)) / 2
    let rem := (x - (3 * k + 3)) % 2
    have hq : q < n := by
      dsimp [q]
      omega
    have hrem : rem < 2 := by
      dsimp [rem]
      exact Nat.mod_lt _ (by omega)
    have hdecomp : x - (3 * k + 3) = 2 * q + rem := by
      dsimp [q, rem]
      omega
    by_cases hr : rem = 0
    · refine ⟨q, hq, false, ?_⟩
      dsimp [fId]
      omega
    · have hr1 : rem = 1 := by omega
      refine ⟨q, hq, true, ?_⟩
      dsimp [fId]
      omega
  by_cases h7 : x = 3 * k + 3 + 2 * n
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by simpa [gId] using h7))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by simpa [rId] using (by omega)))))))))

theorem arrowList_order_le_one {xs : List Ty} {r : Ty}
    (hx : ∀ x ∈ xs, x.order = 0) (hr : r.order ≤ 1) :
    (arrowList xs r).order ≤ 1 := by
  induction xs generalizing r with
  | nil => simpa [arrowList] using hr
  | cons x xs ih =>
    rw [arrowList, List.foldr]
    rw [Ty.order]
    have hx0 : x.order = 0 := hx x List.mem_cons_self
    rw [hx0]
    simp only [Nat.zero_add]
    have hx1 : 0 + 1 ≤ 1 := by omega
    have ht := ih (fun y hy => hx y (List.mem_cons_of_mem x hy)) hr
    exact Nat.max_le.mpr ⟨hx1, ht⟩

theorem all_order_le_one {n k : Nat} (hit : Hit) {x : Nat}
    (hx : x ∈ env n k) : (ty n k hit x).order ≤ 1 := by
  rcases env_decomp hx with h0 | ⟨j, hj, hjx⟩ | h2 | h3 | ⟨j, hj, hjx⟩ |
      ⟨j, hj, hjx⟩ | ⟨i, hi, s, hix⟩ | h7 | h8
  · rw [h0, ty_y1]
    simp [Ty.order]
  · rw [hjx, ty_c n k hit j hj]
    simp [Ty.order]
  · rw [h2, ty_z]
    simp [Ty.order]
  · rw [h3, ty_y0]
    simp [Ty.order]
  · rw [hjx, ty_d n k hit j hj]
    simp [Ty.order]
  · rw [hjx, ty_o n k hit j hj]
    simp [oTy, Ty.order]
  · rw [hix, ty_f n k hit i hi s]
    apply arrowList_order_le_one
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      rfl
    · simp [Ty.order]
  · rw [h7, ty_g]
    apply arrowList_order_le_one
    · intro a ha
      obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
      have ha' : a = .atom (atomS i) := by simpa using ha
      rw [ha']
      rfl
    · simp [Ty.order]
  · rw [h8, ty_r]
    unfold rTy
    rw [Ty.order]
    have hfirst : (Ty.atom atomD).order + 1 ≤ 1 := by simp [Ty.order]
    have htail :
        (arrowList ((List.range n).map (fun i => .atom (atomS i)))
          (.atom atomY ⟶ .atom atomR)).order ≤ 1 := by
      apply arrowList_order_le_one
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        rfl
      · simp [Ty.order]
    exact Nat.max_le.mpr ⟨hfirst, htail⟩

end Ticket.Sat
