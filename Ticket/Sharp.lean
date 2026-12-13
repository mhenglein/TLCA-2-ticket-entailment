import Ticket.Transfer

/-! A uniform lower bound. Two letters suffice even if we require equality
of the full subsequence profiles up to the proposed smaller cutoff. -/
namespace Ticket.Sharp

def alt : Ty → Ty → Nat → Ctx
  | a, _, 0 => [a]
  | a, b, n+1 => a :: alt b a n

def pairs : Ty → Ty → Nat → Ctx
  | _, _, 0 => []
  | a, b, n+1 => b :: a :: pairs b a n

theorem alt_length (a b : Ty) (n : Nat) : (alt a b n).length = n+1 := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp [alt,ih]

theorem alt_reduced (a b : Ty) (n : Nat) (hne : a ≠ b) : Reduced (alt a b n) := by
  induction n generalizing a b with
  | zero => simp [alt,Reduced]
  | succ n ih =>
    rw [alt,Reduced]
    exact ⟨by cases n <;> simpa [alt] using hne.symm, ih b a hne.symm⟩

theorem binary (a b : Ty) (n : Nat) :
    alt a b n ⊆ [a,b] ∧ pairs a b n ⊆ [a,b] := by
  induction n generalizing a b with
  | zero => simp [alt,pairs]
  | succ n ih =>
    have sub : [b,a] ⊆ [a,b] := by simp
    obtain ⟨l,r⟩ := ih b a
    rw [alt,pairs]
    exact ⟨List.cons_subset.mpr ⟨by simp,l.trans sub⟩,
      List.cons_subset.mpr ⟨by simp,List.cons_subset.mpr ⟨by simp,r.trans sub⟩⟩⟩

/-- Use at most one letter per pair. -/
theorem any_binary (a b : Ty) (n : Nat) {t : Ctx}
    (len : t.length ≤ n) (h : t ⊆ [a,b]) : t.Sublist (pairs a b n) := by
  induction n generalizing a b t with
  | zero => simp at len; subst t; exact List.nil_sublist _
  | succ n ih =>
    cases t with
    | nil => exact List.nil_sublist _
    | cons x t =>
      obtain ⟨hx,ht⟩ := List.cons_subset.mp h
      have q := ih b a (t := t) (by simpa using len) (ht.trans (by simp))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rw [pairs]
      rcases hx with e|e <;> subst x
      · exact .cons b (.cons_cons a q)
      · exact .cons_cons b (q.cons a)

theorem no_alt (a b : Ty) (n : Nat) (hne : a ≠ b) :
    ¬ (alt a b n).Sublist (pairs a b n) := by
  induction n generalizing a b with
  | zero => intro h; cases h
  | succ n ih =>
    rw [alt,pairs]
    intro h
    cases h with
    | cons _ h => exact ih b a hne.symm h.of_cons_cons
    | cons_cons => contradiction

theorem sharp_profiles {ts : Ctx} (nd : ts.Nodup) {a b : Ty} (hne : a ≠ b) :
    ∃ w v : Ctx, w ⊆ [a,b] ∧ v ⊆ [a,b] ∧ Ext ts.length w v ∧ Ext ts.length v w ∧
      ¬ Transfers ts w v := by
  let v := pairs a b ts.length
  let t := alt a b ts.length
  obtain ⟨ht,hv⟩ := binary a b ts.length
  have hw : v ++ t ⊆ [a,b] := by
    intro x h
    exact (List.mem_append.mp h).elim (fun i => hv i) (fun i => ht i)
  refine ⟨v ++ t,v,hw,hv,?_,?_,?_⟩
  · intro u l j
    exact any_binary a b _ l (j.subset.trans hw)
  · intro u _ j
    exact j.trans (List.sublist_append_left _ _)
  · intro h
    exact no_alt a b _ hne ((transfer_iff nd).mp h (alt_reduced a b _ hne)
      (Nat.le_of_eq (alt_length a b _)) (List.sublist_append_right v t))

theorem sharp (n : Nat) : ∃ ts : Ctx, ts.Nodup ∧ ts.length = n ∧
    ∃ f, Tags ts f ∧ ¬ Weak n f := by
  let ts := (List.range n).map Ty.atom
  have nd : ts.Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun e r => e (Ty.atom.inj r)) List.nodup_range)
  have ln : ts.length = n := by simp [ts]
  obtain ⟨_,_,_,_,ew,_,noTr⟩ := sharp_profiles nd (a := .atom 0) (b := .atom 1) (by decide)
  rw [ln] at ew
  refine ⟨ts,nd,ln,Classical.byContradiction fun bad => noTr ?_⟩
  intro f tf pf
  have wf : Weak n f := Classical.byContradiction (fun nf => bad ⟨f,tf,nf⟩)
  exact wf pf ew

/-- The shortcut for exact separation can fail at the very next
length, even for a family closed under taking subsequences. -/
theorem short_limit {s : Ctx} (nd : s.Nodup) {a b : Ty} (ne : a ≠ b) (ab : [a,b] ⊆ s) :
    ∃ w v : Ctx, w ⊆ s ∧ w.length = s.length + 2 ∧ v ⊆ s ∧
      (∀ z ∈ domain [v], ¬ Squeeze w z) ∧ ¬ Solution s w (domain [v]) := by
  obtain ⟨hw,hv⟩ := binary a b (s.length+1)
  refine ⟨_,_,hw.trans ab,alt_length a b (s.length+1),hv.trans ab,?_,?_⟩
  · intro z j c
    obtain ⟨_,h,i⟩ := List.mem_flatMap.mp j
    cases List.mem_singleton.mp h
    exact no_alt _ _ _ ne (((alt_reduced _ _ _ ne).rigid c) ▸ mem_sublists.mp i)
  · intro e
    exact (solution_domain_iff nd (hw.trans ab)).mp e _ List.mem_cons_self
      (fun _ _ l j => any_binary _ _ _ l (j.subset.trans hw))

end Ticket.Sharp
