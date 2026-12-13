import Ticket.DecideForest

/-! A converse for the reduced subsequence test. It characterizes transfer
to a subword, a different question from reading the whole target exactly. -/
namespace Ticket

variable {w v ts : Ctx}

/-- Every forest on this palette that reads w plainly can read
some subsequence of v flexibly. Only application labels are restricted. -/
def Transfers (ts w v : Ctx) : Prop :=
  ∀ f, Tags ts f → Plain f w → ∃ u, Run f u ∧ u.Sublist v

theorem Reduced.rigid (d : Reduced w) (e : Squeeze w v) : w = v := by
  induction e with
  | nil => rfl
  | keep _ ih => rw [ih d.2]
  | share e _ => exact (d.1 e.head).elim

theorem scatter_tags (ts w : Ctx) : Tags ts (scatter w) := by
  induction w with
  | nil => intro _ _ _ h; cases h
  | cons a w ih =>
    intro _ _ _ h
    cases h with
    | pl i => cases i
    | pr i => exact ih i

theorem transfer_iff (nd : ts.Nodup) :
    Transfers ts w v ↔ Tests (ts.length+1) w v := by
  constructor
  · intro h t d m j
    have hw : t ⊆ ts ++ w := fun {_} i => List.mem_append.mpr (.inr (j.subset i))
    obtain ⟨g,_,tg,p,e⟩ := exactChain ts nd
      (fun {_} i => List.mem_append.mpr (.inl i)) hw m
    have T : Tags ts (.par (scatter w) g) := by
      intro _ _ _ i
      cases i with
      | pl k => exact scatter_tags _ _ k
      | pr k => exact tg k
    obtain ⟨u,r,b⟩ := h _ T (.par (scatter_plain w) p (Merge.absorb j))
    cases r with
    | par _ q c => rw [d.rigid (e _ q)]; exact c.subR.trans b
  · intro h f tg p
    exact reducedWeak ts f tg p h

/-- Forbid a finite family of words and all their subsequences. A single
forest then suffices exactly when each word misses some reduced test. -/
theorem solution_domain_iff {s w : Ctx} {ws : List Ctx} (nd : s.Nodup) (hw : w ⊆ s) :
    Solution s w (domain ws) ↔ ∀ v ∈ ws, ¬ Tests (s.length+1) w v := by
  constructor
  · rintro ⟨f,i,p,h⟩ v j t
    obtain ⟨_,r,g⟩ := reducedWeak s f i.tags p t
    exact h _ (domain_down (domain_mem j) g) r
  · induction ws with
    | nil =>
      exact fun _ => ⟨_,scatter_in hw,scatter_plain w,by simp [domain]⟩
    | cons v ws ih =>
      intro h
      obtain ⟨f,i,p,e⟩ := ih (fun u j => h u (List.mem_cons_of_mem v j))
      have missing : ∃ t : Ctx, Reduced t ∧ t.length ≤ s.length+1 ∧ t.Sublist w ∧
          ¬ t.Sublist v := by
        apply Classical.byContradiction
        intro bad
        exact h v List.mem_cons_self (fun t d l j => Classical.byContradiction
          (fun no => bad ⟨t,d,l,j,no⟩))
      obtain ⟨t,d,l,j,no⟩ := missing
      obtain ⟨g,k,_,u,r⟩ := exactChain s nd (fun {_} a => a) (j.subset.trans hw) l
      refine ⟨.par f g,⟨i,k⟩,.par p u (Merge.absorb j),?_⟩
      intro z a b
      cases b with
      | par x y m =>
        obtain ⟨v',hv',hz⟩ := List.mem_flatMap.mp a
        have sub := mem_sublists.mp hz
        rcases List.mem_cons.mp hv' with rfl|hv'
        · apply no
          rw [d.rigid (r _ y)]
          exact m.subR.trans sub
        · exact e _ (domain_down (domain_mem hv') (m.subL.trans sub)) x

end Ticket
