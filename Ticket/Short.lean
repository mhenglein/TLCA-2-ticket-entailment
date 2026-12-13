import Ticket.Parts

/-! Contraction of neighbouring equal letters. For short words one chain
with distinct application labels realizes exactly the unavoidable readings. -/
namespace Ticket

inductive Squeeze : Ctx → Ctx → Prop where
  | nil : Squeeze [] []
  | keep {a w v} : Squeeze w v → Squeeze (a :: w) (a :: v)
  | share {a w v} : Squeeze w (a :: v) → Squeeze (a :: w) (a :: v)

variable {a b : Ty} {l r z w v x y s : Ctx} {f : F}

theorem Squeeze.refl (w : Ctx) : Squeeze w w := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .keep ih

theorem Squeeze.head (p : Squeeze w v) : w.head? = v.head? := by cases p <;> rfl

private theorem Squeeze.drop (p : Squeeze w (a :: a :: v)) : Squeeze w (a :: v) := by
  induction w with
  | nil => cases p
  | cons _ _ ih =>
    cases p with
    | keep h => exact .share h
    | share h => exact .share (ih h)

/-- Consume a matching pair unless the source run must be shortened first. -/
def squeezes : Ctx → Ctx → Bool
  | [], v => v.isEmpty
  | _ :: _, [] => false
  | a :: w, b :: v =>
    a == b && (if w.head? == some a && v.head? != some a
      then squeezes w (b :: v) else squeezes w v)

theorem squeezes_iff : squeezes w v = true ↔ Squeeze w v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons => constructor <;> intro h <;> cases h
  | cons a w ih =>
    cases v with
    | nil => constructor <;> intro h <;> cases h
    | cons b v =>
      simp only [squeezes,Bool.and_eq_true,beq_iff_eq]
      constructor
      · rintro ⟨rfl,h⟩
        split at h
        · exact .share (ih.mp h)
        · exact .keep (ih.mp h)
      · intro p
        cases p with
        | keep h =>
          refine ⟨rfl,?_⟩
          simp [h.head, ih, h]
        | share h =>
          refine ⟨rfl,?_⟩
          by_cases e : v.head? = some a
          · have eq : ∃ u, v = a :: u := by
              cases v with
              | nil => cases e
              | cons b v => exact ⟨v, by rw [show b = a from Option.some.inj e]⟩
            obtain ⟨u,rfl⟩ := eq
            simpa using ih.mpr h.drop
          · simp [h.head,e,ih,h]

private theorem addR (d : Merge x y (a :: v)) (i : Squeeze l x) (j : Squeeze r y) :
    ∃ u t, RMerge u t (a :: v) ∧ Squeeze l u ∧ Squeeze (a :: r) t := by
  cases d with
  | left h => exact ⟨_,_,.both h,i,.keep j⟩
  | right h => exact ⟨_,_,.right h,i,.share j⟩
  | both h => exact ⟨_,_,.both h,i,.share j⟩

private theorem addBoth (d : Merge x y (a :: v)) (i : Squeeze l x) (j : Squeeze r y) :
    ∃ u t, RMerge u t (a :: v) ∧ Squeeze (a :: l) u ∧ Squeeze (a :: r) t := by
  cases d with
  | left h => exact ⟨_,_,.both h,.share i,.keep j⟩
  | right h => exact ⟨_,_,.both h,.keep i,.share j⟩
  | both h => exact ⟨_,_,.both h,.share i,.share j⟩

theorem Merge.squeeze (e : Merge l r w) (p : Squeeze w v) :
    ∃ x y, Merge x y v ∧ Squeeze l x ∧ Squeeze r y := by
  induction p generalizing l r with
  | nil => cases e; exact ⟨_,_,.nil,.nil,.nil⟩
  | keep h ih =>
    cases e with
    | left d => obtain ⟨_,_,t,i,j⟩ := ih d; exact ⟨_,_,.left t,.keep i,j⟩
    | right d => obtain ⟨_,_,t,i,j⟩ := ih d; exact ⟨_,_,.right t,i,.keep j⟩
    | both d => obtain ⟨_,_,t,i,j⟩ := ih d; exact ⟨_,_,.both t,.keep i,.keep j⟩
  | share h ih =>
    cases e with
    | left d =>
      obtain ⟨_,_,t,i,j⟩ := ih d
      obtain ⟨_,_,u,g,k⟩ := addR t.swap j i
      exact ⟨_,_,u.merge.swap,k,g⟩
    | right d =>
      obtain ⟨_,_,t,i,j⟩ := ih d
      obtain ⟨_,_,u,g,k⟩ := addR t i j
      exact ⟨_,_,u.merge,g,k⟩
    | both d =>
      obtain ⟨_,_,t,i,j⟩ := ih d
      obtain ⟨_,_,u,g,k⟩ := addBoth t i j
      exact ⟨_,_,u.merge,g,k⟩

theorem RMerge.squeeze (e : RMerge l r w) (p : Squeeze w v) :
    ∃ x y, RMerge x y v ∧ Squeeze l x ∧ Squeeze r y := by
  cases p with
  | nil => cases e; exact ⟨_,_,.nil,.nil,.nil⟩
  | keep h =>
    cases e with
    | right d => obtain ⟨_,_,t,i,j⟩ := d.squeeze h; exact ⟨_,_,.right t,i,.keep j⟩
    | both d => obtain ⟨_,_,t,i,j⟩ := d.squeeze h; exact ⟨_,_,.both t,.keep i,.keep j⟩
  | share h =>
    cases e with
    | right d => obtain ⟨_,_,t,i,j⟩ := d.squeeze h; exact addR t i j
    | both d => obtain ⟨_,_,t,i,j⟩ := d.squeeze h; exact addBoth t i j

theorem Plain.squeeze (e : Plain f w) (p : Squeeze w v) : Plain f v := by
  induction e generalizing v with
  | emp => cases p; exact .emp
  | leaf => cases p with
    | keep h => cases h; exact .leaf
    | share h => cases h
  | par _ _ d i j =>
    obtain ⟨_,_,u,g,k⟩ := d.squeeze p
    exact .par (i g) (j k) u
  | node _ _ d i j =>
    obtain ⟨_,_,u,g,k⟩ := d.squeeze p
    exact .node (i g) (j k) u

theorem Run.squeeze (e : Run f w) (p : Squeeze w v) : Run f v := by
  induction e generalizing v with
  | emp => cases p; exact .emp
  | leaf => cases p with
    | keep h => cases h; exact .leaf
    | share h => cases h
  | par _ _ d i j =>
    obtain ⟨_,_,u,g,k⟩ := d.squeeze p
    exact .par (i g) (j k) u
  | node c _ _ d i j =>
    obtain ⟨_,_,u,g,k⟩ := d.squeeze p
    exact .node c (i g) (j k) u

/-- The right leaf fixes the next letter. A jump is impossible because
each label occurs at most once on the chain. -/
theorem exactChain (ts : Ctx) (nd : ts.Nodup) (sub : ts ⊆ s) (hw : w ⊆ s)
    (n : w.length ≤ ts.length + 1) :
    ∃ f, F.In s f ∧ Tags ts f ∧ Plain f w ∧ ∀ v, Run f v → Squeeze w v := by
  induction w generalizing ts with
  | nil =>
    exact ⟨.emp,trivial,(by intro _ _ _ h; cases h),.emp,by intro _ h; cases h; exact .nil⟩
  | cons a w ih =>
    obtain ⟨ha,ht⟩ := List.cons_subset.mp hw
    cases w with
    | nil =>
      exact ⟨.leaf a,ha,(by intro _ _ _ h; cases h),.leaf,by intro _ h; cases h; exact .keep .nil⟩
    | cons b w =>
      cases ts with
      | nil => simp at n
      | cons c ts =>
        obtain ⟨nc,nt⟩ := List.nodup_cons.mp nd
        obtain ⟨hc,st⟩ := List.cons_subset.mp sub
        obtain ⟨g,ig,tg,pg,rg⟩ := ih ts nt st ht (by simpa using n)
        refine ⟨.node c g (.leaf a),⟨hc,ig,ha⟩,?_,.node pg .leaf (.right (Merge.empty _)),?_⟩
        · intro d u v e
          cases e with
          | here => exact List.mem_cons_self
          | nl h => exact List.mem_cons_of_mem _ (tg h)
          | nr h => cases h
        · intro v h
          cases h with
          | node u pl pr d =>
            cases u with
            | nl j => exact (nc (tg j)).elim
            | nr j => cases j
            | here =>
              cases pr
              cases d with
              | right h => rw [← h.nilR]; exact .keep (rg _ pl)
              | both h => rw [← h.nilR]; exact .share (rg _ pl)

end Ticket
