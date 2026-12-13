import Ticket.Rules
import Ticket.Tree
import Ticket.DecideForest

namespace Ticket

abbrev History := List Goal

def tag (q : Goal) := (q.k, q.ty)
def forbidden (h : History) (q : Goal) : List Ctx :=
  (h.filter fun p => tag p == tag q).map Goal.ctx

theorem forbidden_iff {w h q} :
    w ∈ forbidden h q ↔ ∃ p ∈ h, tag p = tag q ∧ p.ctx = w := by
  simp [forbidden,and_assoc]

def Allowed (s : Ctx) (h : History) (q : Goal) : Prop :=
  q.ty ∈ s ∧ Solution s q.ctx (forbidden h q)

instance allowedDec (s : Ctx) (h : History) (q : Goal) : Decidable (Allowed s h q) :=
  letI := feasible s q.ctx (forbidden h q)
  inferInstanceAs (Decidable (q.ty ∈ s ∧ Solution s q.ctx (forbidden h q)))

def Next (s : Ctx) (t h : History) : Prop := ∃ q, t = q :: h ∧ Allowed s h q

variable {s : Ctx} {q : Goal} {h : History}

theorem noPath (v : Nat → History) (u : Nat → Goal)
    (steps : ∀ i, v (i+1) = u i :: v i)
    (legal : ∀ i, Allowed s (v i) (u i)) : False := by
  classical
  have earlier (i j : Nat) (lt : i < j) : u i ∈ v j := by
    induction lt with
    | refl => rw [steps]; exact List.mem_cons_self
    | step _ ih => rw [steps]; exact List.mem_cons_of_mem _ ih
  let f := fun i => Classical.choose (legal i).2
  have info (i) : F.In s (f i) ∧ Plain (f i) (u i).ctx ∧
      ∀ w ∈ forbidden (v i) (u i), ¬ Run (f i) w :=
    Classical.choose_spec (legal i).2
  let g := fun i => (⟨f i,(info i).1⟩ : {t // F.In s t})
  have labels := AF.equalOn (fun i => tag (u i)) (s.map (true, ·) ++ s.map (false, ·)) (by
    intro i
    unfold tag
    cases e : (u i).k with
    | true => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,(legal i).1,rfl⟩))
    | false => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,(legal i).1,rfl⟩)))
  obtain ⟨i,j,lt,e,p⟩ := (labels.inter ((afForest s).pull g)) id
  exact (info j).2.2 (u i).ctx
    (forbidden_iff.mpr ⟨u i,earlier i j lt,e,rfl⟩) (p (info i).2.1)

/-- All extensions passing the separation test are well founded, even
without checking that consecutive goals match a proof rule. -/
theorem termination (s : Ctx) : WellFounded (Next s) := by
  classical
  apply WellFounded.intro
  intro h
  apply Classical.byContradiction
  intro bad
  let B := {v : History // ¬ Acc (Next s) v}
  have step (x : B) : ∃ q, Allowed s x.val q ∧ ¬ Acc (Next s) (q :: x.val) := by
    apply Classical.byContradiction
    intro hn
    apply x.property
    apply Acc.intro
    rintro _ ⟨q,rfl,u⟩
    exact Classical.byContradiction (fun a => hn ⟨_,u,a⟩)
  let advance := fun x : B => (⟨Classical.choose (step x) :: x.val,
    (Classical.choose_spec (step x)).2⟩ : B)
  let seq : Nat → B := Nat.rec (motive := fun _ => B) ⟨h,bad⟩ (fun _ x => advance x)
  exact noPath (fun i => (seq i).val) (fun i => Classical.choose (step (seq i)))
    (fun _ => rfl) (fun i => (Classical.choose_spec (step (seq i))).1)

end Ticket
