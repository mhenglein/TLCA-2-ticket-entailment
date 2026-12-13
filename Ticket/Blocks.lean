import Ticket.Inhabitants

/-! In a fixed finite family of contexts, let each position stand for a
positive block of copies of its type. Reading from a leaf upwards, the
relation "the later context contracts onto the earlier one" is almost full.
Contraction preserves every proof node, not only existence of a proof. -/
namespace Ticket

theorem NF.squeeze {w v : Ctx} {a : Ty} {k : Bool} {n : Nat}
    (p : NF k w a n) (e : Squeeze w v) : NF k v a n := by
  induction p generalizing v with
  | var =>
    cases e with
    | keep h => cases h; exact .var
    | share h => cases h
  | neu _ ih => exact .neu (ih e)
  | lam _ ih => exact .lam (ih (.keep e))
  | app _ _ m ih jh =>
    obtain ⟨_,_,d,i,j⟩ := m.squeeze e
    exact .app (ih i) (jh j) d

namespace Blocks

variable {a : Ty} {v w z : Ctx}

theorem split (p : Squeeze w (a::v)) :
    ∃ n t, w = List.replicate (n+1) a ++ t ∧ Squeeze t v := by
  generalize e : a::v = u at p
  induction p with
  | nil => cases e
  | keep h => cases e; exact ⟨0,_,rfl,h⟩
  | share h ih =>
    obtain ⟨n,t,f,g⟩ := ih e
    cases e
    subst_vars
    exact ⟨n+1,t,by simp only [List.replicate_succ,List.cons_append],g⟩

theorem extend {i j : Nat} (le : i ≤ j) (e : Squeeze w z) :
    Squeeze (List.replicate (j+1) a ++ w) (List.replicate (i+1) a ++ z) := by
  have diag (k : Nat) : Squeeze (List.replicate k a ++ w) (List.replicate k a ++ z) := by
    induction k with
    | zero => exact e
    | succ k ih =>
      simp only [List.replicate_succ,List.cons_append]
      exact .keep ih
  induction le with
  | refl => exact diag _
  | step l ih =>
    simp only [List.replicate_succ,List.cons_append] at ih ⊢
    exact .share ih

theorem afNat : AF (fun m n : Nat => m ≤ n) := by
  intro f
  obtain ⟨i,_,b⟩ := AF.minimum (fun _ => True) f ⟨0,trivial⟩
  exact ⟨i,i+1,Nat.lt_succ_self _,b _ trivial⟩

abbrev Expansion (v : Ctx) := {w : Ctx // Squeeze w v}

theorem fixed (v : Ctx) : AF (fun i j : Expansion v => Squeeze j.val i.val) := by
  induction v with
  | nil =>
    have h (i : Expansion []) : i.val = [] := by
      obtain ⟨_,e⟩ := i; cases e; rfl
    intro f
    exact ⟨0,1,by decide,by simp only [h]; exact .nil⟩
  | cons a v ih =>
    classical
    have e (i : Expansion (a::v)) :
        ∃ n : Nat, ∃ t : Expansion v, i.val = List.replicate (n+1) a ++ t.val := by
      obtain ⟨n,t,r,h⟩ := split i.property
      exact ⟨n,⟨t,h⟩,r⟩
    let k := fun i => Classical.choose (e i)
    let t := fun i => Classical.choose (Classical.choose_spec (e i))
    have eq (i) : i.val = List.replicate (k i+1) a ++ (t i).val :=
      Classical.choose_spec (Classical.choose_spec (e i))
    apply AF.mono _ ((afNat.pull k).inter (ih.pull t))
    intro i j h
    rw [eq i,eq j]
    exact extend h.1 h.2

def Narrow (W : List Ctx) (q : Goal) := ∃ v ∈ W, Squeeze q.ctx v

def Fits (p q : Goal) := tag p = tag q ∧ Squeeze q.ctx p.ctx

theorem pair {W : List Ctx} {s : Ctx} (f : Nat → Goal)
    (b : ∀ i, (f i).ty ∈ s) (h : ∀ i, Narrow W (f i)) :
    ∃ i j, i < j ∧ Fits (f i) (f j) := by
  classical
  let v := fun i => Classical.choose (h i)
  have e (i) : v i ∈ W ∧ Squeeze (f i).ctx (v i) := Classical.choose_spec (h i)
  have tags := AF.equalOn (fun i => tag (f i)) (s.map (true, ·) ++ s.map (false, ·)) (by
    intro i
    unfold tag
    cases (f i).k with
    | true => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,b i,rfl⟩))
    | false => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,b i,rfl⟩)))
  have same := AF.equalOn v W (fun i => (e i).1)
  obtain ⟨g,m,c⟩ := (tags.inter same).homogeneous id
  have t (i) : Squeeze (f (g i)).ctx (v (g 0)) := by
    cases i with
    | zero => exact (e _).2
    | succ i =>
      rw [show v (g 0) = v (g (i+1)) from (c 0 (i+1) (Nat.succ_pos _)).2]
      exact (e _).2
  obtain ⟨i,j,l,u⟩ := fixed (v (g 0)) (fun i => ⟨_,t i⟩)
  exact ⟨g i,g j,m.strictMono _ _ l,(c i j l).1,u⟩

end Blocks
end Ticket
