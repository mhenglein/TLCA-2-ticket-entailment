import Ticket.SatDefs

/-! Build a body from an assignment. A supply records a lower bound
on the indices of occurrences and a set of positions certainly used. -/
namespace Ticket.Sat
open Ticket.Body

def Supply (n k : Nat) (hit : Hit) (a : Ty) (m : Nat) (A : Nat → Prop) :=
  ∃ w, Use (env n k) (ty n k hit) a w ∧
    (∀ x ∈ w, m ≤ (env n k).idxOf x) ∧ ∀ x, A x → x ∈ w

variable {n k m t : Nat} {hit : Hit} {a b : Ty} {A B : Nat → Prop}

theorem env_index {x : Nat} (i : x ∈ env n k) : (env n k).idxOf x = x := by
  have l := List.idxOf_lt_length_of_mem i
  simpa only [env,List.getElem_range] using List.getElem_idxOf l

theorem Supply.var {x : Nat} (i : x ∈ env n k) (e : ty n k hit x = a) (l : m ≤ x) :
    Supply n k hit a m (fun y => y = x) := by
  subst a
  refine ⟨[x],.var i,?_,by simp⟩
  intro y j
  obtain rfl := List.mem_singleton.mp j
  rwa [env_index i]

theorem Supply.weaken (s : Supply n k hit a m A) (l : t ≤ m) (i : ∀ x, B x → A x) :
    Supply n k hit a t B := by
  obtain ⟨w,h,j,c⟩ := s
  exact ⟨w,h,fun x b => Nat.le_trans l (j x b),fun x b => c x (i x b)⟩

theorem Supply.app (f : Supply n k hit (a ⟶ b) m A) (g : Supply n k hit a m B)
    (e : m ∈ env n k) (u : B m) :
    Supply n k hit b m (fun x => A x ∨ B x) := by
  obtain ⟨l,p,i,c⟩ := f
  obtain ⟨r,q,j,d⟩ := g
  refine ⟨l ++ r,.app p q ?_,?_,fun x b => List.mem_append.mpr (b.imp (c x) (d x))⟩
  · exact fun x b => ⟨m,d _ u,by rw [env_index e]; exact i x b⟩
  · exact fun x b => (List.mem_append.mp b).elim (i x) (j x)

theorem Supply.many {I : Type} {xs : List I} {arg : I → Ty} {C : I → Nat → Prop}
    (f : Supply n k hit (arrowList (xs.map arg) b) m A)
    (g : ∀ i ∈ xs, Supply n k hit (arg i) m (C i))
    (e : m ∈ env n k) (u : ∀ i ∈ xs, C i m) :
    Supply n k hit b m (fun x => A x ∨ ∃ i ∈ xs, C i x) := by
  induction xs generalizing A with
  | nil => simpa [arrowList] using f
  | cons i xs ih =>
    have p := Supply.app (a := arg i) (b := arrowList (xs.map arg) b) f
      (g i (.head _)) e (u i (.head _))
    have q := ih p (fun j h => g j (.tail _ h)) (fun j h => u j (.tail _ h))
    apply q.weaken (Nat.le_refl _)
    rintro x (h|⟨j,v,h⟩)
    · exact .inl (.inl h)
    · rcases List.mem_cons.mp v with rfl|v
      · exact .inl (.inr h)
      · exact .inr ⟨j,v,h⟩

def SignUses (n k : Nat) (hit : Hit) (y : Nat) (c : Nat → Nat) (i : Nat) (s : Bool)
    (x : Nat) :=
  x = fId n k i s ∨ x = y ∨ ∃ j ∈ hit i s, x = oId n k j ∨ x = c j

theorem fill_sign {i y : Nat} {s : Bool} {c : Nat → Nat}
    (valid : ValidHit n k hit) (hi : i < n)
    (ym : y ∈ env n k) (yt : ty n k hit y = .atom atomY) (yl : y ≤ k + 2)
    (ct : ∀ j, j < k → c j ∈ env n k ∧ ty n k hit (c j) = .atom (atomC n j) ∧
      y ≤ c j ∧ c j ≤ oId n k j) :
    Supply n k hit (.atom (atomS i)) y (SignUses n k hit y c i s) := by
  let L j x := x = oId n k j ∨ x = c j ∨ x = y
  have item (j : Nat) (m : j ∈ hit i s) :
      Supply n k hit (.atom (atomL n k j)) y (L j) := by
    have h := valid i hi s j m
    obtain ⟨cm,cj,yc,co⟩ := ct j h
    have t := Supply.var (m := c j) (o_mem n k j h) (ty_o n k hit j h) co
    have p := t.app (Supply.var cm cj (Nat.le_refl _)) cm rfl
    have u := p.weaken yc (fun _ z => z)
    have v := u.app (Supply.var ym yt (Nat.le_refl _)) ym rfl
    exact v.weaken (Nat.le_refl _) (fun _ b => or_assoc.mpr b)
  have hd := Supply.var (m := y) (f_mem n k i hi s) (ty_f n k hit i hi s)
    (by unfold fId; omega)
  have p := Supply.many (xs := hit i s) (arg := fun j => .atom (atomL n k j))
    (C := L) (b := .atom atomY ⟶ .atom (atomS i)) hd item ym (fun _ _ => .inr (.inr rfl))
  apply (p.app (Supply.var ym yt (Nat.le_refl _)) ym rfl).weaken (Nat.le_refl _)
  rintro x (h|h|⟨j,b,h⟩)
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr ⟨j,b,h.imp_right Or.inl⟩)

end Ticket.Sat
