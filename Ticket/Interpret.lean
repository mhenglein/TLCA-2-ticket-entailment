import Ticket.Realize
import Ticket.Sat

/-! A compositional proof of the hard direction. Interpret an atom as a
condition on occurrences of the newer clause positions. At an arrow require
preservation of the condition on every admissible application. -/
namespace Ticket.Sat.Interpret
open Ticket.Body

def Tracks (n k : Nat) (w : List Nat) (P : Nat → Prop) :=
  ∀ j, j < k → cId n k j ∈ w → P j

def Meaning (n k : Nat) (h : Hit) (p : Nat) (w : List Nat) : Prop :=
  if p = atomR then ∃ g : Nat → Bool, Tracks n k w (fun j => ∃ i, i < n ∧ j ∈ h i (g i))
  else if p = atomD ∨ p = atomY then Tracks n k w (fun _ => False)
  else if p = atomZ then w = [zId n k]
  else if p < 4+n then ∃ s, Tracks n k w (fun j => j ∈ h (p-4) s)
  else Tracks n k w (fun j => j = if p < 4+n+k then p-(4+n) else p-(4+n+k))

def Sem (n k : Nat) (h : Hit) : Ty → List Nat → Prop
  | .atom p, w => Meaning n k h p w
  | .arr a b, w => ∀ v, Sem n k h a v → Fits (env n k) w v → Sem n k h b (w ++ v)

variable {n k : Nat} {h : Hit} {w v : List Nat} {i j : Nat} {P : Nat → Prop}

theorem sign (b : i < n) : Sem n k h (.atom (atomS i)) w ↔
    ∃ s, Tracks n k w (fun j => j ∈ h i s) := by
  simp [Sem,Meaning,atomS,atomR,atomD,atomY,atomZ,b]
  rw [if_neg (by omega),if_neg (by omega)]

theorem clause (b : j < k) : Sem n k h (.atom (atomC n j)) w ↔
    Tracks n k w (fun l => l = j) := by
  have a : ¬ 4+n+j < 4+n := by omega
  simp [Sem,Meaning,atomC,atomR,atomD,atomY,atomZ,a,b]
  rw [if_neg (by omega),if_neg (by omega)]

theorem link : Sem n k h (.atom (atomL n k j)) w ↔ Tracks n k w (fun l => l = j) := by
  have a : ¬ 4+n+k+j < 4+n := by omega
  simp [Sem,Meaning,atomL,atomR,atomD,atomY,atomZ,a,show ¬4+n+k+j < 4+n+k by omega]
  rw [if_neg (by omega),if_neg (by omega)]

theorem Tracks.add (s : Tracks n k w P) (t : Tracks n k v P) : Tracks n k (w ++ v) P :=
  fun j b m => (List.mem_append.mp m).elim (s j b) (t j b)

theorem Tracks.skip (s : Tracks n k w P) (t : Tracks n k v (fun _ => False)) :
    Tracks n k (w ++ v) P := s.add (fun j b m => (t j b m).elim)

theorem clean {x : Nat} (l : x = 0 ∨ k < x) : Tracks n k [x] P := by
  intro j b a
  simp only [List.mem_singleton,cId] at a
  omega

theorem g_sem (xs : List Ty) (w : List Nat) :
    Sem n k h (arrowList xs (.atom atomZ ⟶ .atom atomD)) w := by
  induction xs generalizing w with
  | cons a xs ih =>
    change Sem _ _ _ (a ⟶ arrowList xs _) w
    rw [Sem]
    exact fun v _ _ => ih _
  | nil =>
    change Sem _ _ _ (.atom atomZ ⟶ .atom atomD) w
    rw [Sem]
    intro v t u
    change v = [zId n k] at t
    subst v
    change Tracks n k (w ++ [zId n k]) (fun _ => False)
    refine Tracks.add ?_ (clean (.inr (by unfold zId; omega)))
    intro j b i
    obtain ⟨y,m,l⟩ := u _ i
    obtain rfl := List.mem_singleton.mp m
    rw [env_index (z_mem n k),env_index (c_mem n k j b)] at l
    unfold cId zId at l
    omega

theorem f_sem (b : i < n) (s : Bool) (xs : List Nat) (sub : xs ⊆ h i s)
    (t : Tracks n k w (fun j => j ∈ h i s)) :
    Sem n k h (arrowList (xs.map (fun j => .atom (atomL n k j)))
      (.atom atomY ⟶ .atom (atomS i))) w := by
  induction xs generalizing w with
  | nil =>
    change Sem _ _ _ (.atom atomY ⟶ .atom (atomS i)) w
    rw [Sem]
    intro v u _
    exact (sign b).mpr ⟨s,t.skip u⟩
  | cons j xs ih =>
    simp only [List.map_cons,arrowList,List.foldr_cons,Sem]
    intro v u _
    apply ih (fun _ m => sub (.tail _ m))
    apply t.add
    intro l k' m
    rw [(link.mp u) l k' m]
    exact sub (.head _)

theorem r_sem (xs : List Nat) (b : ∀ i ∈ xs, i < n) (d : xs.Nodup) (g : Nat → Bool)
    (t : Tracks n k w (fun j => ∃ i, i < n ∧ i ∉ xs ∧ j ∈ h i (g i))) :
    Sem n k h (arrowList (xs.map (fun i => .atom (atomS i)))
      (.atom atomY ⟶ .atom atomR)) w := by
  induction xs generalizing w g with
  | nil =>
    change Sem _ _ _ (.atom atomY ⟶ .atom atomR) w
    rw [Sem]
    intro v u _
    refine ⟨g,?_⟩
    intro j hj m
    obtain ⟨i,hi,_,l⟩ := t.skip u j hj m
    exact ⟨i,hi,l⟩
  | cons i xs ih =>
    simp only [List.map_cons,arrowList,List.foldr_cons,Sem]
    intro v u _
    have bi := b i (.head _)
    obtain ⟨s,l⟩ := (sign bi).mp u
    obtain ⟨ne,dd⟩ := List.nodup_cons.mp d
    apply ih (fun j a => b j (.tail _ a)) dd (fun j => if j = i then s else g j)
    apply Tracks.add
    · intro j hj m
      obtain ⟨r,br,er,a⟩ := t j hj m
      simp only [List.mem_cons,not_or] at er
      exact ⟨r,br,er.2,by simpa only [if_neg er.1] using a⟩
    · exact fun j hj m => ⟨i,bi,ne,by simpa using l j hj m⟩

theorem variables {x : Nat} (i : x ∈ env n k) : Sem n k h (ty n k h x) [x] := by
  rcases env_decomp i with rfl|⟨j,b,rfl⟩|rfl|rfl|⟨j,b,rfl⟩|⟨j,b,rfl⟩|⟨l,b,s,rfl⟩|rfl|rfl
  · rw [ty_y1]
    change Tracks n k [y1Id n k] (fun _ => False)
    exact clean (.inl rfl)
  · rw [ty_c n k h j b,clause b]
    intro t _ e
    simpa [cId] using e
  · rw [ty_z]
    exact rfl
  · rw [ty_y0]
    change Tracks n k [y0Id n k] (fun _ => False)
    exact clean (.inr (by unfold y0Id; omega))
  · rw [ty_d n k h j b,clause b]
    exact clean (.inr (by unfold dId; omega))
  · rw [ty_o n k h j b,oTy,Sem]
    intro v u _
    rw [Sem]
    intro t z _
    rw [link]
    exact ((clean (.inr (by unfold oId; omega))).add ((clause b).mp u)).skip z
  · rw [ty_f n k h l b s]
    exact f_sem b s _ (List.Subset.refl _) (clean (.inr (by unfold fId; omega)))
  · rw [ty_g]
    exact g_sem _ _
  · rw [ty_r,rTy,Sem]
    intro v t _
    apply r_sem _ (fun _ a => List.mem_range.mp a) List.nodup_range (fun _ => false)
    exact (clean (.inr (by unfold rId; omega))).skip t

theorem evaluate {a : Ty} (p : Use (env n k) (ty n k h) a w) : Sem n k h a w := by
  induction p with
  | var i => exact variables i
  | app _ _ e ih jh =>
    rw [Sem] at ih
    exact ih _ jh e

theorem extract (p : Covers (env n k) (ty n k h) result) : Satisfiable n k h := by
  obtain ⟨w,u,c⟩ := p
  have s := evaluate u
  change ∃ g : Nat → Bool, Tracks n k w (fun j => ∃ i, i < n ∧ j ∈ h i (g i)) at s
  obtain ⟨g,v⟩ := s
  exact ⟨g,fun j b => v _ b (c (c_mem n k j b))⟩

end Ticket.Sat.Interpret
