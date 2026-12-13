import Ticket.Realize
import Ticket.Sat

/-! Fill both signs in the auxiliary group and the selected sign in
each principal slot. A spare variable is enough for the empty CNF. -/
namespace Ticket.Sat

variable {n k : Nat} {hit : Hit}

def bothSigns (n : Nat) :=
  (List.range n).flatMap (fun i => [(i,false),(i,true)])

theorem signs_iff (i : Nat) (s : Bool) : (i,s) ∈ bothSigns n ↔ i < n := by
  cases s <;> simp [bothSigns]

theorem signs_args (n : Nat) :
    (bothSigns n).map (fun p => Ty.atom (atomS p.1)) = gArgs n := by
  simp [bothSigns,gArgs,List.map_flatMap]

def AuxUse (n k : Nat) (hit : Hit) (x : Nat) :=
  (x = gId n k ∨ ∃ p ∈ bothSigns n,
    SignUses n k hit (y0Id n k) (dId n k) p.1 p.2 x) ∨ x = zId n k

theorem auxiliary (valid : ValidHit n k hit) :
    Supply n k hit (.atom atomD) (zId n k) (AuxUse n k hit) := by
  let S := fun p : Nat × Bool => SignUses n k hit (y0Id n k) (dId n k) p.1 p.2
  have arg (p : Nat × Bool) (i : p ∈ bothSigns n) :
      Supply n k hit (.atom (atomS p.1)) (y0Id n k) (S p) := by
    apply fill_sign valid ((signs_iff p.1 p.2).mp i)
      (y0_mem n k) (ty_y0 n k hit) (Nat.le_refl _)
    intro j h
    exact ⟨d_mem n k j h,ty_d n k hit j h,
      by unfold y0Id dId; omega,by unfold dId oId; omega⟩
  have hd := Supply.var (m := y0Id n k) (g_mem n k) (ty_g n k hit)
    (by unfold gId y0Id; omega)
  unfold gTy at hd
  rw [← signs_args] at hd
  have p := Supply.many (C := S) hd arg (y0_mem n k) (fun _ _ => .inr (.inl rfl))
  have u := p.weaken (t := zId n k) (by unfold y0Id zId; omega) (fun _ h => h)
  exact u.app (Supply.var (z_mem n k) (ty_z n k hit) (Nat.le_refl _)) (z_mem n k) rfl

theorem construct (pos : 0 < n) (valid : ValidHit n k hit) (sat : Satisfiable n k hit) :
    Ticket.Body.Covers (env n k) (ty n k hit) result := by
  obtain ⟨g,m⟩ := sat
  let S := fun i => SignUses n k hit (y1Id n k) (cId n k) i (g i)
  have arg (i : Nat) (b : i ∈ List.range n) :
      Supply n k hit (.atom (atomS i)) (y1Id n k) (S i) := by
    apply fill_sign valid (List.mem_range.mp b) (y1_mem n k) (ty_y1 n k) (Nat.zero_le _)
    intro j h
    exact ⟨c_mem n k j h,ty_c n k hit j h,Nat.zero_le _,by unfold cId oId; omega⟩
  have hd := Supply.var (m := zId n k) (r_mem n k) (ty_r n k hit)
    (by unfold rId zId; omega)
  have f := hd.app (auxiliary valid) (z_mem n k) (.inr rfl)
  have p := f.weaken (t := y1Id n k) (Nat.zero_le _) (fun _ h => h)
  have q := Supply.many (C := S) p arg (y1_mem n k) (fun _ _ => .inr (.inl rfl))
  obtain ⟨w,b,_,c⟩ := q.app (Supply.var (y1_mem n k) (ty_y1 n k) (Nat.le_refl _))
    (y1_mem n k) rfl
  refine ⟨w,b,?_⟩
  intro x e
  apply c
  rcases env_decomp e with rfl|⟨j,h,rfl⟩|rfl|rfl|⟨j,h,rfl⟩|⟨j,h,rfl⟩|⟨i,h,s,rfl⟩|rfl|rfl
  · exact .inr rfl
  · obtain ⟨i,t,l⟩ := m j h
    exact .inl (.inr ⟨i,List.mem_range.mpr t,.inr (.inr ⟨j,l,.inr rfl⟩)⟩)
  · exact .inl (.inl (.inr (.inr rfl)))
  · exact .inl (.inl (.inr (.inl (.inr ⟨(0,false),(signs_iff _ _).mpr pos,.inr (.inl rfl)⟩))))
  · obtain ⟨i,t,l⟩ := m j h
    exact .inl (.inl (.inr (.inl (.inr ⟨(i,g i),(signs_iff _ _).mpr t,
      .inr (.inr ⟨j,l,.inr rfl⟩)⟩))))
  · obtain ⟨i,t,l⟩ := m j h
    exact .inl (.inl (.inr (.inl (.inr ⟨(i,g i),(signs_iff _ _).mpr t,
      .inr (.inr ⟨j,l,.inl rfl⟩)⟩))))
  · exact .inl (.inl (.inr (.inl (.inr ⟨(i,s),(signs_iff _ _).mpr h,.inl rfl⟩))))
  · exact .inl (.inl (.inr (.inl (.inl rfl))))
  · exact .inl (.inl (.inl rfl))

end Ticket.Sat
