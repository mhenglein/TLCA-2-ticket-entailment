import Ticket.BinderTest

/-! The history of an extremal proof, read from a leaf to the root.
The extra label is the index of the allowed ambient stack. -/
namespace Ticket.Boundary

theorem Builds.squeeze {t : Shape Ty} {k : Bool} {z w : Ctx} {a : Ty}
    (p : Builds id t k z a) (e : Squeeze z w) : Builds id t k w a := by
  induction p generalizing w with
  | var =>
    cases e with
    | keep h => cases h; exact .var
    | share h => cases h
  | neu _ ih => exact .neu (ih e)
  | lam _ ih => exact .lam (ih (.keep e))
  | app _ _ m ih jh =>
    obtain ⟨_,_,d,i,j⟩ := m.squeeze e
    exact .app (ih i) (jh j) d

end Ticket.Boundary
namespace Ticket.Blocks
open Boundary
variable {W : List Ctx} {a b : Ty} {k : Bool} {s v w z : Ctx} {t : Shape Ty} {m n : Nat}

theorem merge_length {l r : Ctx} (e : Merge l r z) :
    z.length ≤ l.length + r.length := by
  induction e <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem ctx_size (p : Builds id t k z a) : z.length ≤ t.nodes := by
  induction p with
  | var => exact Nat.le_refl _
  | app _ _ e ih jh => have := merge_length e.merge; rw [Shape.nodes]; omega
  | neu _ ih => rw [Shape.nodes]; omega
  | lam _ ih => rw [Shape.nodes]; rw [List.length_cons] at ih; omega

def code (W : List Ctx) (a : Ty) (v : Ctx) := a ⟶ .atom (W.idxOf v)
def alphabet (s : Ctx) (W : List Ctx) := s ++ s.flatMap (fun a => W.map (code W a))

theorem code_eq {u : Ctx} (j : v ∈ W) (l : u ∈ W)
    (e : code W a v = code W b u) : a = b ∧ v = u := by
  have d := Ty.arr.inj e
  have i := List.idxOf_lt_length_of_mem j
  have k := List.idxOf_lt_length_of_mem l
  have p := congrArg (fun n => W[n]?) (Ty.atom.inj d.2)
  exact ⟨d.1,by simpa only [List.getElem?_eq_getElem i,List.getElem?_eq_getElem k,
    List.getElem_idxOf,Option.some.injEq] using p⟩

def MaxAt (W : List Ctx) (v : Ctx) (k : Bool) (z : Ctx) (a : Ty) (n : Nat) :=
  ∀ t, Builds id t k z a → v ∈ stacks W t → t.nodes ≤ n

def Ceiling (W : List Ctx) (q : Goal) (n : Nat) :=
  ∀ a v, q.ty = code W a v → MaxAt W v q.k q.ctx a n

def Chain (s : Ctx) (W : List Ctx) (m : Nat) :=
  ∃ h : History,
    cap (alphabet s W) (W.flatMap sublists) h ≤ cap (alphabet s W) (W.flatMap sublists) [] ∧
    m < 2 ^ h.length ∧ ∀ q ∈ h, Ceiling W q m

theorem empty_chain (s : Ctx) (W : List Ctx) : Chain s W 0 :=
  ⟨[],Nat.le_refl _,by decide,by simp⟩

theorem narrow {q : Goal} (e : q.ctx.Sublist w) (d : Squeeze w v) (i : v ∈ W) :
    Narrow (W.flatMap sublists) q := by
  obtain ⟨x,y,r,_,u⟩ := (Merge.absorb e).squeeze d
  exact ⟨y,List.mem_flatMap.mpr ⟨v,i,mem_sublists.mpr r.subR⟩,u⟩

theorem extend_chain (p : Builds id t k z a) (f : v ∈ stacks W t)
    (sub : z.Sublist w) (d : Squeeze w v) (ok : (Goal.mk k z a).ok s)
    (big : MaxAt W v k z a t.nodes)
    (l : m < t.nodes) (u : t.nodes ≤ 2*m+1) (i : Chain s W m) :
    Chain s W t.nodes := by
  obtain ⟨h,r,b,g⟩ := i
  have n : t.nodes < 2 ^ (h.length+1) := by rw [Nat.pow_succ]; omega
  let q := Goal.mk k z (code W a v)
  have j : v ∈ W := (stacks_sub _ _).subset f
  have o : q.ok (alphabet s W) := by
    refine ⟨List.Subset.trans ok.1 (List.subset_append_left _ _),?_⟩
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨a,ok.2,List.mem_map.mpr ⟨v,j,rfl⟩⟩))
  have ne : ∀ y ∈ h, ¬ Fits y q := by
    rintro y e ⟨eq,sq⟩
    have ek : y.k = k := congrArg Prod.fst eq
    have ea : y.ty = code W a v := congrArg Prod.snd eq
    have c := g y e a v ea
    rw [ek] at c
    exact Nat.not_lt_of_ge (c t (p.squeeze sq) f) l
  have hq := eligible o (h := h) (Nat.le_trans (ctx_size p) (Nat.le_of_lt n))
    (narrow sub d j) ne
  refine ⟨q::h,Nat.le_trans (cap_mono hq) r,n,?_⟩
  intro y e b x eq u r w
  rcases List.mem_cons.mp e with rfl|e
  · obtain ⟨rfl,rfl⟩ := code_eq j ((stacks_sub _ _).subset w) eq
    exact big u r w
  · exact Nat.le_trans (g y e b x eq u r w) (Nat.le_of_lt l)

end Ticket.Blocks
