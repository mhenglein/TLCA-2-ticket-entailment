import Ticket.Small

/-! Polynomial height bound for minimum proofs, and also for maximum
proofs when sizes are bounded. The potential records the context after
any outer abstractions still possible at this goal. -/
namespace Ticket.Boundary

variable {α : Type}

def Shape.height : Shape α → Nat
  | .var _ => 1
  | .neu _ t | .lam _ _ t => t.height + 1
  | .app _ _ t u => max t.height u.height + 1

theorem Shape.height_le (t : Shape α) : t.height ≤ t.nodes := by
  induction t <;> simp only [height,nodes] <;> omega

theorem Shape.nodes_lt (t : Shape α) : t.nodes < 2 ^ t.height := by
  induction t with
  | var => exact Nat.lt_succ_self 1
  | neu _ _ ih | lam _ _ _ ih => rw [height,nodes,Nat.pow_succ]; omega
  | app _ _ t u ih jh =>
    have i := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left t.height u.height)
    have j := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right t.height u.height)
    rw [height,nodes,Nat.pow_succ]
    omega

def potential (q : Goal) : Ctx := (if q.k then [] else binders q.ty) ++ q.ctx

abbrev Color := Bool × Ty × Nat
def color (q : Goal) : Color := (q.k,q.ty,(potential q).length)

def colors (a : Ty) : List Color :=
  (List.range ((binders a).length+1)).flatMap fun i =>
    a.subs.flatMap fun b => [(true,b,i),(false,b,i)]

def heightLimit (a : Ty) := ((binders a).length+1) * (a.subs.length * 2)

theorem colors_length (a : Ty) : (colors a).length = heightLimit a := by
  unfold colors heightLimit
  rw [flat_length _ _ (a.subs.length * 2) (fun _ => flat_length _ _ 2 (fun _ => rfl)),
    List.length_range]

variable {q p : Goal} {n m : Nat} {hi : Bool} {cs : List Color}

theorem same_goal (i : (potential p).Sublist (potential q)) (h : color p = color q) : p = q := by
  obtain ⟨k,z,a⟩ := p
  obtain ⟨j,w,b⟩ := q
  simp only [color,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,e⟩ := h
  have g : z = w := List.append_cancel_left (i.eq_of_length e)
  rw [g]

/-- True selects a maximum, false selects a minimum. -/
def Extreme (hi : Bool) (q : Goal) (n : Nat) : Prop :=
  ∀ m, q.proof m → if hi then m ≤ n else n ≤ m

theorem Extreme.child (h : Extreme hi q n) (cost : Nat) (eq : n = m + cost)
    (lift : ∀ i, p.proof i → q.proof (i+cost)) : Extreme hi p m := by
  intro j u
  have v := h _ (lift j u)
  cases hi <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega

/-- Colors available to smaller extremal subderivations, including the root. -/
def Available (root : Ty) (hi : Bool) (q : Goal) (n : Nat) (cs : List Color) : Prop :=
  ∀ p m, p.ty ∈ root.subs →
    (potential p).Sublist (potential q) → m ≤ n →
    p.proof m → Extreme hi p m → color p ∈ cs

end Ticket.Boundary

namespace Ticket.Boundary
variable {α : Type} {o : Ty → α} {t : Shape α} {root a b : Ty} {l r z : Ctx}
  {k hi : Bool} {cs : List Color} {q p : Goal} {n m : Nat}

theorem Available.drop (h : Available root hi q n cs)
    (sub : (potential p).Sublist (potential q)) (lt : m < n)
    (pr : q.proof n) (ex : Extreme hi q n) :
    Available root hi p m (cs.erase (color q)) := by
  intro s j i u le ps es
  have v := u.trans sub
  have ne : color s ≠ color q := by
    intro d
    have e := same_goal v d
    subst s
    have f := es n pr
    have g := ex j ps
    cases hi <;> simp only [Bool.false_eq_true,if_false,if_true] at f g <;> omega
  exact (List.mem_erase_of_ne ne).mpr (h s j i v (by omega) ps es)

theorem small_app_potential (sm : Small root ⟨true,z,b⟩) (low : root.order ≤ 2)
    (p : NF true l (a ⟶ b) n) (e : RMerge l r z) :
    (potential ⟨false,r,a⟩).Sublist z := by
  obtain ⟨x,i,j⟩ := p.head rfl
  have ord := Nat.le_trans (spine_order j) (binder_low low ((e.merge.subL.trans sm.context).subset i))
  rw [Ty.order] at ord
  cases a with
  | atom => exact e.merge.subR
  | arr => rw [Ty.order] at ord; omega

/-- At a minimum, the given subtree already has least cost. In the
bounded case we charge any subtree the greatest cost attainable there.
This second convention bounds even tall, non-maximal trees. -/
structure Charge (hi : Bool) (q : Goal) (actual weight : Nat) : Prop where
  proof : q.proof weight
  ex : Extreme hi q weight
  tight : hi = false → weight = actual

theorem greatest (h : q.proof n) (bd : ∀ i, q.proof i → i ≤ m) :
    ∃ j, q.proof j ∧ Extreme true q j := by
  obtain ⟨j,p,e⟩ := AF.minimum q.proof (fun i => m - i) ⟨n,h⟩
  refine ⟨j,p,fun i g => ?_⟩
  have u : m-j ≤ m-i := e i g
  have v := bd i g
  change i ≤ j
  omega

theorem Charge.child {w : Nat} (h : Charge hi q n w) (hp : p.proof m)
    (cost : Nat) (pos : 0 < cost) (eq : n = m + cost)
    (lift : ∀ i, p.proof i → q.proof (i+cost)) :
    ∃ j, Charge hi p m j ∧ j < w := by
  cases hi with
  | false =>
    have a := h.tight rfl
    exact ⟨m,⟨hp,h.ex.child cost (a.trans eq) lift,fun _ => rfl⟩,by omega⟩
  | true =>
    have bd (i) (g : p.proof i) : i + cost ≤ w := h.ex _ (lift i g)
    obtain ⟨j,u,v⟩ := greatest (m := w) hp (fun i g => Nat.le_trans (Nat.le_add_right i _) (bd i g))
    exact ⟨j,⟨u,v,by simp⟩,by have := bd _ u; omega⟩

theorem height_aux {w : Nat} (low : root.order ≤ 2) (h : Builds o t k z a)
    (sm : Small root ⟨k,z,a⟩) (c : Charge hi ⟨k,z,a⟩ t.nodes w)
    (av : Available root hi ⟨k,z,a⟩ w cs) : t.height ≤ cs.length := by
  induction h generalizing cs w with
  | var =>
    exact List.length_pos_of_mem (av _ _ sm.1 (.refl _) (Nat.le_refl _) c.proof c.ex)
  | @neu z a t p ih =>
    have i := av _ _ sm.1 (.refl _) (Nat.le_refl _) c.proof c.ex
    obtain ⟨j,u,lt⟩ := c.child (p := ⟨true,z,a⟩) p.normal 1 (by decide) rfl
      (fun _ h => NF.neu h)
    have d := ih sm.neu u (av.drop (List.sublist_append_right _ _) lt c.proof c.ex)
    rw [List.length_erase_of_mem i] at d
    have pos := List.length_pos_of_mem i
    rw [Shape.height]
    omega
  | @lam z a b t p ih =>
    have i := av _ _ sm.1 (.refl _) (Nat.le_refl _) c.proof c.ex
    obtain ⟨j,u,lt⟩ := c.child (p := ⟨false,a::z,b⟩) p.normal 1 (by decide) rfl
      (fun _ h => NF.lam h)
    have eq : potential ⟨false,a::z,b⟩ = potential ⟨false,z,a ⟶ b⟩ := by
      simp [potential,binders,List.append_assoc]
    have d := ih sm.lam u (av.drop (by rw [eq]; exact .refl _) lt c.proof c.ex)
    rw [List.length_erase_of_mem i] at d
    have pos := List.length_pos_of_mem i
    rw [Shape.height]
    omega
  | @app a b l r z t u p g e ih jh =>
    have i := av _ _ sm.1 (.refl _) (Nat.le_refl _) c.proof c.ex
    obtain ⟨sl,sr⟩ := sm.app low p.normal e
    obtain ⟨_,el,lt⟩ := c.child (p := ⟨true,l,a ⟶ b⟩) p.normal (u.nodes+1)
      (by omega) (by rw [Shape.nodes,Nat.add_assoc]) (by
        intro m f
        rw [← Nat.add_assoc]
        exact NF.app f g.normal e)
    obtain ⟨_,er,rt⟩ := c.child (p := ⟨false,r,a⟩) g.normal (t.nodes+1)
      (by omega) (by rw [Shape.nodes]; omega) (by
        intro m f
        rw [← Nat.add_assoc,Nat.add_comm m]
        exact NF.app p.normal f e)
    have dl := ih sl el (av.drop e.merge.subL lt c.proof c.ex)
    have dr := jh sr er (av.drop (small_app_potential sm low p.normal e) rt c.proof c.ex)
    rw [List.length_erase_of_mem i] at dl dr
    have pos := List.length_pos_of_mem i
    rw [Shape.height]
    omega

theorem height_small (low : root.order ≤ 2) (sm : Small root ⟨k,z,a⟩)
    (h : Builds o t k z a) (c : Charge hi ⟨k,z,a⟩ t.nodes n) :
    t.height ≤ heightLimit root := by
  rw [← colors_length]
  apply height_aux low h sm c
  intro p m i sub _ _ _
  have u : (potential p).length ≤ (binders root).length :=
    Nat.le_trans sub.length_le sm.2.length_le
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le u),
    List.mem_flatMap.mpr ⟨_,i,?_⟩⟩
  unfold color
  cases p.k <;> simp

theorem extreme_height (low : root.order ≤ 2) (h : Language o root t)
    (e : Extreme hi (goalOf root) t.nodes) : t.height ≤ heightLimit root :=
  height_small low (small_root root) h ⟨Builds.normal h,e,fun _ => rfl⟩

theorem bounded_height (low : root.order ≤ 2)
    (bd : ∀ i, NF false [] root i → i ≤ m) (h : Language o root t) :
    t.height ≤ heightLimit root := by
  obtain ⟨j,p,u⟩ := greatest (q := goalOf root) (Builds.normal h) bd
  exact height_small low (small_root root) h (hi := true) ⟨p,u,by simp⟩

theorem extreme_nodes (low : root.order ≤ 2) (p : NF false [] root n)
    (e : Extreme hi (goalOf root) n) : n < 2 ^ heightLimit root := by
  obtain ⟨t,h,rfl⟩ := from_normal id p
  exact Nat.lt_of_lt_of_le t.nodes_lt
    (Nat.pow_le_pow_right (by decide) (extreme_height low h e))

end Ticket.Boundary
