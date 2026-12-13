import Ticket.Steps

/-! A finite-state restriction on normal proof trees. Transitions see
the rule, its types and child states. They do not inspect context lists
or how the proof assigns positions to the two branches. -/
namespace Ticket

structure Monitor (d : Nat) where
  var : Ty → Fin d
  app : Ty → Ty → Fin d → Fin d → Fin d
  neu : Ty → Fin d → Fin d
  lam : Ty → Ty → Fin d → Fin d
  final : Fin d → Bool

namespace Monitor
variable {d : Nat}

/-- The specification adds exactly one state to each ordinary rule. -/
inductive Deriv (M : Monitor d) : Bool → Ctx → Ty → Fin d → Nat → Prop where
  | var {a} : Deriv M true [a] a (M.var a) 1
  | app {a b l r z i j n m} : Deriv M true l (a ⟶ b) i n → Deriv M false r a j m →
      RMerge l r z → Deriv M true z b (M.app a b i j) (n+m+1)
  | neu {z a i n} : Deriv M true z a i n → Deriv M false z a (M.neu a i) (n+1)
  | lam {z a b i n} : Deriv M false (a :: z) b i n →
      Deriv M false z (a ⟶ b) (M.lam a b i) (n+1)

variable {M : Monitor d} {k : Bool} {s z : Ctx} {a b : Ty} {i j : Fin d} {n m : Nat}

theorem Deriv.forget (p : M.Deriv k z a i n) : NF k z a n := by
  induction p with
  | var => exact .var
  | neu _ ih => exact .neu ih
  | lam _ ih => exact .lam ih
  | app _ _ e f g => exact .app f g e

theorem annotate (M : Monitor d) (p : NF k z a n) : ∃ i, M.Deriv k z a i n := by
  induction p with
  | var => exact ⟨_,.var⟩
  | neu _ ih => obtain ⟨_,t⟩ := ih; exact ⟨_,.neu t⟩
  | lam _ ih => obtain ⟨_,t⟩ := ih; exact ⟨_,.lam t⟩
  | app _ _ e f g =>
    obtain ⟨_,t⟩ := f
    obtain ⟨_,u⟩ := g
    exact ⟨_,.app t u e⟩

/-- Reuse the existing alphabet of labels. Marked goals use only codes.
Actual hypotheses keep their ordinary types, even if a type happens to
equal a code. No step decodes a leaf or treats a node as a leaf. -/
def code (a : Ty) (i : Fin d) : Ty := a ⟶ .atom i.val

theorem code_inj (e : code a i = code b j) : a = b ∧ i = j := by
  simp only [code,Ty.arr.injEq,Ty.atom.injEq] at e
  exact ⟨e.1,Fin.ext e.2⟩

def mark (q : Goal) (i : Fin d) : Goal := ⟨q.k,q.ctx,code q.ty i⟩

theorem mark_inj {p q : Goal} (e : mark p i = mark q j) : p = q ∧ i = j := by
  obtain ⟨k,z,a⟩ := p
  obtain ⟨l,w,b⟩ := q
  simp only [mark,Goal.mk.injEq] at e
  obtain ⟨rfl,rfl,r⟩ := e
  obtain ⟨rfl,rfl⟩ := code_inj r
  exact ⟨rfl,rfl⟩

def palette (d : Nat) (s : Ctx) : Ctx :=
  s ++ s.flatMap fun a => (List.finRange d).map (code a)

theorem ordinary_mem (d : Nat) (h : a ∈ s) : a ∈ palette d s :=
  List.mem_append.mpr (.inl h)

theorem code_mem (h : a ∈ s) (i : Fin d) : code a i ∈ palette d s :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,h,
    List.mem_map.mpr ⟨i,by simp,rfl⟩⟩))

def Holds (M : Monitor d) (k : Bool) (z : Ctx) (t : Ty) (n : Nat) : Prop :=
  ∃ a i, t = code a i ∧ M.Deriv k z a i n

theorem holds_code : M.Holds k z (code a i) n ↔ M.Deriv k z a i n := by
  constructor
  · rintro ⟨b,j,e,p⟩
    obtain ⟨rfl,rfl⟩ := code_inj e
    exact p
  · exact fun p => ⟨_,_,rfl,p⟩

/-- Flexible jumps now preserve the exact state of the entire replaced
subtree. No assumption about monotonicity of transitions is needed. -/
theorem Deriv.witness (h : M.Deriv k z a i n) (hs : Closed s) (hz : z ⊆ s) (ha : a ∈ s) :
    ∃ f, Witness M.Holds (palette d s) k z (code a i) n f := by
  induction h with
  | var =>
    refine ⟨.leaf _, ordinary_mem _ ha, (by intro _ _ _ u; cases u), .leaf, ?_⟩
    intro _ p
    cases p
    exact ⟨_,Nat.le_refl _,holds_code.mpr .var⟩
  | @app a b l r z i j n m p q e ih jh =>
    have hl := List.Subset.trans e.merge.subL.subset hz
    have hr := List.Subset.trans e.merge.subR.subset hz
    have hf := p.forget.target hs hl rfl
    obtain ⟨x,wx⟩ := ih hl hf
    obtain ⟨y,wy⟩ := jh hr (hs hf).1
    have v : F.Valid M.Holds (n+m+1) (.node (code b (M.app a b i j)) x y) := by
      intro c u v t
      cases t with
      | nl t => exact wx.valid.grow (by omega) t
      | nr t => exact wy.valid.grow (by omega) t
      | here =>
        intro _ _ _ rx ry rm
        obtain ⟨_,hx,px⟩ := wx.realize rx
        obtain ⟨_,hy,py⟩ := wy.realize ry
        exact ⟨_,by omega,holds_code.mpr (.app (holds_code.mp px) (holds_code.mp py) rm)⟩
    refine ⟨.node (code b (M.app a b i j)) x y,⟨code_mem ha _,wx.alphabet,wy.alphabet⟩,v,.node wx.read wy.read e,?_⟩
    intro _ rw
    cases rw with | node t rx ry rm => exact v t rx ry rm
  | neu _ ih =>
    obtain ⟨x,hx⟩ := ih hz ha
    refine ⟨_,hx.alphabet,hx.valid.grow (by omega),hx.read,?_⟩
    intro _ rw
    obtain ⟨_,hm,q⟩ := hx.realize rw
    exact ⟨_,Nat.succ_le_succ hm,holds_code.mpr (.neu (holds_code.mp q))⟩
  | lam _ ih =>
    obtain ⟨hx,hy⟩ := hs ha
    obtain ⟨f,hf⟩ := ih (List.cons_subset.mpr ⟨hx,hz⟩) hy
    obtain ⟨g,hg⟩ := discharge hf.read hf.alphabet hf.valid
    refine ⟨_,hg.alphabet,hg.valid.grow (by omega),hg.read,?_⟩
    intro _ rw
    obtain ⟨_,hm,q⟩ := hf.realize (hg.lift rw)
    exact ⟨_,Nat.succ_le_succ hm,holds_code.mpr (.lam (holds_code.mp q))⟩

end Monitor
end Ticket
