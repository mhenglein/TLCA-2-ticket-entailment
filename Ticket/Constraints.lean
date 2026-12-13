import Ticket.Constrained

/-! Read the constraint directly on ordinary certificates. This connects
the product construction to a specification with no marked types. -/
namespace Ticket.Monitor
variable {d : Nat} {M : Monitor d} {k : Bool} {z : Ctx} {a : Ty} {i : Fin d} {n : Nat}

def eval (M : Monitor d) : Cert → Fin d
  | .zero q => M.var q.ty
  | .one q t => M.up q t.root (M.eval t)
  | .two q u v => M.app v.root.ty q.ty (M.eval u) (M.eval v)

theorem eval_deriv (M : Monitor d) {c : Cert} (v : c.check rules = true) :
    M.Deriv c.root.k c.root.ctx c.root.ty (M.eval c) c.nodes := by
  induction c with
  | zero q =>
    obtain ⟨_,rfl⟩ := rule_zero ((Cert.check_zero _ _).mp v)
    exact .var
  | one q u ih =>
    obtain ⟨e,h⟩ := (Cert.check_one _ _ _).mp v
    have f := ih h
    rw [eval]
    rcases rule_one e with ⟨_,_,rfl,r⟩|⟨_,_,_,rfl,r⟩ <;> rw [r] at f ⊢
    · exact .neu f
    · exact .lam f
  | two q u t ih jh =>
    obtain ⟨e,h,g⟩ := (Cert.check_two _ _ _ _).mp v
    obtain ⟨_,_,_,_,_,rfl,r,w,m⟩ := rule_two e
    have f := ih h
    have x := jh g
    rw [r] at f
    rw [eval]
    rw [w] at x ⊢
    exact .app f x m

theorem Deriv.certificate (p : M.Deriv k z a i n) :
    ∃ c : Cert, c.root = ⟨k,z,a⟩ ∧ c.check rules = true ∧ M.eval c = i ∧ c.nodes = n := by
  induction p with
  | var =>
    exact ⟨.zero _,rfl,(Cert.check_zero _ _).mpr (rule_var _),rfl,rfl⟩
  | @neu z a i n _ ih =>
    obtain ⟨t,r,v,e,l⟩ := ih
    refine ⟨.one ⟨false,z,a⟩ t,rfl,(Cert.check_one _ _ _).mpr
      ⟨by rw [r]; exact rule_neu _ _,v⟩,?_,by simp [Cert.nodes,l]⟩
    rw [eval,r,e]; rfl
  | @lam z a b i n _ ih =>
    obtain ⟨t,r,v,e,l⟩ := ih
    refine ⟨.one ⟨false,z,a ⟶ b⟩ t,rfl,(Cert.check_one _ _ _).mpr
      ⟨by rw [r]; exact rule_lam _ _ _,v⟩,?_,by simp [Cert.nodes,l]⟩
    rw [eval,r,e]; rfl
  | @app a b l r z i j n m f _ merge ih jh =>
    obtain ⟨t,rt,vt,et,lt⟩ := ih
    obtain ⟨u,ru,vu,eu,lu⟩ := jh
    refine ⟨.two ⟨true,z,b⟩ t u,rfl,(Cert.check_two _ _ _ _).mpr
      ⟨by rw [rt,ru]; exact rule_app f.forget merge,vt,vu⟩,?_,by simp [Cert.nodes,lt,lu]⟩
    rw [eval,ru,et,eu]

theorem accepts_iff : M.Accepts a n ↔
    ∃ c : Cert, verifyCert a c = true ∧ M.final (M.eval c) = true ∧ c.nodes = n := by
  constructor
  · rintro ⟨_,f,p⟩
    obtain ⟨c,r,v,e,l⟩ := p.certificate
    exact ⟨c,by simp [verifyCert,goalOf,r,v],by rw [e]; exact f,l⟩
  · rintro ⟨c,v,f,rfl⟩
    simp only [verifyCert,Bool.and_eq_true,decide_eq_true_eq] at v
    have h := M.eval_deriv v.2
    rw [v.1] at h
    exact ⟨_,f,h⟩

theorem certificate_iff (M : Monitor d) (a : Ty) :
    M.decideConstrained a = true ↔
      ∃ c : Cert, verifyCert a c = true ∧ M.final (M.eval c) = true := by
  rw [decision_iff]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨c,v,f,_⟩ := accepts_iff.mp h
    exact ⟨c,v,f⟩
  · rintro ⟨c,v,f⟩
    exact ⟨_,accepts_iff.mpr ⟨c,v,f,rfl⟩⟩

/-- Count applications, saturating at the requested threshold. -/
def atLeast (b : Nat) : Monitor (b+1) where
  var := fun _ => ⟨0,Nat.zero_lt_succ _⟩
  neu := fun _ i => i
  lam := fun _ _ i => i
  app := fun _ _ i j => ⟨min b (i.val+j.val+1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  final := fun i => i.val == b

def applications : Cert → Nat
  | .zero _ => 0
  | .one _ t => applications t
  | .two _ u v => applications u + applications v + 1

theorem eval_atLeast (b : Nat) (c : Cert) :
    ((atLeast b).eval c).val = min b (applications c) := by
  induction c with
  | zero => simp [atLeast,eval,applications]
  | one q t ih =>
    rw [eval,applications]
    unfold up
    split <;> exact ih
  | two q u v ih jh =>
    rw [eval,applications]
    change min b (((atLeast b).eval u).val + ((atLeast b).eval v).val + 1) = _
    rw [ih,jh]
    omega

theorem atLeast_iff (b : Nat) (a : Ty) :
    (atLeast b).decideConstrained a = true ↔
      ∃ c : Cert, verifyCert a c = true ∧ b ≤ applications c := by
  rw [certificate_iff]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  change (((atLeast b).eval c).val == b) = true ↔ _
  rw [beq_iff_eq,eval_atLeast]
  omega

end Ticket.Monitor
