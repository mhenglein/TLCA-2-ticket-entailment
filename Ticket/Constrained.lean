import Ticket.Transitions

/-! Decision and minimum certificates for finite-state constraints. -/
namespace Ticket.Monitor
variable {d : Nat} {M : Monitor d} {q p : Goal} {s : Ctx} {n : Nat} {i : Fin d}

def Meaning (M : Monitor d) (v : Goal) (n : Nat) : Prop :=
  M.Holds v.k v.ctx v.ty n

def Good (d : Nat) (s : Ctx) (v : Goal) : Prop :=
  ∃ q, ∃ i : Fin d, v = mark q i ∧ q.ok s

theorem meaning_mark :
    M.Meaning (mark q i) n ↔ M.Deriv q.k q.ctx q.ty i n := holds_code

theorem permit {h : History} (cs : Closed s) (g : Good d s p) (t : M.Meaning p n)
    (large : Higher M.Meaning h n) : Allowed (palette d s) h p := by
  obtain ⟨q,i,rfl,hz,ha⟩ := g
  obtain ⟨f,w⟩ := (meaning_mark.mp t).witness cs hz ha
  refine ⟨code_mem ha i,f,w.alphabet,w.read,?_⟩
  intro z j e
  obtain ⟨r,m,k,rfl⟩ := forbidden_iff.mp j
  obtain ⟨l,le,u⟩ := w.realize e
  have k₁ : r.k = q.k := congrArg Prod.fst k
  have k₂ : r.ty = code q.ty i := congrArg Prod.snd k
  exact Nat.not_lt_of_ge le (large r m l (by unfold Meaning; rw [k₁,k₂]; exact u))

private theorem premise (o : q.ok s) (t : M.Deriv q.k q.ctx q.ty i n) :
    Good d s (mark q i) ∧ M.Meaning (mark q i) n :=
  ⟨⟨q,i,rfl,o⟩,meaning_mark.mpr t⟩

theorem step (cs : Closed s) (g : Good d s p) (t : M.Meaning p n) :
    Step M.moves (fun q m => Good d s q ∧ M.Meaning q m) p n := by
  obtain ⟨⟨k,z,b⟩,i,rfl,hz,ha⟩ := g
  have u := meaning_mark.mp t
  simp only at u hz ha
  cases u with
  | var => exact .zero (moves_iff.mpr ⟨_,rule_var _,List.mem_singleton.mpr rfl⟩)
  | @neu z a i n h =>
    exact .one (moves_iff.mpr ⟨_,rule_neu z b,stamp_one _ i⟩)
      (premise (q := ⟨true,z,b⟩) ⟨hz,ha⟩ h)
  | @lam z a b i n h =>
    have part := cs ha
    exact .one (moves_iff.mpr ⟨_,rule_lam z a b,stamp_one _ i⟩)
      (premise (q := ⟨false,a :: z,b⟩)
        ⟨List.cons_subset.mpr ⟨part.1,hz⟩,part.2⟩ h)
  | @app a b l r z i j n m f x e =>
    have hl := List.Subset.trans e.merge.subL.subset hz
    have hr := List.Subset.trans e.merge.subR.subset hz
    have hf := f.forget.target cs hl rfl
    exact .two (moves_iff.mpr ⟨_,rule_app f.forget e,stamp_two _ _ i j⟩)
      (premise (q := ⟨true,l,a ⟶ b⟩) ⟨hl,hf⟩ f)
      (premise (q := ⟨false,r,a⟩) ⟨hr,(cs hf).1⟩ x)

def atState (M : Monitor d) (a : Ty) (i : Fin d) : Option Cert :=
  best M.moves (palette d a.subs.eraseDups) [] (mark (goalOf a) i)

/-- Evaluate every accepting root state. Refusing a nonminimal state
would be unsound because the constraint may exclude all small proofs. -/
def synth (M : Monitor d) (a : Ty) : Option Cert :=
  pick (((List.finRange d).filter M.final).map (M.atState a))

def Accepts (M : Monitor d) (a : Ty) (n : Nat) : Prop :=
  ∃ i, M.final i = true ∧ M.Deriv false [] a i n

def decideConstrained (M : Monitor d) (a : Ty) : Bool := (M.synth a).isSome

def verify (M : Monitor d) (a : Ty) (c : Cert) : Bool :=
  c.check M.moves &&
    (List.finRange d).any fun i => M.final i && decide (c.root = mark (goalOf a) i)

variable {c : Cert} {a : Ty}

theorem verify_sound (v : M.verify a c = true) : M.Accepts a c.nodes := by
  simp only [verify,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at v
  obtain ⟨u,i,_,f,r⟩ := v
  exact ⟨i,f,checked u r⟩

theorem synth_bound (t : M.Accepts a n) : ∃ c, M.synth a = some c ∧ c.nodes ≤ n := by
  obtain ⟨i,f,hi⟩ := t
  have h : Good d a.subs.eraseDups (mark (goalOf a) i) := ⟨_,_,rfl,root_ok a⟩
  obtain ⟨c,e,le⟩ := best_bound M.Meaning (Good d a.subs.eraseDups)
    (permit a.closed_unique) (step a.closed_unique) h
    ((meaning_mark (M := M) (q := goalOf a) (i := i) (n := n)).mpr hi) (h := []) (by simp [Higher])
  have k : some c ∈ ((List.finRange d).filter M.final).map (M.atState a) :=
    List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨by simp,f⟩,e⟩
  obtain ⟨u,r,l⟩ := pick_mem k
  exact ⟨u,r,Nat.le_trans l le⟩

theorem synth_correct (e : M.synth a = some c) :
    M.verify a c = true ∧ ∀ n, M.Accepts a n → c.nodes ≤ n := by
  unfold synth at e
  obtain ⟨i,f,h⟩ := List.mem_map.mp (pick_mem_of_some e)
  obtain ⟨r,v⟩ := best_sound h
  constructor
  · exact Bool.and_eq_true_iff.mpr ⟨v,List.any_eq_true.mpr
      ⟨i,(List.mem_filter.mp f).1,Bool.and_eq_true_iff.mpr
        ⟨(List.mem_filter.mp f).2,decide_eq_true r⟩⟩⟩
  · intro n t
    obtain ⟨u,d,l⟩ := synth_bound t
    unfold synth at d
    rw [e] at d
    cases d
    exact l

theorem decision_iff (M : Monitor d) (a : Ty) :
    M.decideConstrained a = true ↔ ∃ n, M.Accepts a n := by
  unfold decideConstrained
  constructor
  · intro h
    obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,verify_sound (synth_correct e).1⟩
  · rintro ⟨n,t⟩
    obtain ⟨c,e,_⟩ := synth_bound t
    exact Option.isSome_iff_exists.mpr ⟨c,e⟩

theorem accepted_provable (h : M.decideConstrained a = true) : Prov a := by
  obtain ⟨_,_,_,t⟩ := (decision_iff M a).mp h
  exact NF.sound t.forget

theorem unrestricted (f : ∀ i, M.final i = true) (a : Ty) :
    M.decideConstrained a = true ↔ Prov a := by
  refine ⟨accepted_provable,fun p => (decision_iff M a).mpr ?_⟩
  obtain ⟨n,t⟩ := p.normal
  obtain ⟨i,u⟩ := annotate M t
  exact ⟨n,i,f i,u⟩

end Ticket.Monitor
