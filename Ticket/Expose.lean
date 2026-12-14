import Ticket.Layers

/-! Every use of the newest variable can be exposed. Recursion into a
lambda body first removes the new binder, then follows the actual covers
of its fillings. Equality of the two binder types has no special case. -/
namespace Ticket.Pump

variable {s xs ys z : Ctx} {a b : Ty} {k : Bool} {n m h : Nat}

def Exposed (s : Ctx) (h : Nat) (a : Ty) (k : Bool) (b : Ty) (z : Ctx) (n : Nat) :=
  ∃ xs j t, Layer s h a k b xs j ∧ Fill xs z t ∧ n = j+t

theorem Fill.expose (u : Fill xs (a::z) n) (le : n ≤ h) (ok : (a::z) ⊆ s)
    (smaller : ∀ ⦃w b m⦄, m ≤ h → (a::w) ⊆ s → b ∈ s → NF true (a::w) b m →
      Exposed s h a true b w m) (cl : Closed s) :
    ∃ ys j t, Batch (Layer s h a true) xs true ys j ∧ Fill ys z t ∧ n = j+t := by
  generalize eq : a::z = v at u
  induction u generalizing z with
  | nil => contradiction
  | @cons b xs l r u n m p q d ih =>
    subst u
    have lsub := List.Subset.trans d.subL.subset ok
    have rsub := List.Subset.trans d.subR.subset ok
    have mem := p.target cl lsub rfl
    cases d with
    | left e =>
      obtain ⟨_,_,_,g,f,rfl⟩ := smaller (by omega) lsub mem p
      have skip {ys : Ctx} : Batch (Layer s h a true) ys false ys 0 := by
        induction ys with
        | nil => exact .nil
        | cons _ _ j => exact .skip j
      exact ⟨_,_,_,.hit g skip,f.join q e,by omega⟩
    | right e =>
      obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) rsub rfl
      exact ⟨_,_,_,.skip g,.cons p f e,by omega⟩
    | both e =>
      obtain ⟨_,_,_,g,f,rfl⟩ := smaller (by omega) lsub mem p
      obtain ⟨_,_,_,j,t,rfl⟩ := ih (by omega) rsub rfl
      exact ⟨_,_,_,.hit g j,f.join t e,by omega⟩

theorem expose (cl : Closed s) (le : n ≤ h) (ok : (a::z) ⊆ s) (mem : b ∈ s)
    (p : NF k (a::z) b n) : Exposed s h a k b z n := by
  induction h generalizing k a b z n with
  | zero => cases p <;> omega
  | succ h ih =>
    unfold Exposed
    rw [Layer]
    cases p with
    | var => exact ⟨_,_,_,.var,.nil,rfl⟩
    | neu p =>
      obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) ok mem p
      exact ⟨_,_,_,.neu g,f,by omega⟩
    | app p q e =>
      have lsub := List.Subset.trans e.merge.subL.subset ok
      have rsub := List.Subset.trans e.merge.subR.subset ok
      have arrow := p.target cl lsub rfl
      cases e with
      | right d =>
        obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) rsub (cl arrow).1 q
        exact ⟨_,_,_,.right arrow g,.cons p f d,by omega⟩
      | both d =>
        obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) lsub arrow p
        obtain ⟨_,_,_,i,j,rfl⟩ := ih (by omega) rsub (cl arrow).1 q
        exact ⟨_,_,_,.both arrow g i,f.join j d,by omega⟩
    | lam p =>
      obtain ⟨x,y⟩ := cl mem
      obtain ⟨_,_,_,g,f,rfl⟩ := ih (by omega) (List.cons_subset.mpr ⟨x,ok⟩) y p
      obtain ⟨_,_,_,i,j,rfl⟩ := f.expose (by omega) ok (fun _ _ _ => ih) cl
      exact ⟨_,_,_,.lam g i,j,by omega⟩

def Output (s : Ctx) (a : Ty) (k : Bool) (b : Ty) (xs : Ctx) (n : Nat) :=
  ∃ h, Layer s h a k b xs n

/-- A closed proof must bind at its root. Every remaining hole would
require a neutral proof in the empty context. -/
theorem closed_iff (cl : Closed s) (mem : b ∈ s) :
    NF false [] b n ↔ ∃ a c j, b = (a ⟶ c) ∧ n = j+1 ∧ Output s a false c [] j := by
  constructor
  · intro p
    cases p with
    | neu q =>
      obtain ⟨_,i,_⟩ := q.head rfl
      cases i
    | lam p =>
      obtain ⟨x,y⟩ := cl mem
      obtain ⟨_,_,_,g,f,rfl⟩ := expose cl (Nat.le_refl _) (List.cons_subset.mpr ⟨x, by simp⟩) y p
      obtain ⟨rfl,rfl⟩ := f.closed
      exact ⟨_,_,_,rfl,rfl,_,g⟩
  · rintro ⟨_,_,_,rfl,rfl,_,p⟩
    exact .lam (p.fill .nil)

end Ticket.Pump
