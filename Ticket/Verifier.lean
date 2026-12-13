import Ticket.Names

/-! An operational upper bound. A finite Boolean word suffices even when
the logical presentation quantifies over a relation on an infinite sort. -/
namespace Ticket.Complexity

abbrev CertificateWord := List Bool

def lookup (w : CertificateWord) (i : Nat) : Bool := (w[i]?).getD false

def misses (w : CertificateWord) (c : Clause Nat) :=
  decide ((c.filter (fun l => decide (lookup w l.1 = l.2))).length = 0)

def verifyWord (x : CNF Nat × CertificateWord) :=
  decide (((indexed x.1).filter (misses x.2)).length = 0)

theorem verifierP : P verifyWord := by
  unfold verifyWord misses lookup
  apply P.eq _ P.lit
  apply P.len
  apply P.filter (indexedP.comp P.input.fst)
  apply P.eq _ P.lit
  apply P.len
  apply P.filter P.input.snd
  exact P.eq (P.atD P.input.fst.fst.snd P.input.snd.fst P.lit) P.input.snd.snd

theorem verified (s : CNF Nat) (w : CertificateWord) :
    verifyWord (s,w) = true ↔ Models (lookup w) (indexed s) := by
  simp only [verifyWord,decide_eq_true_eq,List.length_eq_zero_iff,
    List.filter_eq_nil_iff,misses,Models,Holds,
    Classical.not_forall,exists_prop,Classical.not_not]

theorem word_iff (s : CNF Nat) :
    Satisfies s ↔ ∃ w : CertificateWord, w.length ≤ (names s).length ∧ verifyWord (s,w) = true := by
  rw [indexed_iff s]
  constructor
  · rintro ⟨g,m⟩
    let w := (List.range (names s).length).map g
    refine ⟨w,by simp [w],(verified s w).mpr ?_⟩
    intro c h
    obtain ⟨l,j,b⟩ := m c h
    have i := indices_in_range h j
    have r : l.1 < w.length := by simpa [w] using i
    exact ⟨l,j,by rw [lookup,List.getElem?_eq_getElem r]; simpa [w] using b⟩
  · rintro ⟨w,_,v⟩
    exact ⟨_,(verified s w).mp v⟩

theorem word_weight (w : CertificateWord) : weight w = 2 * w.length := by
  induction w with
  | nil => simp
  | cons x w ih => rw [wCons,wBool,ih,List.length_cons]; omega

/-- The same program works on all inputs. Both bounds depend only on
the input weight, even for rejected guesses within the length bound. -/
def ShortVerifier {X : Type} [Data X] (L : X → Prop) :=
  ∃ (f : X × CertificateWord → Bool) (v : Program f) (r t : Poly),
    (∀ x, L x ↔ ∃ w : CertificateWord, w.length ≤ r.run (weight x) ∧ f (x,w) = true) ∧
    ∀ x w, w.length ≤ r.run (weight x) → ticks v (x,w) ≤ t.run (weight x)

theorem NP.short {X : Type} [Data X] {L : X → Prop} (h : NP L) : ShortVerifier L := by
  obtain ⟨f,p,e⟩ := cnf_complete.2 X L h
  obtain ⟨_,r,i⟩ := (namesP.len.comp p).bound
  have v : P (fun x : X × CertificateWord => verifyWord (f x.1,x.2)) :=
    verifierP.comp ((p.comp P.input.fst).pair P.input.snd)
  obtain ⟨d,t,j⟩ := v.bound
  refine ⟨_,d,r,.comp t (.add (.add .arg (.mul (.lit 2) r)) (.lit 1)),?_,?_⟩
  · intro x
    rw [e,word_iff]
    constructor
    · rintro ⟨w,b,a⟩
      have l := i x
      rw [wNat] at l
      exact ⟨w,by omega,a⟩
    · rintro ⟨w,_,a⟩
      exact (word_iff _).mp ((indexed_iff _).mpr ⟨_,(verified _ w).mp a⟩)
  · intro x w b
    have k := Nat.le_trans (Nat.le_add_right _ _) (j (x,w))
    apply Nat.le_trans k (t.mono _)
    simp only [wPair,word_weight,Poly.run]
    omega

end Ticket.Complexity
