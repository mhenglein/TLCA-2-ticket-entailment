import Ticket.Compress

/-! A Boolean relational representation of the bounded certificate.
The same requirement bits may serve several rows. Soundness never
requires that the guessed relation describe a function. -/
namespace Ticket.Certificate
open Boundary

abbrev Cell := Nat × Claim
abbrev Address := Sum Cell (Nat × Pos)
abbrev Guess := Address → Bool

def cells (a : Ty) := (List.range (budget a)).flatMap fun i => (keys a).map fun q => (i,q)

def readRow (a : Ty) (g : Guess) (c : Cell) : Claim :=
  { c.2 with need := (outer a).filter (fun p => g (.inr (c.1,p))) }

def readBook (a : Ty) (g : Guess) : Book :=
  ((cells a).filter fun c => g (.inl c)).map (readRow a g)

def encode (db : Book) : Guess
  | .inl c => decide (∃ q ∈ db, db.idxOf q = c.1 ∧ { q with need := [] } = c.2)
  | .inr j => decide (∃ q ∈ db, db.idxOf q = j.1 ∧ j.2 ∈ q.need)

variable {a : Ty} {q r : Claim} {db : Book} {c : Cell} {g : Guess} {lo : Nat}

theorem readBook_mem : q ∈ readBook a g ↔
    ∃ c ∈ cells a, g (.inl c) = true ∧ readRow a g c = q := by
  simp only [readBook,List.mem_map,List.mem_filter,and_assoc]

theorem same_index (i : q ∈ db) (j : r ∈ db) (e : db.idxOf q = db.idxOf r) : q = r := by
  have h := List.idxOf_lt_length_of_mem i
  have t := List.idxOf_lt_length_of_mem j
  have p := congrArg (fun n => db[n]?) e
  simpa only [List.getElem?_eq_getElem h,List.getElem?_eq_getElem t,
    List.getElem_idxOf,Option.some.injEq] using p

theorem recover (i : q ∈ db) (b : BoundedRow a q) :
    readRow a (encode db) (db.idxOf q,{ q with need := [] }) = q := by
  let p : Pos → Bool := fun x => encode db (.inr (db.idxOf q,x))
  have hp (x : Pos) : p x = true ↔ x ∈ q.need := by
    simp only [p,encode,decide_eq_true_eq]
    constructor
    · rintro ⟨r,j,e,m⟩; rwa [← same_index j i e]
    · intro m; exact ⟨q,i,rfl,m⟩
  have e : (outer a).filter p = q.need := by
    have s := b.2.2.2.filter p
    rw [List.filter_eq_self.mpr (fun x j => (hp x).mpr j)] at s
    have sub : (outer a).filter p ⊆ q.need := fun {x} m =>
      (hp x).mp (List.mem_filter.mp m).2
    exact (s.eq_of_length (Nat.le_antisymm s.length_le
      (List.Nodup.length_le_of_subset ((desc_nodup (descending a)).filter p) sub))).symm
  change { q with need := (outer a).filter p } = q
  rw [e]

theorem round_trip (n : db.length ≤ budget a) (b : ∀ q ∈ db, BoundedRow a q) :
    q ∈ readBook a (encode db) ↔ q ∈ db := by
  rw [readBook_mem]
  constructor
  · rintro ⟨⟨i,r⟩,_,h,e⟩
    simp only [encode,decide_eq_true_eq] at h
    obtain ⟨t,j,rfl,rfl⟩ := h
    rw [recover j (b t j)] at e
    exact e ▸ j
  · intro i
    have u := b q i
    refine ⟨(db.idxOf q,{q with need := []}),?_,?_,recover i u⟩
    · exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr
        (Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem i) n),
        List.mem_map.mpr ⟨_,in_keys (q := { q with need := [] })
          ⟨u.1,u.2.1,u.2.2.1,List.nil_sublist _⟩ rfl,rfl⟩⟩
    · exact decide_eq_true ⟨q,i,rfl,rfl⟩

theorem relational (low : a.order ≤ 2) :
    (∃ g, Accepts a lo (readBook a g)) ↔ Boundary.Body id a lo := by
  constructor
  · rintro ⟨g,h⟩
    exact check_sound (db := readBook a g) (decide_eq_true h)
  · intro h
    obtain ⟨db,n,b,c⟩ := check_complete low h
    obtain ⟨s,q,i,t⟩ := of_decide_eq_true c
    have u : db ⊆ readBook a (encode db) := fun _ i => (round_trip n b).mpr i
    exact ⟨encode db,fun r j => (s r ((round_trip n b).mp j)).grow u,q,u i,t⟩

end Ticket.Certificate
