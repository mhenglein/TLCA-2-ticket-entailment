import Ticket.Names
import Ticket.SatDefs

/-! Boolean clauses as a signed incidence table. -/
namespace Ticket.Complexity

abbrev Instance := CNF Nat

/-- A spare position keeps the auxiliary group nonempty even for the empty CNF. -/
def vars (s : Instance) := (names s).length + 1
def count (s : Instance) := (indexed s).length

def hits (s : Instance) (i : Nat) (b : Bool) : List Nat :=
  (List.range (count s)).filter fun j =>
    let c := ((indexed s)[j]?).getD []
    decide (c.idxOf (i,b) < c.length)

theorem valid_hits (s : Instance) : Sat.ValidHit (vars s) (count s) (hits s) := by
  intro i _ b j h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem hit_iff {s : Instance} {j : Nat} (hj : j < count s) (i : Nat) (b : Bool) :
    j ∈ hits s i b ↔ (i,b) ∈ (indexed s)[j] := by
  simp [hits,hj,List.getElem?_eq_getElem hj,List.idxOf_lt_length_iff]

theorem incidence (s : Instance) : Satisfies s ↔ Sat.Satisfiable (vars s) (count s) (hits s) := by
  rw [indexed_iff s]
  constructor
  · rintro ⟨g,m⟩
    refine ⟨g,?_⟩
    intro j hj
    have v := List.getElem_mem (l := indexed s) (n := j) hj
    obtain ⟨⟨i,b⟩,h,e⟩ := m _ v
    refine ⟨i,Nat.lt_succ_of_lt (indices_in_range v h),?_⟩
    exact (hit_iff hj i (g i)).mpr (by change g i = b at e; rwa [e])
  · rintro ⟨g,m⟩
    refine ⟨g,?_⟩
    intro c h
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    obtain ⟨i,_,b⟩ := m j hj
    exact ⟨_,(hit_iff (s := s) hj _ _).mp b,rfl⟩

theorem varsP : P vars := P.add namesP.len (P.lit (y := 1))
theorem countP : P count := indexedP.len

theorem hitsP {X : Type} [Data X] {s : X → Instance} {i : X → Nat} {b : X → Bool}
    (p : P s) (q : P i) (r : P b) : P (fun x => hits (s x) (i x) (b x)) := by
  unfold hits
  apply P.filter (countP.comp p).range
  have t : P (fun z : X × Nat => ((indexed (s z.1))[z.2]?).getD []) :=
    P.atD (indexedP.comp (p.comp P.input.fst)) P.input.snd P.lit
  exact P.lt (P.index t ((q.pair r).comp P.input.fst)) t.len

end Ticket.Complexity
