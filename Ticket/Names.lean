import Ticket.Satisfiability

/-! Compress arbitrary wire names to unary indices of literal occurrences.
The first occurrence is canonical even with repeated names or clauses. -/
namespace Ticket.Complexity
variable {V : Type}

def names (s : CNF V) : List V := s.flatMap (fun c => c.map Prod.fst)

theorem named {s : CNF V} {c : Clause V} {l : V × Bool} (i : c ∈ s) (m : l ∈ c) :
    l.1 ∈ names s := List.mem_flatMap.mpr ⟨c,i,List.mem_map.mpr ⟨l,m,rfl⟩⟩

theorem namesP [Data V] : P (@names V) := by
  unfold names
  apply P.flat P.input
  apply P.map P.input.snd
  exact P.input.snd.fst

section
variable [BEq V] [LawfulBEq V]

def indexed (s : CNF V) := rename (names s).idxOf s

theorem indexedP [Data V] : P (@indexed V _) := by
  unfold indexed rename
  apply P.map P.input
  apply P.map P.input.snd
  apply P.pair _ P.input.snd.snd
  exact P.index (namesP.comp P.input.fst.fst) P.input.snd.fst

theorem indexed_iff (s : CNF V) : Satisfies s ↔ Satisfies (indexed s) := by
  unfold indexed Satisfies
  simp only [models_rename]
  constructor
  · rintro ⟨g,m⟩
    refine ⟨fun i => ((names s)[i]?.map g).getD false,?_⟩
    intro c k
    obtain ⟨l,j,b⟩ := m c k
    have t := List.idxOf_lt_length_of_mem (named k j)
    refine ⟨l,j,?_⟩
    simp only [List.getElem?_eq_getElem t,List.getElem_idxOf t]
    exact b
  · rintro ⟨g,m⟩
    exact ⟨_,m⟩

theorem indices_in_range {s : CNF V} {c : Clause Nat} {l : Nat × Bool}
    (i : c ∈ indexed s) (m : l ∈ c) : l.1 < (names s).length := by
  obtain ⟨c',j,rfl⟩ := List.mem_map.mp i
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
  exact List.idxOf_lt_length_of_mem (named j k)

end

/-- A single source problem for all input sorts and all witness sorts. -/
theorem cnf_complete : Complete NP (@Satisfies Nat) := by
  refine ⟨satisfies_np Nat,?_⟩
  intro X d L h
  obtain ⟨V,v,i⟩ := h.toCNF
  classical
  exact i.trans ⟨indexed,indexedP,indexed_iff⟩

end Ticket.Complexity
