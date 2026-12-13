import Ticket.Logic

/-! A direct input to the SAT compiler from polynomially clocked
nondeterministic Turing machines. One semi-infinite binary tape,
moves left (saturating at zero), right or stationary. A word is written
as 1 b₀ 1 b₁ ... 1 bₙ₋₁ followed by zeros. -/
namespace Ticket.Complexity.TM

abbrev Word := List Bool
abbrev Move := Nat × Bool × Nat × Bool × Nat

structure Machine where
  start : Nat
  accept : List Nat
  moves : List Move

structure Config where
  state : Nat
  pos : Nat
  tape : Nat → Bool

def input (w : Word) (i : Nat) :=
  if i % 2 = 0 then decide (i/2 < w.length) else (w[i/2]?).getD false

def init (M : Machine) (w : Word) : Config := ⟨M.start,0,input w⟩

def next (i d : Nat) := if d = 0 then i-1 else if d = 1 then i+1 else i

def perform (c : Config) (m : Move) : Config :=
  ⟨m.2.2.1,next c.pos m.2.2.2.2,fun j => if j = c.pos then m.2.2.2.1 else c.tape j⟩

def Step (M : Machine) (c d : Config) :=
  ∃ m ∈ M.moves, c.state = m.1 ∧ c.tape c.pos = m.2.1 ∧ d = perform c m

def Path (M : Machine) (w : Word) (l : Nat) (f : Nat → Config) :=
  f 0 = init M w ∧ ∀ t, t < l → Step M (f t) (f (t+1))

def Accept (M : Machine) (p : Poly) (w : Word) :=
  ∃ l, l ≤ p.run w.length ∧ ∃ f, Path M w l f ∧ (f l).state ∈ M.accept

def MachineNP (L : Word → Prop) := ∃ M p, ∀ w, L w ↔ Accept M p w

def states (M : Machine) := M.start :: M.moves.map (fun m => m.2.2.1)

abbrev Name := Sum (Nat × Nat × Nat) (Nat × Nat)
abbrev Marking := Name → Bool

def Local (M : Machine) (n : Nat) (g : Marking) (t : Nat) :=
  ∀ q ∈ states M, ∀ i ∈ List.range (n+1), g (.inl (t,q,i)) = true →
    ∃ m ∈ M.moves, q = m.1 ∧ g (.inr (t,i)) = m.2.1 ∧
      g (.inl (t+1,m.2.2.1,next i m.2.2.2.2)) = true ∧
      g (.inr (t+1,i)) = m.2.2.2.1 ∧
      ∀ j ∈ List.range (n+1), ¬ j = i → g (.inr (t+1,j)) = g (.inr (t,j))

def Table (M : Machine) (p : Poly) (w : Word) (g : Marking) :=
  let n := p.run w.length
  g (.inl (0,M.start,0)) = true ∧
  (∀ i ∈ List.range (n+1), g (.inr (0,i)) = input w i) ∧
  ∃ l ∈ List.range (n+1), (∀ t ∈ List.range l, Local M n g t) ∧
    ∀ q ∈ states M, ∀ i ∈ List.range (n+1), g (.inl (l,q,i)) = true → q ∈ M.accept

variable {M : Machine} {p : Poly} {w : Word} {n l : Nat} {g : Marking}

def trace (f : Nat → Config) : Marking
  | .inl (t,q,i) => decide ((f t).state = q ∧ (f t).pos = i)
  | .inr (t,i) => (f t).tape i

theorem table_of_accept (h : Accept M p w) : ∃ g, Table M p w g := by
  obtain ⟨l,b,f,⟨e,r⟩,a⟩ := h
  refine ⟨trace f,by simp [trace,e,init],fun i _ => by simp [trace,e,init],
    l,List.mem_range.mpr (Nat.lt_succ_of_le b),?_,?_⟩
  · intro t ht q _ i _ z
    simp only [trace,decide_eq_true_eq] at z
    obtain ⟨m,k,u,v,d⟩ := r t (List.mem_range.mp ht)
    obtain ⟨rfl,rfl⟩ := z
    refine ⟨m,k,u,v,by simp [trace,d,perform],by simp [trace,d,perform],?_⟩
    intro j _ ne
    simp [trace,d,perform,ne]
  · intro q _ i _ z
    simp only [trace,decide_eq_true_eq] at z
    rw [← z.1]
    exact a

def Tracks (M : Machine) (n : Nat) (g : Marking) (t : Nat) (c : Config) :=
  c.state ∈ states M ∧ c.pos ≤ t ∧ g (.inl (t,c.state,c.pos)) = true ∧
  ∀ i ∈ List.range (n+1), g (.inr (t,i)) = c.tape i

theorem advance {t : Nat} {c : Config} (b : t < n) (u : Local M n g t)
    (e : Tracks M n g t c) : ∃ d, Step M c d ∧ Tracks M n g (t+1) d := by
  obtain ⟨a,h,s,w⟩ := e
  have i : c.pos ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  obtain ⟨m,k,x,y,z,v,r⟩ := u c.state a c.pos i s
  refine ⟨perform c m,⟨m,k,x,(w _ i).symm.trans y,rfl⟩,
    .tail _ (List.mem_map.mpr ⟨m,k,rfl⟩),?_,z,?_⟩
  · simp only [perform,next]; split <;> (try split) <;> omega
  · intro j ij
    change _ = if j = c.pos then m.2.2.2.1 else c.tape j
    split
    · subst j; exact v
    · exact (r j ij (by assumption)).trans (w j ij)

/-- Extra marked states are harmless. Follow just one marked path. -/
theorem follow (b : l ≤ n) (s : g (.inl (0,M.start,0)) = true)
    (i : ∀ j ∈ List.range (n+1), g (.inr (0,j)) = input w j)
    (r : ∀ t ∈ List.range l, Local M n g t) :
    ∃ f, Path M w l f ∧ Tracks M n g l (f l) := by
  induction l with
  | zero => exact ⟨fun _ => init M w,⟨rfl,by simp⟩,.head _,Nat.le_refl _,s,i⟩
  | succ l ih =>
    obtain ⟨f,⟨e,a⟩,t⟩ := ih (by omega) (fun j u =>
      r j (List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp u))))
    obtain ⟨d,h,v⟩ := advance b (r l (List.mem_range.mpr (Nat.lt_succ_self _))) t
    let f' := fun j => if j = l+1 then d else f j
    refine ⟨f',⟨by simp [f',e],?_⟩,by simpa [f'] using v⟩
    intro j hj
    by_cases k : j = l
    · subst j; simpa [f'] using h
    · simpa [f',show j ≠ l+1 by omega,k] using a j (by omega)

theorem table_iff (M : Machine) (p : Poly) (w : Word) :
    Accept M p w ↔ ∃ g, Table M p w g := by
  refine ⟨table_of_accept,?_⟩
  rintro ⟨g,s,i,l,b,r,z⟩
  have h := Nat.le_of_lt_succ (List.mem_range.mp b)
  obtain ⟨f,d,a,t,y,_⟩ := follow h s i r
  exact ⟨l,h,f,d,z _ a _ (List.mem_range.mpr (by omega)) y⟩

end Ticket.Complexity.TM
