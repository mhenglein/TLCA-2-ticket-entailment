import Std

/-!
  Almost-full relations.

  `AF r` says that every infinite sequence contains an increasing pair for `r`.
  This is the formulation used by Mellie's and Padovani's finiteness argument.
  The elementary closure lemmas below are deliberately independent of any
  reflexivity or transitivity assumptions on `r`.
-/
namespace Ticket

def AF {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ f : Nat → α, ∃ i j, i < j ∧ r (f i) (f j)

def Bad {α : Type u} (r : α → α → Prop) (f : Nat → α) : Prop :=
  ∀ i j, i < j → ¬ r (f i) (f j)

/- `Inf P` means that `P` holds arbitrarily far out in the natural numbers. -/
def Inf (P : Nat → Prop) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ P m

def Strict (u : Nat → Nat) : Prop :=
  ∀ n, u n < u (n + 1)

def Subseq {α : Type u} (u v : Nat → α) : Prop :=
  ∃ e : Nat → Nat, Strict e ∧ ∀ n, u n = v (e n)

theorem inf_or_inf_not (P : Nat → Prop) : Inf P ∨ Inf (fun n => ¬ P n) := by
  classical
  by_cases hP : Inf P
  · exact Or.inl hP
  · right
    intro n
    apply Classical.byContradiction
    intro hn
    apply hP
    intro k
    let m := max k n
    refine ⟨m, Nat.le_max_left _ _, ?_⟩
    apply Classical.byContradiction
    intro hm
    exact hn ⟨m, Nat.le_max_right _ _, hm⟩

theorem Inf.tail {P : Nat → Prop} {a : Nat} (h : Inf P) :
    Inf (fun n => a < n ∧ P n) := by
  intro n
  obtain ⟨m, hm, hPm⟩ := h (max n (a + 1))
  exact ⟨m, by omega, ⟨by omega, hPm⟩⟩

noncomputable def chooseInf (P : Nat → Prop) (h : Inf P) : Nat → Nat
  | 0 => Classical.choose (h 0)
  | n + 1 => Classical.choose (h (chooseInf P h n + 1))

theorem chooseInf_spec {P : Nat → Prop} (h : Inf P) (n : Nat) :
    chooseInf P h n + 1 ≤ chooseInf P h (n + 1) ∧
      P (chooseInf P h n) := by
  induction n with
  | zero =>
      have hs := Classical.choose_spec (h 0)
      have hn := Classical.choose_spec (h (chooseInf P h 0 + 1))
      exact ⟨hn.1, hs.2⟩
  | succ n ih =>
      have hcur := Classical.choose_spec (h (chooseInf P h n + 1))
      have hn := Classical.choose_spec (h (chooseInf P h (n + 1) + 1))
      exact ⟨hn.1, by simpa [chooseInf] using hcur.2⟩

theorem chooseInf_strict {P : Nat → Prop} (h : Inf P) : Strict (chooseInf P h) := by
  intro n
  exact (chooseInf_spec h n).1

theorem Strict.monotone {u : Nat → Nat} (hu : Strict u) :
    ∀ i j, i ≤ j → u i ≤ u j := by
  intro i j hij
  induction hij with
  | refl => exact Nat.le_refl _
  | @step j hij ih => exact Nat.le_trans ih (Nat.le_of_lt (hu j))

theorem Strict.strictMono {u : Nat → Nat} (hu : Strict u) :
    ∀ i j, i < j → u i < u j := by
  intro i j hij
  have hi := hu i
  have hm := hu.monotone (i + 1) j (by omega)
  exact Nat.lt_of_lt_of_le hi hm

theorem Subseq.refl {α : Type u} (u : Nat → α) : Subseq u u := by
  exact ⟨id, (by intro n; exact Nat.lt_succ_self n), by intro n; rfl⟩

theorem Subseq.trans {α : Type u} {u v w : Nat → α}
    (huv : Subseq u v) (hvw : Subseq v w) : Subseq u w := by
  obtain ⟨e, he, hue⟩ := huv
  obtain ⟨d, hd, hvd⟩ := hvw
  refine ⟨fun n => d (e n), ?_, ?_⟩
  · intro n
    have hde := hd (e n)
    have hmono : ∀ i j, i ≤ j → d i ≤ d j := by
      intro i j hij
      induction hij with
      | refl => exact Nat.le_refl _
      | @step j hij ih => exact Nat.le_trans ih (Nat.le_of_lt (hd j))
    have hen := he n
    exact (Nat.lt_of_lt_of_le hde (hmono (e n + 1) (e (n + 1)) (by omega)))
  · intro n
    rw [hue n, hvd]

theorem not_inf_eventually {P : Nat → Prop} (h : ¬ Inf P) :
    ∃ n, ∀ m, n ≤ m → ¬ P m := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro n
  apply Classical.byContradiction
  intro hnone
  apply hn
  refine ⟨n, ?_⟩
  intro m hm
  apply Classical.byContradiction
  intro hPm
  exact hnone ⟨m, hm, Classical.byContradiction hPm⟩

noncomputable def badIndex {α : Type u} (u : Nat → α) (r : α → α → Prop)
    (hcut : ∀ n, ∃ k, ∀ m, k ≤ m → ¬ (n < m ∧ r (u n) (u m))) : Nat → Nat
  | 0 => 0
  | n + 1 => max (badIndex u r hcut n + 1)
      (Classical.choose (hcut (badIndex u r hcut n)))

theorem badIndex_strict {α : Type u} {u : Nat → α} {r : α → α → Prop}
    {hcut : ∀ n, ∃ k, ∀ m, k ≤ m → ¬ (n < m ∧ r (u n) (u m))} :
    Strict (badIndex u r hcut) := by
  intro n
  dsimp [badIndex]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)

theorem badIndex_cut {α : Type u} {u : Nat → α} {r : α → α → Prop}
    {hcut : ∀ n, ∃ k, ∀ m, k ≤ m → ¬ (n < m ∧ r (u n) (u m))} (n : Nat) :
    Classical.choose (hcut (badIndex u r hcut n)) ≤ badIndex u r hcut (n + 1) := by
  dsimp [badIndex]
  exact Nat.le_max_right _ _

theorem AF.infinite_successor {α : Type u} {r : α → α → Prop}
    (haf : AF r) (u : Nat → α) :
    ∃ n, Inf (fun m => n < m ∧ r (u n) (u m)) := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hcut : ∀ n, ∃ k, ∀ m, k ≤ m →
      ¬ (n < m ∧ r (u n) (u m)) := by
    intro n
    exact not_inf_eventually (fun hn => hnone ⟨n, hn⟩)
  let q := badIndex u r hcut
  have hq : Strict q := by
    dsimp [q]
    exact badIndex_strict
  have hbad : Bad r (fun n => u (q n)) := by
    intro i j hij hr
    have hqij : q i < q j := by
      have hm := hq.monotone (i + 1) j (by omega)
      have hi := hq i
      omega
    have hqle : badIndex u r hcut (i + 1) ≤ q j := by
      have hm := hq.monotone (i + 1) j (by omega)
      exact hm
    have hcut_i := Classical.choose_spec (hcut (q i))
    have hqi := badIndex_cut (u := u) (r := r) (hcut := hcut) i
    exact hcut_i (q j) (Nat.le_trans hqi hqle) ⟨hqij, hr⟩
  obtain ⟨i, j, hij, hr⟩ := haf (fun n => u (q n))
  exact hbad i j hij hr

theorem Strict.comp {u v : Nat → Nat} (hu : Strict u) (hv : Strict v) :
    Strict (fun n => u (v n)) := by
  intro n
  have hstep : u (v n) < u (v n + 1) := hu (v n)
  have hmono : ∀ i j, i ≤ j → u i ≤ u j := hu.monotone
  have hvn := hv n
  exact Nat.lt_of_lt_of_le hstep (hmono (v n + 1) (v (n + 1)) (by omega))

structure HomState where
  val : Nat → Nat
  strict : Strict val

namespace HomState

noncomputable def anchor {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) : Nat :=
  Classical.choose (AF.infinite_successor haf (fun n => f (s.val n)))

theorem anchor_inf {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) :
    Inf (fun m => anchor haf f s < m ∧
      r (f (s.val (anchor haf f s))) (f (s.val m))) := by
  exact Classical.choose_spec (AF.infinite_successor haf (fun n => f (s.val n)))

noncomputable def tailIndices {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) : Nat → Nat :=
  chooseInf
    (fun m => anchor haf f s < m ∧
      r (f (s.val (anchor haf f s))) (f (s.val m)))
    (anchor_inf haf f s)

noncomputable def step {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) : HomState :=
  { val := fun n => s.val (tailIndices haf f s n)
    strict := by
      exact s.strict.comp (chooseInf_strict (anchor_inf haf f s)) }

theorem step_rel {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) (n : Nat) :
    r (f (s.val (anchor haf f s)))
      (f ((step haf f s).val n)) := by
  have hp := chooseInf_spec (anchor_inf haf f s) n
  exact hp.2.2

theorem step_subseq {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (s : HomState) :
    Subseq (step haf f s).val s.val := by
  exact ⟨tailIndices haf f s, chooseInf_strict (anchor_inf haf f s), by
    intro n; rfl⟩

end HomState

noncomputable def initialState : HomState :=
  { val := id
    strict := by intro n; exact Nat.lt_succ_self n }

noncomputable def states {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) : Nat → HomState
  | 0 => initialState
  | n + 1 => HomState.step haf f (states haf f n)

theorem states_strict {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (n : Nat) :
    Strict (states haf f n).val := by
  cases n with
  | zero => exact initialState.strict
  | succ n => exact (HomState.step haf f (states haf f n)).strict

theorem states_subseq_succ {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (n : Nat) :
    Subseq (states haf f (n + 1)).val (states haf f n).val := by
  exact HomState.step_subseq haf f (states haf f n)

theorem states_subseq_of_le {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) :
    ∀ i j, i ≤ j → Subseq (states haf f j).val (states haf f i).val := by
  intro i j hij
  induction hij with
  | refl => exact Subseq.refl _
  | @step j hij ih =>
      exact Subseq.trans (states_subseq_succ haf f j) ih

noncomputable def chosen {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) (n : Nat) : Nat :=
  (states haf f n).val (HomState.anchor haf f (states haf f n))

theorem chosen_strict {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) : Strict (chosen haf f) := by
  intro n
  let s := states haf f n
  let sNext := states haf f (n + 1)
  let a := HomState.anchor haf f s
  let b := HomState.anchor haf f sNext
  have hp := chooseInf_spec (HomState.anchor_inf haf f s) b
  have hab : a < HomState.tailIndices haf f s b := hp.2.1
  have hs := states_strict haf f n
  have hval := hs.strictMono a (HomState.tailIndices haf f s b) hab
  change s.val a < s.val (HomState.tailIndices haf f s b)
  exact hval

theorem chosen_subseq_after {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) {i j : Nat} (hij : i < j) :
    Subseq (states haf f j).val (states haf f (i + 1)).val := by
  apply states_subseq_of_le haf f (i + 1) j
  omega

theorem chosen_rel {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) {i j : Nat} (hij : i < j) :
    r (f (chosen haf f i)) (f (chosen haf f j)) := by
  obtain ⟨e, he, heq⟩ := chosen_subseq_after haf f hij
  have hrel := HomState.step_rel haf f (states haf f i) (e (HomState.anchor haf f (states haf f j)))
  have hjval := heq (HomState.anchor haf f (states haf f j))
  change r (f ((states haf f i).val (HomState.anchor haf f (states haf f i))))
      (f ((states haf f j).val (HomState.anchor haf f (states haf f j))))
  change r (f ((states haf f i).val (HomState.anchor haf f (states haf f i))))
      (f ((states haf f (i + 1)).val (e (HomState.anchor haf f (states haf f j))))) at hrel
  rw [← hjval] at hrel
  exact hrel

theorem AF.homogeneous {α : Type u} {r : α → α → Prop}
    (haf : AF r) (f : Nat → α) :
    ∃ g : Nat → Nat, Strict g ∧
      ∀ i j, i < j → r (f (g i)) (f (g j)) := by
  exact ⟨chosen haf f, chosen_strict haf f, fun i j hij => chosen_rel haf f hij⟩

theorem AF.inter {α : Type u} {r s : α → α → Prop}
    (hr : AF r) (hs : AF s) :
    AF (fun a b => r a b ∧ s a b) := by
  intro f
  obtain ⟨g, hg, hrg⟩ := AF.homogeneous hr f
  obtain ⟨i, j, hij, hsj⟩ := hs (fun n => f (g n))
  exact ⟨g i, g j, hg.strictMono i j hij, hrg i j hij, hsj⟩

theorem not_af_iff {α : Type u} {r : α → α → Prop} :
    ¬ AF r ↔ ∃ f : Nat → α, Bad r f := by
  constructor
  · intro h
    classical
    apply Classical.byContradiction
    intro h'
    exact h (fun f => Classical.byContradiction (fun hf =>
      h' ⟨f, fun i j hij hr => hf ⟨i, j, hij, hr⟩⟩))
  · rintro ⟨f, hf⟩ h
    obtain ⟨i, j, hij, hr⟩ := h f
    exact hf i j hij hr

namespace AF

theorem mono {α : Type u} {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b) (h : AF r) : AF s := by
  intro f
  obtain ⟨i, j, hij, hr⟩ := h f
  exact ⟨i, j, hij, hrs _ _ hr⟩

theorem pull {α β : Type u} {r : α → α → Prop}
    (h : AF r) (g : β → α) : AF (fun x y => r (g x) (g y)) := by
  intro f
  obtain ⟨i, j, hij, hr⟩ := h (fun n => g (f n))
  exact ⟨i, j, hij, hr⟩

theorem of_subrelation {α : Type u} {r s : α → α → Prop}
    (h : AF s) (hrs : ∀ a b, s a b → r a b) : AF r :=
  mono hrs h

/- A list-valued relation is the subsequence embedding relation.  The `skip`
   constructor drops a head of the target and `cons` matches the two heads. -/
inductive Emb {α : Type u} (r : α → α → Prop) : List α → List α → Prop where
  | nil : Emb r [] ys
  | skip : Emb r xs ys → Emb r xs (y :: ys)
  | cons : r x y → Emb r xs ys → Emb r (x :: xs) (y :: ys)

theorem Emb.refl {α : Type u} {r : α → α → Prop}
    (hrefl : ∀ a, r a a) : ∀ xs : List α, Emb r xs xs := by
  intro xs
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (hrefl x) ih

theorem Emb.nil_left {α : Type u} {r : α → α → Prop} (ys : List α) :
    Emb r [] ys := by
  exact .nil

theorem Emb.mono {α : Type u} {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b) {xs ys : List α}
    (h : Emb r xs ys) : Emb s xs ys := by
  revert s
  induction h with
  | nil =>
      intro s hrs
      exact .nil
  | skip h ih =>
      intro s hrs
      exact .skip (ih hrs)
  | cons hxy h ih =>
      intro s hrs
      exact .cons (hrs _ _ hxy) (ih hrs)

/- A useful finite pigeonhole lemma.  It is proved directly by induction on the
   finite list, avoiding any imported cardinality theorem. -/
theorem repeat_of_mem {α : Type u} {f : Nat → α} :
    ∀ xs : List α, (∀ n, f n ∈ xs) → ∃ i j, i < j ∧ f i = f j := by
  intro xs
  induction xs generalizing f with
  | nil =>
      intro h
      have := h 0
      simp at this
  | cons a xs ih =>
      intro hm
      by_cases ha : ∃ n, f n = a
      · obtain ⟨n, hn⟩ := ha
        by_cases hrep : ∃ i j, i < j ∧ f i = f j
        · exact hrep
        exfalso
        have hnot : ∀ i j, i < j → f i ≠ f j := by
          intro i j hij heq
          exact hrep ⟨i, j, hij, heq⟩
        have htail : ∀ k, f (n + k + 1) ∈ xs := by
          intro k
          have hk : f (n + k + 1) ≠ a := by
            intro heq
            have hidx : n < n + k + 1 := by omega
            exact hnot n (n + k + 1) hidx (hn.trans heq.symm)
          have hmem := hm (n + k + 1)
          simp only [List.mem_cons] at hmem
          rcases hmem with hmem | hmem
          · exact False.elim (hk hmem)
          · exact hmem
        obtain ⟨i, j, hij, heq⟩ := ih (f := fun k => f (n + k + 1)) htail
        exact hrep ⟨n + i + 1, n + j + 1, by omega, heq⟩
      · have htail : ∀ n, f n ∈ xs := by
          intro n
          have hmem := hm n
          simp only [List.mem_cons] at hmem
          rcases hmem with hmem | hmem
          · exact False.elim (ha ⟨n, hmem⟩)
          · exact hmem
        exact ih htail

theorem finite {α : Type u} {r : α → α → Prop}
    (xs : List α) (hall : ∀ a : α, a ∈ xs) (hdiag : ∀ a : α, r a a) : AF r := by
  intro f
  obtain ⟨i, j, hij, heq⟩ := repeat_of_mem (f := f) xs (fun n => hall (f n))
  exact ⟨i, j, hij, heq ▸ hdiag (f i)⟩

end AF
end Ticket
