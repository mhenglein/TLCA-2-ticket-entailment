import Ticket.Sharp
import Ticket.Generated

/-! The distinguishing test is a typed head applied to alternating atoms. -/
namespace Ticket.TypedSharp

def p : Ty := .atom 0
def a : Ty := .atom 1
def b : Ty := .atom 2
def c : Ty := p ⟶ p

def t (m : Nat) : Ctx := Ticket.Sharp.alt a b (m - 1)
def pairs (n : Nat) : Ctx := Ticket.Sharp.pairs a b n

def H (m : Nat) : Ty := (t m).reverse.foldr (· ⟶ ·) c

def source (m : Nat) : Ctx := pairs (m - 1) ++ t m ++ [H m] ++ pairs m
def target (m : Nat) : Ctx := pairs (m - 1) ++ [H m] ++ pairs m

def chain_tags : Ctx → Ty → Ctx
  | [], _ => []
  | x :: xs, base => base :: chain_tags xs (x ⟶ base)

def rdepth : Ty → Nat
  | .atom _ => 0
  | .arr _ b => rdepth b + 1

theorem alt_mem (n : Nat) : Ticket.Sharp.alt a b n ⊆ [a,b] := by
  exact (Ticket.Sharp.binary a b n).1

theorem pairs_mem (n : Nat) : pairs n ⊆ [a,b] := by
  exact (Ticket.Sharp.binary a b n).2

theorem depth_fold (z : Ctx) : rdepth (z.foldr (· ⟶ ·) c) = z.length + 1 := by
  induction z with
  | nil => rfl
  | cons _ _ ih => simp [rdepth,ih]

theorem H_ne (m : Nat) : H m ≠ a ∧ H m ≠ b := by
  constructor <;> intro e <;>
    have g := congrArg rdepth e <;>
    simp only [H,depth_fold,a,b,rdepth,Nat.succ_ne_zero] at g

theorem not_marker {m : Nat} {xs : Ctx} (h : xs ⊆ [a,b]) :
    ∀ q ∈ xs, q ≠ H m := by
  intro q i e
  have j := h i
  rw [e] at j
  simp [H_ne] at j

theorem sublist_append_split {u x y : Ctx} (h : u.Sublist (x ++ y)) :
    ∃ u₁ u₂, u = u₁ ++ u₂ ∧ u₁.Sublist x ∧ u₂.Sublist y := by
  induction x generalizing u with
  | nil =>
    simp only [List.nil_append] at h
    exact ⟨[], u, by simp, List.nil_sublist _, h⟩
  | cons z x ih =>
    cases h with
    | cons _ h =>
      obtain ⟨u₁,u₂,e,h₁,h₂⟩ := ih h
      exact ⟨u₁,u₂,e,.cons z h₁,h₂⟩
    | cons_cons _ h =>
      obtain ⟨u₁,u₂,e,h₁,h₂⟩ := ih h
      refine ⟨z :: u₁,u₂,?_,.cons_cons z h₁,h₂⟩
      simp [e, List.cons_append]

theorem append_insert_sublist (l ins r : Ctx) :
    (l ++ r).Sublist (l ++ ins ++ r) := by
  induction l with
  | nil => exact List.sublist_append_right ins r
  | cons z l ih =>
    exact .cons_cons z ih

theorem target_sublist_source (m : Nat) : (target m).Sublist (source m) := by
  unfold target source
  simpa only [List.append_assoc] using
    (append_insert_sublist (pairs (m - 1)) (t m) ([H m] ++ pairs m))

theorem source_ext_target {m : Nat} (hm : 1 ≤ m) : Ext m (source m) (target m) := by
  intro u hu hsub
  have hleft : pairs (m - 1) ++ t m ⊆ [a,b] := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact pairs_mem _ hz
    · exact alt_mem _ hz
  have hsource : source m =
      (pairs (m - 1) ++ t m) ++ ([H m] ++ pairs m) := by
    simp [source, List.append_assoc]
  rw [hsource] at hsub
  obtain ⟨u₀,u' , eu, hu₀, hu'⟩ := sublist_append_split hsub
  obtain ⟨u₁,u₂,eu',hu₁,hu₂⟩ := sublist_append_split hu'
  cases u₁ with
  | nil =>
    have eu₂ : u' = u₂ := by simpa using eu'
    have eu0 : u = u₀ ++ u₂ := by simpa [eu₂] using eu
    have hmem : u ⊆ [a,b] := by
      intro z hz
      rw [eu0] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hleft (hu₀.mem hz)
      · exact pairs_mem _ (hu₂.mem hz)
    have hp := Ticket.Sharp.any_binary a b m (by simpa [eu0] using hu) hmem
    have ht : (pairs m).Sublist ((pairs (m - 1) ++ [H m]) ++ pairs m) :=
      List.sublist_append_right _ _
    exact hp.trans ht
  | cons z zs =>
    have eu₁ : z :: zs = [H m] := by
      cases hu₁ with
      | cons _ h => cases h
      | cons_cons _ h => cases h; rfl
    have ez : z = H m := by simpa using congrArg List.head? eu₁
    have ezs : zs = [] := by simpa using congrArg List.tail eu₁
    subst z
    subst zs
    have eu'': u = u₀ ++ [H m] ++ u₂ := by
      simpa [eu', List.append_assoc] using eu
    have hlen₀ : u₀.length ≤ m - 1 := by
      rw [eu''] at hu
      simp only [List.length_append, List.length_cons, List.length_nil] at hu
      omega
    have hlen₂ : u₂.length ≤ m := by
      rw [eu''] at hu
      simp only [List.length_append, List.length_cons, List.length_nil] at hu
      omega
    have hmem₀ : u₀ ⊆ [a,b] := by
      intro q hq
      exact hleft (hu₀.mem hq)
    have hmem₂ : u₂ ⊆ [a,b] := by
      intro q hq
      exact pairs_mem _ (hu₂.mem hq)
    have hs₀ := Ticket.Sharp.any_binary a b (m - 1) hlen₀ hmem₀
    have hs₂ := Ticket.Sharp.any_binary a b m hlen₂ hmem₂
    have hpre : (u₀ ++ [H m]).Sublist (pairs (m - 1) ++ [H m]) :=
      hs₀.append (.refl _)
    have hall : ((u₀ ++ [H m]) ++ u₂).Sublist
        ((pairs (m - 1) ++ [H m]) ++ pairs m) := hpre.append hs₂
    simpa [eu'', List.append_assoc, target] using hall

theorem target_ext_source {m : Nat} : Ext m (target m) (source m) := by
  intro u _ h
  exact h.trans (target_sublist_source m)

theorem equal_profiles {m : Nat} (hm : 1 ≤ m) :
    Ext m (source m) (target m) ∧ Ext m (target m) (source m) :=
  ⟨source_ext_target hm, target_ext_source⟩

theorem marker_prefix {x : Ty} {u v z : Ctx}
    (hu : ∀ q ∈ u, q ≠ x) (hv : ∀ q ∈ v, q ≠ x) (hz : ∀ q ∈ z, q ≠ x)
    (h : (u ++ [x]).Sublist (v ++ [x] ++ z)) : u.Sublist v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => exact List.nil_sublist _
    | cons q u =>
      simp only [List.cons_append, List.nil_append] at h
      cases h with
      | cons _ h =>
        have hmem : x ∈ (q :: u) ++ [x] := by simp
        exact (hz x (h.mem hmem) rfl).elim
      | cons_cons _ h =>
        exact (hu x (by simp) rfl).elim
  | cons q v ih =>
    cases u with
    | nil => exact List.nil_sublist _
    | cons r u =>
      simp only [List.cons_append, List.append_assoc] at h
      cases h with
      | cons _ h =>
        have hh : ((r :: u) ++ [x]).Sublist (v ++ [x] ++ z) := by
          simpa [List.append_assoc] using h
        exact .cons q (ih (u := r :: u) hu (by
          intro y hy
          exact hv y (by simp [hy])) hh)
      | cons_cons _ h =>
        have hh : (u ++ [x]).Sublist (v ++ [x] ++ z) := by
          simpa [List.append_assoc] using h
        exact .cons_cons q (ih (u := u) (by
          intro y hy
          exact hu y (by simp [hy])) (by
            intro y hy
            exact hv y (by simp [hy])) hh)

theorem test_not_target (m : Nat) {xs : Ctx} (hs : ∀ q ∈ xs, q ≠ H m) :
    ¬ (t m ++ [H m]).Sublist (target m ++ xs) := by
  intro h
  have last : ∀ q ∈ pairs m ++ xs, q ≠ H m := by
    intro q i
    exact (List.mem_append.mp i).elim (not_marker (pairs_mem m) q) (hs q)
  have i := marker_prefix (not_marker (alt_mem (m-1))) (not_marker (pairs_mem (m-1)))
    last (by simpa only [target,List.append_assoc,t] using h)
  exact Sharp.no_alt a b _ (by decide) i

theorem reduced_test {m : Nat} (_hm : 1 ≤ m) :
    Reduced (t m ++ [H m]) := by
  have hne : a ≠ b := by
    intro e
    simp [a, b] at e
  have hr : Reduced (t m) := Ticket.Sharp.alt_reduced a b (m - 1) hne
  have hmem : ∀ q ∈ t m, q ≠ H m := not_marker (alt_mem _)
  have reduced_append : ∀ xs : Ctx, Reduced xs →
      (∀ q ∈ xs, q ≠ H m) → Reduced (xs ++ [H m]) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _
      change none ≠ some (H m) ∧ True
      constructor
      · intro e; cases e
      · trivial
    | cons q qs ih =>
      cases qs with
      | nil =>
        intro _ hmem'
        simp only [List.cons_append, List.nil_append, Reduced, List.head?_cons]
        refine ⟨?_, by simp⟩
        intro e
        exact hmem' q (by simp) (Option.some.inj e).symm
      | cons r rs =>
        intro hr hmem'
        have hq : r ≠ q := by simpa [Reduced] using hr.1
        have hrest : Reduced (r :: rs) := hr.2
        have hmemrest : ∀ z ∈ r :: rs, z ≠ H m := by
          intro z hz
          exact hmem' z (by simp [hz])
        have hi : Reduced ((r :: rs) ++ [H m]) := ih hrest hmemrest
        refine ⟨?_, hi⟩
        intro e
        apply hq
        exact Option.some.inj (by simpa using e)
  exact reduced_append (t m) hr hmem

def chain_forest : Ctx → Ty → F
  | [], base => .leaf base
  | x :: xs, base => .node base (chain_forest xs (x ⟶ base)) (.leaf x)

theorem chain_tags_length (xs : Ctx) (base : Ty) :
    (chain_tags xs base).length = xs.length := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => simp [chain_tags, ih]

theorem chain_tags_lower (xs : Ctx) (base lo q : Ty)
    (hlo : rdepth lo < rdepth base)
    (hq : q ∈ chain_tags xs base) : rdepth lo < rdepth q := by
  induction xs generalizing base lo with
  | nil => cases hq
  | cons x xs ih =>
    simp only [chain_tags, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hlo
    · have hb : rdepth base < rdepth (x ⟶ base) := by simp [rdepth]
      exact Nat.lt_trans hlo (ih (base := x ⟶ base) (lo := base) hb hq)

theorem chain_tags_nodup (xs : Ctx) (base : Ty) :
    (chain_tags xs base).Nodup := by
  induction xs generalizing base with
  | nil => simp [chain_tags]
  | cons x xs ih =>
    simp only [chain_tags, List.nodup_cons]
    refine ⟨?_, ih (base := x ⟶ base)⟩
    intro hq
    have hb : rdepth base < rdepth (x ⟶ base) := by simp [rdepth]
    have hq' := chain_tags_lower xs (x ⟶ base) base _ hb hq
    exact (Nat.ne_of_lt hq') rfl

theorem chain_tags_tags (xs : Ctx) (base : Ty) :
    Tags (chain_tags xs base) (chain_forest xs base) := by
  induction xs generalizing base with
  | nil =>
    intro _ _ _ h
    cases h
  | cons x xs ih =>
    intro c u v h
    cases h with
    | here => simp [chain_tags]
    | nl h => exact List.mem_cons_of_mem _ (ih (x ⟶ base) h)
    | nr h => cases h

theorem chain_run_squeeze (xs : Ctx) (base : Ty)
    (nd : (chain_tags xs base).Nodup) {u : Ctx}
    (h : Run (chain_forest xs base) u) :
    Squeeze (xs ++ [xs.reverse.foldr (· ⟶ ·) base]) u := by
  induction xs generalizing base u with
  | nil =>
    cases h
    exact .refl _
  | cons x xs ih =>
    have nd' : (chain_tags xs (x ⟶ base)).Nodup := by
      exact (List.nodup_cons.mp nd).2
    cases h with
    | node under l r rm =>
      cases under with
      | nl j =>
        have hj : base ∈ chain_tags xs (x ⟶ base) :=
          chain_tags_tags xs (x ⟶ base) j
        exact ((List.nodup_cons.mp nd).1 hj).elim
      | nr j => cases j
      | here =>
        cases r
        cases rm with
        | right d =>
          rw [← d.nilR]
          apply Squeeze.keep
          simpa [List.reverse_cons, List.foldr, List.append_assoc] using
            (ih (x ⟶ base) nd' l)
        | both d =>
          rw [← d.nilR]
          apply Squeeze.share
          simpa [List.reverse_cons, List.foldr, List.append_assoc] using
            (ih (x ⟶ base) nd' l)

theorem chain_run_rigid {m : Nat} (hm : 1 ≤ m) {u : Ctx}
    (h : Run (chain_forest (t m) c) u) :
    u = t m ++ [H m] := by
  exact (Reduced.rigid (reduced_test hm)
    (chain_run_squeeze (t m) c (chain_tags_nodup _ _ ) h)).symm

theorem chain_generated (xs : Ctx) (base : Ty) :
    ∃ n, Generated true (xs ++ [xs.reverse.foldr (· ⟶ ·) base]) base n
      (chain_forest xs base) := by
  induction xs generalizing base with
  | nil => exact ⟨1, .var⟩
  | cons x xs ih =>
    obtain ⟨n, h⟩ := ih (base := x ⟶ base)
    refine ⟨n + 2 + 1, ?_⟩
    simpa [chain_forest, List.reverse_cons, List.foldr, List.append_assoc] using
      (Generated.app h (.neu .var) (.right (Merge.empty _)))

theorem typed_chain (hm : 1 ≤ m) :
    ∃ (ts : Ctx) (f : F) (n : Nat),
      ts.Nodup ∧ ts.length = m ∧ c ∈ ts ∧ Tags ts f ∧
      Generated true (t m ++ [H m]) c n f ∧
      (∀ u, Run f u → u = t m ++ [H m]) := by
  let ts := chain_tags (t m) c
  let f := chain_forest (t m) c
  obtain ⟨n, hn⟩ := chain_generated (t m) c
  refine ⟨ts, f, n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact chain_tags_nodup _ _
  · have htlen : (t m).length = m := by
      simp only [t, Ticket.Sharp.alt_length]
      omega
    simp [ts, chain_tags_length, htlen]
  · have h : (t m).length = m := by
      simp only [t,Sharp.alt_length]
      omega
    unfold ts
    cases e : t m with
    | nil => rw [e] at h; simp at h; omega
    | cons => simp [chain_tags]
  · exact chain_tags_tags _ _
  · simpa [f, H]
      using hn
  · intro u hu
    exact chain_run_rigid hm hu

end Ticket.TypedSharp
