import Ticket.Search

/-! Minimum-size certificates for the finite normal-goal search.

The certificate type is deliberately independent of `NF`.  A certificate
records only its root goal and the rule instance used at each node.  The
`best` function evaluates the finite rule list and keeps the least-size
successful certificate.  Its well-founded recursion is the same relation
used by `search`.
-/
namespace Ticket

inductive Cert where
  | zero (q : Goal)
  | one (q : Goal) (p : Cert)
  | two (q : Goal) (p r : Cert)
  deriving Repr

namespace Cert

def root : Cert → Goal
  | .zero q => q
  | .one q _ => q
  | .two q _ _ => q

def nodes : Cert → Nat
  | .zero _ => 1
  | .one _ p => p.nodes + 1
  | .two _ p q => p.nodes + q.nodes + 1

def check (r : Goal → List (List Goal)) : Cert → Bool
  | .zero q => [] ∈ r q
  | .one q p => [p.root] ∈ r q && p.check r
  | .two q p t => [p.root,t.root] ∈ r q && p.check r && t.check r

theorem check_zero (r : Goal → List (List Goal)) (q : Goal) :
    (Cert.zero q).check r = true ↔ [] ∈ r q := by simp [check]

theorem check_one (r : Goal → List (List Goal)) (q : Goal) (p : Cert) :
    (Cert.one q p).check r = true ↔ [p.root] ∈ r q ∧ p.check r = true := by
  simp [check]

theorem check_two (r : Goal → List (List Goal)) (q : Goal) (p t : Cert) :
    (Cert.two q p t).check r = true ↔
      [p.root,t.root] ∈ r q ∧ p.check r = true ∧ t.check r = true := by
  simp [check, and_assoc]

end Cert

def smaller (x y : Option Cert) : Option Cert :=
  match x, y with
  | none, z => z
  | z, none => z
  | some p, some q => if p.nodes ≤ q.nodes then some p else some q

def pick : List (Option Cert) → Option Cert
  | [] => none
  | x :: xs => smaller x (pick xs)

theorem smaller_left_spec (p : Cert) (q : Option Cert) :
    ∃ u, smaller (some p) q = some u ∧ u.nodes ≤ p.nodes := by
  cases q with
  | none => exact ⟨p, by simp [smaller], Nat.le_refl _⟩
  | some q =>
    by_cases e : p.nodes ≤ q.nodes
    · exact ⟨p, by simp [smaller,e], Nat.le_refl _⟩
    · exact ⟨q, by simp [smaller,e], Nat.le_of_not_ge e⟩

theorem smaller_right_spec (p : Option Cert) (q : Cert) :
    ∃ u, smaller p (some q) = some u ∧ u.nodes ≤ q.nodes := by
  cases p with
  | none => exact ⟨q, by simp [smaller], Nat.le_refl _⟩
  | some p =>
    by_cases e : p.nodes ≤ q.nodes
    · exact ⟨p, by simp [smaller,e], e⟩
    · exact ⟨q, by simp [smaller,e], Nat.le_refl _⟩

theorem pick_mem {xs : List (Option Cert)} {p : Cert}
    (h : some p ∈ xs) : ∃ q, pick xs = some q ∧ q.nodes ≤ p.nodes := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨u,hu,le⟩ := smaller_left_spec p (pick xs)
      exact ⟨u, by simpa [pick] using hu, le⟩
    · obtain ⟨q,hq,le⟩ := ih h
      obtain ⟨u,hu,le'⟩ := smaller_right_spec x q
      exact ⟨u, by simpa [pick,hq] using hu, Nat.le_trans le' le⟩

theorem smaller_mem {x y : Option Cert} {q : Cert}
    (h : smaller x y = some q) : x = some q ∨ y = some q := by
  cases x with
  | none =>
    cases y with
    | none => simp [smaller] at h
    | some y => exact .inr (by simpa [smaller] using h)
  | some x =>
    cases y with
    | none => exact .inl (by simpa [smaller] using h)
    | some y =>
      by_cases e : x.nodes ≤ y.nodes
      · exact .inl (by simpa [smaller,e] using h)
      · exact .inr (by simpa [smaller,e] using h)

theorem pick_mem_of_some {xs : List (Option Cert)} {q : Cert}
    (h : pick xs = some q) : some q ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    have e := smaller_mem (x := x) (y := pick xs) h
    rcases e with e|e
    · exact List.mem_cons.mpr (.inl e.symm)
    · exact List.mem_cons.mpr (.inr (ih e))

def assemble (q : Goal) (get : Goal → Option Cert) : List Goal → Option Cert
  | [] => some (.zero q)
  | [p] => (get p).map (.one q)
  | [p,t] => (get p).bind fun u => (get t).map (.two q u)
  | _ => none

theorem assemble_spec {q : Goal} {get : Goal → Option Cert} {ps : List Goal} {c : Cert}
    (h : assemble q get ps = some c) :
    (ps = [] ∧ c = .zero q) ∨
    (∃ p u, ps = [p] ∧ get p = some u ∧ c = .one q u) ∨
    (∃ p t u v, ps = [p,t] ∧ get p = some u ∧ get t = some v ∧ c = .two q u v) := by
  cases ps with
  | nil => simp [assemble] at h; exact .inl ⟨rfl,h.symm⟩
  | cons p ps =>
    cases ps with
    | nil =>
      cases hp : get p with
      | none => simp [assemble,hp] at h
      | some u =>
        have hc : c = .one q u := Option.some.inj (by simpa [assemble,hp] using h.symm)
        exact .inr (.inl ⟨p,u,rfl,hp,hc⟩)
    | cons t ps =>
      cases ps with
      | nil =>
        cases hp : get p with
        | none => simp [assemble,hp] at h
        | some u =>
          cases ht : get t with
          | none => simp [assemble,hp,ht] at h
          | some v =>
            have hc : c = .two q u v :=
              Option.some.inj (by simpa [assemble,hp,ht] using h.symm)
            exact .inr (.inr ⟨p,t,u,v,rfl,hp,ht,hc⟩)
      | cons a ps => simp [assemble] at h

def best (r : Goal → List (List Goal)) (s : Ctx) (h : History) (q : Goal) : Option Cert :=
  if _a : Allowed s h q then
    pick ((r q).map (assemble q (fun p => best r s (q :: h) p)))
  else none
termination_by (termination s).wrap h
decreasing_by
  all_goals
    change Next s (q :: h) h
    exact ⟨q,rfl,_a⟩

theorem best_le_candidate {r : Goal → List (List Goal)} {s : Ctx} {h : History} {q : Goal}
    (ha : Allowed s h q) {ps : List Goal} {t : Cert}
    (hm : ps ∈ r q)
    (ht : assemble q (fun p => best r s (q :: h) p) ps = some t) :
    ∃ c, best r s h q = some c ∧ c.nodes ≤ t.nodes := by
  rw [best]
  split
  · have hc : some t ∈ (r q).map (assemble q (fun p => best r s (q :: h) p)) :=
      List.mem_map.mpr ⟨ps,hm,ht⟩
    obtain ⟨c,hc',le⟩ := pick_mem hc
    exact ⟨c,hc',le⟩
  · contradiction

theorem best_zero {r : Goal → List (List Goal)} {s : Ctx} {h : History} {q : Goal}
    (ha : Allowed s h q) (hm : [] ∈ r q) :
    ∃ c, best r s h q = some c ∧ c.nodes ≤ 1 := by
  obtain ⟨c,hc,le⟩ :=
    best_le_candidate (t := .zero q) ha hm (by simp [assemble])
  exact ⟨c,hc,by simpa [Cert.nodes] using le⟩

theorem best_one {r : Goal → List (List Goal)} {s : Ctx} {h : History} {q p : Goal}
    (ha : Allowed s h q) (hm : [p] ∈ r q)
    {u : Cert} (hu : best r s (q :: h) p = some u) :
    ∃ c, best r s h q = some c ∧ c.nodes ≤ u.nodes + 1 := by
  obtain ⟨c,hc,le⟩ :=
    best_le_candidate (t := .one q u) ha hm (by simp [assemble,hu])
  exact ⟨c,hc,by simpa [Cert.nodes] using le⟩

theorem best_two {r : Goal → List (List Goal)} {s : Ctx} {h : History}
    {q p t : Goal} (ha : Allowed s h q) (hm : [p,t] ∈ r q)
    {u v : Cert} (hu : best r s (q :: h) p = some u)
    (hv : best r s (q :: h) t = some v) :
    ∃ c, best r s h q = some c ∧ c.nodes ≤ u.nodes + v.nodes + 1 := by
  obtain ⟨c,hc,le⟩ :=
    best_le_candidate (t := .two q u v) ha hm (by simp [assemble,hu,hv])
  exact ⟨c,hc,by simpa [Cert.nodes] using le⟩

theorem best_sound {r : Goal → List (List Goal)} {s : Ctx} {h : History} {q : Goal}
    {c : Cert} (hb : best r s h q = some c) :
    c.root = q ∧ c.check r = true := by
  induction h using (termination s).induction generalizing q c with
  | h h ih =>
    rw [best] at hb
    split at hb <;> rename_i a
    · have hd : some c ∈ (r q).map (assemble q (fun p => best r s (q :: h) p)) :=
        pick_mem_of_some hb
      obtain ⟨ps,hps,he⟩ := List.mem_map.mp hd
      obtain hz|ho|ht := assemble_spec he
      · obtain ⟨rfl,rfl⟩ := hz
        exact ⟨rfl,by simp [Cert.check,hps]⟩
      · obtain ⟨p,u,rfl,hu,rfl⟩ := ho
        have cu := ih _ ⟨q,rfl,a⟩ hu
        exact ⟨rfl,by simp [Cert.check,hps,cu.1,cu.2]⟩
      · obtain ⟨p,t,u,v,rfl,hu,hv,rfl⟩ := ht
        have cu := ih _ ⟨q,rfl,a⟩ hu
        have cv := ih _ ⟨q,rfl,a⟩ hv
        exact ⟨rfl,by simp [Cert.check,hps,cu.1,cu.2,cv.1,cv.2]⟩
    · simp at hb

end Ticket
