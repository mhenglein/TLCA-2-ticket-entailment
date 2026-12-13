import Ticket.Use

/-! Bridge the occurrence-sensitive atomic-body formulation to closed
implicational provability.  The numbered scope remembers which occurrence of
an equal-typed variable is being used. -/
namespace Ticket.Body

open Ticket.Boundary

variable {ι : Type} [DecidableEq ι]

def mark (env : List ι) (ty : ι → Ty) (x : ι) : Nat × Ty :=
  (env.length - env.idxOf x, ty x)

def full (env : List ι) (ty : ι → Ty) : Scope :=
  env.map (mark env ty)

def marks (env : List ι) (ty : ι → Ty) (w : List ι) : Scope :=
  w.map (mark env ty)

def support (env : List ι) (ty : ι → Ty) (w : List ι) : Scope :=
  (full env ty).filter (fun q => decide (q ∈ marks env ty w))

theorem beq_false_of_ne {x y : ι} (hxy : x ≠ y) : (x == y) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hxy (beq_iff_eq.mp h)

theorem mark_mem_full {env : List ι} {ty : ι → Ty} {x : ι}
    (hx : x ∈ env) : mark env ty x ∈ full env ty := by
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

theorem mark_idx_le {env : List ι} {ty : ι → Ty} {x y : ι}
    (_hx : x ∈ env) (_hy : y ∈ env)
    (h : env.idxOf y ≤ env.idxOf x) :
    (mark env ty x).1 ≤ (mark env ty y).1 := by
  exact Nat.sub_le_sub_left h _

theorem mark_idx_of_level {env : List ι} {ty : ι → Ty} {x y : ι}
    (hx : x ∈ env) (hy : y ∈ env)
    (h : (mark env ty x).1 ≤ (mark env ty y).1) :
    env.idxOf y ≤ env.idxOf x := by
  have hx' := List.idxOf_lt_length_of_mem hx
  have hy' := List.idxOf_lt_length_of_mem hy
  dsimp [mark] at h
  omega

theorem mark_cons_of_ne {env : List ι} {ty : ι → Ty} {x y : ι}
    (hxy : x ≠ y) :
    mark (x :: env) ty y = mark env ty y := by
  simp [mark, List.idxOf_cons, beq_false_of_ne hxy]

theorem map_mark_cons {env : List ι} {ty : ι → Ty} {x : ι}
    (nd : (x :: env).Nodup) :
    List.map (mark (x :: env) ty) env = List.map (mark env ty) env := by
  apply List.map_congr_left
  intro y hy
  apply mark_cons_of_ne
  intro e
  subst y
  exact (List.nodup_cons.mp nd).1 hy

theorem full_desc {env : List ι} {ty : ι → Ty} (nd : env.Nodup) :
    Descending (full env ty) := by
  induction env with
  | nil => simp [full, Descending]
  | cons x env ih =>
      have nd' : env.Nodup := nd.tail
      rw [full, List.map]
      apply List.pairwise_cons.mpr
      constructor
      · intro q hq
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
        have hxy : x ≠ y := by
          intro e
          subst y
          exact (List.nodup_cons.mp nd).1 hy
        have hy' := List.idxOf_lt_length_of_mem hy
        simp [mark, List.idxOf_cons, beq_false_of_ne hxy]
        omega
      · rw [map_mark_cons nd]
        exact ih nd'

theorem descending_nodup {z : Scope} (h : Descending z) : z.Nodup := by
  induction z with
  | nil => simp
  | cons q z ih =>
      apply List.nodup_cons.mpr
      constructor
      · intro hq
        exact Nat.lt_irrefl _ ((List.pairwise_cons.mp h).1 _ hq)
      · exact ih (List.pairwise_cons.mp h).2

theorem full_nodup {env : List ι} {ty : ι → Ty} (nd : env.Nodup) :
    (full env ty).Nodup := descending_nodup (full_desc nd)

theorem filter_eq_nil_of_not_mem {α : Type} [DecidableEq α]
    {xs : List α} {a : α} (h : a ∉ xs) :
    xs.filter (fun q => decide (q = a)) = [] := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      have hb : b ≠ a := by
        intro e
        exact h (by simp [e])
      have htail : a ∉ xs := by
        intro ha
        exact h (by simp [ha])
      rw [List.filter_cons_of_neg]
      · exact ih htail
      · simp only [decide_eq_true_eq]
        exact hb

theorem filter_eq_singleton_of_nodup {α : Type} [DecidableEq α]
    {xs : List α} {a : α} (nd : xs.Nodup) (ha : a ∈ xs) :
    xs.filter (fun q => decide (q = a)) = [a] := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
      by_cases e : b = a
      · subst b
        rw [List.filter_cons_of_pos]
        · simp only [List.cons.injEq, true_and]
          exact filter_eq_nil_of_not_mem (List.nodup_cons.mp nd).1
        · simp only [decide_eq_true_eq]
      · have htail : a ∈ xs := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact False.elim (e rfl)
          · exact h
        have ndtail := (List.nodup_cons.mp nd).2
        rw [List.filter_cons_of_neg]
        · exact ih ndtail htail
        · simp only [decide_eq_true_eq]
          exact e

theorem support_mem {env : List ι} {ty : ι → Ty} {w : List ι} {q : Nat × Ty} :
    q ∈ support env ty w ↔ q ∈ full env ty ∧ q ∈ marks env ty w := by
  simp [support, decide_eq_true_eq]

theorem support_sublist_full {env : List ι} {ty : ι → Ty} {w : List ι} :
    (support env ty w).Sublist (full env ty) := by
  exact List.filter_sublist

theorem support_desc {env : List ι} {ty : ι → Ty} {w : List ι}
    (nd : env.Nodup) : Descending (support env ty w) := by
  exact List.Pairwise.filter _ (full_desc nd)

theorem filter_mono_sublist {α : Type} {p q : α → Bool} {xs : List α}
    (h : ∀ x, p x = true → q x = true) :
    (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
      by_cases hp : p x = true
      · have hq : q x = true := h x hp
        simpa [List.filter, hp, hq] using (List.Sublist.cons_cons x ih)
      · by_cases hq : q x = true
        · simpa [List.filter, hp, hq] using (List.Sublist.cons x ih)
        · simpa [List.filter, hp, hq] using ih

theorem support_sublist_of_subset {env : List ι} {ty : ι → Ty}
    {w v : List ι} (h : w ⊆ v) :
    (support env ty w).Sublist (support env ty v) := by
  unfold support
  apply filter_mono_sublist
  intro q hq
  simp only [decide_eq_true_eq] at hq ⊢
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact List.mem_map.mpr ⟨x, h hx, rfl⟩

theorem support_eq_full_of_subset {env : List ι} {ty : ι → Ty}
    {w : List ι} (h : env ⊆ w) : support env ty w = full env ty := by
  apply List.filter_eq_self.mpr
  intro q hq
  simp only [decide_eq_true_eq]
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact List.mem_map.mpr ⟨x, h hx, rfl⟩

theorem types_full {env : List ι} {ty : ι → Ty} :
    types (full env ty) = env.map ty := by
  simp [full, types, mark]

theorem support_singleton {env : List ι} {ty : ι → Ty} {x : ι}
    (nd : env.Nodup) (hx : x ∈ env) :
    support env ty [x] = [mark env ty x] := by
  unfold support marks
  simp only [List.map, List.mem_singleton]
  exact filter_eq_singleton_of_nodup (full_nodup nd) (mark_mem_full hx)

theorem Use.nonempty {env : List ι} {ty : ι → Ty} {a : Ty} {w : List ι}
    (h : Use env ty a w) : w ≠ [] := by
  induction h with
  | var => simp
  | app _ _ _ ih jh => simp [ih, jh]

theorem Use.env_mem {env : List ι} {ty : ι → Ty} {a : Ty} {w : List ι}
    (h : Use env ty a w) : ∀ x ∈ w, x ∈ env := by
  induction h with
  | var hx =>
      intro y hy
      simp only [List.mem_singleton] at hy
      subst y
      exact hx
  | app _ _ _ ih jh =>
      intro x hx
      simp only [List.mem_append] at hx
      cases hx with
      | inl hx => exact ih x hx
      | inr hx => exact jh x hx

theorem Use.support_nonempty {env : List ι} {ty : ι → Ty} {a : Ty} {w : List ι}
    (h : Use env ty a w) : support env ty w ≠ [] := by
  obtain ⟨x, hx, rfl⟩ := List.exists_cons_of_ne_nil h.nonempty
  have hxenv : x ∈ env := h.env_mem x (by simp)
  apply List.ne_nil_of_mem
  apply support_mem.mpr
  constructor
  · exact mark_mem_full hxenv
  · exact List.mem_map.mpr ⟨x, by simp, rfl⟩

theorem descending_head_le {q : Nat × Ty} {z : Scope}
    (h : Descending (q :: z)) {p : Nat × Ty} (hp : p ∈ q :: z) :
    p.1 ≤ q.1 := by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_cons.mp h).1 _ hp)

theorem support_level_le_head_right {env : List ι} {ty : ι → Ty}
    {l r : List ι} {q qr : Nat × Ty} {zr : Scope}
    (fit : Fits env l r)
    (nd : env.Nodup)
    (hl : ∀ x ∈ l, x ∈ env) (hr : ∀ x ∈ r, x ∈ env)
    (hqr : qr :: zr = support env ty r)
    (hq : q ∈ support env ty l) : q.1 ≤ qr.1 := by
  obtain ⟨x, hxl, hqx⟩ := List.mem_map.mp (support_mem.mp hq).2
  obtain ⟨y, hyr, hxy⟩ := fit x hxl
  have hxenv := hl x hxl
  have hyenv := hr y hyr
  have hqy : mark env ty y ∈ support env ty r := support_mem.mpr ⟨
    mark_mem_full hyenv, List.mem_map.mpr ⟨y, hyr, rfl⟩⟩
  have hqle : q.1 ≤ (mark env ty y).1 := by
    rw [← hqx]
    exact mark_idx_le hxenv hyenv hxy
  have hdesc : Descending (qr :: zr) := by
    rw [hqr]
    exact support_desc nd
  have hmem : mark env ty y ∈ qr :: zr := by
    rw [hqr]
    exact hqy
  have hhead : (mark env ty y).1 ≤ qr.1 := descending_head_le hdesc hmem
  exact Nat.le_trans hqle hhead

theorem sublist_cons_of_mem {α : Type} [DecidableEq α]
    {a : α} {z u : List α} (nd : (a :: z).Nodup)
    (hsub : u.Sublist (a :: z)) (ha : a ∈ u) :
    ∃ v, u = a :: v ∧ v.Sublist z := by
  cases hsub with
  | cons b h =>
      have hnot : a ∉ z := (List.nodup_cons.mp nd).1
      exact False.elim (hnot (h.subset ha))
  | cons_cons b h => exact ⟨_, rfl, h⟩

theorem sublist_eq_of_subset {α : Type} [DecidableEq α]
    {z u : List α} (nd : z.Nodup) (hsub : u.Sublist z) (hmem : z ⊆ u) :
    u = z := by
  induction z generalizing u with
  | nil =>
      cases hsub
      rfl
  | cons a z ih =>
      obtain ⟨v, rfl, hv⟩ := sublist_cons_of_mem nd hsub
        (hmem List.mem_cons_self)
      have hz : z.Nodup := (List.nodup_cons.mp nd).2
      have hztail : z ⊆ v := by
        intro x hx
        have hxu := hmem (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hxu with rfl | hxu
        · exact False.elim ((List.nodup_cons.mp nd).1 hx)
        · exact hxu
      have heq := ih hz hv hztail
      simp [heq]

theorem support_union_mem {env : List ι} {ty : ι → Ty}
    {l r : List ι} {q : Nat × Ty}
    (hq : q ∈ support env ty (l ++ r)) :
    q ∈ support env ty l ∨ q ∈ support env ty r := by
  have hfull := (support_mem.mp hq).1
  obtain ⟨x, hx, hqx⟩ := List.mem_map.mp (support_mem.mp hq).2
  rcases List.mem_append.mp hx with hx | hx
  · exact Or.inl (support_mem.mpr ⟨hfull, List.mem_map.mpr ⟨x, hx, hqx⟩⟩)
  · exact Or.inr (support_mem.mpr ⟨hfull, List.mem_map.mpr ⟨x, hx, hqx⟩⟩)

theorem use_has {env : List ι} {ty : ι → Ty} {a : Ty} {w : List ι}
    (nd : env.Nodup) (h : Use env ty a w) :
    ∃ t, Boundary.Has env.length t true (support env ty w) a := by
  induction h with
  | @var x hx =>
      refine ⟨.var (mark env ty x).1, ?_⟩
      rw [support_singleton nd hx]
      exact .var
  | @app a b l r f g fit ihf ihg =>
      obtain ⟨tf, hf⟩ := ihf
      obtain ⟨tg, hg⟩ := ihg
      obtain ⟨xl, zl, hzl⟩ := List.exists_cons_of_ne_nil f.support_nonempty
      obtain ⟨xr, zr, hzr⟩ := List.exists_cons_of_ne_nil g.support_nonempty
      rw [hzl] at hf
      rw [hzr] at hg
      have il : (xl :: zl).Sublist (support env ty (l ++ r)) := by
        rw [← hzl]
        exact support_sublist_of_subset (by
          intro x hx
          exact List.mem_append.mpr (.inl hx))
      have ir : (xr :: zr).Sublist (support env ty (l ++ r)) := by
        rw [← hzr]
        exact support_sublist_of_subset (by
          intro x hx
          exact List.mem_append.mpr (.inr hx))
      have lev := support_level_le_head_right (env := env) (ty := ty)
        (l := l) (r := r) (q := xl) (qr := xr) (zr := zr)
        fit nd f.env_mem g.env_mem hzr.symm (by
        rw [hzl]
        simp)
      obtain ⟨u, hu, e⟩ :=
        (newest_iff (support_desc nd) il ir).mp lev
      have parent_mem : support env ty (l ++ r) ⊆ u := by
        intro q hq
        rcases support_union_mem hq with hq | hq
        · apply (e.members q).mpr
          exact .inl (by rw [← hzl]; exact hq)
        · apply (e.members q).mpr
          exact .inr (by rw [← hzr]; exact hq)
      have eu : u = support env ty (l ++ r) :=
        sublist_eq_of_subset (descending_nodup (support_desc nd)) hu parent_mem
      refine ⟨Boundary.Term.app tf tg, ?_⟩
      rw [← eu]
      exact .app hf (.neu hg) e

theorem Use.toNF {env : List ι} {ty : ι → Ty} {a : Ty} {w : List ι}
    (nd : env.Nodup) (h : Use env ty a w) :
    ∃ t n, Boundary.Has env.length t true (support env ty w) a ∧
      NF true (types (support env ty w)) a n ∧
      t.size ≤ n ∧ n + 1 ≤ 2 * t.size := by
  obtain ⟨t, ht⟩ := use_has nd h
  obtain ⟨n, hn, hsize, hbound⟩ := ht.normal
  exact ⟨t, n, ht, hn, hsize, by simpa using hbound⟩

theorem covers_prov {env : List ι} {ty : ι → Ty} {p : Nat}
    (nd : env.Nodup) (h : Covers env ty (.atom p)) :
    Prov (close (env.map ty) (.atom p)) := by
  obtain ⟨w, hw, hsub⟩ := h
  obtain ⟨t, ht⟩ := use_has nd hw
  obtain ⟨n, pn, _, _⟩ := (Boundary.Has.neu ht).normal
  rw [support_eq_full_of_subset hsub, types_full] at pn
  exact pn.sound

omit [DecidableEq ι] in
theorem binders_close {env : List ι} {ty : ι → Ty} {p : Nat} :
    Boundary.binders (close (env.map ty) (.atom p)) = env.map ty := by
  have aux : ∀ (xs : List ι) (a : Ty),
      Boundary.binders (close (xs.map ty) a) =
        Boundary.binders a ++ xs.map ty := by
    intro xs
    induction xs with
    | nil => intro a; simp [close]
    | cons x xs ih =>
        intro a
        simp only [List.map, close]
        rw [ih]
        simp [Boundary.binders, List.append_assoc]
  simpa [Boundary.binders] using aux env (.atom p)

omit [DecidableEq ι] in
theorem result_close {env : List ι} {ty : ι → Ty} {p : Nat} :
    Boundary.result (close (env.map ty) (.atom p)) = .atom p := by
  have aux : ∀ (xs : List ι) (a : Ty),
      Boundary.result (close (xs.map ty) a) = Boundary.result a := by
    intro xs
    induction xs with
    | nil => intro a; rfl
    | cons x xs ih =>
        intro a
        simp only [List.map, close]
        exact ih (ty x ⟶ a)
  simpa [Boundary.result] using aux env (.atom p)

theorem full_low {env : List ι} {ty : ι → Ty}
    (lo : ∀ x ∈ env, (ty x).order ≤ 1) :
    ∀ q ∈ full env ty, q.2.order ≤ 1 := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact lo x hx

theorem idxOf_inj_of_nodup {env : List ι} (nd : env.Nodup)
    {x y : ι} (hx : x ∈ env) (hy : y ∈ env)
    (h : env.idxOf x = env.idxOf y) : x = y := by
  induction env generalizing x y with
  | nil => contradiction
  | cons z env ih =>
      have nd' := (List.nodup_cons.mp nd).2
      by_cases hzx : z = x
      · by_cases hzy : z = y
        · exact hzx.symm.trans hzy
        · have hzero : (z :: env).idxOf x = 0 := by simp [hzx]
          have hpos : (z :: env).idxOf y = env.idxOf y + 1 := by
            simp [List.idxOf_cons, beq_false_of_ne hzy]
          omega
      · by_cases hzy : z = y
        · have hzero : (z :: env).idxOf y = 0 := by simp [hzy]
          have hpos : (z :: env).idxOf x = env.idxOf x + 1 := by
            simp [List.idxOf_cons, beq_false_of_ne hzx]
          omega
        · apply ih nd'
          · rcases List.mem_cons.mp hx with h | h
            · exact False.elim (hzx h.symm)
            · exact h
          · rcases List.mem_cons.mp hy with h | h
            · exact False.elim (hzy h.symm)
            · exact h
          · simpa [List.idxOf_cons, hzx, hzy,
              beq_false_of_ne hzx, beq_false_of_ne hzy] using h

theorem ordered_left_level {l r z : Scope} (e : Ordered l r z)
    (dec : Descending z) {q : Nat × Ty} (hq : q ∈ l) :
    ∃ p ∈ r, q.1 ≤ p.1 := by
  cases e with
  | nil => contradiction
  | @right x l r z s =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      have hq' := s.sublists.1.subset hq
      exact Nat.le_of_lt ((List.pairwise_cons.mp dec).1 _ hq')
  | @both x l r z s =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · have hq' := s.sublists.1.subset hq
        exact Nat.le_of_lt ((List.pairwise_cons.mp dec).1 _ hq')

theorem has_to_use {env : List ι} {ty : ι → Ty}
    (nd : env.Nodup)
    {d : Nat} {t : Boundary.Term} {k : Bool} {z : Scope} {a : Ty}
    (h : Boundary.Has d t k z a) (free : Boundary.Term.binderFree t)
    (zsub : z.Sublist (full env ty)) :
    ∃ w, Use env ty a w ∧
      (∀ q ∈ z, ∃ x ∈ w, mark env ty x = q) ∧
      (∀ x ∈ w, mark env ty x ∈ z) := by
  induction h with
  | @var d i a =>
      have hq : (i, a) ∈ full env ty := zsub.subset (by simp)
      obtain ⟨x, hx, hmark⟩ := List.mem_map.mp hq
      have hty : ty x = a := congrArg Prod.snd hmark
      subst a
      refine ⟨[x], .var hx, ?_, ?_⟩
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst q
        exact ⟨x, by simp, hmark⟩
      · intro y hy
        simp only [List.mem_singleton] at hy
        subst y
        exact hmark ▸ List.mem_cons_self
  | @app d t u l r z a b f g e ihf ihg =>
      rcases free with ⟨fFree, gFree⟩
      obtain ⟨wl, ul, hzl, hwl⟩ := ihf fFree (e.sublists.1.trans zsub)
      obtain ⟨wr, ur, hzr, hwr⟩ := ihg gFree (e.sublists.2.trans zsub)
      have dec : Descending z := List.Pairwise.sublist zsub (full_desc nd)
      have fit : Fits env wl wr := by
        intro x hx
        have hmx := hwl x hx
        obtain ⟨q, hq, hlev⟩ := ordered_left_level e dec hmx
        obtain ⟨y, hy, hmy⟩ := hzr q hq
        have hxenv := (ul.env_mem) x hx
        have hyenv := (ur.env_mem) y hy
        refine ⟨y, hy, ?_⟩
        apply mark_idx_of_level hxenv hyenv
        rw [hmy]
        exact hlev
      refine ⟨wl ++ wr, .app ul ur fit, ?_, ?_⟩
      · intro q hq
        rcases (e.members q).mp hq with hq | hq
        · obtain ⟨x, hx, hqx⟩ := hzl q hq
          exact ⟨x, List.mem_append.mpr (.inl hx), hqx⟩
        · obtain ⟨x, hx, hqx⟩ := hzr q hq
          exact ⟨x, List.mem_append.mpr (.inr hx), hqx⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact e.sublists.1.subset (hwl x hx)
        · exact e.sublists.2.subset (hwr x hx)
  | @neu d t z a h ih =>
      exact ih free zsub
  | @lam d t z a b h ih =>
      simp [Boundary.Term.binderFree] at free

theorem prov_covers {env : List ι} {ty : ι → Ty} {p : Nat}
    (nd : env.Nodup) (lo : ∀ x ∈ env, (ty x).order ≤ 1)
    (h : Prov (close (env.map ty) (.atom p))) :
    Covers env ty (.atom p) := by
  obtain ⟨n, nf⟩ := h.normal
  obtain ⟨s, hs, _⟩ := Boundary.from_normal id nf
  obtain ⟨u, hu, _, _⟩ := Boundary.open_outer hs
  have nfu := Boundary.Builds.normal hu
  rw [result_close, binders_close] at nfu
  simp only [List.append_nil] at nfu
  obtain ⟨term, ht, _⟩ := Boundary.assign nfu (z := full env ty) types_full env.length
  have free := ht.binderFree (full_low lo) (.inr rfl)
  obtain ⟨w, hw, hq, _⟩ := has_to_use nd ht free.1 (List.Sublist.refl _)
  refine ⟨w, hw, ?_⟩
  intro x hx
  obtain ⟨y, hy, hmark⟩ := hq (mark env ty x) (mark_mem_full hx)
  have hyenv := hw.env_mem y hy
  have hxidx := List.idxOf_lt_length_of_mem hx
  have hyidx := List.idxOf_lt_length_of_mem hyenv
  have hlevel : (mark env ty x).1 = (mark env ty y).1 :=
    congrArg Prod.fst hmark.symm
  dsimp [mark] at hlevel
  have hidx : env.idxOf x = env.idxOf y := by omega
  have hxy : x = y := idxOf_inj_of_nodup nd hx hyenv hidx
  exact hxy ▸ hy

theorem covers_iff {env : List ι} {ty : ι → Ty} {p : Nat}
    (nd : env.Nodup) (lo : ∀ x ∈ env, (ty x).order ≤ 1) :
    Covers env ty (.atom p) ↔ Prov (close (env.map ty) (.atom p)) := by
  constructor
  · exact covers_prov nd
  · exact prov_covers nd lo

end Ticket.Body
