import Ticket.Stock

/-! From comprehensive deductions to arbitrarily large ticket proofs.
At each state the newest marker is used. At a split it occurs on both
sides. A decrement takes its counter before its state argument. -/
namespace Ticket.BV
open Boundary

variable {z l r : Ctx} {u y : Used} {v : Vec} {leaf q i m n : Nat}
  {rs : List Rule} {f : Rule}

noncomputable def tail (rs : List Rule) (leaf : Nat) (z : Ctx) (u : Used) :=
  (z ++ [pack,stop leaf]) ++ heads rs u

theorem head_merge (d : rs.Nodup) (j : f ∈ rs) (z : Ctx) (u : Used) :
    Merge [code f] (tail rs leaf z u) (tail rs leaf z (add f u)) :=
  append_merge (Merge.empty _).swap (add_merge d j u)

theorem forks (rs : List Rule) (d : Merge l r z) (u y : Used) :
    Merge (tail rs leaf l u) (tail rs leaf r y) (tail rs leaf z (union u y)) :=
  append_merge (append_merge d (self _)) (merge_heads _ _ _)

theorem dec_merge (nd : rs.Nodup) (j : f ∈ rs) (d : Merge [token i] l z) (u : Used) :
    Merge [token i,code f] (tail rs leaf l u) (tail rs leaf z (add f u)) := by
  exact append_merge (append_merge d (Merge.empty _).swap) (add_merge nd j u)

/-- Pack a nonempty list of markers, using the oldest marker at least
twice so the packing head occurs even on a leaf with a single marker. -/
theorem more_marks (p : NF false (mark::z ++ [pack]) mark n) :
    ∃ t, n < t ∧ NF false (mark::z ++ [pack]) mark t := by
  have i : [pack].Sublist (z ++ [pack]) := List.sublist_append_right ..
  have g := NF.app (a := mark) (b := mark ⟶ mark) .var p
    (.right (Merge.absorb i).swap)
  have h := NF.app g (.neu .var) (.both (Merge.empty _))
  exact ⟨_,by omega,.neu h⟩

theorem markers (z : Ctx) (d : Stock z) (e : counts z = zero) (b : Nat) :
    ∃ n, b < n ∧ NF false (mark::z ++ [pack]) mark n := by
  induction z with
  | nil =>
    have p := NF.app (a := mark) (b := mark ⟶ mark) .var (.neu .var) (.right (.left .nil))
    have g := NF.neu (NF.app p (.neu .var) (.both (.left .nil)))
    clear d e
    induction b with
    | zero => exact ⟨_,by decide,g⟩
    | succ b ih =>
      obtain ⟨_,l,h⟩ := ih
      obtain ⟨_,i,u⟩ := more_marks (z := []) h
      exact ⟨_,by omega,u⟩
  | cons a z ih =>
    have sub := d.sub (List.subset_cons_of_subset a (List.Subset.refl z))
    rcases d _ List.mem_cons_self with rfl|⟨i,rfl⟩
    · obtain ⟨_,l,h⟩ := ih sub (by simpa using e)
      have i : [pack].Sublist (z ++ [pack]) := List.sublist_append_right ..
      have g := NF.app (a := mark) (b := mark ⟶ mark) .var h
        (.right (Merge.absorb i).swap)
      exact ⟨_,by omega,.neu (.app g (.neu .var) (.right (Merge.empty _)))⟩
    · rw [counts_token] at e
      have := congrFun e i
      simp [up,zero] at this

theorem leaf_proof (d : Stock z) (e : counts z = zero) (b : Nat) :
    ∃ n, b < n ∧ NF false (mark :: tail rs leaf z empty) (state leaf) n := by
  obtain ⟨_,l,h⟩ := markers z d e b
  have g : Merge [stop leaf] (z ++ [pack]) (z ++ [pack,stop leaf]) := by
    have p : Merge [stop leaf] [pack] [pack,stop leaf] := .right (.left .nil)
    simpa only [List.nil_append] using append_merge (Merge.empty z).swap p
  rw [tail,heads_empty,List.append_nil]
  exact ⟨_,by omega,.neu (.app .var h (.right g))⟩

theorem Run.realize (p : Run leaf q v u) (nd : rs.Nodup)
    (sub : ∀ f, u f → f ∈ rs) (d : Stock z) (e : counts z = v) (b : Nat) :
    ∃ n, b < n ∧ NF false (mark :: tail rs leaf z u) (state q) n := by
  induction p generalizing z with
  | finish => exact leaf_proof d e b
  | @inc q i r v u _ ih =>
    have j := sub _ (.inl rfl)
    have k : Stock (token i::mark::z) := (d.cons (.inl rfl)).cons (.inr ⟨_,rfl⟩)
    obtain ⟨n,l,h⟩ := ih (fun _ m => sub _ (.inr m)) k (by simp [e])
    have g : NF false (mark :: tail rs leaf z u) (token i ⟶ mark ⟶ state r) (n+1+1) :=
      .lam (.lam h)
    have t := head_merge (leaf := leaf) nd j z u
    exact ⟨_,by omega,.neu (.app .var g (.right t))⟩
  | @dec q i r v u _ ih =>
    have j := sub _ (.inl rfl)
    obtain ⟨w,x,c⟩ := remove e
    obtain ⟨_,l,h⟩ := ih (fun _ m => sub _ (.inr m)) (d.sub x.subR.subset) c
    have g : NF true [token i,code (.dec q i r)] (state r ⟶ state q) 4 :=
      .app .var (.neu .var) (.right (.left .nil))
    exact ⟨_,by omega,.neu (.app g h (.right (dec_merge nd j x u)))⟩
  | @fork q r t v w u y _ _ ih jh =>
    have j := sub _ (.inl rfl)
    obtain ⟨l,_,g,c,k⟩ := distribute d e
    obtain ⟨n,lt,p⟩ := ih (fun _ m => sub _ (.inr (.inl m))) (d.sub g.subL.subset) c
    obtain ⟨_,_,h⟩ := jh (fun _ m => sub _ (.inr (.inr m))) (d.sub g.subR.subset) k
    have x : NF true (mark :: tail rs leaf l (add (.fork q r t) u))
        (state t ⟶ state q) (1+n+1) := .app .var p (.right (head_merge nd j l u))
    have m := forks (leaf := leaf) rs g (add (.fork q r t) u) y
    rw [add_union] at m
    exact ⟨_,by omega,.neu (.app x h (.both m))⟩
  | @expand q i v u _ ih =>
    obtain ⟨_,g,c,j⟩ := duplicate e
    obtain ⟨_,l,h⟩ := ih sub (d.sub j) c
    have lift {w z : Ctx} (g : Squeeze w z) (r : Ctx) :
        Squeeze (w ++ r) (z ++ r) := by
      induction g with
      | nil => exact .refl _
      | keep _ ih => exact .keep ih
      | share _ ih => exact .share ih
    exact ⟨_,l,h.squeeze (.keep (lift (lift g _) _))⟩

theorem encode (nd : rs.Nodup) (p : Comprehensive rs q leaf) (b : Nat) :
    ∃ n, b < n ∧ NF false [] (target rs q leaf) n := by
  obtain ⟨_,l,h⟩ := Run.realize p nd (fun _ i => i) (z := []) (by simp [Stock]) counts_nil b
  rw [tail,heads_all] at h
  suffices u : ∀ (z : Ctx) (a : Ty) n, b < n → NF false z a n →
      ∃ j, b < j ∧ NF false [] (close z a) j from u (environment rs leaf) _ _ l h
  intro z
  induction z with
  | nil => exact fun _ _ l h => ⟨_,l,h⟩
  | cons x z ih => exact fun _ _ l h => ih _ _ (Nat.lt_succ_of_lt l) (.lam h)

theorem reduction (nd : rs.Nodup) (q leaf : Nat) :
    (Comprehensive rs q leaf ↔ Prov (target rs q leaf)) ∧
    (Comprehensive rs q leaf ↔ ¬ Listed (Inhabitant (target rs q leaf))) := by
  have i : Comprehensive rs q leaf → ¬ Listed (Inhabitant (target rs q leaf)) := by
    rw [finite_inhabitants]
    rintro p ⟨m,g⟩
    obtain ⟨_,l,h⟩ := encode nd p m
    exact Nat.not_lt_of_ge (g _ h) l
  have g : ¬ Listed (Inhabitant (target rs q leaf)) → Prov (target rs q leaf) := by
    intro inf
    apply (inhabitant_iff _).mp
    exact Classical.byContradiction fun h => inf ⟨[],fun t x => False.elim (h ⟨t,x⟩)⟩
  exact ⟨⟨fun p => g (i p),decode⟩,⟨i,fun p => decode (g p)⟩⟩

theorem order (rs : List Rule) (q leaf : Nat) : (target rs q leaf).order ≤ 3 := by
  have le : ∀ a ∈ environment rs leaf, Ty.order a ≤ 2 := by
    intro a i
    simp only [environment,List.mem_cons,List.mem_map] at i
    rcases i with rfl|rfl|rfl|⟨r,_,rfl⟩
    · decide
    · decide
    · simp [stop,mark,state,Ty.order]
    · cases r <;> simp [code,state,mark,token,Ty.order]
  suffices g : ∀ (z : Ctx) (a : Ty), (∀ t ∈ z, Ty.order t ≤ 2) → a.order ≤ 3 →
      (close z a).order ≤ 3 from g _ _ le (by simp [state,Ty.order])
  intro z
  induction z with
  | nil => exact fun _ _ h => h
  | cons x z ih =>
    intro a f h
    exact ih _ (fun _ j => f _ (.tail _ j)) (by have := f x (.head _); rw [Ty.order]; omega)

end Ticket.BV
