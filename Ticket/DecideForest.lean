import Ticket.Read
import Ticket.Short

/-! Decide whether some finite forest separates one plain reading from the
forbidden flexible readings. Each iteration adds a previously absent table.
The count of absent tables is used only in the termination proof. -/
namespace Ticket

def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => let t := bits n; t.map (false :: ·) ++ t.map (true :: ·)

theorem mem_bits (bs : List Bool) : bs ∈ bits bs.length := by
  induction bs with
  | nil => simp [bits]
  | cons b t ih =>
    cases b <;> simp [bits,ih]

variable {s w : Ctx} {ws : List Ctx} {fs : List F} {f g : F}

def generate (s : Ctx) (fs : List F) : List F :=
  .emp :: (s.map F.leaf ++ fs.reverse.flatMap fun x =>
    fs.reverse.flatMap fun y => .par x y :: s.map fun a => .node a x y)

theorem generate_iff : f ∈ generate s fs ↔
    f = .emp ∨ (∃ a ∈ s, F.leaf a = f) ∨
    (∃ x ∈ fs, ∃ y ∈ fs, f = .par x y ∨ ∃ a ∈ s, F.node a x y = f) := by
  simp only [generate,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_reverse]

def Inside (s : Ctx) (fs : List F) : Prop := ∀ f ∈ fs, F.In s f

theorem generate_in (i : Inside s fs) : Inside s (generate s fs) := by
  intro f hf
  rcases generate_iff.mp hf with rfl|⟨a,h,rfl⟩|⟨x,hx,y,hy,rfl|⟨a,h,rfl⟩⟩
  · trivial
  · exact h
  · exact ⟨i x hx,i y hy⟩
  · exact ⟨h,i x hx,i y hy⟩

def fresh (s : Ctx) (ws : List Ctx) (fs : List F) (f : F) : Bool :=
  let code := key s ws f
  !(fs.any fun g => code == key s ws g)

def nextF (s : Ctx) (ws : List Ctx) (fs : List F) : Option F :=
  (generate s fs).find? (fresh s ws fs)

def Represented (s : Ctx) (ws : List Ctx) (fs : List F) (f : F) : Prop :=
  ∃ g ∈ fs, key s ws f = key s ws g

theorem saturated (h : nextF s ws fs = none) (i : F.In s f) :
    Represented s ws fs f := by
  have step : ∀ g ∈ generate s fs, Represented s ws fs g := by
    intro g hg
    have r := List.find?_eq_none.mp h g hg
    simpa [fresh,Represented,List.any_eq_true] using r
  induction f with
  | emp => exact step _ (generate_iff.mpr (.inl rfl))
  | leaf a => exact step _ (generate_iff.mpr (.inr (.inl ⟨_,i,rfl⟩)))
  | par x y ix iy =>
    obtain ⟨l,u,p⟩ := ix i.1
    obtain ⟨r,v,q⟩ := iy i.2
    obtain ⟨g,m,t⟩ := step (.par l r) (generate_iff.mpr (.inr (.inr ⟨_,u,_,v,.inl rfl⟩)))
    exact ⟨g,m,(key_par p q).trans t⟩
  | node a x y ix iy =>
    obtain ⟨l,u,p⟩ := ix i.2.1
    obtain ⟨r,v,q⟩ := iy i.2.2
    obtain ⟨g,m,t⟩ := step (.node a l r)
      (generate_iff.mpr (.inr (.inr ⟨_,u,_,v,.inr ⟨a,i.1,rfl⟩⟩)))
    exact ⟨g,m,(key_node i.1 p q).trans t⟩

private def missing (s : Ctx) (ws : List Ctx) (fs : List F) : List (List Bool) :=
  (bits (probes s ws).length).filter fun t => !(fs.any fun g => t == key s ws g)

private theorem decr (h : nextF s ws fs = some f) :
    (missing s ws (f :: fs)).length < (missing s ws fs).length := by
  have eq : missing s ws (f :: fs) =
      (missing s ws fs).filter (fun t => !(t == key s ws f)) := by
    simp [missing,List.filter_filter]
  have m : key s ws f ∈ missing s ws fs := by
    apply List.mem_filter.mpr
    have he : (key s ws f).length = (probes s ws).length := by simp [key]
    exact ⟨he ▸ mem_bits (key s ws f),List.find?_some (p := fresh s ws fs) h⟩
  rw [eq]
  have sub : ((missing s ws fs).filter (fun t => !(t == key s ws f))).Sublist
      (missing s ws fs) := List.filter_sublist
  apply Nat.lt_of_not_ge
  intro le
  rw [← sub.eq_of_length_le le] at m
  simp at m

def separates (w : Ctx) (ws : List Ctx) (f : F) : Bool :=
  f.test .plain w && !(ws.any (f.test .flex))

def Solution (s w : Ctx) (ws : List Ctx) : Prop :=
  ∃ f, F.In s f ∧ Plain f w ∧ ∀ t ∈ ws, ¬Run f t

theorem separates_iff :
    separates w ws f = true ↔ Plain f w ∧ ∀ t ∈ ws, ¬ Run f t := by
  simp [separates,F.plain_iff,List.any_eq_false,F.run_iff]

theorem solved (i : F.In s f) (h : separates w ws f = true) : Solution s w ws :=
  ⟨f,i,separates_iff.mp h⟩

private theorem impossible (h : nextF s (w :: ws) fs = none)
    (n : ∀ g ∈ fs, ¬ separates w ws g = true) : ¬ Solution s w ws := by
  rintro ⟨f,i,p,v⟩
  obtain ⟨g,hg,e⟩ := saturated h i
  apply n g hg
  apply separates_iff.mpr
  constructor
  · apply F.plain_iff.mp
    rw [← key_eq.mp e .plain (by simp [queries]) _ (domain_mem (by simp))]
    exact F.plain_iff.mpr p
  · intro t ht u
    apply v t ht
    apply F.run_iff.mp
    rw [key_eq.mp e .flex (by simp [queries]) _ (domain_mem (by simp [ht]))]
    exact F.run_iff.mpr u

def saturate (s w : Ctx) (ws : List Ctx) (fs : List F) (i : Inside s fs)
    (n : ∀ g ∈ fs, ¬ separates w ws g = true) : Decidable (Solution s w ws) :=
  if doneNow : (generate s fs).any (separates w ws) then
    isTrue (by
      obtain ⟨f,hf,h⟩ := List.any_eq_true.mp doneNow
      exact solved (generate_in i f hf) h)
  else
    match h : nextF s (w :: ws) fs with
    | none => isFalse (impossible h n)
    | some f =>
      have m : f ∈ generate s fs := List.mem_of_find?_eq_some h
      saturate s w ws (f :: fs)
        (by intro g hg; rcases List.mem_cons.mp hg with rfl|t
            · exact generate_in i _ m
            · exact i _ t)
        (by intro g hg; rcases List.mem_cons.mp hg with rfl|t
            · exact fun q => doneNow (List.any_eq_true.mpr ⟨_,m,q⟩)
            · exact n _ t)
termination_by (missing s (w :: ws) fs).length
decreasing_by exact decr h

/-- A cheap candidate for all cases where parallel leaves suffice. -/
def scatter : Ctx → F
  | [] => .emp
  | a :: t => .par (.leaf a) (scatter t)

theorem scatter_in (i : w ⊆ s) : F.In s (scatter w) := by
  induction w with
  | nil => trivial
  | cons a t ih =>
    obtain ⟨u,v⟩ := List.cons_subset.mp i
    exact ⟨u,ih v⟩

theorem solution_avoids (u : Solution s w ws) : ∀ v ∈ ws, ¬ Squeeze w v := by
  obtain ⟨_,_,p,d⟩ := u
  exact fun v i c => d v i (p.squeeze c).run

theorem distinct_tags (s : Ctx) : s.eraseDups.Nodup := by
  induction s using (measure (fun t : Ctx => t.length)).wf.induction with
  | h s ih =>
    cases s with
    | nil => simp
    | cons a t =>
      rw [List.eraseDups_cons,List.nodup_cons]
      exact ⟨by simp, ih _ (Nat.lt_succ_of_le (List.length_filter_le _ _))⟩

/-- At most one distinct application label per gap in the word suffices. -/
theorem short_solution (hw : w ⊆ s) (n : w.length ≤ s.eraseDups.length + 1) :
    Solution s w ws ↔ ∀ v ∈ ws, ¬ Squeeze w v := by
  refine ⟨solution_avoids,fun h => ?_⟩
  obtain ⟨f,i,_,p,e⟩ := exactChain s.eraseDups (distinct_tags s)
    (fun {_} j => List.mem_eraseDups.mp j) hw n
  exact ⟨f,i,p,fun v j g => h v j (e v g)⟩

theorem scatter_plain (w : Ctx) : Plain (scatter w) w := by
  induction w with
  | nil => exact .emp
  | cons a w ih => exact .par .leaf ih (.left (Merge.empty _).swap)

/-- Never build a table for a short context. The negative shortcut also
works for long contexts. With no forbidden word, scatter always suffices. -/
def feasible (s w : Ctx) (ws : List Ctx) : Decidable (Solution s w ws) :=
  if i : ∀ a ∈ w, a ∈ s then
    have hw : w ⊆ s := fun {_} e => i _ e
    if d : ws.any (squeezes w) then
      isFalse (by
        obtain ⟨v,h,e⟩ := List.any_eq_true.mp d
        exact fun u => solution_avoids u v h (squeezes_iff.mp e))
    else if n : w.length ≤ s.eraseDups.length + 1 then
      isTrue ((short_solution hw n).mpr fun v h c =>
        d (List.any_eq_true.mpr ⟨v,h,squeezes_iff.mpr c⟩))
    else if q : ws.any ((scatter w).test .flex) then
      saturate s w ws [] (by simp [Inside]) (by simp)
    else
      isTrue ⟨_,scatter_in hw,scatter_plain w,fun _ h c =>
        q (List.any_eq_true.mpr ⟨_,h,F.run_iff.mpr c⟩)⟩
  else isFalse (by rintro ⟨_,j,p,_⟩; exact i (fun _ t => p.subset j t))

end Ticket
