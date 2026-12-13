import Ticket.Use

/-! A finite set-cover presentation of the order-two hardness family.

The environment is numbered newest first.  Its entries are positions, not
types: two positions may have the same type but still remain distinct. -/
namespace Ticket.Sat

open Ticket
open Ticket.Body

abbrev Hit := Nat → Bool → List Nat

def ValidHit (n k : Nat) (hit : Hit) : Prop :=
  ∀ i, i < n → ∀ s, ∀ j ∈ hit i s, j < k

def Satisfiable (n k : Nat) (hit : Hit) : Prop :=
  ∃ assignment : Nat → Bool,
    ∀ j, j < k → ∃ i, i < n ∧ j ∈ hit i (assignment i)

def atomR : Nat := 0
def atomD : Nat := 1
def atomY : Nat := 2
def atomZ : Nat := 3
def atomS (i : Nat) : Nat := 4 + i
def atomC (n j : Nat) : Nat := 4 + n + j
def atomL (n k j : Nat) : Nat := 4 + n + k + j

def rId (n k : Nat) : Nat := 3 * k + 4 + 2 * n
def gId (n k : Nat) : Nat := 3 * k + 3 + 2 * n
def fId (_n k i : Nat) (s : Bool) : Nat :=
  3 * k + 3 + 2 * i + (if s then 1 else 0)
def oId (_n k j : Nat) : Nat := 2 * k + 3 + j
def dId (_n k j : Nat) : Nat := k + 3 + j
def cId (_n _k j : Nat) : Nat := j + 1
def y0Id (_n k : Nat) : Nat := k + 2
def zId (_n k : Nat) : Nat := k + 1
def y1Id (_n _k : Nat) : Nat := 0

def env (n k : Nat) : List Nat := List.range (3 * k + 5 + 2 * n)

def arrowList (xs : List Ty) (r : Ty) : Ty :=
  xs.foldr (fun x y => x ⟶ y) r

def rTy (n : Nat) : Ty :=
  .atom atomD ⟶
    arrowList ((List.range n).map (fun i => .atom (atomS i)))
      (.atom atomY ⟶ .atom atomR)

def gArgs (n : Nat) : List Ty :=
  (List.range n).flatMap (fun i => [.atom (atomS i), .atom (atomS i)])

def gTy (n : Nat) : Ty :=
  arrowList (gArgs n) (.atom atomZ ⟶ .atom atomD)

def fTy (n k : Nat) (hit : Hit) (i : Nat) (s : Bool) : Ty :=
  arrowList ((hit i s).map (fun j => .atom (atomL n k j)))
    (.atom atomY ⟶ .atom (atomS i))

def oTy (n k j : Nat) : Ty :=
  .atom (atomC n j) ⟶ .atom atomY ⟶ .atom (atomL n k j)

def ty (n k : Nat) (hit : Hit) (x : Nat) : Ty :=
  if x = y1Id n k then .atom atomY
  else if x < k + 1 then .atom (atomC n (x - 1))
  else if x = zId n k then .atom atomZ
  else if x = y0Id n k then .atom atomY
  else if x < 2 * k + 3 then .atom (atomC n (x - (k + 3)))
  else if x < 3 * k + 3 then oTy n k (x - (2 * k + 3))
  else if x < 3 * k + 3 + 2 * n then
    fTy n k hit ((x - (3 * k + 3)) / 2) ((x - (3 * k + 3)) % 2 = 1)
  else if x = gId n k then gTy n
  else rTy n

def result : Ty := .atom atomR

theorem env_nodup (n k : Nat) : (env n k).Nodup := by
  exact List.nodup_range

theorem y1_mem (n k : Nat) : y1Id n k ∈ env n k := by
  simp [env, y1Id]
  omega

theorem c_mem (n k j : Nat) (hj : j < k) : cId n k j ∈ env n k := by
  simp only [cId, env, List.mem_range]
  omega

theorem z_mem (n k : Nat) : zId n k ∈ env n k := by
  simp only [zId, env, List.mem_range]
  omega

theorem y0_mem (n k : Nat) : y0Id n k ∈ env n k := by
  simp only [y0Id, env, List.mem_range]
  omega

theorem d_mem (n k j : Nat) (hj : j < k) : dId n k j ∈ env n k := by
  simp only [dId, env, List.mem_range]
  omega

theorem o_mem (n k j : Nat) (hj : j < k) : oId n k j ∈ env n k := by
  simp only [oId, env, List.mem_range]
  omega

theorem f_mem (n k i : Nat) (hi : i < n) (s : Bool) :
    fId n k i s ∈ env n k := by
  simp only [fId, env, List.mem_range]
  cases s <;> simp <;> omega

theorem g_mem (n k : Nat) : gId n k ∈ env n k := by
  simp only [gId, env, List.mem_range]
  omega

theorem r_mem (n k : Nat) : rId n k ∈ env n k := by
  simp only [rId, env, List.mem_range]
  omega

theorem ty_y1 (n k : Nat) : ty n k hit (y1Id n k) = .atom atomY := by
  simp [ty, y1Id]

theorem ty_c (n k : Nat) (hit : Hit) (j : Nat) (hj : j < k) :
    ty n k hit (cId n k j) = .atom (atomC n j) := by
  simp only [ty, cId, y1Id]
  have h : j + 1 < k + 1 := by omega
  simp [h]

theorem ty_z (n k : Nat) (hit : Hit) :
    ty n k hit (zId n k) = .atom atomZ := by
  simp only [ty, zId, y1Id]
  have h₁ : ¬(k + 1 = 0) := by omega
  have h₂ : ¬(k + 1 < k + 1) := by omega
  simp [h₂]

theorem ty_y0 (n k : Nat) (hit : Hit) :
    ty n k hit (y0Id n k) = .atom atomY := by
  simp only [ty, y0Id, zId, y1Id]
  have h₁ : ¬(k + 2 = 0) := by omega
  have h₂ : ¬(k + 2 < k + 1) := by omega
  simp [h₂]

theorem ty_d (n k : Nat) (hit : Hit) (j : Nat) (hj : j < k) :
    ty n k hit (dId n k j) = .atom (atomC n j) := by
  simp only [ty, dId, y1Id, zId, y0Id]
  have h₁ : ¬(k + 3 + j = 0) := by omega
  have h₂ : ¬(k + 3 + j < k + 1) := by omega
  have h₃ : ¬(k + 3 + j = k + 1) := by omega
  have h₄ : ¬(k + 3 + j = k + 2) := by omega
  have h₅ : k + 3 + j < 2 * k + 3 := by omega
  simp [h₂, h₃, h₄, h₅]

theorem ty_o (n k : Nat) (hit : Hit) (j : Nat) (hj : j < k) :
    ty n k hit (oId n k j) = oTy n k j := by
  simp only [ty, oId, y1Id, zId, y0Id]
  have h₁ : ¬(2 * k + 3 + j = 0) := by omega
  have h₂ : ¬(2 * k + 3 + j < k + 1) := by omega
  have h₃ : ¬(2 * k + 3 + j = k + 1) := by omega
  have h₄ : ¬(2 * k + 3 + j = k + 2) := by omega
  have h₅ : ¬(2 * k + 3 + j < 2 * k + 3) := by omega
  have h₆ : 2 * k + 3 + j < 3 * k + 3 := by omega
  simp [h₂, h₃, h₄, h₅, h₆]

theorem ty_f (n k : Nat) (hit : Hit) (i : Nat) (hi : i < n) (s : Bool) :
    ty n k hit (fId n k i s) = fTy n k hit i s := by
  simp only [ty, fId, y1Id, zId, y0Id]
  have h₁ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) = 0) := by
    cases s <;> omega
  have h₂ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) < k + 1) := by
    cases s <;> omega
  have h₃ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) = k + 1) := by
    cases s <;> omega
  have h₄ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) = k + 2) := by
    cases s <;> omega
  have h₅ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) < 2 * k + 3) := by
    cases s <;> omega
  have h₆ : ¬(3 * k + 3 + 2 * i + (if s then 1 else 0) < 3 * k + 3) := by
    cases s <;> omega
  have h₇ : 3 * k + 3 + 2 * i + (if s then 1 else 0) < 3 * k + 3 + 2 * n := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      omega
  have hd :
      (3 * k + 3 + 2 * i + (if s then 1 else 0) - (3 * k + 3)) / 2 = i := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hsub : 3 * k + 3 + 2 * i - (3 * k + 3) = 2 * i := by omega
      rw [hsub]
      omega
    · simp only [↓reduceIte]
      have hsub : 3 * k + 3 + 2 * i + 1 - (3 * k + 3) = 2 * i + 1 := by omega
      rw [hsub]
      omega
  have hs :
      ((3 * k + 3 + 2 * i + (if s then 1 else 0) - (3 * k + 3)) % 2 = 1) = (s = true) := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hsub : 3 * k + 3 + 2 * i - (3 * k + 3) = 2 * i := by omega
      rw [hsub]
      simp
    · simp only [↓reduceIte]
      have hsub : 3 * k + 3 + 2 * i + 1 - (3 * k + 3) = 2 * i + 1 := by omega
      rw [hsub]
      simp
  simp [h₂, h₃, h₄, h₅, h₆, h₇, hd, hs, fTy]

theorem ty_g (n k : Nat) (hit : Hit) :
    ty n k hit (gId n k) = gTy n := by
  simp only [ty, gId, y1Id, zId, y0Id]
  have h₁ : ¬(3 * k + 3 + 2 * n = 0) := by omega
  have h₂ : ¬(3 * k + 3 + 2 * n < k + 1) := by omega
  have h₃ : ¬(3 * k + 3 + 2 * n = k + 1) := by omega
  have h₄ : ¬(3 * k + 3 + 2 * n = k + 2) := by omega
  have h₅ : ¬(3 * k + 3 + 2 * n < 2 * k + 3) := by omega
  have h₆ : ¬(3 * k + 3 + 2 * n < 3 * k + 3) := by omega
  have h₇ : ¬(3 * k + 3 + 2 * n < 3 * k + 3 + 2 * n) := by omega
  simp [h₂, h₃, h₄, h₅, h₆, h₇, gTy]

theorem ty_r (n k : Nat) (hit : Hit) :
    ty n k hit (rId n k) = rTy n := by
  simp only [ty, rId, gId, y1Id, zId, y0Id]
  have h₁ : ¬(3 * k + 4 + 2 * n = 0) := by omega
  have h₂ : ¬(3 * k + 4 + 2 * n < k + 1) := by omega
  have h₃ : ¬(3 * k + 4 + 2 * n = k + 1) := by omega
  have h₄ : ¬(3 * k + 4 + 2 * n = k + 2) := by omega
  have h₅ : ¬(3 * k + 4 + 2 * n < 2 * k + 3) := by omega
  have h₆ : ¬(3 * k + 4 + 2 * n < 3 * k + 3) := by omega
  have h₇ : ¬(3 * k + 4 + 2 * n < 3 * k + 3 + 2 * n) := by omega
  have h₈ : ¬(3 * k + 4 + 2 * n = 3 * k + 3 + 2 * n) := by omega
  simp [h₂, h₃, h₄, h₅, h₆, h₇, rTy]

end Ticket.Sat
