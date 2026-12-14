import Ticket

/-! Runtime checks. These calculations provide regression tests only. -/
open Ticket

private def checkBool (label : String) (result expected : Bool) : IO Unit := do
  if result != expected then
    throw (IO.userError s!"{label} gave {result}, expected {expected}")
  IO.println s!"PASS {label} = {result}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let a := Ty.atom 0
  let b := Ty.atom 1
  let c := Ty.atom 2
  checkBool "I" (decideTicket (a ⟶ a)) true
  checkBool "B" (decideTicket ((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b)) true
  checkBool "B'" (decideTicket ((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c)) true
  checkBool "W" (decideTicket ((a ⟶ a ⟶ b) ⟶ a ⟶ b)) true
  checkBool "atom" (decideTicket a) false
  checkBool "K" (decideTicket (a ⟶ b ⟶ a)) false
  checkBool "C" (decideTicket ((a ⟶ b ⟶ c) ⟶ b ⟶ a ⟶ c)) false
  checkBool "loop" (decideTicket ((a ⟶ a) ⟶ a)) false
  checkBool "shared input" (decideTicket ((a ⟶ a) ⟶ a ⟶ a)) true
  let t := F.node b (.leaf a) (.node b (.leaf c) (.leaf b))
  checkBool "plain needs all leaves" (t.test .plain [b,c]) false
  checkBool "flexible can jump" (t.test .flex [b,c]) true
  checkBool "wrong head" (t.test .flex [c,b]) false
  -- The first two contexts are within the exact short-case bound.
  checkBool "order separates" (@decide _ (feasible [a,b] [a,b] [[b,a]])) true
  checkBool "contraction prevents separation" (@decide _ (feasible [a] [a,a] [[a]])) false
  checkBool "multiple runs" (squeezes [a,a,b,b,a] [a,b,a]) true
  checkBool "no deletion across a gap" (squeezes [a,b,a] [b,a]) false
  checkBool "no expansion" (squeezes [a,b] [a,a,b]) false
  checkBool "duplicate palette" (@decide _ (feasible [a,a,b] [a,b,a] [[b,a]])) true
  checkBool "foreign letter" (@decide _ (feasible [a] [b] [])) false
  checkBool "empty palette" (@decide _ (feasible [] [] [])) true
  checkBool "long word" (@decide _ (feasible [a,b] [a,a,b,b] [[a,b]])) false
  -- Exercise the general table procedure directly, bypassing the fast paths.
  checkBool "table separates" (@decide _ (saturate [a,b] [a,b] [[b,a]] [] (by simp [Inside]) (by simp))) true
  checkBool "table rejects" (@decide _ (saturate [a] [a,a] [[a]] [] (by simp [Inside]) (by simp))) false
  let ident := a ⟶ a
  let w := (a ⟶ a ⟶ b) ⟶ a ⟶ b
  checkBool "minimal identity" ((minimumProof ident).any fun d =>
    d.nodes == 3 && verifyCert ident d) true
  checkBool "minimal W" ((minimumProof w).any fun d => d.nodes == 10 && verifyCert w d) true
  checkBool "no K certificate" (minimumProof (a ⟶ b ⟶ a)).isSome false
  checkBool "fake leaf" (verifyCert ident (.zero (goalOf ident))) false
  checkBool "wrong requested type" ((minimumProof ident).any (verifyCert w)) false
  let ty := Monitor.iterator 0
  for (threshold, nodes) in [(0,3),(1,7),(2,10)] do
    let machine := Monitor.atLeast threshold
    checkBool s!"minimum with {threshold} applications" ((machine.synth ty).any fun d =>
      d.nodes == nodes && machine.verify ty d) true
  checkBool "application required on identity" ((Monitor.atLeast 1).decideConstrained ident) false
  checkBool "wrong monitor" (((Monitor.atLeast 0).synth ty).any ((Monitor.atLeast 1).verify ty)) false
  let idTree : Boundary.Shape Ty := .lam a a (.neu a (.var a))
  let recId := Boundary.recognizer id ident
  checkBool "typed identity shape" (recId.final (recId.run idTree)) true
  checkBool "incorrect leaf type"
    (recId.final (recId.run (.lam a a (.neu a (.var b))))) false
  let raw := Boundary.recognizer (fun _ => ()) ident
  checkBool "erased identity shape" (raw.final (raw.run (.lam () () (.neu () (.var ()))))) true
  checkBool "missing abstraction" (raw.final (raw.run (.neu () (.var ())))) false
  checkBool "all identity proofs small" (Boundary.boundCheck ident 3) true
  checkBool "identity needs three nodes" (Boundary.boundCheck ident 2) false
  for (label,t,yes,inf) in [("atom",a,false,false),("I",ident,true,false),
      ("discard",a ⟶ b ⟶ a,false,false),("iterator",ty,true,true),("W with distinct atoms",w,true,false),
      ("binary iterator",(a ⟶ a ⟶ a) ⟶ a ⟶ a,true,true),
      ("apply",(a ⟶ b) ⟶ a ⟶ b,true,false)] do
    checkBool s!"order-two table {label}" (Boundary.classify t == some (yes,inf)) true
  let higher := ((a ⟶ a) ⟶ a) ⟶ (a ⟶ a ⟶ a) ⟶ a
  checkBool "order three outside table" (Boundary.classify higher).isNone true
  let yes : Complexity.Instance := [[(4000,true),(4000,true)],[(4000,true)]]
  let no : Complexity.Instance := [[(7,true)],[(7,false)]]
  checkBool "CNF empty" (Complexity.verifyWord ([],[])) true
  checkBool "CNF empty clause" (Complexity.verifyWord ([[]],[])) false
  checkBool "CNF sparse repeated" (Complexity.verifyWord (yes,[true])) true
  checkBool "CNF contradicted true" (Complexity.verifyWord (no,[true])) false
  checkBool "CNF contradicted false" (Complexity.verifyWord (no,[false])) false
  checkBool "CNF empty has spare" (Complexity.vars [] == 1) true
  checkBool "CNF selected hit" (Complexity.hits no 0 true == [0]) true
  checkBool "CNF opposite hit" (Complexity.hits no 0 false == [1]) true
  checkBool "CNF generated order" ((Complexity.target no).order == 2) true
  checkBool "loop stays order two" ((Boundary.loop (Complexity.target yes)).order == 2) true
  let v : Certificate.Claim := ⟨true,a,(0,a),1,[(0,a)]⟩
  let u : Certificate.Claim := ⟨false,a,(0,a),2,[(0,a)]⟩
  checkBool "certificate I" (Certificate.check ident 0 [v,u]) true
  checkBool "missing premise" (Certificate.check ident 0 [u]) false
  checkBool "forged height" (Certificate.check ident 0 [v,{u with ht := 3}]) false
  let allowed : List Ctx := [[],[a]]
  let two := Boundary.Shape.lam a ident idTree
  let mixed := Boundary.Shape.lam b ident idTree
  checkBool "same binder may repeat" (decide ([] ∈ Blocks.stacks allowed two)) true
  checkBool "different binder needs space" (decide ([] ∈ Blocks.stacks [[],[a],[b]] mixed)) false
  checkBool "different binder with space" (decide ([] ∈ Blocks.stacks [[],[b],[a,b]] mixed)) true
  checkBool "uniform nonregular example"
    (decide (Blocks.Uniform (Boundary.binders Boundary.Counter.A) Boundary.Counter.p)) true
  checkBool "alternating example outside uniform condition"
    (decide (Blocks.Uniform (Boundary.binders Blocks.Alternating.A) Blocks.Alternating.p)) false
  checkBool "empty slice at an atom" (Blocks.finiteSlice [] a) true
  checkBool "hole multiplicity may increase"
    (decide (Pump.Covers [a,b] [b,a,b])) true
  checkBool "hole multiplicity may not drop"
    (decide (Pump.Covers [a,b,a] [a,b,b])) false
  checkBool "new hole type excluded"
    (decide (Pump.Covers [a] [a,b])) false
  checkBool "pump needs matching binder"
    (decide (Pump.Fits ⟨a,false,c,[b]⟩ ⟨b,false,c,[b]⟩)) false
  checkBool "pump needs matching mode"
    (decide (Pump.Fits ⟨a,false,c,[b]⟩ ⟨a,true,c,[b]⟩)) false
  checkBool "pump allows reordered holes"
    (decide (Pump.Fits ⟨a,false,c,[a,b]⟩ ⟨a,false,c,[b,a,b]⟩)) true
  checkBool "empty layer palette" (Pump.cap [] 0 [] == 0) true
  checkBool "opening layer offers" ((Pump.offers [a] 0 []).length == 4) true
  let rs : List BV.Rule := [.inc 0 0 1, .fork 1 2 2, .dec 2 0 3]
  checkBool "BVASS distinct rules" (decide rs.Nodup) true
  checkBool "BVASS order three" ((BV.target rs 0 3).order == 3) true
  checkBool "BVASS marker newest"
    ((Boundary.binders (BV.target rs 0 3)).head? == some BV.mark) true
  checkBool "BVASS binary size"
    (decide (Complexity.bits (BV.target rs 0 3) ≤ 4 * BV.inputBits rs 0 3 + 20)) true
