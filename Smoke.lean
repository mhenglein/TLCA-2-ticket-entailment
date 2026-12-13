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
