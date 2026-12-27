import Transform
import Surface.Read

open Reflect Transform

-- Read the actual file on every run. A change to the guest source must
-- not be hidden by a cached native executable.
private def check (source : String) : Except String Unit := do
  let ops := [Op.add 7, .sub 5, .sub 9, .add 1]
  let input := reify (program ops)
  let report := receipt ops
  let some result := checkReceipt input report | throw "receipt rejected"
  unless result == [.sub 7,.add 1] do throw "unexpected normal form"
  unless (certify ops (reify (program result))).isSome do throw "bad result"
  let fake := Data.arr [reify (program result), .nat 14, .nat 1, .nat 9]
  unless (checkReceipt input fake).isNone &&
         (checkReceipt (.nat 0) report).isNone &&
         (checkReceipt (reify (program [])) report).isNone &&
         (certify [.sub 1] (reify (program [.sub 2]))).isNone do
    throw "changed evidence accepted"
  let a := [Op.sub 4, .add 4, .add 0]
  let b := [Op.sub 4, .add 4]
  unless (certify a (reify (program b))).isSome &&
      History.first (a ++ [.sub 5]) 4 == some 4 &&
      History.first (b ++ [.sub 5]) 4 == some 3 do throw "lost continuation witness"
  let (toks, line, col) ← Surface.Read.lex source.toUTF8
  let expr ← Surface.Read.parse toks line col
  let names := Surface.Read.runNames expr
  unless names.count "isDigit" == 1 do throw "missing unique isDigit"
  let (defs, _) ← Surface.Read.trRun {ctx := [], outer := none} [] expr
  let some classifier := defs[names.idxOf "isDigit"]? | throw "missing classifier"
  unless Digit.certify Digit.original classifier &&
    Data.same (reify classifier) (reify Digit.lowerFirst) &&
    !Digit.certify Digit.original Digit.allowsColon do throw "classifier proof mismatch"
  let t ← Surface.read source.toUTF8
  let (.halted (.value (.data (.text chars))),cost) := metered 5000000 (load (compile t))
    | throw "calculator failed"
  unless String.ofList chars == "2 * (3 + 4) * 5 - 100 / (7 - 2) = 50" && cost == 7372 do
    throw s!"calculator result or measured charge changed ({cost})"

def main : IO Unit := do
  let source ← IO.FS.readFile "../examples/calc.hom"
  IO.ofExcept (check source)
  let mutant := source.replace "def isDigit c = case less c '0'"
    "def  isDigit c = case less c 47 ; def isDigit c = case less c '0'"
  let .error "classifier proof mismatch" := check mutant |
    throw (IO.userError "failed to catch a changed classifier hidden behind a comment")
  IO.println "PASS receipts, continuation witness, classifier and calculator (7372 fuel)"
