module
public meta import Lean.Elab.Term

public section

/-!
Read an untrusted nonnegative integer cheaply during elaboration.
The resulting term is solely a natural number literal. No proposition,
cast, constant reference, proof or code can occur in that term.
-/
namespace Kernel28.Input
open Lean Elab Term

meta def readNat (bytes : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | depth+1, off, size =>
    if size ≤ 64 then Id.run do
      let mut result := 0
      for i in [:size] do
        result := (result <<< 8) + (bytes[off+size-1-i]!).toNat
      return result
    else
      let k := size/2
      readNat bytes depth off k + (readNat bytes depth (off+k) (size-k) <<< (8*k))

elab "payload% " n:str : term => do
  let name := n.getString
  unless !name.isEmpty && name.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') do
    throwError "simple payload name required"
  let bytes ← IO.FS.readBinFile ("../../.local/kernel28/payload/" ++ name ++ ".bin")
  if bytes.size > 33554432 then throwError "oversized literal"
  return mkRawNatLit (readNat bytes 32 0 bytes.size)

end Kernel28.Input
