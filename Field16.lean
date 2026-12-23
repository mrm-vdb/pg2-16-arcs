import Algebra

/-! A concrete field of sixteen elements. Use polynomial-basis labels in
little endian order with t^4=t+1. The operations are a bitwise XOR and
packed multiplication and inverse tables with four bits per result.
Lean checks the field laws themselves by exhaustive kernel reduction. -/
namespace Model16
open Arc146Proof
abbrev E := Fin 16

def add16 (a b : E) : E := ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩
def mul16 (a b : E) : E :=
  ⟨(0xa5783ce1b4692df05ba48679c23d1fe07ae36bf258c149d0843fd16a2e957bc0386d92c74f1ae5b0c6b1285f394ed7a0e7f6c5d4a3b28190192a7f4cd5e6b380bc5243ad618f9e70428ef93517dbac6063c914be8d27fa509d15ae26fb73c8402147ed8b9afc5630df9b5713eca86420fedcba98765432100000000000000000 >>> (4*(16*a.val+b.val))) % 16, Nat.mod_lt _ (by decide)⟩
def inv16 (a : E) : E := ⟨(0x834a5c2f67bde910 >>> (4*a.val)) % 16, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
instance field16 : CharTwoField16 E where
  decEq := inferInstance
  zero := 0
  one := 1
  add := add16
  mul := mul16
  inv := inv16
  add_comm := by decide +kernel
  add_assoc := by decide +kernel
  add_zero := by decide +kernel
  add_self := by decide +kernel
  mul_comm := by decide +kernel
  mul_assoc := by decide +kernel
  mul_one := by decide +kernel
  mul_zero := by decide +kernel
  left_distrib := by decide +kernel
  mul_inv_cancel := by decide +kernel
  zero_ne_one := by decide +kernel
  elems := List.finRange 16
  elems_nodup := List.nodup_finRange _
  elems_len := List.length_finRange
  elems_mem := List.mem_finRange
end Model16
