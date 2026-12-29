import MicroJS.TCB.Semantics

/-!
# Boundary Encoding (`ToJS`) — TCB

This file is part of the **Trusted Computing Base (TCB)**.
It defines how pure Lean values at the JS boundary map to `MicroJS.Val`.

Conventions:
- `Unit`        ↔ JS `null`
- `Bool`        ↔ JS `boolean`
- `Nat` / `Int` ↔ JS `BigInt`
- `UInt32`      ↔ JS unboxed unsigned 32-bit `Number` (`>>> 0`)
- `Float`       ↔ JS IEEE-754 `binary64` `Number`
- `String`      ↔ JS `string`
- `α × β`       ↔ 2-element JS array `[encode a, encode b]`
- `Option α`    ↔ `[0n]` for `none`, `[1n, encode a]` for `some a`
- `List α`      ↔ tagged cons-cells `[0n]` for `nil` and `[1n, head, tail]` for `cons`
-/

namespace MicroJS

/-- Encode a Lean value of type `α` into a `MicroJS.Val` at the JS boundary. -/
class ToJS (α : Type) where
  encode : α → Val

export ToJS (encode)

instance : ToJS Unit where
  encode _ := .null

instance : ToJS Bool where
  encode b := .bool b

instance : ToJS Nat where
  encode n := .int (Int.ofNat n)

instance : ToJS Int where
  encode n := .int n

instance : ToJS UInt32 where
  encode n := .u32 n

instance : ToJS Float where
  encode f := .f64 f

instance : ToJS String where
  encode s := .str (strToUtf16 s)

instance [ToJS α] [ToJS β] : ToJS (α × β) where
  encode p := .arr [encode p.1, encode p.2]

instance [ToJS α] : ToJS (Option α) where
  encode
    | none => .arr [.int 0]
    | some a => .arr [.int 1, encode a]

instance [ToJS α] : ToJS (List α) where
  encode := encodeList
where
  encodeList : List α → Val
    | [] => .arr [.int 0]
    | x :: xs => .arr [.int 1, encode x, encodeList xs]

end MicroJS
