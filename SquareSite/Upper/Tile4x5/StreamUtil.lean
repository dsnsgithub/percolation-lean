import SquareSite.Upper.TileCertEngine

/-!
# Stream-Packed Certificate Decoders for the 4×5 Tile Proof

Ultra-compact bit-stream chunk decoders for per-step bucket demands (`dPlusB`, `dMinusB`)
and flow blocks (`blocks`). Packing up to 32 entries per `Nat` literal reduces Lean AST
size by ~100× (keeping RAM < 2 GiB and elaboration fast) while maintaining exact bit-level
unpacking in Lean's kernel.
-/

namespace SquareSite.Upper.Tile4x5

def smask36 : ℕ := (1 <<< 36) - 1

/-- Decode a sparse `H`-mode packed 96-bit-lane word from a bit-stream `blob`,
consuming 36 bits per set bit of `mask` and returning `(word, remainingBlob)`. -/
def decodeStreamModesGo : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, _, blob, acc => (acc, blob)
  | s :: ss, sh, mask, blob, acc =>
    if mask == 0 then (acc, blob)
    else if (mask &&& 1) == 1 then
      decodeStreamModesGo ss (sh + 96) (mask >>> 1) (blob >>> 36)
        (acc ||| ((blob &&& smask36) <<< (sh + s)))
    else
      decodeStreamModesGo ss (sh + 96) (mask >>> 1) blob acc

/-- Pairwise bitwise OR for balanced reduction of shifted bucket entries. -/
def sbalOrPair : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x ||| y) :: sbalOrPair rest

def sbalOrFuel : ℕ → List ℕ → ℕ
  | 0, xs => xs.foldl (· ||| ·) 0
  | _, [] => 0
  | _, [x] => x
  | fuel + 1, xs => sbalOrFuel fuel (sbalOrPair xs)

def sbalOr (xs : List ℕ) : ℕ := sbalOrFuel 10 xs

/-- Unpack `n` active bucket entries from a bit-stream `blob`. Each entry has
`lo` (8 bits), `mask` (`H` bits), followed by `popcount(mask)` 36-bit mantissas. -/
def decodeBucketChunk (H : ℕ) (shifts : List ℕ) (maskH stride : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, blob =>
    let lo := blob &&& 0xFF
    let mask := (blob >>> 8) &&& maskH
    let (w, rest) := decodeStreamModesGo shifts 0 mask (blob >>> (8 + H)) 0
    (w <<< (stride * lo)) :: decodeBucketChunk H shifts maskH stride n rest

/-- Decode a list of stream-packed buckets into `List ℕ` for `dPlusB` / `dMinusB`. -/
def decodeBucketsStream (H : ℕ) (shifts : List ℕ) (raw : List (List (ℕ × ℕ))) : List ℕ :=
  let maskH := (1 <<< H) - 1
  let stride := 96 * H
  raw.map fun chunks =>
    sbalOr (chunks.flatMap fun c => decodeBucketChunk H shifts maskH stride c.1 c.2)

/-- Unpack `n` flow edges from a bit-stream `blob`. Each edge has `loU` (8 bits),
`loV` (8 bits), `mask` (`H` bits), followed by `popcount(mask)` 36-bit mantissas. -/
def decodeEdgeChunk (H : ℕ) (shifts : List ℕ) (maskH : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | n + 1, blob =>
    let loU := blob &&& 0xFF
    let loV := (blob >>> 8) &&& 0xFF
    let mask := (blob >>> 16) &&& maskH
    let (w, rest) := decodeStreamModesGo shifts 0 mask (blob >>> (16 + H)) 0
    (loU, loV, w) :: decodeEdgeChunk H shifts maskH n rest

/-- Decode a stream-packed block list `(bU, bV, [(cnt, blob), ...])` into standard flow blocks. -/
def decodeBlocksStream (H : ℕ) (shifts : List ℕ) (raw : List (ℕ × ℕ × List (ℕ × ℕ))) :
    List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  let maskH := (1 <<< H) - 1
  raw.map fun blk =>
    (blk.1, blk.2.1, blk.2.2.flatMap fun c => decodeEdgeChunk H shifts maskH c.1 c.2)

end SquareSite.Upper.Tile4x5
