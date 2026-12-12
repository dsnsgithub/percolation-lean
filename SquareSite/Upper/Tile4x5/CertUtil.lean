import SquareSite.Upper.TileCertEngine

/-!
# Compact Certificate Decoders for the 4×5 Tile Proof

Small, kernel-friendly structural decoders for:
1. Packed 288-bit orbit-run chunks (`unpackRunChunk`, `unpackLeafRuns`), keeping
   `AllRuns.lean` compact and fast to elaborate.
2. Shifted sparse mode-packed flow edges (`decodeSparseModesSh`, `decodeBlocksSh`)
   and sparse bucket demands (`decodeBucketSh`, `decodeBucketsSh`), storing 36-bit
   mantissas with per-mode power-of-2 bitshifts so each `Step{k}Half{h}.lean` is
   ~2× smaller on disk while reducing cleanly in Lean's kernel.
-/

namespace SquareSite.Upper.Tile4x5

def mask16 : ℕ := 0xFFFF
def mask32 : ℕ := 0xFFFFFFFF
def mask36 : ℕ := (1 <<< 36) - 1
def mask240 : ℕ := (1 <<< 240) - 1

/-- Unpack `n` runs from a single packed `Nat` `x` (288 bits per run:
`key` in bits `0..31`, `len` in bits `32..47`, `sums` in bits `48..287`). -/
def unpackRunChunk : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | n + 1, x =>
    (x &&& mask32, (x >>> 32) &&& mask16, (x >>> 48) &&& mask240) ::
      unpackRunChunk n (x >>> 288)

/-- Unpack a list of `(count, packedWord)` chunks into a flat list of runs. -/
def unpackLeafRuns (chunks : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  chunks.flatMap fun c => unpackRunChunk c.1 c.2

/-- Decode a sparse `H`-mode packed 96-bit-lane word from per-mode bitshifts `shifts`,
bitmask `mask`, and packed 36-bit mantissas `vals` (LSB-first for each set bit). -/
def decodeSparseModesShGo : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _, acc => acc
  | s :: ss, sh, mask, vals, acc =>
    if mask == 0 then acc
    else if (mask &&& 1) == 1 then
      decodeSparseModesShGo ss (sh + 96) (mask >>> 1) (vals >>> 36)
        (acc ||| ((vals &&& mask36) <<< (sh + s)))
    else
      decodeSparseModesShGo ss (sh + 96) (mask >>> 1) vals acc

def decodeSparseModesSh (shifts : List ℕ) (mask vals : ℕ) : ℕ :=
  decodeSparseModesShGo shifts 0 mask vals 0

/-- Decode a compactly stored block list `(bU, bV, [(hdr, vals), ...])` where
`hdr = loU | (loV <<< 8) | (mask <<< 16)` into standard flow blocks
`(bU, bV, [(loU, loV, w), ...])`. -/
def decodeBlocksSh (shifts : List ℕ) (raw : List (ℕ × ℕ × List (ℕ × ℕ))) :
    List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  raw.map fun blk =>
    (blk.1, blk.2.1, blk.2.2.map fun e =>
      (e.1 &&& 0xFF, (e.1 >>> 8) &&& 0xFF, decodeSparseModesSh shifts (e.1 >>> 16) e.2))

/-- Pairwise bitwise OR for balanced reduction of shifted bucket entries. -/
def balOrPair : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x ||| y) :: balOrPair rest

def balOrFuel : ℕ → List ℕ → ℕ
  | 0, xs => xs.foldl (· ||| ·) 0
  | _, [] => 0
  | _, [x] => x
  | fuel + 1, xs => balOrFuel fuel (balOrPair xs)

def balOr (xs : List ℕ) : ℕ := balOrFuel 10 xs

/-- Decode a single sparse bucket from `[(hdr, vals), ...]` where `hdr = lo | (mask <<< 8)`
into a packed `256 * H * 96`-bit bucket word. -/
def decodeBucketSh (H : ℕ) (shifts : List ℕ) (entries : List (ℕ × ℕ)) : ℕ :=
  let stride := 96 * H
  balOr (entries.map fun e =>
    let lo := e.1 &&& 0xFF
    let mask := e.1 >>> 8
    (decodeSparseModesSh shifts mask e.2) <<< (stride * lo))

/-- Decode a list of sparse buckets into `List ℕ` for `dPlusB` / `dMinusB`. -/
def decodeBucketsSh (H : ℕ) (shifts : List ℕ) (raw : List (List (ℕ × ℕ))) : List ℕ :=
  raw.map (decodeBucketSh H shifts)

end SquareSite.Upper.Tile4x5
