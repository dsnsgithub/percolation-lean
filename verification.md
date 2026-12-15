## 1. Generate Challenge.ndjson yourself and verify hash

```bash
lake env leanexport Challenge -- \
  SquareSite.critical_lower_bound \
  SquareSite.critical_upper_bound \
  propext Quot.sound Classical.choice \
  Quot Quot.mk Quot.lift Quot.ind \
  Nat Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod \
  Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
  String String.mk String.ofList Char Char.ofNat List \
  eagerReduce optParam autoParam semiOutParam outParam \
  > Challenge.ndjson && ls -lh Challenge.ndjson


sha256sum Challenge.ndjson
# 337179bf01c82e6eebb75a6a7d0bf31fe67f2489c95790953e951026e717e5f6  Challenge.ndjson
```

## 2. Use my provided (untrusted) Solution.ndjson or generate it yourself

```bash
TARGETS=(
  SquareSite.critical_lower_bound
  SquareSite.critical_upper_bound
  propext Quot.sound Classical.choice
  Quot Quot.mk Quot.lift Quot.ind
  Nat Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod
  Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String String.mk String.ofList Char Char.ofNat List
  eagerReduce optParam autoParam semiOutParam outParam
)

CONE_FLAGS=()
for t in "${TARGETS[@]}"; do
  CONE_FLAGS+=(-c "$t")
done

lake env olean-export Solution "${CONE_FLAGS[@]}" --rss -o Solution.ndjson


sha256sum Solution.ndjson
# 8e50651bc4b972ef652c15c2a42304b0b13fc009d296c296f694e1ffede889a3  Solution.ndjson
```

## 3. Verify with Comparator

Con-ron:
```bash
elan run leanprover/lean4-nightly:nightly-2026-12-11 \
  con-ron --compare --progress=1000 Challenge.ndjson Solution.ndjson
```

Normal:

The reason to use nightly is that Lean stable has a bug that makes large numbers parse very slowly: https://github.com/leanprover/lean4/pull/17071.

```
elan run leanprover/lean4-nightly:nightly-2026-12-11 \
  lake comparator \
    --challenge-from-export=Challenge.ndjson \
    --solution-from-export=Solution.ndjson
```
