import Init

/-!
Executable definitions for the edge certificate. No compiled Boolean is used
as proof. Numerals and the expressions for the linear forms are supplied by
the generator and checked by definitional equality.
-/
namespace V4.Packed

def mask (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def word (w i x : Nat) := Nat.land (Nat.shiftRight x (Nat.mul w i)) (mask w)
def low (n d : Nat) := Nat.div (mask n) (Nat.add (Nat.shiftLeft 1 d) 1)
def repeat1 (n w : Nat) := Nat.div (mask (Nat.mul n w)) (mask w)

def swap (m n w i x : Nat) :=
  let a := Nat.shiftLeft w i
  let b := Nat.mul m a
  let bits := Nat.mul (Nat.mul m n) w
  let sel := Nat.land (low bits b) (Nat.shiftLeft (low bits a) a)
  let s := Nat.sub b a
  let z := Nat.land (Nat.xor x (Nat.shiftRight x s)) sel
  Nat.xor (Nat.xor x z) (Nat.shiftLeft z s)

def transpose (m n w x : Nat) : Nat → Nat
  | 0 => x
  | j+1 => swap m n w j (transpose m n w x j)

inductive Parts
  | leaf (v : Nat)
  | branch (a b : Parts)

def cut (w : Nat) : Nat → Nat → Parts
  | 0, x => .leaf x
  | k+1, x =>
    let j := Nat.shiftLeft w k
    .branch (cut w k (Nat.land x (mask j))) (cut w k (Nat.shiftRight x j))

noncomputable def read (i : Nat) : Nat → Parts → Nat
  | 0, .leaf x => x
  | n+1, .branch a b =>
    read i n (Bool.rec b a (Nat.beq (Nat.land (Nat.shiftRight i n) 1) 0))
  | _, _ => 0

def dots (w : Nat) (v : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => Nat.add (dots w v c i) (Nat.mul (word w i c) (v i))

def top (n w : Nat) := Nat.shiftLeft (repeat1 n w) (Nat.sub w 1)
def le (n w a b : Nat) : Bool :=
  let t := top n w
  Nat.beq (Nat.land (Nat.sub (Nat.add t b) a) t) t

def half (n x q : Nat) := Nat.land (Nat.shiftRight x q) (Nat.mul (repeat1 n 112) (mask 56))
abbrev Vec := Nat → Nat
abbrev Mat := List Nat
abbrev Program := Nat → Vec → Vec → Bool
def all (test : Nat → Bool) : Mat → Bool
  | [] => true
  | a :: v => test a && all test v
def positive (n : Nat) (a b : Vec) (c : Nat) :=
  le n 112 (dots 56 a (Nat.shiftRight c 2800) 10) (dots 56 b c 50)
def evalM (v : Mat) (n : Nat) (a b : Vec) := all (positive n a b) v

def allM (f : Nat → Program) (n : Nat) (cnt : Vec) (v : Nat → Vec) : Nat → Bool
  | 0 => true
  | i+1 => f i n cnt (v i) && allM f n cnt v i

noncomputable def get (cols : Nat → Parts) (n high t i : Nat) :=
  let idx := Nat.add (Nat.mul t 5) (Nat.mod i 5)
  let addr := Nat.add (Nat.mul (Nat.mod idx n) (Nat.div 512 n)) (Nat.div idx n)
  half n (read addr 9 (cols (Nat.div i 5))) high

noncomputable def price (cols : Nat → Parts) (n i : Nat) :=
  get cols n (Nat.mul (Nat.land i 1) 56) (Nat.shiftRight i 1)
noncomputable def ready (cols : Nat → Parts) (n : Nat) (f : Nat → Program) (m : Nat) :=
  allM f n (fun g => get cols n 0 58 (Nat.mul g 5)) (price cols n) m

/-- A tag is an index of the global table. The proof of each atom binds
its exact value to the same table, regardless of how the record is used. -/
abbrev Book := Nat → Nat
def cat (low high bits : Nat) := Nat.add low (Nat.shiftLeft high bits)

inductive Build (b : Book) : Nat → Nat → Nat → Nat → Prop
  | atom (i x : Nat) (bound : Nat.ble i 200101 = true) (hit : b i = x) : Build b 1 1 i x
  | add {r s i j x y} (a : Build b r 1 i x) (c : Build b s 1 j y) :
      Build b (Nat.add r s) 1 (cat i j (Nat.mul 18 r)) (Nat.add x y)
  | pile {r n m i j x y} (a : Build b r n i x) (c : Build b r m j y) :
      Build b r (Nat.add n m) (cat i j (Nat.mul (Nat.mul 18 r) n)) (cat x y (Nat.mul 57344 n))

structure Box (b : Book) (r n : Nat) where
  key : Nat
  val : Nat
  built : Build b r n key val

def slot (b : Book) (i x : Nat) (bound : Nat.ble i 200101 = true) (hit : b i = x) :
    Box b 1 1 := ⟨i,x,.atom i x bound hit⟩

def join (b : Book) (r s : Nat) (a : Box b r 1) (c : Box b s 1) : Box b (Nat.add r s) 1 :=
  ⟨cat a.key c.key (Nat.mul 18 r), Nat.add a.val c.val, .add a.built c.built⟩

def stack (b : Book) (r n m : Nat) (a : Box b r n) (c : Box b r m) : Box b r (Nat.add n m) :=
  ⟨cat a.key c.key (Nat.mul (Nat.mul 18 r) n), cat a.val c.val (Nat.mul 57344 n),
   .pile a.built c.built⟩

structure Ten (α : Type) where
  e0 : α
  e1 : α
  e2 : α
  e3 : α
  e4 : α
  e5 : α
  e6 : α
  e7 : α
  e8 : α
  e9 : α

def Ten.atN {α : Type} (x : Ten α) : Nat → α
  | 0 => x.e0
  | 1 => x.e1
  | 2 => x.e2
  | 3 => x.e3
  | 4 => x.e4
  | 5 => x.e5
  | 6 => x.e6
  | 7 => x.e7
  | 8 => x.e8
  | _ => x.e9

def Ten.all (test : Nat → Bool) : Bool :=
  test 0 && test 1 && test 2 && test 3 && test 4 &&
  test 5 && test 6 && test 7 && test 8 && test 9

structure Batch (b : Book) where
  t0 : Box b 4 256
  t1 : Box b 16 256
  t2 : Box b 24 256
  t3 : Box b 16 256
  t4 : Box b 4 256
  t5 : Box b 4 256
  t6 : Box b 16 256
  t7 : Box b 24 256
  t8 : Box b 16 256
  t9 : Box b 4 256

abbrev Tags := Ten Nat
def sizes : Tags := ⟨4,16,24,16,4,4,16,24,16,4⟩
variable {b : Book}
def Batch.keys (x : Batch b) : Tags :=
  ⟨x.t0.key,x.t1.key,x.t2.key,x.t3.key,x.t4.key,
   x.t5.key,x.t6.key,x.t7.key,x.t8.key,x.t9.key⟩
def Batch.vals (x : Batch b) : Tags :=
  ⟨x.t0.val,x.t1.val,x.t2.val,x.t3.val,x.t4.val,
   x.t5.val,x.t6.val,x.t7.val,x.t8.val,x.t9.val⟩
def columns (x : Tags) (g : Nat) : Parts :=
  cut 28672 9 (transpose 512 256 112 (x.atN g) 8)

def group (x : Tags) : Nat → Parts
  | 0 => columns x 0
  | 1 => columns x 1
  | 2 => columns x 2
  | 3 => columns x 3
  | 4 => columns x 4
  | 5 => columns x 5
  | 6 => columns x 6
  | 7 => columns x 7
  | 8 => columns x 8
  | _ => columns x 9

noncomputable def test (f : Nat → Program) (k : Tags) (x : Batch b) : Bool :=
  (Ten.all fun g => Nat.beq (x.keys.atN g) (k.atN g)) &&
  ready (group x.vals) 256 f 116

def Paid (b : Book) (f : Nat → Program) (k : Tags) : Prop :=
  ∃ x : Batch b, test f k x = true

theorem pay (b : Book) (f : Nat → Program) (k : Tags) (x : Batch b)
    (h : test f k x = true) : Paid b f k := ⟨x,h⟩

end V4.Packed
