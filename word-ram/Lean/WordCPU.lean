import WordRAM
import ParityCode

/-!
Compilation of all non-price instructions. The field is fixed and finite:
choose an injection into f-bit words with a left inverse. The finite tables
for its arithmetic depend only on that field. Output is an append-only port;
there is no instruction to read or traverse past output. No price register
is present: a price opcode faults, never invoking an ideal-price primitive.
-/
namespace WordRAM.Ordinary
open ParityCode Lean.Grind

structure Codec (F : Type) (f : Nat) where
  enc : F → Ix f
  dec : Ix f → F
  ok : ∀ x, dec (enc x) = x

abbrev Stream (b : Nat) := List (Ix b × Ix b)

structure State (b f : Nat) where
  pc : Ix b
  ix : Ix b → Ix b
  data : Ix b → Ix f
  out : Stream b

structure Rom (b f : Nat) where
  m : Ix b
  g : Ix b
  n : Ix b
  a : Ix b → Ix b → Ix f

inductive Next (b f : Nat) where
  | step (s : State b f)
  | finish (out : Option (Stream b))
  | abort

variable {b f : Nat} {F P : Type}

def row (b : Nat) (e : Nat × Nat) : Ix b × Ix b := (idx b e.1,idx b e.2)
def lower (b : Nat) (C : Codec F f) (x : Ctrl F P) : State b f :=
  ⟨idx b x.pc,fun i => idx b (x.index i.val),fun i => C.enc (x.field i.val),
    x.result.map (row b)⟩

def image (b : Nat) (C : Codec F f) (u : Input F P) : Rom b f :=
  ⟨idx b u.m, idx b u.g, idx b u.n, fun i j => C.enc (u.a i.val j.val)⟩

def project (b : Nat) (C : Codec F f) :
    ParityMachine.Op (Ctrl F P) F Answer → Next b f
  | .step x => .step (lower b C x)
  | .abort => .abort
  | .finish o => .finish (o.map fun out => out.map (row b))

def socket (y : State b f) : Adr → Ix b
  | .reg i => idx b i
  | .ptr i => y.ix (idx b i)

def addressOK (b : Nat) : Adr → Prop
  | .reg i | .ptr i => Small b i

def ordinary (b : Nat) : Inst → Prop
  | .lit d _ | .one d | .emit d | .iszero d _ => addressOK b d
  | .mov d a | .inc d a | .dec d a | .inv d a | .le d a _ =>
      addressOK b d ∧ addressOK b a
  | .entry d a c | .plus d a c | .minus d a c | .prod d a c =>
      addressOK b d ∧ addressOK b a ∧ addressOK b c
  | .jump _ | .yes | .no | .abort => True
  | _ => False

structure Size (b : Nat) (u : Input F P) (x : Ctrl F P) : Prop where
  m : Small b u.m
  g : Small b u.g
  n : Small b u.n
  pc : Small b x.pc
  indices : ∀ i, Small b (x.index i)

variable {u : Input F P} {x : Ctrl F P} {C : Codec F f}
theorem socket_ok {a : Adr} (ok : Size b u x) (ha : addressOK b a) :
    (socket (lower b C x) a).val = a.atReg x.index := by
  cases a with
  | reg i => exact idx_eq ha
  | ptr i => simp only [socket,lower,idx_eq (ok.indices _),idx_eq (show Small b i from ha),
      Adr.atReg]

theorem index_ok {a : Adr} (ok : Size b u x) (ha : addressOK b a) :
    ((lower b C x).ix (socket (lower b C x) a)).val = x.index (a.atReg x.index) := by
  change (idx b (x.index (socket (lower b C x) a).val)).val = _
  rw [idx_eq (ok.indices _),socket_ok ok ha]

theorem data_ok {a : Adr} (ok : Size b u x) (ha : addressOK b a) :
    C.dec ((lower b C x).data (socket (lower b C x) a)) = x.field (a.atReg x.index) := by
  change C.dec (C.enc (x.field (socket (lower b C x) a).val)) = _
  rw [C.ok,socket_ok ok ha]

theorem update {X Y : Type} (A : Nat → X) (enc : X → Y)
    (d : Ix b) (v : X) :
    ParityMachine.put (fun i : Ix b => enc (A i.val)) d (enc v) =
      fun i : Ix b => enc (ParityMachine.put A d.val v i.val) := by
  funext i
  unfold ParityMachine.put
  by_cases e : i = d
  · subst d; simp
  simp [e,show i.val ≠ d.val from fun h => e (Fin.ext h)]

def go (y : State b f) (t : Nat) := { y with pc := idx b t }
def next (y : State b f) := go y (y.pc.val+1)
def si (y : State b f) (d : Adr) (z : Nat) :=
  { next y with ix := ParityMachine.put y.ix (socket y d) (idx b z) }
def sf (C : Codec F f) (y : State b f) (d : Adr) (z : F) :=
  { next y with data := ParityMachine.put y.data (socket y d) (C.enc z) }

theorem next_ok (ok : Size b u x) : next (lower b C x) = lower b C { x with pc := x.pc+1 } := by
  simp only [next,go,lower,idx_eq ok.pc]

theorem si_ok {d : Adr} (ok : Size b u x) (hd : addressOK b d) (z : Nat) :
    si (lower b C x) d z =
      lower b C { x with pc := x.pc+1, index := ParityMachine.put x.index (d.atReg x.index) z } := by
  have e := update x.index (idx b) (socket (lower b C x) d) z
  rw [socket_ok ok hd] at e
  unfold si
  rw [next_ok ok]
  exact congrArg (fun v => { lower b C { x with pc := x.pc+1 } with ix := v }) e

theorem sf_ok {d : Adr} (ok : Size b u x) (hd : addressOK b d) (z : F) :
    sf C (lower b C x) d z =
      lower b C { x with pc := x.pc+1, field := ParityMachine.put x.field (d.atReg x.index) z } := by
  have e := update x.field C.enc (socket (lower b C x) d) z
  rw [socket_ok ok hd] at e
  unfold sf
  rw [next_ok ok]
  exact congrArg (fun v => { lower b C { x with pc := x.pc+1 } with data := v }) e

variable [Field F] [DecidableEq F]

def dispatch (C : Codec F f) (u : Rom b f) (y : State b f) (op : Inst) : Next b f :=
  let i := fun d => (y.ix (socket y d)).val
  let d := fun a => C.dec (y.data (socket y a))
  match op with
  | .lit a v => .step (si y a v)
  | .mov a c => .step (si y a (i c))
  | .inc a c => .step (si y a (i c+1))
  | .dec a c => .step (si y a (i c-1))
  | .le a c t => .step (if i a ≤ i c then go y t else next y)
  | .jump t => .step (go y t)
  | .entry a i₁ i₂ =>
    if i i₁ < u.m.val ∧ i i₂ < u.n.val then
      .step (sf C y a (C.dec (u.a (y.ix (socket y i₁)) (y.ix (socket y i₂)))))
    else .abort
  | .one a => .step (sf C y a 1)
  | .plus a c e => .step (sf C y a (d c + d e))
  | .minus a c e => .step (sf C y a (d c - d e))
  | .prod a c e => .step (sf C y a (d c * d e))
  | .inv a c => if d c = 0 then .abort else .step (sf C y a (d c)⁻¹)
  | .iszero a t => .step (if d a = 0 then go y t else next y)
  | .emit a => if i a < u.g.val then
      .step { next y with out := row b (pair (i a)) :: y.out } else .abort
  | .yes => .finish (some y.out)
  | .no => .finish none
  | _ => .abort

variable [IntModule P] [LE P] [DecidableLE P]

theorem simulate (sc : Scalars P) (C : Codec F f) (ok : Size b u x)
    (op : Inst) (ho : ordinary b op) :
    dispatch C (image b C u) (lower b C x) op = project b C (ParityCode.decode sc u x op) := by
  cases op <;> simp only [ordinary] at ho
  all_goals try contradiction
  all_goals try rcases ho with ⟨ha,hc,he⟩
  all_goals try rcases ho with ⟨ha,hc⟩
  all_goals
    simp (disch := assumption) only [dispatch,ParityCode.decode,image,idx_eq ok.m,idx_eq ok.g,idx_eq ok.n,
      Codec.ok, index_ok ok, data_ok ok, si_ok ok, sf_ok ok, next_ok ok,project] <;>
      first | rfl | split <;> rfl
#print axioms simulate
end WordRAM.Ordinary
