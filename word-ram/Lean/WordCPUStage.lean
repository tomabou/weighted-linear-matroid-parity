import WordCPU
import WordRAMInsert
import WordPairMachine
import WordPricePrimary

/-!
A native price/ordinary CPU. Two separate finite memories hold the main
and auxiliary tables. A static argument template is a literal instruction
sequence: per entry resolve one source address, read its *current* label,
and write two pairs of cells. No vector, coefficient function, comparison
result or choice of address provided by an oracle.
-/
namespace WordRAM.Native
open Ordinary WordGram ParityCode Lean.Grind

abbrev Args := List (Adr × Int)
variable {b f m r w u a t : Nat} {h : Mem b} {σ : State b f} {V : Store}
def labelAt (σ : State b f) (x : Adr) := (σ.ix (socket σ x)).val
def resolve (σ : State b f) (xs : Args) : Terms Nat :=
  xs.map fun x => (labelAt σ x.1, x.2)
def place (h : Mem b) (j l : Nat) (c : Int) : Mem b :=
  put (put h .label j 0 0 l) .coeff j 0 0 c

def stage (σ : State b f) (h : Mem b) : Args → Mem b
  | [] => h
  | (x,c)::xs => place (stage σ h xs) xs.length (labelAt σ x) c

theorem stage_data (σ : State b f) (h : Mem b) (xs : Args) {bank : Bank}
    (ok : bank = .gram ∨ bank = .digit) (i j k : Nat) :
    get (stage σ h xs) bank i j k = get h bank i j k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hl : bank ≠ .label := by grind
    have hc : bank ≠ .coeff := by grind
    simpa [stage,get,place,put,hl,hc] using ih

theorem stage_table (σ : State b f) (xs : Args) (tab : Table h V m r w) :
    Table (stage σ h xs) V m r w := by
  exact ⟨fun t ht i hi d hd => (stage_data _ _ _ (.inr rfl) _ _ _).trans
    (tab.digits t ht i hi d hd),
    fun t ht i hi j hj => (stage_data _ _ _ (.inl rfl) _ _ _).trans (tab.matrix t ht i hi j hj)⟩

theorem keep {xs : Terms Nat} (pre : Packed h m a xs) {j l : Nat} {c : Int}
    (sj : Small b j) (le : xs.length ≤ j) :
    Packed (place h j l c) m a xs := by
  induction pre with
  | nil => exact .nil
  | @cons i z xs _ il hz lab coeff ih =>
    have lt : xs.length < j := le
    have ne : (idx b xs.length).val ≠ j := by
      rw [idx_eq (sj.down (Nat.le_of_lt lt))]
      omega
    refine .cons (ih (Nat.le_of_lt lt)) il hz ?_ ?_
    · simpa [place,get,put,ne] using lab
    simpa [place,get,put,ne] using coeff

theorem staged (h : Mem b) (xs : Args) (sk : Small b xs.length)
    (ha : Small b a) (legal : ∀ x ∈ xs, labelAt σ x.1 < m ∧ x.2.natAbs ≤ a) :
    Packed (stage σ h xs) m a (resolve σ xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨⟨li,lc⟩,tail⟩ := List.forall_mem_cons.mp legal
    have sj := sk.down (Nat.le_succ xs.length)
    have sl : Small b (labelAt σ x.1) := (σ.ix (socket σ x.1)).isLt
    have sc : Fits b x.2 := ha.down lc
    simp only [resolve,List.map_cons,stage]
    refine .cons (keep (ih sj tail) sj (by simp [resolve])) li lc ?_ ?_
    · rw [List.length_map]
      unfold place
      rw [read_put _ _ _ sj small_zero small_zero _ _ _ sc]
      rw [ite_eq_right (by simp : ¬(Bank.label = .coeff ∧ xs.length = xs.length ∧ 0 = 0 ∧ 0 = 0))]
      exact written sj small_zero small_zero (nat_fits sl)
    rw [List.length_map]
    exact written sj small_zero small_zero sc

structure File (b : Nat) where
  main : Mem b
  aux : Mem b
  env : Env b

structure Machine (b f : Nat) where
  cpu : State b f
  file : File b

def setup (σ : State b f) (H : File b) (xs : Args) : File b :=
  ⟨stage σ H.main xs, stage σ H.aux xs,
    bind (bind (bind H.env .terms xs.length) .blk 0) .dig 0⟩

/-- 2 loads (including optional indirection) and 4 stores per operand;
set three loop registers, with literal argument count. -/
def setupCost (xs : Args) := 6*xs.length + 3

inductive Code where
  | ordinary (op : Inst)
  | capture (dst : Reg) (src : Adr)
  | lit (dst : Reg) (v : Int)
  | loadWeight (dst : Reg) (src : Adr)
  | compute (isAux : Bool) (dst : Reg) (e : Expr)
  | execute (isAux : Bool) (c : Cmd)
  | prepare (xs : Args)
  | branch (primary secondary : Expr) (target : Nat)

inductive Out (b f : Nat) where
  | step (s : Machine b f)
  | finish (o : Option (Stream b))
  | abort

def onward (σ : State b f) (H : File b) := Out.step (Machine.mk (next σ) H)
def lift (H : File b) : Next b f → Out b f
  | .step y => .step ⟨y,H⟩
  | .finish a => .finish a
  | .abort => .abort

def chosen (σ : State b f) (H : File b) (p z : Int) (target : Nat) :=
  Out.step (Machine.mk (if p < 0 ∨ (p = 0 ∧ z ≤ 0) then go σ target else next σ) H)

def File.bank (H : File b) (isAux : Bool) := if isAux then H.aux else H.main
def File.save (H : File b) (isAux : Bool) (x : Mem b) :=
  if isAux then { H with aux := x } else { H with main := x }

structure InputROM (b f : Nat) where
  data : Rom b f
  weights : Ix b → Word b

variable {F : Type} [Field F] [DecidableEq F]

/-- One decoded instruction. Ordinary opcodes are the original unit-cost
finite-field & index instructions. Decoding a structured expression/command
also costs one; all internal steps are charged separately. -/
inductive Do (C : Codec F f) (I : InputROM b f) (σ : State b f) (H : File b) :
    Code → Out b f → Nat → Prop where
  | core (op : Inst) : Do C I σ H (.ordinary op) (lift H (dispatch C I.data σ op)) 1
  | capture (dst : Reg) (src : Adr) : Do C I σ H (.capture dst src)
      (onward σ { H with env := bind H.env dst (labelAt σ src) }) 3
  | lit (dst : Reg) {v : Int} (hv : Fits b v) : Do C I σ H (.lit dst v)
      (onward σ { H with env := bind H.env dst v }) 1
  | weight (dst : Reg) {src : Adr} (le : labelAt σ src < I.data.g.val) :
      Do C I σ H (.loadWeight dst src)
        (onward σ { H with env := bind H.env dst (I.weights (σ.ix (socket σ src))).val }) 4
  | compute {lane : Bool} {dst : Reg} {e : Expr} {z : Int} {p : Nat}
      (run : Eval (H.bank lane) H.env e z p) (hz : Fits b z) :
      Do C I σ H (.compute lane dst e)
        (onward σ { H with env := bind H.env dst z }) (p+2)
  | execute {lane : Bool} {c : Cmd} {x : Mem b} {p : Nat}
      (run : Exec (H.bank lane) H.env c x p) :
      Do C I σ H (.execute lane c) (onward σ (H.save lane x)) (p+1)
  | prepare {xs : Args} (sk : Small b xs.length) (ha : ∀ x ∈ xs, Fits b x.2) :
      Do C I σ H (.prepare xs) (onward σ (setup σ H xs)) (setupCost xs+1)
  | branch {e d : Expr} {p z : Int} {target c v : Nat}
      (a : Eval H.main H.env e p c) (g : Eval H.aux H.env d z v) :
      Do C I σ H (.branch e d target) (chosen σ H p z target) (c+v+4)

def fetch (code : List Code) (σ : State b f) : Code :=
  code.getD σ.pc.val (.ordinary .abort)

def Tick (C : Codec F f) (I : InputROM b f) (code : List Code) (s : Machine b f) :=
  Do C I s.cpu s.file (fetch code s.cpu)

inductive Run (C : Codec F f) (I : InputROM b f) (code : List Code) :
    Machine b f → Out b f → Nat → Prop where
  | one {s : Machine b f} {o : Out b f} {p : Nat}
      (op : Tick C I code s o p) : Run C I code s o p
  | more {s s' : Machine b f} {o : Out b f} {p q : Nat}
      (op : Tick C I code s (.step s') p) (tail : Run C I code s' o q) :
      Run C I code s o (p+q)

#print axioms staged
end WordRAM.Native
