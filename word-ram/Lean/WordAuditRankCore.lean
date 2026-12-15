import WordAuditRanks
import WordGaugeClass
namespace WordAudit.Radix
open WordRAM
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
variable {m n i j x y b d:Nat} {h u t:Mem b} {ρ:Env b}
  {R X:Nat→Nat} {A:Nat→Nat→Int}

variable {k : Nat}

/-- Low-to-high signed digit passes. The histogram and exclusive scans
share the Gram scratch bank, never accessed in the comparison path. -/
def loadRank : Expr := .load .label (.reg .outer) (.reg .scale) .zero
def address : Expr :=
  .add (.mul (.add (.load .digit (.reg .outer) (.reg .dig) .zero) (.reg .terms))
      (.reg .labels)) loadRank
def rowLoop (body:Cmd) := Cmd.loop .outer (.reg .labels) body
def slots (body:Cmd) := Cmd.loop .outer (.reg .width) body
def init : Cmd := rowLoop (.store .label (.reg .outer) (.reg .scale) .zero .zero)
def clear : Cmd := slots (.store .gram (.reg .outer) .zero .zero .zero)
def increment : Cmd := .store .gram address .zero .zero
    (.add (.load .gram address .zero .zero) (.reg .scale))
def collect : Cmd := rowLoop increment
def base : Cmd := .store .gram .zero (.reg .scale) .zero .zero
def step : Cmd :=
  .store .gram (.add (.reg .outer) (.reg .scale)) (.reg .scale) .zero
    (.add (.load .gram (.reg .outer) (.reg .scale) .zero) (.load .gram (.reg .outer) .zero .zero))
def finish : Cmd := .store .label (.reg .outer) (.reg .scale) .zero
  (.load .gram address (.reg .scale) .zero)
def pass : Cmd := .both clear (.both collect (.both base (.both (slots step) (rowLoop finish))))
def build : Cmd := .both init (.loop .dig (.reg .blocks) pass)

structure Config (ρ:Env b) (m n:Nat) : Prop where
  unit:atReg ρ .scale (1:Nat)
  offset:atReg ρ .terms (2:Nat)
  rows:atReg ρ .labels m
  width:atReg ρ .width (5*m)
  height:atReg ρ .blocks n

structure Rows (h:Mem b) (m n:Nat) (A:Nat→Nat→Int) : Prop where
  bound:∀i<m,ParityRoute.small (A i)
  cell:∀i<m,∀d<n,WordRAM.get h .digit i d 0=A i d

structure Ready (h:Mem b) (m n:Nat) (A:Nat→Nat→Int) (d:Nat) : Prop extends Rows h m n A where
  rank:∀i<m,WordRAM.get h .label i 1 0=radix A m d i

theorem config_d (v:Config ρ m n) (k:Nat) : Config (WordRAM.bind ρ .dig k) m n :=
  ⟨v.unit,v.offset,v.rows,v.width,v.height⟩

theorem config_i (v:Config ρ m n) (k:Nat) : Config (WordRAM.bind ρ .outer k) m n :=
  ⟨v.unit,v.offset,v.rows,v.width,v.height⟩

theorem Rows.keep {a:Bank} {x y z v:Nat} (s:Rows h m n A) (ne:a≠.digit) :
    Rows (put h a x y z v) m n A := by
  refine ⟨s.bound,?_⟩
  intro i hi d hd
  rw [show WordRAM.get (put h a x y z v) .digit i d 0=WordRAM.get h .digit i d 0 by
    simp [WordRAM.get,put,Ne.symm ne]]
  exact s.cell _ hi _ hd

theorem Ready.keep {x y z v:Nat} (s:Ready h m n A d) :
    Ready (put h .gram x y z v) m n A d := by
  refine ⟨s.toRows.keep (by decide),?_⟩
  intro i hi
  rw [show WordRAM.get (put h .gram x y z v) .label i 1 0=WordRAM.get h .label i 1 0 by
    simp [WordRAM.get,put]]
  exact s.rank _ hi

theorem getSlot (v:Config ρ m n) (row:atReg ρ .outer i) (column:atReg ρ .dig d)
    (hi:i<m) (_hd:d<n) (source:WordRAM.get h .digit i d 0=A i d)
    (cap:ParityRoute.small (A i)) (rank:WordRAM.get h .label i 1 0=radix A m d i) :
    Eval h ρ address (bucket A (radix A m d) m d i) 13 := by
  have raw:Eval h ρ (.load .digit (.reg .outer) (.reg .dig) .zero) (A i d) 4:=by
    rw [←source];exact .load (var_read row) (var_read column) zero_read
  have label:Eval h ρ loadRank (radix A m d i) 4:=by
    rw [←rank];exact .load (var_read row) (var_read v.unit) zero_read
  have size:Small b (5*m):=v.width.small
  have bound:=cap d
  have piece:=Nat.mul_le_mul_right m (show (A i d+2).toNat≤4 by omega)
  have old:=narrow A d hi
  have sm:Small b ((A i d+2).toNat*m+radix A m d i):=size.down (by omega)
  have cast:Eval h ρ (.add (.load .digit (.reg .outer) (.reg .dig) .zero) (.reg .terms))
      ((A i d+2).toNat:Nat) 6:=by
    rw [Int.toNat_of_nonneg (by omega)]
    exact .add raw (var_read v.offset) (by unfold Fits;unfold Small at size;omega)
  have amount:Eval h ρ (.mul (.add (.load .digit (.reg .outer) (.reg .dig) .zero)
      (.reg .terms)) (.reg .labels)) ((A i d+2).toNat*m:Nat) 8:=by
    rw [Int.natCast_mul]
    have lim:=nat_fits (size.down (show (A i d+2).toNat*m≤5*m by omega))
    rw [Int.natCast_mul] at lim
    exact .mul cast (var_read v.rows) lim
  have ok:=nat_fits sm
  rw [Int.natCast_add] at ok
  rw [bucket,Int.natCast_add]
  exact .add amount label ok

#print axioms getSlot
end WordAudit.Radix
