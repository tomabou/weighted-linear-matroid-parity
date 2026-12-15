import WordGaugeGrid
/-! Link and tip synthesis using the freshly ingested mask matrix, in three linear passes. -/
namespace WordRAM.Native.Low32.Ingest
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open Reopen
open WordOrbit.Packed WordOrbit.Address WordRelative.Source
open Flat (key atAxis)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w : Books P}
  {R : Reg} {f : Nat→Nat→Int} {e : Expr} {xs : List Nat}

def lhs : Expr := .add (.add (.reg .old) (.add (.reg .outer) (.reg .outer))) (.reg .labels)
def rhs : Expr := .add lhs (.reg .labels)
def apex : Expr :=
  .add rhs (.mul (.reg .scale) (.load .gram (lit 4) (.reg .outer) lhs))

def script (k : Nat) (v : Expr) : Cmd := plane 2 k .tj .labels v
def left (n j _i : Nat) : Int := (n+2*j+1:Nat)
def right (n j _i : Nat) : Int := (n+2*j+2:Nat)
def center (w : Books P) (j _i : Nat) : Int := dir (tip w (Flat.key w j))
def links : Cmd := .both (script 0 lhs) (.both (script 1 rhs) (script 2 apex))

theorem named (h : Dense n w) (mj : j<w.cs.length) :
    w.link (Flat.key w j)=(n+2*j,n+2*j+1) := by
  have ke : Flat.key w j=j := by
    unfold Flat.key
    rw [h.1,List.getElem?_eq_getElem (by simpa using mj),List.getElem_range];rfl
  rw [h.2 _ (Flat.key_mem mj),ke]

theorem calcL (h : Mem b) (c : Config ρ n m t) (mj : j<m) (i : Nat) :
    Eval h (bind (bind ρ .outer j) .inner i) lhs (left n j i) 7 ∧ Fits b (left n j i) := by
  let σ := bind (bind ρ .outer j) .inner i
  have sj : atReg σ .outer j := decode (nat_fits (c.cuts.small.down (Nat.le_of_lt mj)))
  have e := c.full
  have plus : Fits b ((j:Int)+j) := by rw [←Int.natCast_add]; exact nat_fits (c.room.down (by omega))
  have sum : Fits b ((n:Int)+(j+j:Int)) := by
    rw [←Int.natCast_add,←Int.natCast_add]; exact nat_fits (c.room.down (by omega))
  have f : Fits b (left n j i) := nat_fits (c.room.down (by omega))
  have val : left n j i=(n:Int)+(j+j:Int)+1 := by unfold left;omega
  refine ⟨?_,f⟩
  rw [val]
  rw [val] at f
  exact .add (.add (var_read (show atReg σ .old n from c.spanReg))
    (.add (var_read sj) (var_read sj) plus) sum) (var_read (show atReg σ .labels 1 from c.one)) f

theorem calcR (h : Mem b) (c : Config ρ n m t) (mj : j<m) (i : Nat) :
    Eval h (bind (bind ρ .outer j) .inner i) rhs (right n j i) 9 ∧ Fits b (right n j i) := by
  have f : Fits b (right n j i) := nat_fits (c.room.down (by have :=c.full;omega))
  have val : right n j i=left n j i+1 := by unfold right left;omega
  refine ⟨?_,f⟩
  rw [val]
  rw [val] at f
  exact .add (calcL _ c mj i).1
    (var_read (show atReg (bind (bind ρ .outer j) .inner i) .labels 1 from c.one)) f

theorem calcT (c : Config ρ n w.cs.length t) (a : Dense n w)
    (ma : Grid h 4 1 w.cs.length t (mesh w)) (mj : j<w.cs.length) (i : Nat) :
    Eval h (bind (bind ρ .outer j) .inner i) apex (center w j i) 30 ∧ Fits b (center w j i) := by
  let σ := bind (bind ρ .outer j) .inner i
  have sc : Const σ := ⟨c.one,c.neg,c.space⟩
  have sj : atReg σ .outer j := decode (nat_fits (c.cuts.small.down (Nat.le_of_lt mj)))
  have val := Eval.load (a:=.gram) (sc.literal (h:=h) (4:Nat) (by decide))
    (var_read sj) (show Eval h σ lhs (n+2*j+1:Nat) 7 from (calcL _ c mj i).1)
  have ok := c.full
  rw [show n+2*j+1=1+(n+2*j) by omega,ma j mj _ (by omega)] at val
  let z := mesh w j (n+2*j)
  have sm : Fits b (-1*z) := by unfold z mesh bit;split <;> exact c.toConst.fits (by decide)
  have equal : center w j i=right n j i + -1*z := by
    unfold center dir tip right z mesh bit
    rw [named a mj]
    simp only
    split <;> omega
  have fit : Fits b (center w j i) := by
    unfold center dir tip
    rw [named a mj]
    split <;> exact nat_fits (c.room.down (by simp only;omega))
  refine ⟨?_,fit⟩
  rw [equal];rw [equal] at fit
  exact .add (calcR _ c mj i).1 (.mul (var_read sc.neg) val sm) fit

#print axioms calcT
end WordRAM.Native.Low32.Ingest
