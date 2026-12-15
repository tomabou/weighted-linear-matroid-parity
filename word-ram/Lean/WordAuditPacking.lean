import WordAuditHistogram
import WordAddressPrice

namespace WordAudit.Foreign
open WordRAM
variable {b m r w p q c i j n:Nat} {V:Store} {h:Mem b} {ρ:Env b}

def flat (V:Store) (i d:Nat) := V i (d,0)

/-- Copy the right rank to a one-word scratch, keeping the second
value at its permanent label address until the branch. -/
def fetch (reg:Reg) : Expr := .load .label (.reg reg) (.reg .scale) .zero

def prepare : Cmd := .store .label .zero .zero .zero (fetch .inner)
def filled (h:Mem b) (q:Nat) := put h .label 0 0 0 q
def compareRank : Expr :=
  .add (fetch .outer) (.mul (.reg .old) (.load .label .zero .zero .zero))

def Keep (h h':Mem b) := ∀a i j k, (a=.digit ∨ a=.gram ∨
  (a=.label ∨ a=.coeff) ∧ Small b j ∧ j≠0) → get h' a i j k=get h a i j k

theorem remains : Keep h (filled h q) := by
  intro a i j k test
  rcases test with rfl|rfl|⟨e,bound,nz⟩
  · simp [filled,WordRAM.get,put]
  · simp [filled,WordRAM.get,put]
  rcases e with rfl|rfl <;> simp [filled,WordRAM.get,put,idx_eq bound,nz]

theorem Keep.trans {a y z:Mem b} (old:Keep a y) (e:Keep y z) : Keep a z :=
  fun i j k l t=>(e i j k l t).trans (old i j k l t)

theorem Keep.refl (a:Mem b) : Keep a a := fun _ _ _ _ _=>rfl


theorem Keep.table {h':Mem b} (e:Keep h h') (one:Small b 1)
    (old:Radix.Ready h m n (flat V) n) : Radix.Ready h' m n (flat V) n := by
  refine ⟨⟨old.bound,?_⟩,?_⟩
  · intro i lt d le
    rw [e _ _ _ _ (.inl rfl)]
    exact old.cell _ lt _ le
  intro i lt
  rw [e _ _ _ _ (.inr (.inr ⟨.inl rfl,one,by decide⟩))]
  exact old.rank _ lt

theorem fill (left:atReg ρ .outer i) (right:atReg ρ .inner j)
    (one:atReg ρ .scale 1) (minus:atReg ρ .old (-1))
    (l:get h .label i 1 0=p) (r:get h .label j 1 0=q) (mreg:Small b m)
    (lp:p<m) (lq:q<m) :
    Exec h ρ prepare (filled h q) 8 ∧
    Eval (filled h q) ρ compareRank ((p:Int)+ -1*q) 11 ∧ Keep h (filled h q) := by
  have o:atReg ρ .scale (1:Nat):=one
  have qo:Small b q:=mreg.down (Nat.le_of_lt lq)
  have read:Eval h ρ (fetch .inner) q 4:=by
    rw [←r]
    exact .load (var_read right) (var_read o) zero_read
  have x:Eval (filled h q) ρ (fetch .outer) p 4:=by
    have rp:get (filled h q) .label i 1 0=p:=by
      unfold filled
      rw [read_put _ _ _ left.small o.small small_zero _ _ _ (nat_fits qo)]
      simpa using l
    rw [←rp]
    exact .load (var_read left) (var_read o) zero_read
  have y:Eval (filled h q) ρ (.load .label .zero .zero .zero) q 4:=by
    have rp:get (filled h q) .label 0 0 0=q:=by
      unfold filled
      rw [read_put _ _ _ small_zero small_zero small_zero _ _ _ (nat_fits qo)]
      simp
    rw [←rp];exact .load zero_read zero_read zero_read
  unfold Small at mreg
  refine ⟨.store zero_read zero_read zero_read read,?_,remains⟩
  exact .add x (.mul (var_read minus) y (by unfold Fits;omega)) (by unfold Fits;omega)

#print axioms fill
end WordAudit.Foreign
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign
variable {name:Nat→Nat} {top c p q:Nat} {tag:Nat→Nat→Int} {δ:Lex P}

structure Directory (h:Mem b) (x:Sheet F P) (j:Nat) (name:Nat→Nat)
    (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c top m r w n:Nat) (V:Store) : Prop where
  ages:WordOrbit.Address.Fits x name top
  bound:Small b top
  room:Small b m
  cut:Small b c
  ordered:∀d<n,mapping (d,0)=some d
  matrix:Radix.Ready h m n (flat V) n
  bounded:∀ a d,(V a d).natAbs≤2
  anchor:∃a,a<m ∧ WordRAM.get h .label c 2 1=a
  find:∀i∈chosen x j,name i<m ∧
    ∀a:Nat,WordRAM.get h .label c 2 1=a→∀d<n,flat V (name i) d-flat V a d=tag i d

variable {mapD:Coord→Option Nat} {V:Store} {h:Mem b}

theorem Directory.keep {h':Mem b}
    (dir:Directory h x j name tag mapD c top m r w (grand u) V)
    (two:Small b 2) (kept:Keep h h') :
    Directory h' x j name tag mapD c top m r w (grand u) V := by
  have one:=two.down (by decide : 1≤2)
  refine ⟨dir.ages,dir.bound,dir.room,dir.cut,dir.ordered,kept.table one dir.matrix,
    dir.bounded,?_,?_⟩
  · rw [kept .label c 2 1 (.inr (.inr ⟨.inl rfl,two,by decide⟩))]
    exact dir.anchor
  intro i mi
  rw [kept .label c 2 1 (.inr (.inr ⟨.inl rfl,two,by decide⟩))]
  exact dir.find _ mi

theorem Directory.ordering
    (dir:Directory h x j name tag mapD c top m r w (grand u) V)
    (mi:i∈chosen x j) (mv:v∈chosen x j)
    (left:atReg ρ .outer (name i)) (right:atReg ρ .inner (name v))
    (one:atReg ρ .scale 1) (minus:atReg ρ .old (-1))
    (two:Small b 2) :
    ∃h' z, Exec h ρ prepare h' 8 ∧ Keep h h' ∧
      Directory h' x j name tag mapD c top m r w (grand u) V ∧
      Eval h' ρ compareRank z 11 ∧
      (grade (grand u) (tag i)≤grade (grand u) (tag v) ↔ z≤0) := by
  obtain ⟨lp,_⟩:=dir.find i mi
  obtain ⟨lq,_⟩:=dir.find v mv
  let rows:=flat V
  let scores:=Radix.radix rows m (grand u)
  obtain ⟨exec,ev,keep⟩:=fill left right one minus (dir.matrix.rank _ lp) (dir.matrix.rank _ lq)
    dir.room (Radix.narrow _ _ lp) (Radix.narrow _ _ lq)
  refine ⟨_,_,exec,keep,dir.keep two keep,ev,?_⟩
  obtain ⟨a,_,e⟩:=dir.anchor
  have exactRow (i:Nat) (mem:i∈chosen x j) :
      grade (grand u) (tag i)=grade (grand u) (rows (name i))+ -grade (grand u) (rows a):=by
    unfold grade
    rw [←subcode]
    apply ParityNest.code_eq
    exact fun d hd=>((dir.find _ mem).2 a e d (List.mem_range.mp hd)).symm
  have le:scores (name i)≤scores (name v) ↔
      grade (grand u) (rows (name i))≤grade (grand u) (rows (name v)):=
    Radix.ordered dir.matrix.bound lp lq _
  change _ ↔ (scores (name i):Int)+ -1*scores (name v)≤0
  rw [exactRow i mi,exactRow v mv]
  omega

#print axioms Directory.ordering
end Foreign
end WordAudit
