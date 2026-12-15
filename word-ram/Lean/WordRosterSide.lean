import WordRosterAxis
import WordRosterEmit
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}


def From (h : Mem b) (l : Nat) (xs : List Nat) :=
  ∀j<xs.length,get h .gram 14 l j=atAxis xs j

structure SourceAt (h : Mem b) (H : Harvest F P) (u : Input F P) (N : Nat) : Prop where
  rows : From h 0 H.board.B
  cols : From h 1 H.board.N
  keys : From h 2 H.ledger.cs
  high : ∀i∈H.front.desk.shelf.axes,i<N
  live : Chrono.Index h N H.ledger
  dues : Dues h H u

structure Registers (ρ : Env b) (H : Harvest F P) (u : Input F P) : Prop extends Const ρ where
  rows : atReg ρ .ti H.board.B.length
  cols : atReg ρ .tj H.board.N.length
  keys : atReg ρ .inner H.ledger.cs.length
  bound : atReg ρ .old (span u)
  room : Small b (2*span u+2*H.ledger.cs.length+1)

def label (l : Nat) (r : Reg) : Expr := .load .gram (lit 14) (lit l) (.reg r)
def key (l : Nat) : Expr := .add (label l .outer) (.reg .labels)
def bitAt (e : Expr) : Expr := .load .gram (lit 11) e .zero
def sample (l : Nat) (yes : Bool) : Expr :=
  .test (bitAt (label l .outer)) (if yes then .zero else .reg .labels) (if yes then .reg .labels else .zero)
def twin (z : Nat) : Expr :=
  .add (.add (.reg .old) (.add (.reg .outer) (.reg .outer))) (lit (z+1))
def endpoints (lim : Reg) (l : Nat) (yes : Bool) : Cmd:=
  .loop .outer (.reg lim) (emit 6 (key l) (sample l yes))
def dummy (z : Nat) : Cmd:=.loop .outer (.reg .inner) (emit 6 (twin z) (.reg .labels))

theorem lookup {R : Reg} (a : Const ρ) (q : atReg ρ R j)
    (src : From old l xs) (small : l≤2) (m : j<xs.length)
    (z : Same old h 5 d 1) :
    Eval h ρ (label l R) (atAxis xs j) (32+2*l) := by
  rw [←src j m,←z.gr 14 (a.space.down (by decide)) l j q.small (.inl (by decide)),
    show 32+2*l=29+(1+2*l)+1+1 by omega]
  exact .load (a.literal _ (by decide)) (a.literal l (by omega)) (var_read q)

theorem chosen (a : Const ρ) (q : Eval h ρ e (bit (Carry.turns H i)) n) (yes : Bool) :
    Eval h ρ (.test e (if yes then .zero else .reg .labels) (if yes then .reg .labels else .zero))
      ((if yes then Carry.turns H i else !(Carry.turns H i)).toNat) (n+1+1) := by
  cases e : Carry.turns H i <;>rw [e] at q <;>cases yes
  · exact .yes (q:=1) q (var_read a.one)
  · exact .yes (q:=1) q zero_read
  · exact .no (q:=1) (i:=1) q (by decide) zero_read
  exact .no (q:=1) (i:=1) q (by decide) (var_read a.one)

theorem side (a : Registers ρ H u) (data : SourceAt old H u N)
    (src : From old l xs) (small : l≤1) (size : xs.length≤span u)
    (lo : ∀i∈xs,i<span u) (yes : Bool) :
    Segment old ρ 6 xs Ingest.dir (fun i=>if yes then Carry.turns H i else !(Carry.turns H i))
      (key l) (sample l yes) 36 61 := by
  intro j mj g keep
  have ok : Const (bind ρ .outer j):=⟨a.one,a.neg,a.space⟩
  have q : atReg (bind ρ .outer j) .outer j:=one_bound (a.bound.small.down (by omega))
  have v:=lookup ok q src (by omega) mj keep
  have lt:=lo _ (Flat.axis_mem mj)
  have sm : Small b (Ingest.dir (atAxis xs j)):=a.bound.small.down lt
  have k : Eval g (bind ρ .outer j) (key l) (Ingest.dir (atAxis xs j)) (32+2*l+1+1):=by
    unfold Ingest.dir;rw [Int.natCast_add]
    exact .add v (var_read (show atReg _ .labels (1:Nat) from ok.one))
      (by rw [←Int.natCast_add];exact nat_fits sm)
  have t : Eval g (bind ρ .outer j) (bitAt (label l .outer))
      (bit (Carry.turns H (atAxis xs j))) (23+(32+2*l)+1+1):=by
    rw [←data.dues.flip _ lt,←keep.gr 11 (ok.space.down (by decide)) _ _ small_zero (.inl (by decide))]
    exact .load (ok.literal _ (by decide)) v zero_read
  exact ⟨⟨_,k,by omega⟩,sm,_,chosen ok t yes,by omega⟩

theorem dummyAt (a : Registers ρ H u) (old : Mem b) (z : Nat) (mz : z≤1) :
    Segment old ρ 6 (List.range H.ledger.cs.length) (fun i=>Ingest.dir (span u+2*i+z)) (fun _=>true)
      (twin z) (.reg .labels) 11 1 := by
  intro j mj g _
  rw [List.length_range] at mj
  rw [Cash.axis_eq (by simpa using mj : j<(List.range H.ledger.cs.length).length),List.getElem_range]
  have ok : Const (bind ρ .outer j):=⟨a.one,a.neg,a.space⟩
  have reg : atReg (bind ρ .outer j) .outer j:=one_bound (a.keys.small.down (by omega))
  have num : atReg (bind ρ .outer j) .old (span u):=a.bound
  have room:=a.room
  have bound:=a.room.down (show Ingest.dir (span u+2*j+z)≤2*span u+2*H.ledger.cs.length+1 by unfold Ingest.dir;omega)
  have dd:=ok.literal (h:=g) (z+1:Nat) (by omega)
  rw [Int.natAbs_natCast] at dd
  have val : Eval g (bind ρ .outer j) (twin z) (Ingest.dir (span u+2*j+z)) (5+(1+2*(z+1))+1):=by
    rw [show ((Ingest.dir (span u+2*j+z):Nat):Int)=span u+((j:Int)+j)+((z+1:Nat):Int) by unfold Ingest.dir;omega]
    unfold Small at room
    exact .add (.add (var_read num) (.add (var_read reg) (var_read reg) (by unfold Fits;omega))
      (by unfold Fits;omega)) dd (by unfold Fits;omega)
  exact ⟨⟨_,val,by omega⟩,bound,_,var_read ok.one,by decide⟩

#print axioms side
#print axioms dummyAt

end Roster
end Salary
end WordRAM.Native.Low32

