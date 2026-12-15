import WordRosterRead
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



def leaf (H : Harvest F P) (k : Nat) (m : Bool) := if m then mark H k else H.ledger.sets k

def heard (e : Expr) (m : Bool) := census (.reg .ti) (examine e 0 m)
def left (e : Expr) (m : Bool) := census (.reg .tj) (examine e 1 m)

theorem pickAt (a : H.Contact sc u) (k : Nat) (m : Bool) :
    H.board.B.filter (predicate H k m)=H.board.R.filter (leaf H k m) ∧
    H.board.N.filter (predicate H k m)=H.board.Z.filter (leaf H k m) := by
  have p:=a.phase.base.armed.ready.table.part
  have br : H.board.B⊆ends (graph u):=fun i mi=>p.mem_iff.mpr (List.mem_append_left _ mi)
  have cr : H.board.N⊆ends (graph u):=fun i mi=>p.mem_iff.mpr (List.mem_append_right _ mi)
  change _=(ParityBare.take H.board.B H.walk).filter _ ∧
    _=(ParityBare.take H.board.N H.walk).filter _
  unfold ParityBare.take
  rw [List.filter_filter,List.filter_filter]
  constructor <;>apply List.filter_congr
  · intro i mi;cases m <;> simp [predicate,leaf,Carry.turns,a.selectedReal,br mi,Bool.and_comm]
  intro i mi;cases m <;> simp [predicate,leaf,Carry.turns,a.selectedReal,cr mi,Bool.and_comm]

theorem splitCount (a : Registers ρ H u) (src : SourceAt h H u N) (r : H.Contact sc u)
    (loc : Locate h j k e) (idx : atReg ρ .outer j) (mk : k∈H.ledger.cs) (m : Bool) :
    Billable h ρ (heard e m) (H.board.R.filter (leaf H k m)).length (4+265*H.board.B.length) ∧
    Billable h ρ (left e m) (H.board.Z.filter (leaf H k m)).length (4+265*H.board.N.length) := by
  rw [←(pickAt r k m).1,←(pickAt r k m).2]
  obtain ⟨_,br,cr⟩:=listAt r
  have go (xs : List Nat) (l : Nat) (sl : l≤1)
      (sr : From h l xs) (dim : Small b xs.length) (lt : ∀i∈xs,i<span u)
      (sub : xs⊆H.front.desk.shelf.axes)
      (i : Nat) (mi : i<xs.length) (z : Int) :
      Billable h (bind2 ρ .dig .blk i z) (examine e l m) (predicate H k m (atAxis xs i)).toNat 260:=by
    have ok : Const (bind2 ρ .dig .blk i z):=⟨a.one,a.neg,a.space⟩
    have v:=lookup (d:=0) (R:=.dig) ok (counter (dim.down (by omega)) (by decide)) sr (by omega) mi Same.id
    exact verify ok src r loc idx mk v sl (lt _ (Flat.axis_mem mi)) (sub (Flat.axis_mem mi)) a.bound.small m
  constructor
  · exact tally a.rows.small (var_read a.rows) (go _ 0 (by decide) src.rows a.rows.small br
      (fun _ l=>List.mem_append_left _ (List.mem_append_left _ l)))
  exact tally a.cols.small (var_read a.cols) (go _ 1 (by decide) src.cols a.cols.small cr
    (fun _ l=>List.mem_append_right _ (List.mem_append_left _ l)))

def totalAt (e : Expr) := Expr.add (heard e false) (left e false)
def surplus (e : Expr) := Expr.add (left e true) (.mul (.reg .scale) (heard e true))

theorem tallyBound (r : H.Contact sc u) (k : Nat) (m : Bool) :
    (H.board.R.filter (leaf H k m)).length+(H.board.Z.filter (leaf H k m)).length≤span u := by
  rw [←(pickAt r k m).1,←(pickAt r k m).2,←(listAt r).1]
  exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

theorem weight (a : Registers ρ H u) (src : SourceAt h H u N) (r : H.Contact sc u)
    (loc : Locate h j k e) (idx : atReg ρ .outer j) (mk : k∈H.ledger.cs) :
    ∃n : Nat,Billable h ρ (totalAt e) n (9+265*span u) ∧ (n≠0 ↔ hits H k=true) := by
  obtain ⟨⟨p,b,c⟩,⟨q,d,f⟩⟩:=splitCount a src r loc idx mk false
  have sum:=tallyBound r k false
  have len:=(listAt r).1
  refine ⟨(H.board.R.filter (leaf H k false)).length+(H.board.Z.filter (leaf H k false)).length,
    ⟨p+q+1,?_,by omega⟩,?_⟩
  · rw [Int.natCast_add];exact .add b d (by rw [←Int.natCast_add];exact nat_fits (a.bound.small.down sum))
  rw [←List.length_append,←List.filter_append,Ne, List.length_eq_zero_iff, List.filter_eq_nil_iff,hits,List.any_eq_true]
  constructor
  · intro v
    exact Classical.byContradiction (fun n=>v fun i mi t=>n ⟨i,mi,t⟩)
  exact fun ⟨i,mi,t⟩ v=>v i mi t

#print axioms weight

#print axioms pickAt
#print axioms splitCount

theorem liveSign (a : Registers ρ H u) (src : SourceAt h H u N) (r : H.Contact sc u)
    (loc : Locate h j k e) (idx : atReg ρ .outer j) (mk : k∈H.ledger.cs) :
    Billable h ρ (positive (surplus e))
      (decide ((H.board.R.filter (mark H k)).length < (H.board.Z.filter (mark H k)).length)).toNat
      (33+265*span u+14*span u) := by
  let δ:=bind2 ρ .seen .hit 0 0
  have st : Registers δ H u:=⟨⟨a.one,a.neg,a.space⟩,a.rows,a.cols,a.keys,a.bound,a.room⟩
  obtain ⟨⟨p,b,c⟩,⟨q,d,f⟩⟩:=splitCount st src r loc idx mk true
  have cap:=tallyBound r k true
  have len:=(listAt r).1
  let X:=(H.board.R.filter (leaf H k true)).length
  let Y:=(H.board.Z.filter (leaf H k true)).length
  change X+Y≤span u at cap
  let v:=(Y:Int)+ -1*(X:Int)
  have sv:=a.bound.small
  have value : Billable h δ (surplus e) v (11+265*span u):=by
    exact ⟨_,.add d (.mul (var_read st.neg) b (sv.down (show (-1*(X:Int)).natAbs≤span u by omega)))
      (sv.down (show v.natAbs≤span u by unfold v;omega)),by omega⟩
  have got:=sign a.toConst (a.room.down (by omega)) a.bound value
    (by unfold v;omega) (by unfold v;omega)
  rw [show decide (0<v)=decide (X<Y) from Bool.eq_iff_iff.mpr (by simp;unfold v;omega),
      show 11+265*span u+22=33+265*span u by omega] at got
  exact got

def swapAt (e : Expr) := Expr.test (totalAt e) .zero (positive (surplus e))

theorem swapAtRun (a : Registers ρ H u) (src : SourceAt h H u N) (r : H.Contact sc u)
    (loc : Locate h j k e) (idx : atReg ρ .outer j) (mk : k∈H.ledger.cs) :
    Billable h ρ (swapAt e) (rotate H k).toNat (43+544*span u) := by
  obtain ⟨n,⟨j,v,l⟩,iff⟩:=weight a src r loc idx mk
  obtain ⟨q,t,y⟩:=liveSign a src r loc idx mk
  unfold rotate
  by_cases x:n=0
  · rw [Bool.eq_false_iff.mpr (fun z=>iff.mpr z x),Bool.false_and]
    subst n
    exact ⟨_,.yes v zero_read,by omega⟩
  rw [iff.mp x,Bool.true_and]
  exact ⟨_,.no v (by omega) t,by omega⟩

#print axioms swapAtRun

end Roster
end Salary
end WordRAM.Native.Low32

