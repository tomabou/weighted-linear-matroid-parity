import WordFieldCapList
import WordFieldTrieColumn
import WordGaugeMarkerPass
import WordFieldRosterExpose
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






namespace Roster.Journal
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



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie (Lane Column)

theorem actual (a:Ready sc u x) (room:∀i∈x.line.desk.shelf.axes,i<N)
    (v:Model h N x.line.desk) (q:tracks h 0 N (number x.line.desk))
    (idx:Chrono.Index h N x.book) (mk:Marker.Stored h x.line) : SeenAt h N x := by
  have ends : ∀k∈x.book.cs,(x.book.link k).1∈x.line.desk.shelf.axes ∧
      (x.book.link k).2∈x.line.desk.shelf.axes:=fun _ m=>a.state.mounted.st.escrow.axes m
  refine ⟨idx,fun k m=>⟨room _ (ends k m).1, room _ (ends k m).2⟩,?_,?_,?_⟩
  · intro k m
    rw [q _ (room _ (ends k m).1),number,ite_eq_left (ends k m).1]
  · intro k m
    rw [mk _ (ends k m).1]
    cases x.line.mark (x.line.desk.s.g.block (x.book.link k).1) <;>rfl
  intro k m j member
  obtain ⟨f,v,t⟩:=v
  have alive:j∈x.line.desk.shelf.axes:=by
    rcases member with rfl|rfl
    · exact (ends _ m).1
    exact (ends _ m).2
  have e:=(v _ (room _ alive)).1
  rw [t _ alive] at e
  exact e

def ordinal := Expr.add (read0 4) (.mul (.reg .scale) (.reg .ti))
def recover := Expr.load .gram (lit 5) ordinal (lit 4)
def pointer (tipSide:Bool) := Expr.load .gram (lit 13) (pairAt recover tipSide) (lit (if tipSide then 0 else 1))
def keyLine : Lane:=⟨read0 4,recover⟩
def pLine : Lane:=⟨read0 4,pointer true⟩
def aLine : Lane:=⟨read0 4,pointer false⟩

theorem fetchKey (a:Const ρ) (src:Tape h 4 xs) (i:Nat) (m:i<xs.reverse.length)
    (reg:atReg ρ .ti i) : Reads h ρ recover (atAxis xs.reverse i) := by
  have lt:i<xs.length:=by simpa using m
  have q:=read a (by decide) src
  have line:=Reads.diff (h:=h) a (e₁:=read0 4) (e₂:=.reg .ti) (.raw q (by decide)) (.reg reg)
    q.fits reg.small
  have sub: (xs.length:Int)-i=(xs.length-1-i+1:Nat):=by omega
  rw [sub] at line
  have eq:=gram (literal a 5 (by decide)) line (literal a 4 (by decide))
  rw [src.data _ (by omega),Cash.axis_eq (by omega)] at eq
  rw [Cash.axis_eq m,List.getElem_reverse]
  exact eq

variable {A D₀:Nat→Nat}
structure Tally (h:Mem b) (N:Nat) (x:Sheet F P) (A D₀:Nat→Nat) : Prop where
  seen:SeenAt h N x
  tape:Tape h 4 (x.book.cs.filter (falling x))
  qty:x.book.cs.length≤N
  bound:∀k∈x.book.cs,k<N
  first:∀k∈queue x,get h .gram 13 (dir (Reopen.bud x.book k)) 1=A (Reopen.bud x.book k)
  last:∀k∈queue x,get h .gram 13 (dir (Reopen.tip x.book k)) 0=D₀ (Reopen.tip x.book k)
  fit:∀k∈queue x,A (Reopen.bud x.book k)<N ∧ D₀ (Reopen.tip x.book k)<N

abbrev keyValue (x:Sheet F P) (i:Nat):=atAxis (queue x) i
abbrev firstValue (x:Sheet F P) (A:Nat→Nat) (i:Nat):=A (Reopen.bud x.book (keyValue x i))
abbrev lastValue (x:Sheet F P) (D₀:Nat→Nat) (i:Nat):=D₀ (Reopen.tip x.book (keyValue x i))

theorem original (m:k∈queue x): k∈x.book.cs ∧ falling x k=true :=
  List.mem_filter.mp (List.mem_reverse.mp m)

theorem columns (s:Tally h N x A D₀) :
    Column h keyLine N (queue x).length (keyValue x) 600 ∧
    Column h aLine N (queue x).length (firstValue x A) 600 ∧
    Column h pLine N (queue x).length (lastValue x D₀) 600 := by
  have sz:(queue x).length≤N:=by rw [queue,List.length_reverse];exact Nat.le_trans (List.length_filter_le _ _) s.qty
  have count:∀ρ:Env b,Const ρ→atReg ρ .terms N→∃q,Eval h ρ (read0 4) (queue x).length q ∧ q≤600:=by
    intro ρ a _
    rw [queue,List.length_reverse]
    exact ⟨_,read a (by decide) s.tape,by decide⟩
  have mem:∀i<(queue x).length,keyValue x i∈queue x:=fun _ m=>Flat.axis_mem m
  refine ⟨⟨sz,fun i m=>s.bound _ (original (mem i m)).1,count,?_⟩,
    ⟨sz,fun i m=>(s.fit _ (mem i m)).1,count,?_⟩,⟨sz,fun i m=>(s.fit _ (mem i m)).2,count,?_⟩⟩
  · intro ρ a _ i m r
    obtain ⟨_,q,l⟩:=fetchKey a s.tape i m r
    exact ⟨_,q,Nat.le_trans l (by decide)⟩
  · intro ρ a _ i m r
    have data:=(legs a s.seen (fetchKey a s.tape i m r) (original (mem i m)).1).2
    have result:=gram (literal a 13 (by decide)) data (literal a 1 (by decide))
    rw [s.first (atAxis (x.book.cs.filter (falling x)).reverse i) (mem i m)] at result
    obtain ⟨_,q,l⟩:=result
    exact ⟨_,q,Nat.le_trans l (by decide)⟩
  intro ρ a _ i m r
  have data:=(legs a s.seen (fetchKey a s.tape i m r) (original (mem i m)).1).1
  have result:=gram (literal a 13 (by decide)) data (literal a 0 (by decide))
  rw [s.last (atAxis (x.book.cs.filter (falling x)).reverse i) (mem i m)] at result
  obtain ⟨_,q,l⟩:=result
  exact ⟨_,q,Nat.le_trans l (by decide)⟩

#print axioms columns
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
