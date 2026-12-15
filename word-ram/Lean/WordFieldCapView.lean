import WordFieldCapWrite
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
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}

structure Accounts (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (V:Store) (M:Nat→Int) (dec:Coord→Option Nat) (m:Nat) (A D₀:Nat→Nat) : Prop where
  plus:∀i∈x.line.desk.shelf.axes,role x i=.plus→Label sc (Ground u) V M dec m (A i) (hgt x i-WordClockMin.o x)
  raw:∀k∈x.book.cs,Label sc (Ground u) V M dec m (D₀ (Reopen.tip x.book k)) (x.book.p (Reopen.tip x.book k))

theorem tipLive (a:Ready sc u x) (m:k∈x.book.cs) : Reopen.tip x.book k∈axes x := by
  have both:=a.state.mounted.st.escrow.axes m
  unfold Reopen.tip;split
  · exact both.1
  exact both.2

theorem live (a:Ready sc u x) (h:k∈queue x) :
    (Reopen.bud x.book k)∈x.line.desk.shelf.axes ∧ role x (Reopen.bud x.book k)=.plus ∧
    (Reopen.tip x.book k)∈x.line.desk.shelf.axes := by
  obtain ⟨m,v⟩:=original h
  have both:=a.state.mounted.st.escrow.axes m
  refine ⟨?_,(WordClockMin.paid a m v).1,?_⟩
  · unfold Reopen.bud;split
    · exact both.2
    exact both.1
  unfold Reopen.tip;split
  · exact both.1
  exact both.2

theorem Accounts.atKey (h:Accounts sc u x V M dec m A D₀) (a:Ready sc u x) (mk:k∈queue x) :
    Label sc (Ground u) V M dec m (A (Reopen.bud x.book k)) (capLegs x k).1 ∧
    Label sc (Ground u) V M dec m (D₀ (Reopen.tip x.book k)) (capLegs x k).2 := by
  obtain ⟨b,p,_⟩:=live a mk
  exact ⟨h.plus _ b p,h.raw _ (original mk).1⟩

def name (x:Sheet F P) (base j:Nat) := keyValue x (j-base)

theorem prepared (a:Ready sc u x) (act:Accounts sc u x V M dec m A D₀)
    (ready:Cabin root base N σ file) (p:Panels base σ N x A D₀)
    (size:(queue x).length≤N) :
    View sc u x σ dec m V M (name x base) ∧ Mirrored σ N x := by
  have lo:=ready.tree.low
  have area:=ready.secure
  refine ⟨⟨by rw [ready.left,p.count],?_,?_⟩,?_⟩
  · rw [ready.right];exact ready.limit.down (by omega)
  · intro i k mk
    obtain ⟨lt,eq⟩:=List.getElem?_eq_some_iff.mp mk
    have key:keyValue x i=k:=by rw [keyValue,Cash.axis_eq lt,eq]
    have pair:=act.atKey a (show k∈queue x from List.mem_of_getElem? mk)
    rw [ready.left,ready.right]
    refine ⟨by omega,by omega,ready.limit.down (by omega),ready.limit.down (by omega),?_,?_,?_⟩
    · rw [p.first _ lt,firstValue,key];exact pair.1
    · rw [p.last _ lt,lastValue,key];exact pair.2
    rw [name,Nat.add_sub_cancel_left,key]
  intro i k mk
  obtain ⟨lt,eq⟩:=List.getElem?_eq_some_iff.mp mk
  rw [ready.left]
  refine ⟨by omega,ready.limit.down (by omega),?_⟩
  rw [show base+i+N=base+N+i by omega,p.keys _ lt,keyValue,Cash.axis_eq lt,eq]

theorem build (loc:Lines b pc (banner pc) prog) (atPc:σ.pc.val=pc)
    (c:Cabin root base N σ file) (src:Tally file.main N x A D₀)
    (a:Ready sc u x) (act:Accounts sc u x V M dec m A D₀) :
    ∃τ U q,Run C I prog ⟨σ,file⟩ (.step ⟨τ,U⟩) q ∧ q≤ticket N x ∧ τ.pc.val=pc+78 ∧
      Screen base (3*N) σ τ file U ∧ Cabin root base N τ U ∧
      View sc u x τ dec m V M (name x base) ∧ Mirrored τ N x := by
  obtain ⟨Y,U,k,e,l,f,g,w,p⟩:=write (C:=C) (I:=I) loc atPc c src
  exact ⟨_,_,_,e,l,f,g,w,prepared a act w p (columns src).1.size⟩

#print axioms build
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
