import WordRosterZero
import WordRosterDecode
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



open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}

open Carry.Switch.Residual (complete reviveMore)
variable {dir : Nat→Nat}
open WordGram
open Repack.Active (sources)
variable {M : Nat→Int} {V : Store} {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int}
  {dec : Coord→Option Nat} {R width K : Nat} {G A out : File b}

namespace Previous

open Gather (desc)
open Consult.Roster (Slot)
variable {m₀ : Nat}

theorem launchRun (front tail : List Code) (space : Small b (front.length+10))
    (r : Ready sc u x) (contact : x.harvest.Contact sc u)
    (src : Journal.Placed file.main x) (v : Chrono.Index file.main N x.book)
    (rank : atReg file.env .hit u.m) (cnt : labelAt σ (.reg 16)=grand u)
    (br : atReg file.env .blocks R) (bw : atReg file.env .width width)
    (valid : Small b 66) (parts : Small b (2*span u+2*x.book.cs.length+1))
    (room : Small b (8*grand u+(axes x).length+1)) (dim : (axes x).length≤6*grand u) :
    ∃g fee,Run C I (front++launch++tail)
      (atPC σ file front.length) (.step (atPC σ g (front.length+11))) fee ∧
      fee≤142+168*span u+358*x.book.cs.length ∧ Same file.main g.main 5 8 1 ∧
      g.aux=file.aux ∧ Tape g.main 8 (axes x) ∧
      Header g.env (grand u) (axes x).length u.m R width 0 := by
  obtain ⟨A,e,am,aa,ab,aw,pre⟩:=prime (C:=C) (I:=I) front (prepare++closeAt++tail)
    (space.down (by omega)) rank cnt src valid parts
  let f:=front++openAt
  have fl : f.length=front.length+3:=by rw [show f=front++openAt from rfl,List.length_append];rfl
  obtain ⟨B,t,bm,ba,bh,bw',bb,recp⟩:=prepKeep (C:=C) (I:=I) (σ:=σ) f (closeAt++tail)
    (space.down (by omega)) pre contact
  let g:=f++prepare
  have gl : g.length=front.length+7:=by
    rw [show g=f++prepare from rfl,List.length_append,fl];rfl
  have b0:=bm.trans am
  obtain ⟨O,k,i,le,s,eq,tape,hdr⟩:=bindOld (C:=C) (I:=I) g tail (space.down (by omega))
    recp r (b0.symm ▸ src) (b0.symm ▸ v) (show atReg B.env .hit u.m from congrArg Subtype.val bh |>.trans pre.rank) cnt
    (show atReg B.env .blocks R from congrArg Subtype.val (bb.trans ab) |>.trans br)
    (show atReg B.env .width width from congrArg Subtype.val (bw'.trans aw) |>.trans bw) room dim
  rw [gl] at i
  rw [fl] at t
  simp only [launch,g,f,List.append_assoc] at e t i ⊢
  rw [b0] at s
  exact ⟨O,_,(e.append t).append i,by omega,s,eq.trans (ba.trans aa),tape,hdr⟩

def finish := Cmd.both zeroes aliases
def feeEnd (n l : Nat) := 3+1+(5+3)*(n+1)+2+(1+(1+79*l)+2)

theorem finalize (a : Header ρ (grand u) (axes x).length u.m R width j)
    (data : Tape old 8 (axes x)) (nd : (axes x).Nodup)
    (rows : RowSet old sc u x (axes x).length) (pos : 0<grand u) :
    ∃g,Exec old ρ finish g (feeEnd (grand u) (axes x).length) ∧
      (∃o,Write.Stable old o ∧ Cash.Held o g) ∧ Cash.Dir g (axes x) (addr u x) ∧
      InputAt sc (grand u) x g (addr u x) (14*grand u+1) 0 := by
  obtain ⟨h,e,q⟩:=blank a old
  have live : Tape h 8 (axes x):=
    ⟨(q.plane 5 (a.space.down (by decide)) (by decide) _ _).trans data.count,
      fun _ mi=>(q.plane 5 (a.space.down (by decide)) (by decide) _ _).trans (data.data _ mi)⟩
  obtain ⟨g,t,p,dir⟩:=publish a live nd
  refine ⟨g,.both e t,⟨h,q.toStable,p⟩,dir,?_,by omega,p.keep (q.has sc)⟩
  intro i mi
  have lt : (axes x).idxOf i<(axes x).length:=List.idxOf_lt_length_iff.mpr mi
  have val:=rows _ lt
  rw [Cash.axis_eq lt,List.getElem_idxOf] at val
  exact ⟨by unfold addr;have:=a.active;omega,p.keep (q.keep (i:=8*grand u+(axes x).idxOf i) (by omega) val)⟩

#print axioms launchRun
#print axioms finalize

end Previous

end Roster
end Salary
end WordRAM.Native.Low32

