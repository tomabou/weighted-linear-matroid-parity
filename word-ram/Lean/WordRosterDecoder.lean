import WordRosterLaunch
import WordRosterFrame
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

open WordRAM.FieldCPU.Gift (Accounted High spec)
open PortBill (physical)

def decodeAt (pc : Nat) : List Code:=launch++listAt (pc+11)++[.execute false finish]
theorem decodeLen (pc : Nat) : (decodeAt pc).length=29:=rfl

def tariff (u : Input F P) (x : Sheet F P) :=
  142+168*span u+358*x.book.cs.length+
    ((121+48*grand u)*(axes x).length+11)+(feeEnd (grand u) (axes x).length+1)

theorem decodeRun (front tail : List Code) (space : Small b (front.length+28))
    (r : Ready sc u x) (contact : x.harvest.Contact sc u)
    (src : Journal.Placed file.main x) (v : Chrono.Index file.main (physical u.n) x.book)
    (rank : atReg file.env .hit u.m) (cnt : labelAt σ (.reg 16)=grand u)
    (valid : Small b 66) (parts : Small b (2*span u+2*x.book.cs.length+1))
    (room : Small b (8*grand u+(axes x).length+1)) (dim : (axes x).length≤6*grand u)
    (small : ∀i∈axes x,Small b (i+1)) (ok : 0<grand u)
    (pre : High file sc x D₀ L₀ (desc width (grand u)) V M m₀ R)
    (tab : TripleTable file V M m₀ R width K)
    (raw : WordRoll.Raw sc u x.harvest L₀) (cap : grand u≤R*width) (pos : 0<width) :
    ∃out fee,Run C I (front++decodeAt front.length++tail)
      (atPC σ file front.length) (.step (atPC σ out (front.length+29))) fee ∧ fee≤tariff u x ∧ Frame file.main out.main ∧
      Accounted out u sc x (14*grand u+1) (addr u x) ∧
      High out sc x D₀ L₀ (desc width (grand u)) V M m₀ R ∧ TripleTable out V M m₀ R width K := by
  let f:=front++launch
  let g:=f++listAt (front.length+11)
  let z : List Code:=[.execute false finish]
  have fl : f.length=front.length+11:=by rw [show f=front++launch from rfl,List.length_append,launchLen]
  have gl : g.length=front.length+28:=by
    rw [show g=f++listAt (front.length+11) from rfl,List.length_append,fl,lineLength]
  obtain ⟨A,k,e,le,s,eq,tape,a⟩:=launchRun (C:=C) (I:=I) front (listAt (front.length+11)++z++tail)
    (space.down (by omega)) r contact src v rank cnt tab.br tab.bw valid parts room dim
  have y : Pool A.main (axes x) u D₀:=⟨tape,
    fun _ mi=>(s.gr 13 (valid.down (by decide)) _ _ small_zero (by decide)).trans (pre.live.row _ mi),small⟩
  obtain ⟨B,t,st,aux,bh,rows⟩:=runList (C:=C) (I:=I) (σ:=σ) f (z++tail)
    (space.down (by omega)) a y (eq.symm ▸ tab.aux) pre.slots raw cap pos
  have nd : (axes x).Nodup:=r.state.mounted.st.armed.ready.live.sparse.1
  obtain ⟨out,u₀,⟨o,f₀,p⟩,d,w⟩:=finalize bh (y.keep st valid).keys nd rows ok
  have endp:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=B) (cmd:=finish)
    (space.down (show g.length+0≤front.length+28 by omega))
    (WordBootCell.embedded g z tail 0 (by decide)) u₀
  have final:=Frame.props (out:={B with main:=out}) (combine s st f₀ p)
    bh (aux.trans eq) src v d w pre tab ok
  rw [gl] at endp
  rw [fl] at t
  simp only [decodeAt,g,f,z,List.append_assoc] at e t endp ⊢
  exact ⟨_,_,(e.append t).append (.one endp),Nat.add_le_add (Nat.add_le_add le (Nat.le_refl _)) (Nat.le_refl _),combine s st f₀ p,final⟩

#print axioms decodeRun

end Previous

end Roster
end Salary
end WordRAM.Native.Low32

