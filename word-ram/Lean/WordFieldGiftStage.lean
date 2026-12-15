import WordFieldGift
import WordSalaryGrantHit
namespace WordRAM.FieldCPU.Gift
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}

open Native.Low32.Salary
open Native.Low32.Salary.Carry.Switch (receive dispatch spanAt)
open Native.Low32.Salary.Gather (Setup desc)
open Consult.Roster (Common Slots)
open WordFredman (Cell)

variable {V : Store} {M ot : Nat→Int} {en : Enabled T sc u s} {Q : Slots}
  {owner : Cell→Nat} {role : ParityGuard.Role} {w m K : Nat}


variable {no : Nat}


open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Native.Low32.Salary.Carry.Switch.Residual (Dues Outside grant sizeGrant)
variable {σ : State b f} {I : InputROM b f}

open Native.Low32.Salary.Carry.Switch.Residual (publishHit)
def lead (front : List Code) := front++args++grant (front++args).length

theorem lead_len (front : List Code) : (lead front).length=front.length+20 := by
  rw [lead,List.length_append,sizeGrant,List.length_append];rfl

def cost (u : Input F P) := 44+1330*grand u

structure Received (H L : File b) (Q : Slots) (u : Input F P) (sc : Scalars P)
    (s : Sheet F P) (V : Store) (M : Nat→Int) (m R w K : Nat) : Prop where
  setup : Setup L.env Q.origin (spec (grand u)) R w
  countAt : atReg L.env .ti (grand u)
  hit : L.env .hit=H.env .hit
  aux : L.aux=H.aux
  tab : TripleTable L V M m R w K
  turns : Dues L.main s.harvest u
  data : ∀j<grand u,get L.main .gram 0 (spec (grand u)) j=Pulse.delta sc u s j
  outside : Outside H.main L.main (grand u) (spec (grand u))

theorem Received.banked (v : Received H L Q u sc s V M m R w K) :
    Pull.Banked L (Pulse.delta sc u s) (spec (grand u)) (count u) := by
  refine ⟨v.setup.target,fun j lt=>v.data j (by unfold grand;omega),?_⟩
  intro j _
  have:=Pulse.small (B:=s.line.desk.shelf.B) (xs:=reals sc u s.harvest) j
  unfold Pulse.delta;omega

theorem stage (C : Codec F f) (weights : Ix b→Word b)
    (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (origin : X.ix 23=Q.origin) (cnt : X.ix 16=grand u)
    (width : 0<w) (cap : grand u≤R*w)
    (tab : TripleTable H V M m R w K)
    (common : Common en Q role (desc w (grand u)) R w m M V ot owner)
    (pre : Start (lead front++back) u (pack x X front.length) n)
    (space : Small b (n+cost u+spec (grand u))) :
    ∃(L : File b) (i : Nat),Native.Run C (env C u weights) (lead front++back)
      (state C H (pack x X front.length)) (.step (state C L (pack x X (lead front).length))) i ∧
      i≤cost u ∧ Start (lead front++back) u (pack x X (lead front).length) (n+20) ∧
      Received H L Q u sc s V M m R w K := by
  let σ:=lower b C (pack x X front.length)
  have pos : front.length≤n:=pre.moves.1
  have lg : 1≤grand u:=by have:=en.big;unfold grand;omega
  have ok (i : Nat) (l : i≤n+cost u+spec (grand u)):=space.down l
  have reg (i : Nat) (le : i≤23) : labelAt σ (.reg i)=X.ix i := by
    change (WordRAM.idx b (X.ix (WordRAM.idx b i).val)).val=_
    have used : X.ix i≤n:=pre.moves.2 i
    rw [idx_eq (ok i (by unfold cost;omega)),idx_eq (ok (X.ix i) (by omega))]
  let top:=front++args
  obtain ⟨G,r,p,h,t,m₀,a₀,h₀⟩:=set (C:=C) (I:=env C u weights) (σ:=σ)
    front (grant top.length++back) (space.down (by unfold cost;omega)) tab
    ((reg _ (by decide)).trans origin) ((reg _ (by decide)).trans cnt)
    (space.down (by omega)) (space.down (by unfold cost spec;omega))
  have first : top.length=front.length+7:=by rw [show top=front++args from rfl,List.length_append];rfl
  obtain ⟨L,i,tic,le,aux,setting,unit,h₁,tb,flag,v,out⟩:=publishHit (C:=C) (I:=env C u weights)
    (σ:=σ) top back (space.down (by unfold cost;omega)) (space.down (by unfold cost;omega))
    width cap p h a c t common
  rw [←first] at r
  rw [←List.append_assoc] at r
  have len : (lead front).length=top.length+13:=by rw [lead_len,first]
  rw [←len] at tic
  rw [m₀] at out
  have next : Start (lead front++back) u (pack x X (lead front).length) (n+20) :=
    ⟨⟨by change (lead front).length≤_;omega,fun j=>Nat.le_trans (pre.moves.2 j) (Nat.le_add_right ..)⟩,
      Nat.le_trans pre.prog (Nat.le_add_right ..),Nat.le_trans pre.rows (Nat.le_add_right ..),
      Nat.le_trans pre.pairs (Nat.le_add_right ..),Nat.le_trans pre.columns (Nat.le_add_right ..)⟩
  exact ⟨L,_,r.append tic,by unfold cost;omega,next,
    setting,unit,h₁.trans h₀,aux.trans a₀,tb,flag,v,out⟩

#print axioms stage
end WordRAM.FieldCPU.Gift
