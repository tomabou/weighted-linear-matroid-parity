import WordOriginRegenerate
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



open Native.Low32
open WordRelative.Source (contactAt after)
open PortController (span)
open WordOrbit.Address (axes)
variable {c : Cursor sc u} {r : Nat} {dir : Nat→Nat}

open WordGram
open Consult.Roster (Slot)
variable {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int} {dec : Coord→Option Nat}

open Roster.Previous (decodeAt addr decodeLen decodeRun)


open WordRoll.Buckets (Job cuts)
open WordSize (maxPrice)
open Carry (remaining)
open Native.Linear (RoomFor)
variable {W : Nat}

open WordAudit (blockWidth blockCount blockDims)
open WordRoll.Buckets (rate)

open WordRoll.Buckets (freeO)


open WordRoll.Buckets (shiftStart shiftEnd revalueFree recoverO)

structure Trail (c : Cursor sc u) (H B : File b) : Prop where
  live : ∀j i,get B.main .gram 8 j i=get H.main .gram 8 j i
  runs : ∀i<PortController.span u,
    get B.main .gram 11 i 0=Ingest.bit (Carry.turns (contactAt c).x.harvest i)

theorem regenerateOriginSaved (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u (contactAt c).x X H name Q V M m R w K t)
    (src : AtContact H sc u (contactAt c).x D₀ L₀ V M m R w)
    (pre : Start (trusted T front back) u (pack x X front.length) n)
    (space : Small b (n+8484*u.n+154)) (head : Small b (header T)) (busy : 0<(after c).debt u)
    (dimR : R=blockCount (grand u)) (dimW : w=blockWidth (grand u))
    (input : WordSize.Axis.Integers sc u W)
    (room : grand u*(maxPrice u W+maxPrice u W)≤K) (safe : RoomFor b 3 1 K w 1 1) :
    ∃(B : File b) (Y : Tape F) (i : Nat),
      Native.Run C (env C u weights) (trusted T front back) (state C H (pack x X front.length))
        (.step (state C B (pack x Y (exitAt T front).length))) i ∧
      i≤350000*(grand u*grand u*w) ∧
      Start (trusted T front back) u (pack x Y (exitAt T front).length) (n+8484*u.n+154) ∧
      Charged c H B L₀ R w K ∧ Trail c H B ∧
      Debt.Frame X Y ∧ Y.ix 14=(contactAt c).x.debt u ∧ Y.ix 15=2 ∧
      Directory b t (directory T u.n) (physical u.n) Y (contactAt c).x.line name ∧
      Y.ix (header T)=physical u.n ∧ Seal.kept (directory T u.n) (physical u.n) u Y :=by
  let f:=spend T front
  let cmd : List Code:=[.execute false pinOrigin]
  obtain ⟨A,L,G,D,Y,j,z,cost,ready,fr,recv,post,d,tape⟩:=makeO (front:=front)
    (back:=revalueFree f.length++cmd++back) C weights h src pre (space.down (by omega)) head busy
  have pos : f.length≤n+8484*u.n+63:=ready.moves.1
  obtain ⟨job,cap,size⟩:=available h src busy input room safe (space.down (by omega))
  let σ:=lower b C (pack x Y f.length)
  have lim : Small b (shiftEnd (contactAt c).x.harvest u+1):=by
    have l:=h.limits.2.2.2
    unfold spec at l
    obtain ⟨a,_,_,_,_,act⟩:=job.re.authorized
    have dim : (axes (after c)).length≤6*grand u:=(a.state.bounded act).2
    have le : cuts (contactAt c).x.harvest≤remaining (contactAt c).x.harvest u:=by
      unfold cuts remaining;omega
    have v:=Carry.lengths c
    unfold shiftEnd shiftStart; exact space.down (by omega)
  obtain ⟨E,k,run,le,high⟩:=recoverO (C:=C) (I:=env C u weights) (σ:=σ)
    f (cmd++back) (space.down (by omega)) job d cap (two safe) lim
  let g:=f++revalueFree f.length
  have len : g.length=f.length+90:=by
    rw [show g=f++revalueFree f.length from rfl,List.length_append,WordRoll.Buckets.freeLen]
  obtain ⟨B,x0,hb,addr⟩:=pin (C:=C) (I:=env C u weights) (σ:=σ) g back
    (space.down (by omega)) high
  rw [len] at x0
  have next : Start (trusted T front back) u (pack x Y (exitAt T front).length) (n+8484*u.n+154):=
    ⟨⟨by change (exitAt T front).length≤_;rw [exitLen];unfold f at pos;omega,
      fun i=>Nat.le_trans (ready.moves.2 i) (by omega)⟩,
      Nat.le_trans ready.prog (by omega),Nat.le_trans ready.rows (by omega),
      Nat.le_trans ready.pairs (by omega),Nat.le_trans ready.columns (by omega)⟩
  have bill : j+k+32≤tariffO u c R w:=by unfold tariffO;omega
  have done:=chargeO h addr fr recv post hb
  have saved:Trail c H B:=by
    have sp:=done.reg.fixed.space
    constructor
    · intro j i
      have sp8:=sp.down (show 8≤66 by decide)
      rw [hb.keep _ sp8 (by decide) (by decide),post.pages _ sp8 (by decide),
          recv.outside.pages _ sp8 (by decide) (by decide) (by decide),
          fr.fresh sp 8 (by decide) (by decide) (by decide) (by decide)]
    intro i mi
    have sp11:=sp.down (show 11≤66 by decide)
    rw [hb.keep _ sp11 (by decide) (by decide),post.pages _ sp11 (by decide)]
    exact recv.turns.flip _ mi
  rw [earnedEq] at z
  rw [←List.append_assoc,←List.append_assoc] at z
  rw [←List.append_assoc] at run
  refine ⟨B,Y,j+k+32,?_,bill.trans (by rw [dimR,dimW];exact finalBound job.en busy),next,done,saved,tape⟩
  rw [trustedEq,exitLen]
  exact (z.append run).append x0

#print axioms regenerateOriginSaved
end WordRAM.FieldCPU.Gift


