import WordOriginFront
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

open WordRoll.Buckets (freeBound)

open WordRoll.Buckets (ReadyO shiftStart shiftEnd freeO revalueFree recoverO)
variable {A B E : File b}


def earned (T : TensorBlocks.Table) (front back : List Code) :=
  brief T front (Roster.park (endPC T (entrance T front))++back)

def spend (T : TensorBlocks.Table) (front : List Code) :=
  restarted T (entrance T front) ++ Roster.park (endPC T (entrance T front))

theorem earnedEq (T : TensorBlocks.Table) (front back : List Code) :
    earned T front back=spend T front++back:=by
  rw [earned,brief,tailEq,spend,List.append_assoc]

theorem spendLen (T : TensorBlocks.Table) (front : List Code) :
    (spend T front).length=endPC T (entrance T front)+17:=by
  rw [spend,List.length_append,endEq,Roster.parkLength]

def trusted (T : TensorBlocks.Table) (front back : List Code) :=
  earned T front (revalueFree (spend T front).length++[.execute false pinOrigin]++back)

def exitAt (T : TensorBlocks.Table) (front : List Code) :=
  spend T front++revalueFree (spend T front).length++[.execute false pinOrigin]

theorem trustedEq (T : TensorBlocks.Table) (front back : List Code) :
    trusted T front back=exitAt T front++back:=by
  rw [trusted,earnedEq,exitAt];simp only [List.append_assoc]

theorem trustedPrefix (T : TensorBlocks.Table) (front back : List Code) :
    ∃tail, trusted T front back=front++tail:=prefixBrief ..

theorem exitLen (T : TensorBlocks.Table) (front : List Code) :
    (exitAt T front).length=(spend T front).length+91:=by
  rw [exitAt,List.length_append,List.length_append,WordRoll.Buckets.freeLen];rfl


theorem terminalOrigin (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u s X H name Q V M m R w K t)
    (src : AtContact H sc u s D₀ L₀ V M m R w)
    (empty : x.result=[])
    (pre : Start (trusted T front back) u (pack x X front.length) n)
    (space : Small b (n+14400*(u.n*u.n)+35)) (head : Small b (header T))
    (done : (s.reenter sc u).debt u=0) :
    ∃o j, Native.Run C (env C u weights) (trusted T front back)
      (state C H (pack x X front.length)) (.finish o) j ∧
      reveal o=s.harvest.result sc u ∧ j≤22400*(u.n*u.n)+22 ∧ u.right (reveal o) :=by
  have pos:=h.limits.2.1
  have sq : u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_right u.n pos
  let p:=entrance T front
  let tail:=Roster.park (endPC T p)++(revalueFree (spend T front).length++[Code.execute false pinOrigin]++back)
  obtain ⟨A,k,e,le,next,a,_⟩:=beginContact (front:=front) (back:=tail)
    C weights h src pre (space.down (by omega)) head
  obtain ⟨o,j,t,z,lim,valid⟩:=finish (front:=p) (no:=landing T p) (back:=Roster.resume++tail)
    C weights a empty next (space.down (by omega)) done
  exact ⟨o,_,e.append t,z,by omega,valid⟩

theorem makeO (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u (contactAt c).x X H name Q V M m R w K t)
    (src : AtContact H sc u (contactAt c).x D₀ L₀ V M m R w)
    (pre : Start (earned T front back) u (pack x X front.length) n)
    (space : Small b (n+8484*u.n+63)) (head : Small b (header T)) (busy : 0<(after c).debt u) :
    ∃(A L G B : File b) (Y : Tape F) (i : Nat),
      Native.Run C (env C u weights) (earned T front back) (state C H (pack x X front.length))
        (.step (state C B (pack x Y (spend T front).length))) i ∧
      i≤68000*(u.n*u.n)+(134+Repack.Active.fee R ((axes (after c)).length+2) w) ∧
      Start (earned T front back) u (pack x Y (spend T front).length) (n+8484*u.n+63) ∧
      Roster.Previous.Frame H.main A.main ∧ Received A L Q u sc (contactAt c).x V M m R w K ∧
      Roster.Done L G c (addr u (contactAt c).x) ∧
      Roster.PackedO G B c L₀ (Pulse.delta sc u (contactAt c).x) (desc w (grand u)) R w K ∧
      Debt.Frame X Y ∧ Y.ix 14=(contactAt c).x.debt u ∧ Y.ix 15=2 ∧
      Directory b t (directory T u.n) (physical u.n) Y (contactAt c).x.line name ∧
      Y.ix (header T)=physical u.n ∧ Seal.kept (directory T u.n) (physical u.n) u Y :=by
  let p:=entrance T front
  let tail:=Roster.park (endPC T p)++back
  obtain ⟨A,k,e,le,next,a,fr,cash,old⟩:=beginContact (front:=front) (back:=tail)
    C weights h src pre (space.down (by omega)) head
  obtain ⟨L,G,Y,j,run,lim,ready,recv,post,tape⟩:=issue (front:=p) (back:=tail)
    C weights a cash next (space.down (by omega)) busy
  obtain ⟨en,_⟩:=h.roster
  have sub:=Nat.le_trans lim (upper en busy)
  have pos : endPC T p≤n+35+8484*u.n+11:=ready.moves.1
  have live : Repack.Active.Live (contactAt c).x.harvest L.main D₀ m:=by
    refine ⟨old.live.zero,?_,old.live.bound⟩
    intro i mi;exact (recv.outside.pages 13 (recv.setup.space.down (by decide)) (by decide)
      (by decide) (by decide) _ _).trans (old.live.row i mi)
  let σ:=lower b C (pack x Y (endPC T p))
  have read : labelAt σ (.reg 23)=Q.origin:=by
    change (WordRAM.idx b (Y.ix (WordRAM.idx b 23).val)).val=_
    have used : Y.ix 23≤n+35+8484*u.n+11:=ready.moves.2 23
    rw [idx_eq (space.down (show 23≤n+8484*u.n+63 by omega)),
      idx_eq (space.down (show Y.ix 23≤n+8484*u.n+63 by omega)),tape.1.fixed 23 (by unfold Debt.clean; decide),h.origin]
  have low : Small b (remaining (contactAt c).x.harvest u+2):=by
    rw [Carry.lengths]
    obtain ⟨ok,_,_,_,_,act⟩:=(en.reached.renew busy).authorized
    have dim : (axes (after c)).length≤6*grand u:=(ok.state.bounded act).2
    have cut:=h.limits.2.2.2;unfold spec at cut;exact space.down (by omega)
  have eq:=endEq T p
  obtain ⟨B,f,step,cost,roll⟩:=Roster.reserveOrigin (C:=C) (I:=env C u weights) (σ:=σ)
    (restarted T p) back (space.down (by omega)) post recv.tab live old.slots read (fromContact h)
    low old.small old.blocks
  rw [eq] at step
  rw [Carry.lengths] at cost
  have el : Start (earned T front back) u (pack x Y (spend T front).length) (n+8484*u.n+63):=
    ⟨⟨by change (spend T front).length≤_;rw [spendLen];unfold p at pos;omega,
      fun i=>Nat.le_trans (ready.moves.2 i) (by omega)⟩,
      Nat.le_trans ready.prog (by omega),Nat.le_trans ready.rows (by omega),
      Nat.le_trans ready.pairs (by omega),Nat.le_trans ready.columns (by omega)⟩
  rw [tailEq] at run
  unfold tail at run
  rw [←List.append_assoc] at run
  rw [spendLen] at el ⊢
  rw [brief,tailEq] at e
  unfold tail p at e
  rw [←List.append_assoc] at e
  rw [earnedEq] at el ⊢
  exact ⟨A,L,G,B,Y,_,(e.append run).append step,by omega,el,fr,recv,post,roll,tape⟩

#print axioms makeO
#print axioms terminalOrigin
end WordRAM.FieldCPU.Gift

