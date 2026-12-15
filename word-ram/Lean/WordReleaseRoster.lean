import WordGrowRosterFinal
import WordAfterCutRelease
import WordLapseEvent
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)

open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}

open Consult.Track.Flow (Woke Hot awakenAt wakeAt wakeLen awakeFee returnToLoop wakeSwap)
open RollCode (setI)
open Bias.Pay.Cycle (refreshFee addRows)
variable {D₁ E₅:PortLedger.Record} {ok:Ready sc u x}

open Consult.Track.Flow.Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap fees)
open WordRelative (Safe)
open WordOrbit.Address (charge)
open Bias.Pay.Cycle (closeCount)
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {now:Sheet F P} {ready:Ready sc u y} {D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}
  {extra:Invoice F P → Nat} {t:Machine b f} {v v₁:Nat}


open WordBootAuxCPU (jumpAt)
variable {buf:FiveStore.Store F} {newName:Nat→Nat} {V':Store} {M':Nat→Int}
  {limit newTop l:Nat}

namespace High
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}

open WordAudit.Schur (ReadFrame)

open WordRAM.Native.Low32.Salary.Roster.Journal (Placed)
open Bias.Pay.Cycle (ArchiveFrame)
open Centers (Intact)
open WordClockMin (role)
open WordRAM.FieldCPU.Repair.Reseat (notClock)
variable {bill:Bill} {β₁:ParityPrice.Lex P}
variable {h₀ h₁ h₂:Mem b} {v₀:ParityPrice.Lex P}


namespace Lapse
open Consult.Track.Flow (turnBase)
open Grid (quietFee)
open FiveBound (width)
variable {A₀:Nat} {inv:Invoice F P} {a:Recipe .rect (2*k) (4*k+1)}
local notation "nn" => physical (ParityCode.Input.n u)

open Grid (quietCeiling)
variable {v₂ j₁ n₁:Nat} {b₁:File b}

open Consult.Track.Flow.Fuse 
open Consult.Track.Flow.Fuse.Stage (roomBound roomPrice)
local notation "DD" => directory a.tab u.n
local notation "HH" => header a.tab
local notation "WW" => FiveBound.width u.n

open WordAudit.Schur (parent plan wayPoint)
variable {ticket:PortChart.Exit.Pocket F P} {amt:ParityPrice.Lex P} {tx:WordAudit.Tick F P}
local notation "P₀" => parent x.pre.line x.book i


variable {ep:Episode sc u x y bill i tx amt ticket} {G:File b}
open WordAudit.Schur (priorSide)
open WordAudit.Schur.Layer (addition row col)

theorem Episode.limits (e:Episode sc u x y bill i tx amt ticket)
    (tr:Debit ok D₁ y D₂ bill) (en:Enabled a.tab sc u x) (track:Tracked u x D₁)
    (alloc:WordOrbit.Address.Room u D₁ top) :
    top+2≤nn ∧ x.pre.stamp+1≤nn ∧ (axes x).length≤nn ∧ (axes y).length≤nn ∧
    (∀j∈axes x,j<nn) ∧ (∀j∈axes y,j<nn) ∧ (∀i∈x.book.cs,i<nn) ∧ grand u≤nn:=by
  obtain ⟨pos,size,_⟩:=WordAudit.sizes en.legal
  have lo:=alloc.bound track
  have hi:x.pre.stamp+1<nn:=by
    obtain ⟨D₀,m₀,paid⟩:=en.reached
    have g: x.stamp≤18*grand u:=(WordOrbit.Packed.used paid).bound paid.valid.2.1
    have eq:x.pre.stamp=x.stamp:=congrArg Desk.spare e.axesBefore
    omega
  have nx: (axes x).length≤6*grand u:=(ok.state.bounded track.choose_spec).2
  have ny: (axes y).length≤6*grand u:=(tr.after.state.bounded tr.next.choose_spec).2
  have before:=(WordOrbit.Packed.high en.legal en.reached).2
  have ids:= (WordOrbit.Stamp.capacity en.legal en.reached).2
  refine ⟨by omega,by omega,by omega,by omega,before,?_,fun i m=>(ids i m).1,by omega⟩
  intro j hj
  by_cases old:j∈axes x
  · exact before j old
  have fresh:j∈WordOrbit.Address.fresh x y:=List.mem_filter.mpr ⟨hj,decide_eq_true old⟩
  rw [addition e.real e.event e.old e.trail e.line] at fresh
  split at fresh
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
    unfold Schur.Layer.row Schur.Layer.col at fresh
    split at fresh <;> omega
  contradiction

theorem PostFlags.afterRoster
    (e:PostFlags a C prog u sc x y bill i tx amt ticket ep control X H name S V M p n top m K)
    (weights:Ix b→Word b) (tr:Debit ok D₁ y D₂ bill) (en:Enabled a.tab sc u x) (track:Tracked u x D₁)
    (alloc:WordOrbit.Address.Room u D₁ top)
    (sites:At q (Roster.rosterMaxAt a.tab q) prog)
    (mapping:At (q+277) (Pane.AfterCut.Roll.program a.tab (q+277)) prog)
    (boot:Start prog u (pack control Z q) z) (cell:Buffer a.tab buf nn WW DD Z)
    (hold:Consult.Track.Flow.Hold H G) (high:X.ix (HH+1)≤Z.ix (HH+1))
    (frame:∀j, DD+11*nn ≤ j → j < X.ix (HH+1) → Z.ix j=X.ix j)
    (endAt:q+277+Pane.AfterCut.Roll.length a.tab≤z)
    (room:Small b (Pane.AfterCut.Roll.room (Roster.maxRoom z nn) nn)) :
    ∃W J t, Run C (env C u weights) prog (state C G (pack control Z q))
        (.step (state C J (pack control W (q+277+Pane.AfterCut.Roll.length a.tab)))) t ∧
      t≤Roster.maxFee nn+Pane.AfterCut.Roll.charge nn ∧
      Start prog u (pack control W (q+277+Pane.AfterCut.Roll.length a.tab)) (Pane.AfterCut.Roll.room (Roster.maxRoom z nn) nn) ∧
      Buffer a.tab buf nn WW DD W ∧
      Pane.Directory b (Pane.AfterCut.Roll.room (Roster.maxRoom z nn) nn) DD nn W y.line (WordOrbit.Address.advance x y name top) ∧
      Keeps H J ∧ Const J.env ∧ Frames DD nn X W ∧ DD+nn*nn≤W.ix (HH+1):=by
  obtain ⟨lo,tip,nx,ny,sx,sy,ids,size⟩:=ep.limits tr en track alloc
  have prior:∀j∈axes x.pre,j<nn:=by rw [ep.axesBefore];exact sx
  have lim:=e.bound
  have names:∀j∈axes x,name j<nn:=fun j m=>Nat.lt_trans (lim.lt _ m) (by omega)
  have legal:=en.legal
  have pos:0<u.n:=Nat.le_trans legal.1 legal.2.1
  have mult:=Nat.mul_le_mul_right nn (show 64≤nn by unfold physical;omega)
  have old:=e.high
  have ray : DD+49*nn≤Z.ix (HH+1):=by omega
  have bot:=StencilQuiet.low a.tab
  have hd : HH+5≤DD:=by unfold directory;omega
  have zone (j:Nat) (h:DD+11*nn≤j) (v:j<DD+16*nn):Z.ix j=X.ix j:=frame j h (by omega)
  have dir:=keepPane e.dir (Nat.le_refl _) e.dir.cap names sx nx zone
  have use:Small b (Roster.maxRoom z nn):=room.down (by unfold Pane.AfterCut.Roll.room;omega)
  have bit:=(lengthBit tr ep.loss).trans ep.spent
  have fixed:=holdConst hold e.data.co
  have nums:Numbers G.main x top:=hold.main.symm ▸ e.data.prior
  have saved:Schur.Scratch.Saved G.main x i P₀ (wayPoint ep.real amt).2 (wayPoint ep.real amt).1:=by
    rw [hold.main];exact e.saved
  have fresh:get G.main .gram 5 0 9=y.book.cs.length:=by rw [hold.main];exact e.fresh
  have alias₀:Schur.Scratch.Alias G.main x.line name:=by
    rw [hold.main];refine ⟨?_,?_⟩
    · intro j hj;exact e.alias₀.inv _ (show j∈axes x.pre by rw [ep.axesBefore];exact hj)
    intro j hj;exact e.alias₀.fwd _ (show j∈axes x.pre by rw [ep.axesBefore];exact hj)
  have side:get G.main .gram 8 14 P₀=if P₀∈x.pre.line.desk.shelf.rows then 0 else 1:=by
    rw [hold.main,e.side]
    simp only [priorSide ep.real ep.event ep.old]
  obtain ⟨Y₀,J₀,r₁,run₁,fee₁,start₁,buf₁,cross,cmp,origin⟩:=
    Roster.installedMax (a:=a) C (env C u weights) G sites boot cell hd ray use (by omega)
      ep.real ep.event ep.old ep.trail ep.line bit ok tr.after lim lo tip nx ny dir
      fixed nums saved fresh alias₀.fwd side
  have high₁:Y₀.ix (HH+1)=Z.ix (HH+1):=cmp.frame _ (by omega) (by omega) (by omega)
  have alias₁:Schur.Scratch.Alias J₀.main x.line name:=by rw [cross.main];exact alias₀
  have rows₁:tracks J₀.main 0 nn (number y.line.desk):=by rw [cross.main,hold.main];exact e.data.flags.rows
  have src:=Roster.fromSaved (y:=y) ep.real ok nums saved fresh alias₀.fwd side
  rw [←cross.main] at src
  obtain ⟨W,J₁,r₂,run₂,fee₂,dir₂,start₂,buf₂,_,done,keep⟩:=
    Pane.AfterCut.Roll.released ep.real ep.event ep.old ep.trail ep.line bit ok lim lo tip prior ids size sy ny
      e.dir (fun j a h=>zone j a (by omega)) cmp origin C weights J₀ mapping start₁ room
      (by unfold Roster.maxRoom Roster.room;omega) buf₁ (by omega) hd (cross.const fixed) src alias₁ rows₁
  have keep₁:Keeps G J₀:=⟨cross.main,cross.aux,cross.same _ (by decide) (by decide) (by decide),
    cross.same _ (by decide) (by decide) (by decide)⟩
  have keep₂:Keeps J₀ J₁:=⟨done.main,done.aux,done.keep₀ _ (by decide) (by decide) (by decide) (by decide),
    done.keep₀ _ (by decide) (by decide) (by decide) (by decide)⟩
  refine ⟨W,J₁,_,run₁.append run₂,Nat.add_le_add fee₁ fee₂,start₂,buf₂,dir₂,
    (moved hold).trans (keep₁.trans keep₂),done.cfg,?_,?_⟩
  · intro j m₀
    rw [keep j (by omega) (by omega) (by omega),cmp.frame _ (by omega) (by omega) (by omega)]
    exact frameOf legal old frame _ m₀
  rw [keep _ (by omega) (by omega) (by omega),high₁]
  exact old.trans high

#print axioms Episode.limits
#print axioms PostFlags.afterRoster
end Lapse
end High
end WordAudit.Clock.Agenda.Send
