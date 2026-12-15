import WordLapseEvent
import WordLapseSettle
import WordReleaseGrow
import WordReleaseRoster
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

open WordOrbit.Address (advance)
open WordAudit.Schur.Layer (priorTo)
variable {e:PostFlags a C prog u sc x y bill i tx amt ticket ep control X H name S V M p n top m K}
local notation "AP" => WordOrbit.Address.advance x y name top

theorem PostFlags.paid (e:PostFlags a C prog u sc x y bill i tx amt ticket ep control X H name S V M p n top m K)
    (weights:Ix b→Word b) (tr:Debit ok D₁ y D₂ bill) (en:Enabled a.tab sc u x)
    (track:Tracked u x D₁) (alloc:WordOrbit.Address.Room u D₁ top)
    (loc:Segments a prog p pc n) (fits:prog.length≤n)
    (space:Small b (n+allowance a u.n factor+wordCap a u.n)):
    ∃Z J S' n' j, Run C (env C u weights) prog (FieldCPU.state C H (pack control X p))
      (.step (FieldCPU.state C J (pack control Z (resumePc a p)))) j ∧
      Post a prog u x y bill control X Z H J AP S' (resumePc a p) top n n' (FiveStore.width S) j factor:=by
  have law:=en.legal
  have hn:0<u.n:=Nat.le_trans law.1 law.2.1
  have large:=Nat.mul_le_mul_right nn (show 64≤nn by unfold physical;omega)
  obtain ⟨mx,_,nx₀,ny,sx₀,sy,_,_⟩:=ep.limits tr en track alloc
  have nx:(axes x.pre).length≤nn:=by rw [ep.axesBefore];exact nx₀
  have sx' :∀l∈axes x.pre,l<nn:=by rw [ep.axesBefore];exact sx₀
  have end₃:=loc.endAt
  have end₂:growPc a p≤n:=(Nat.le_add_right _ _).trans (show resumePc a p≤n by omega)
  have end₁:queuePc a p≤n:=by unfold growPc mapPc at end₂;omega
  have res:=reserves a law
  have fw:=fieldRoom law e.cell
  obtain ⟨Z₁,G₁,S₁,c₁,cut,fee₁,h₁,start₁,buf₁,mod₁,hi₁,f₁⟩:=
    WordAudit.Schur.Layer.cut C weights ep.real ep.event ep.old loc.cut end₁ fits law
      e.boot e.cell (by have:=e.high;omega) (ep.toPrior e.dir) (by omega) nx sx' e.field
      e.data.co e.alias₀ e.saved (space.down (by omega))
  let z₁:=n+c₁
  let z₂:=Pane.AfterCut.Roll.room (Roster.maxRoom z₁ nn) nn
  have rz:z₂≤n+c₁+dispatch nn:=(restoreRoom law _).1
  have zz:n≤z₂:=by
    unfold z₂;rw [Pane.AfterCut.Roll.linearRoom]
    unfold Roster.maxRoom Roster.room z₁
    omega
  obtain ⟨Z₂,G₂,c₂,fix,stateFee,start₂,buf₂,dr₂,h₂,co₂,f₂,hi₂⟩:=
    e.afterRoster weights tr en track alloc loc.roster loc.map start₁ buf₁ h₁ hi₁ f₁ (end₂.trans (Nat.le_add_right _ c₁))
      (show Small b z₂ from space.down (by omega))
  change c₂≤dispatch nn at stateFee
  have cap:top+2*ticket.result.spent.toNat≤nn:=by cases ticket.result.spent <;>simp <;>omega
  have hot₁:get G₂.main .gram 5 0 9=y.book.cs.length:=by rw [h₂.main];exact e.fresh
  have top₁:get G₂.main .gram 13 0 6=top:=by rw [h₂.main];exact e.data.prior.topAt
  obtain ⟨Z₃,G₃,S₃,c₃,path,fee₃,h₃,start₃,buf₃,mod₃,hi₃,f₃⟩:=
    WordAudit.Schur.Layer.grow C weights ep.real ep.event ep.old ep.trail ep.line ep.book e.bound
      loc.grow (by omega) (fits.trans zz) law start₂ buf₂ (by omega) dr₂ cap ny sy mod₁
      co₂ (by rw [h₂.main];exact e.alias₀) (by rw [h₂.main];exact e.saved) hot₁ top₁
      (by rw [h₂.main];exact e.side) (space.down (by omega))
  have room:Small b (z₂+c₃):=space.down (by omega)
  have dir₃:=directoryCost law (Nat.le_add_right z₂ c₃) room hi₂ f₃ dr₂ mod₃ cap sy ny
  refine ⟨Z₃,G₃,S₃,z₂+c₃,c₁+(c₂+c₃),cut.append (fix.append path),start₃,by omega,by omega,
    buf₃,?_,dir₃,hi₂.trans hi₃,Frames.trans f₂ (frameOf law hi₂ f₃),h₂.trans (moved h₃),
    holdConst h₃ co₂,by omega⟩
  rw [freshTop,ep.spent];exact mod₃

theorem PostFlags.resume {ep:Episode sc u x y bill i inv.tick amt ticket}
    (e:PostFlags a C prog u sc x y bill i inv.tick amt ticket ep control X H name S V M p n top m K)
    (en:Enabled a.tab sc u x) (input:WordSize.Axis.Integers sc u W) (bound:3*WordSize.maxPrice u W≤K)
    (tr:Debit ok D₁ y D₂ bill) (step:ok.step=some y)
    (pair:Linear.RoomFor b 2 1 K (highWidth u) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth u) K (highRows u) (2000*grand u+10)
      (Bias.Account.Rise.priceAt u))
    (free:m+1+addRows x y≤2000*grand u+10)
    (alloc:WordOrbit.Address.Room u D₁ top) (track:Tracked u x D₁) 
    (fits:prog.length≤n₁) (dest:pc≤n₁) (res:n₁≤z+reserveAt a u)
    (p₀:Run C (env C u weights) prog s (.step (FieldCPU.state C H (pack control X p))) j)
    (low:n₁≤n) (high:n≤n₁+prefixCost a u x y i inv) (cost:j≤prefixCost a u x y i inv)
    (loc:At p (settle a p pc) prog)
    (cap:Small b (n₁+quietFee a u x y (rate a factor) inv+wordCap a u.n)):
    FinishAt a C (env C u weights) prog sc u pc K y D₁ D₂ s z (FiveStore.width S) (m+1+addRows x y)
      (quietFee a u x y (rate a factor) inv) (directory a.tab u.n+nn*nn) (reserveAt a u):=by
  have le:=enough a factor en.legal tr track ep.real
  have f:=fits.trans low
  have t:=segments loc f
  obtain ⟨Z,J,T,r,h,l,p⟩:=e.paid weights tr en track alloc t f (cap.down (by omega))
  exact Post.finish (W:=W) e.data en input bound tr step ep.loss pair room free alloc track ep.real e.blank f
    (dest.trans low) e.vault e.atlas (by omega) p₀ cost l p t.resume (cap.down (t.endAt.trans (by omega)))

#print axioms PostFlags.paid
#print axioms PostFlags.resume

end Lapse
end High
end WordAudit.Clock.Agenda.Send
