import WordLapseMarkedFacts
import WordGrowFastLine
import WordLapsePaid
import WordLapseMarkedImage
import WordLapseFastFlags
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


open WordAudit.Schur (afterFlags scratchFirst signedRestore stagedAt inside)
set_option maxRecDepth 16500
set_option maxHeartbeats 6000000

/-- The byte positions for the first staged start and the settle entry are
computed from the same prefix, not an independent label environment. -/
theorem stageFits (t:TensorBlocks.Table) (f:List Code) :
    (stagedAt (inside f)).length+24 ≤ afterFlags (scratchFirst f t++[signedRestore]) t := by
  rw [Schur.stagedAt_length,Schur.inside_length]
  unfold afterFlags Schur.rawExit
  rw [List.length_append,Schur.openBody_eq,List.length_append]
  omega

theorem markedNative {pad d:Nat}
    (legal:u.Legal) (input:WordSize.Axis.Integers sc u W) (bound:W≤(u.n+2)^d)
    (base:Small pad 5000) (lift:WordGlobalWidth.bits pad d u.n≤b)
    (dry:∀p,At p (settle a p pc) prog → ∃zone,Native.Flow.Good b zone 0 prog ∧ ¬zone p) :
    Grid.Marked a C weights prog sc u pc (WordRenewRoom.cap u W) (rate a factor)
      (markedAt a (fastAt (StencilPort.header a.tab))) := by
  constructor
  intro job x y ready D E cost event pay val control X H name S Q V M D₀ L U z top m A G Z buf V' M'
    σ Y YY p inv n δ start₀ cpu eq hdr track advance tr issue _actual _hide _flux dock alloc _slots free
    _neg _nod quiet tick clock fr noted _table _cfg _flag releases key real primed _land
    pcFit fits loc landing reserve safe
  subst u
  let N := physical job.u.n
  let addr := directory a.tab job.u.n
  let h := StencilPort.header a.tab
  let fastCode := fastAt h
  let dest := markExit a fastCode (p+3)
  have en:=dock.res.post.en
  obtain ⟨price,pair,max₀,words,room⟩:=physicalBudget legal bound base lift
  obtain ⟨ticket,ep⟩:=episode real en tr tick issue key advance
  obtain ⟨front,tail,len,image,endEq,first,last⟩:=markedImage a fastCode loc
  have stop:dest≤n:= (markedWindow a fastCode (p+3) pc).2.trans landing
  have firstEnd:front.length=p+4+WordAudit.Anchor.Primer.width h:=by
    rw [len,flagEntry,show (fastCode (p+3)).length=1+WordAudit.Anchor.Primer.width h from fastLen _ _]
    omega
  have before:front.length≤dest:=by
    rw [len];exact Nat.le_add_right _ _
  obtain ⟨zone,flow,notOut⟩:=dry _ last
  have bill:=enough (inv:=inv) a factor legal tr track real
  unfold prefixCost at bill
  change _+fast job.u event.children.length+_+_+_+_+_≤_ at bill
  have ⟨gp,gn,_⟩:=WordAudit.sizes legal
  have safeN:Small b n:=safe.down (by omega)
  have fastSpace:Small b (n+2*(trade job.u+1)+fast job.u event.children.length):=safe.down (by omega)
  have regs:Small b (m+7000*(physical job.u.n+1)):=by
    unfold hardMax at free
    exact safe.down (by omega)
  obtain ⟨τ,J,J₀,j,args,n',path,fee,lo,hi,atEnd,visible,_,atlas,dim,ptr,post,cache,ref,
    digit,seen,blank⟩:=fastLine (env C job.u weights) dock quiet tr tick clock fr noted track issue key real
      primed hdr first (firstEnd ▸ before.trans stop) fastSpace regs
  have s':Small b n':=fastSpace.down hi
  have pos:τ.pc.val=front.length:=atEnd.trans firstEnd.symm
  have codeFit:afterFlags (scratchFirst front a.tab++[signedRestore]) a.tab≤n':=
    endEq.le.trans (stop.trans lo)
  have start:Start prog job.u (pack control Z ((stagedAt (inside front)).length+24)) n':=by
    have r:=clock.boot
    exact ⟨⟨(stageFits _ _).trans codeFit,fun i=>(r.moves.2 i).trans lo⟩,
      r.prog.trans lo,r.rows.trans lo,r.pairs.trans lo,r.columns.trans lo⟩
  have high:addr+N*N≤Z.ix (h+1):=by
    have r:=clock.hdr
    unfold FieldCPU.Trie.floorSpace at r
    rw [hdr] at r
    exact r
  have bounded:Z.ix (h+1)≤n:=clock.boot.moves.2 _
  have arena:addr+64*N≤Z.ix (h+1):=by
    have ge:64≤N:=Nat.mul_le_mul_left 64 job.positive
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ ge) addr).trans high
  obtain ⟨sz,children,ids,size,axesFit,axisLength,side⟩:=
    ep.sizing en tr track alloc (safeN.down ((Nat.le_add_left _ _).trans (high.trans bounded))) ref.aim
  have oldDir:=raisedDirectory (x:=x) clock.dir lo s'
  have addrFee:=earlyAddress (u:=job.u) (x:=x) (y:=y) (i:=index σ 30) a inv (Nat.le_refl _)
  have stamped:atPC τ J front.length=(⟨τ,J⟩:Machine b f):=by
    unfold atPC;rw [WordRAM.Native.Pane.Restart.asPC pos]
  have shape:= (WordAudit.blockDims gp).2.2.1
  have timed:x.pre.time sc=some (WordClockMin.o x.pre-WordClockMin.o y):=by
    rw [clock.sel.1];congr 1;grind
  have notOut':¬zone (idx b (afterFlags (scratchFirst front a.tab++[signedRestore]) a.tab)).val:=by
    rw [idx_eq (s'.down codeFit),endEq]
    exact notOut
  subst prog
  obtain ⟨v,J',n'',q,run,resumed,lower,upper,total⟩:=
    Schur.fastToFlags (front:=front) (back:=settle a dest pc++tail) (weights:=weights)
      (s:=⟨cpu,start₀⟩) real ref.aim (by omega) post.arms ptr dim post.witness (by omega)
      sz children ref.flags.active ref.flags.gate ref.tabs ids post.replies ref.flags.rows
      (by unfold directory;omega) rfl (by unfold addr N h at arena;omega) visible clock.cell
      (FieldCPU.span _).2 clock.field size job.positive clock.small (regs.down (by omega))
      ref.aim.live ref.placed ref.hist ref.active ref.dims side ref.prices post.backed digit
      (safe.down (by omega)) codeFit start a ep inv rfl rfl rfl rfl rfl rfl en tr tick releases track advance
      (regs.down (by omega)) (Salary.Gather.order shape)
      (fun c i e=>List.mem_range.mpr (Virtual.Feed.validDigits job.u c i e))
      clock.focus timed max₀ words ref.routes ref.flags.role high oldDir clock.vault atlas axesFit axisLength
      (safeN.down (arena.trans bounded)) seen
      (fun _ _ tab cert _ saved g13 g28=>enrolledFinal dock clock ref cache cert saved.count tab g13 g28)
      flow notOut' blank pos n j (by rw [stamped];exact path) fee lo hi
  rw [endEq] at run resumed
  exact PostFlags.resume (inv:=inv) resumed en input price tr advance pair room free alloc track fits pcFit
    reserve run lower upper total last safe

#print axioms markedNative
end Lapse
end High
end WordAudit.Clock.Agenda.Send
