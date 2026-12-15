import WordTurnHigh
import WordTurnActive
import WordGrowRoute



namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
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

open Consult.Track.Flow (target Directed motionWeak cannotFuse PreparedWeak projectionWeak
  rankToMove resumeRankWeak turnPaid turnSmall turnBase turnAt turnLen turnToLoop Inside
  renew menu rotateFee)
open Portal.Track (fullProgram)
variable {newPc afterPc:Nat} {back:List Code}
set_option maxHeartbeats 2100000

theorem swapped
    (a:Dock C prog tab u sc x control X p H name S Q V M D₀ L U g top m K)
    (previous:baseHi≤X.ix (header tab+1))
    (high:X.ix (header tab+1)≤Z.ix (header tab+1))
    (keep:∀i,directory tab u.n+11*physical u.n≤i→i<X.ix (header tab+1)→ Z.ix i=X.ix i)
    (hot:Hot tab u sc y V' M' l K top d B)
    (initial:Start prog u (pack control Z afterPc) n)
    (fits:prog.length≤n) (dest:pc≤n)
    (data:Buffer tab buf (physical u.n) (FiveBound.width u.n) (directory tab u.n) Z)
    (model:WordField.Model y.line name top buf)
    (dir:Pane.Directory b n (directory tab u.n) (physical u.n) Z y.line name)
    (en:Enabled tab sc u y)
    (tr:Tracked u y D₂)
    (alloc:WordOrbit.Address.Room u D₂ top):
    LiveAt C prog tab sc u pc K y D₂
      (FieldCPU.state C B (pack control (setI Z 19 (physical u.n)) pc))
      l n (FiveStore.width buf) baseHi:=by
  have narrow:=a.res.post.narrow.trans high
  have small:=a.res.post.small
  let Y:=setI Z 19 (physical u.n)
  have sm:=dir.cap
  have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have headBound:header tab≤directory tab u.n:=by unfold directory;omega
  have eq (z:Nat) (ne:z≠19):Y.ix z=Z.ix z:=by simp [Y,setI,ParityMachine.put,ne]
  have same (z:Nat) (hz:Arena.pinned tab (physical u.n) (directory tab u.n) Z z):
      Y.ix z=Z.ix z:=by
    apply eq;have:=narrow;unfold Arena.pinned at hz;omega
  have old:=initial
  have dim:=dir.hi
  have start:Start prog u (pack control Y pc) n:=by
    refine ⟨⟨dest,?_⟩,old.prog,old.rows,old.pairs,old.columns⟩
    intro z
    change Y.ix z≤n
    by_cases h:z=19
    · simp [Y,h,setI,ParityMachine.put];omega
    rw [eq _ h];exact old.moves.2 _
  obtain ⟨ready,_,_,_,_,act⟩:=en.reached.authorized
  have names (k : Nat) (mi : k∈y.line.desk.shelf.axes) :=
    Nat.lt_of_lt_of_le (model.lt _ mi) small
  have dims:=WordAudit.sizes en.legal
  have len : y.line.desk.shelf.axes.length≤physical u.n:=by
    have sz : y.line.desk.shelf.axes.length≤6*grand u:=(ready.state.bounded act).2
    omega
  have bounds:=WordOrbit.Packed.high en.legal en.reached
  have out:=WordContactView.directory (Y:=Y) dir names bounds.2 len
    (fun i l _=>eq i (by omega))



  refine seated a previous ?_ ?_ hot start fits dest (Arena.preserve data same rfl)
    model out en tr alloc
  · rw [eq _ (by omega)];exact high
  · intro t l g;rw [eq _ (by omega),keep _ (by omega) g]

end High
end WordAudit.Clock.Agenda.Send




namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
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

open Consult.Track.Flow (target Directed motionWeak cannotFuse PreparedWeak projectionWeak
  rankToMove resumeRankWeak turnPaid turnSmall turnBase turnAt turnLen turnToLoop Inside
  renew menu rotateFee)
open Portal.Track (fullProgram)
variable {newPc afterPc:Nat} {back:List Code}
set_option maxHeartbeats 2100000

theorem directLoop {cost:Bill}
    (a:Dock C prog recipe.tab u sc x control X meet H name S Q V M D₀ L U z top m K)
    (previous:baseHi≤X.ix (header recipe.tab+1))
    (tr:Tracked u x D₁)
    (step:ok.step=some (target x i j)) (debit:Debit ok D₁ (target x i j) D₂ cost)
    (slots:WordOrbit.Address.Room u D₁ top)
    (met:x.line.desk.meet=some (i,j)) (same:x.line.desk.ancestorAt i=x.line.desk.ancestorAt j)
    (names:Names H x X name z i j) (job:Directed x i j name H recipe front ex exit p prog)
    (image:prog=fullProgram recipe front ex exit back)
    (ins:Inside recipe front ex exit z)
    (reload:Lines b (ex.edit .rank) (renew (ex.edit .rank) afterPc) prog)
    (site:At afterPc (turnAt afterPc pc) prog)
    (dest:pc≤z)
    (wt:WordSize.Axis.Integers sc u W) (allow:Allow b recipe.tab u W K)
    (sizes:Bias.Account.Rise.Room b (highWidth u) K (highRows u) (hardMax u)
      (Bias.Account.Rise.priceAt u))
    (free:m+1+addRows x (target x i j)≤hardMax u)
    (supply:turnBase u.n≤cap)
    (room:Small b (z+netFee recipe u x (target x i j) cap+wordCap recipe u.n+reserve)):
    FinishAt recipe C (env C u weights) prog sc u pc K (target x i j) D₁ D₂
      (atPC (lower b C (pack control X meet)) H p) z (FiveStore.width S)
      (m+1+addRows x (target x i j)) (netFee recipe u x (target x i j) cap) baseHi reserve:=by
  have r:=a.res.post
  have c:=names.const
  have d:=Spot.lowered C a.start r.dir.cap meet
  have no:=cannotFuse r.en met same job
  have hi:65≤physical u.n:=by
    have:=r.en.big;have:=r.en.legal.2.1
    unfold physical
    omega
  have sp:directory recipe.tab u.n+64*physical u.n+2≤X.ix (header recipe.tab+1):=by
    have h:=Nat.mul_le_mul_right (physical u.n) hi
    have:=a.space
    omega
  have hd:Small b (header recipe.tab+5):=r.dir.cap.down (by
    have:=r.dir.hi;unfold directory at *;omega)
  have hn:0<u.n:=by unfold physical at hi;omega
  have ready:∀e∈menu,Small b (z+Consult.Track.Flow.bound recipe e u.n 1):=by
    intro e h
    have:=turnSmall recipe u.n hn h
    exact room.down (by unfold netFee;omega)
  obtain ⟨Z,J,B,t,k,run,⟨e,h,bill⟩,rank⟩:=projectionWeak r d c weights a.buf sp hd image ins a.start job ready
  have lo:afterPc+194≤z:=by
    have f:=a.fits
    obtain ⟨l,r,eq,allAt⟩:=site
    rw [allAt] at f
    simp only [List.length_append,turnLen] at f
    omega
  have prep:PreparedWeak recipe.tab u sc x name S X H H z top Q V M D₀ m K i j:=
    ⟨r,names,a.res.mark,a.res.decoded,a.res.flags.gate,rfl,fun _ _ _ _ _ _=>rfl⟩
  obtain ⟨G,cost,ev,price,st,post⟩:=resumeRankWeak prep a.res.prices.tags a.res.flags.role
    met same no rank reload rank.dir.cap (by omega) C (env C u weights)
  have turn:=rankToMove a.res names met no rank.hold st post.roles
  have dim:Probe.index (lower b C (pack control Z afterPc)) 1=physical u.n:=
    (post.display.fixed _ (c.space.down (by decide)) (.inl (by decide))).trans rank.buf.live.factors.dim
  have next:x.line.next=some (x.line.joining i j):=by rw [Frontline.next,met];simp [same]
  obtain ⟨_,active⟩:=tr
  obtain ⟨_,tr₁⟩:=ok.edited active next
  obtain ⟨D,a₁,V',M',l,res,paid,_,sl,hot⟩:=turnToLoop (C:=C) (I:=env C u weights)
    a.res a.counter a.history a.routes turn met no step tr₁ dim wt allow.primary allow.pair sizes
    (by unfold hardMax at free;omega) site (r.dir.cap.down lo)
  rw [←wakeSwap Z control C afterPc (physical u.n) (c.space.down (by decide))] at res
  have alloc:WordOrbit.Address.Room u D₂ top:=by
    have:=WordOrbit.Address.charge debit
    unfold WordOrbit.Address.Room at slots ⊢
    omega
  have live:=swapped a previous rank.high rank.same hot post.start
    (a.fits.trans (Nat.le_add_right _ _)) (dest.trans (Nat.le_add_right _ _))
    rank.buf post.field rank.dir post.fresh debit.next alloc
  have bound:=turnPaid recipe u.n hn h rank.fee
  have sv:FiveStore.width S≤u.n:=by
    have:=a.buf.small
    have hw:FiveBound.width u.n≤u.n:=FiveBound.width_iff.mpr (by
      rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ hn)
    omega
  have spare:FiveStore.width S*flushUnit recipe u.n≤wordCap recipe u.n:=by
    have h:=Nat.mul_le_mul sv (fees recipe hn).2.2
    unfold wordCap
    rw [Nat.mul_assoc 26];omega
  have reward' := Nat.mul_le_mul_right (guardPrice recipe u.n)
    (show reward D₁≤reward D₂ by have:=WordOrbit.Address.charge debit;omega)
  have tiny:46≤awakeFee u:=Nat.le_add_left ..
  exact ⟨_,_,l,z+k,FiveStore.width B,run.append (ev.append res),live,by omega,
    by unfold netFee;omega,by unfold netFee;omega⟩
#print axioms directLoop
end High
end WordAudit.Clock.Agenda.Send



namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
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
theorem splitEdge
    (plan:ProbePlan recipe prog pc meet rise q)
    (side:Lanes recipe b prog front ex exit alt q)
    (allow:Allow b recipe.tab u W K)
    (pkt:Packet C prog recipe.tab sc u pc K x control H X name S Q V M D₀ top m n)
    (nums:Numbers H.main x top)
    {ok:Ready sc u x} (edge:ok.step=some y)
    (lo:m≤baseAt recipe.tab u.n) (room:Small b (n+visit recipe u x)):
    ∃t j z L U Z J p,Run C (env C u weights) prog (FieldCPU.state C H (pack control X pc)) (.step t) j ∧
      j≤visit recipe u x ∧ n≤z ∧ z≤n+visit recipe u x ∧
      Dock C prog recipe.tab u sc x control Z p J name S Q V M D₀ L U z top m K ∧
      Z.ix (header recipe.tab+1)=X.ix (header recipe.tab+1) ∧
      Reaction C recipe prog front ex exit alt pc meet rise K sc u x y control Z p J name V M L U z m t:=by
  obtain ⟨hi,_,hcap⟩:=pkt.bounds pkt.en.en
  have ht:49≤header recipe.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have hc:surviving (directory recipe.tab u.n) (physical u.n) (header recipe.tab+1):=by
    unfold surviving directory;omega
  have d₀:=Spot.lowered C pkt.start pkt.en.dir.cap pc
  have pos:(lower b C (pack control X pc)).pc.val=pc:=
    idx_eq (pkt.en.dir.cap.down (show pc≤n from pkt.start.moves.1))
  have fits:=pkt.fits
  have len:=plan.bound.trans fits
  have yes:=plan.yes.trans fits
  have no:=plan.no.trans fits
  have lim:=maxCost recipe u x m
  have bill:=visit_upper (x:=x) recipe lo
  have small:Small b (n+mountedMax recipe u x):=room.down (by omega)
  have on:probePc recipe.tab pc≤n:=by rw [←driverLen _ _ meet rise] at len;omega
  have prob:=probe pkt.en pkt.cfg pkt.roles pkt.mark pkt.live hcap allow.max allow.wide allow.size
    lo pkt.root weights d₀ pkt.bf pkt.start hi pkt.atlas pos plan.site on (by omega) (by omega) no small
  cases h : x.line.desk.meet with
  | none=>
    cases j : x.line.desk.discover with
    | none=>
      obtain ⟨B,Z,j₀,z,L,U,A,G,ev,cost,le,sz,bf,keep,_,st,f,head,cn,tab,atlas,eq,quote,surf,sup,acc,res⟩:=
        missed pkt.en pkt.cfg pkt.roles pkt.mark pkt.live hcap allow.max allow.wide allow.size
          lo pkt.root weights d₀ pkt.bf pkt.start hi pkt.atlas pos plan.site len (by omega) no small
          h j plan.miss pkt.routes
      exact ⟨_,_,z,L,U,Z,B,_,ev,cost,le,by omega,pkt.dock nums res le st bf keep atlas f,keep _ hc,
        .inl ⟨h,j,rfl,rfl,A,G,head,cn,tab,eq,quote,surf,sup,acc⟩⟩
    | some ij=>
      obtain ⟨r,t⟩:=ij
      have next:x.line.next=some (x.line.rising r t):=by rw [Frontline.next,h];simp [j]
      have yy:y=x.next (x.line.rising r t):=Option.some.inj (edge.symm.trans (ok.stepEdit next))
      obtain ⟨J,Z,c,z,L,U,ev,cost,le,sz,bf,keep,_,st,f,roots,atlas,_,res⟩:=prob
      have a:readyPc x meet rise (closedPc recipe (probePc recipe.tab pc))=rise:=by simp [readyPc,h,j]
      rw [a] at ev st atlas
      rw [show selected x=x.line.desk.discover by unfold selected;rw [h];rfl] at roots
      exact ⟨_,_,z,L,U,Z,J,_,ev,by omega,le,by omega,pkt.dock nums res le st bf keep atlas f,keep _ hc,
        .inr (.inl ⟨r,t,h,j,rfl,rfl,yy,roots⟩)⟩
  | some ij=>
    obtain ⟨r,t⟩:=ij
    have eq:x.line.desk.ancestorAt r=x.line.desk.ancestorAt t:=by
      by_contra nh
      have next:x.line.next=none:=by rw [Frontline.next,h];simp [nh]
      exact absurd (edge.symm.trans (ok.stepDone next h)) (by simp)
    have next:x.line.next=some (x.line.joining r t):=by rw [Frontline.next,h];simp [eq]
    have yy:y=x.next (x.line.joining r t):=Option.some.inj (edge.symm.trans (ok.stepEdit next))
    obtain ⟨J,Z,c,z,L,U,ev,cost,le,sz,bf,keep,_,st,f,roots,atlas,disp,res⟩:=prob
    have a:readyPc x meet rise (closedPc recipe (probePc recipe.tab pc))=meet:=by simp [readyPc,h]
    rw [a] at ev st atlas disp
    have site:=plan.hit
    unfold crossCode closeCode at site
    rw [List.append_assoc] at site
    obtain ⟨fork,_⟩:=site.split (n:=4) rfl
    have beg:(lower b C (pack control Z meet)).pc.val=meet:=
      idx_eq (pkt.en.dir.cap.down (show meet≤n by omega))
    obtain ⟨B,c',p₁,rn,fee,tracks,_,pins,act⟩:=
      matched (I:=env C u weights) res disp bf roots h eq (fork.lines (n:=4) rfl
        (pkt.en.dir.cap.down (show meet+4≤n by omega))) side.names side.route beg pkt.cfg.constants.space
    refine ⟨_,_,z,L,U,Z,B,_,ev.append rn,by omega,le,by omega,
      (pkt.dock nums res le st bf keep atlas f).move tracks,keep _ hc,.inr (.inr ⟨r,t,h,eq,rfl,yy,pins,?_⟩)⟩
    rcases act with ⟨rfl,ef⟩|d
    · exact .inl ⟨rfl,ef⟩
    exact .inr ⟨p₁,rfl,d⟩

#print axioms splitEdge

end High
end WordAudit.Clock.Agenda.Send
