import WordLapseMeter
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
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Consult.Track.Flow.Fuse
open WordWide (lit)
open Bias.Account (Ledger)
open WordAudit.Schur (Certified)
open Chrono.Tint (eq Reads)
open WordOrbit.Stamp (added)
variable {g₁:Stamp.Birth F P} {paid:Bool} {oldCount:Nat}


open Bias.Account.Rise (rollAt rollLength)
open Chrono.Tint.Photo (Taken)
local notation "nn" => physical (ParityCode.Input.n u)

theorem Enrolled.prepared
    (d:Enrolled tab u sc x y V M m K top H) (en:Enabled tab sc u x)
    (tr:Debit ok D₁ y D₂ bill)
    (count:get (stampFile H (added x bill) top m).main .gram 13 0 6=freshTop x bill top):
    let Y:=stampFile H (added x bill) top m
    Rooted tab sc u x V M (m+1) Y ∧ Ledger Y sc u x V M (digits u) (m+1) [] ∧
    Taken Y.main x nn ∧ get Y.main .gram 13 0 1=m ∧ Numbers Y.main y (freshTop x bill top) ∧
    TripleTable Y V M (m+1) (highRows u) (highWidth u) K ∧
    Flags Y.main nn y.line.desk ∧ Present Y.main nn (axes y) ∧ Marker.Stored Y.main y.line ∧
    Placed Y.main y ∧ Chrono.Index Y.main nn y.book ∧ CopyMap.History Y.main y.book nn ∧
    Chrono.Record.Data Y.main nn y:=by
  intro Y
  have sm:=d.co.space
  obtain ⟨p,q,g⟩:=painted.same d.co top (added x bill)
  have fg:ArchiveFrame H Y:=fun j h=>q j (sm.down (by omega)) (by omega)
  have led:=d.ledger.frame (D:=Y) en.reached.authorized.1 (Nat.le_refl _)
    (V':=V) (M':=M) (fun _ _=>⟨rfl,rfl⟩) (fun _ _ _ v=>q _ (sm.down (by omega)) (by omega) _)
  have t:=p 28 (sm.down (by decide)) (by decide)
  have j:=p 14 (sm.down (by decide)) (by decide)
  have b₁:=p 2 (sm.down (by decide)) (by decide)
  have b₂:=p 7 (sm.down (by decide)) (by decide)
  have b₃:=p 15 (sm.down (by decide)) (by decide)
  have s:=p 8 (sm.down (by decide)) (by decide)
  have a:=d.photo
  have l:=d.table
  have r:=d.order
  have mask:=d.mask
  refine ⟨d.root.carry fg,led,
    ⟨⟨fun i u=>(t _ _).trans (a.plus i u),fun i u=>(t _ _).trans (a.idle i u),
      fun i u=>(t _ _).trans (a.mark i u),fun i u k p e=>(t _ _).trans (a.prev _ u k p e)⟩,
      fun i u=>(t _ _).trans (a.present _ u)⟩,
    (q 1 (sm.down (by decide)) (by decide) 0).trans d.origin,
    Counter.stable ok tr.after d.prior (fun k _ _=>q k (sm.down (by omega)) (by omega) 0) count,
    ⟨l.br,l.bw,l.aux,?_,l.norm,l.size⟩,
    Consult.Track.Flow.Grow.preserveFlags d.flags (fun j _ _=>s j),
    fun i hi=>(s _ _).trans (d.pref i hi),fun i hi=>(s _ _).trans (d.marks i hi),
    ⟨fun _ mi=>(j _ _).trans (r.left _ mi),fun _ mi=>(j _ _).trans (r.right _ mi),
      fun _ mi=>(j _ _).trans (r.keys _ mi),
      (p 5 (sm.down (by decide)) (by decide) _ _).trans r.count⟩,
    ⟨fun _ mi=>(b₁ _ _).trans (mask.first _ mi),fun _ mi=>(b₁ _ _).trans (mask.last _ mi),
      fun _ mi _ mt=>(b₂ _ _).trans (mask.bits _ mi _ mt)⟩,
    ⟨fun _ mi=>(b₁ _ _).trans (d.hist.left _ mi),fun _ mi=>(b₁ _ _).trans (d.hist.right _ mi),d.hist.bound⟩,
    fun _ mi _ mt=>(b₃ _ _).trans (d.routes _ mi _ mt)⟩
  intro i mi
  change get (Counter.nextAt H.main (top+2*(added x bill).toNat)) .digit 0 i 0=_
  unfold WordRAM.get
  rw [g];exact l.main _ mi

theorem warm
    (d:Enrolled tab u sc x y V M m K top H)
    (en:Enabled tab sc u x) (input:WordSize.Axis.Integers sc u W) (bound:3*WordSize.maxPrice u W≤K)
    (tr:Debit ok D₁ y D₂ bill) (step:ok.step=some y) (loss:Stamp.Snapshot.loss x bill=some i)
    (ix:index σ 19=nn)
    (pair:Linear.RoomFor b 2 1 K (highWidth u) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth u) K (highRows u) (2000*grand u+10)
      (Bias.Account.Rise.priceAt u))
    (free:m+1+addRows x y≤2000*grand u+10)
    (sm:Small b (freshTop x bill top))
    (loc:At p (thaw p pc) prog) (pos:Small b (p+194)):
    ∃G q V' M' l,Run C I prog (atPC σ H p) (.step (atPC σ G (p+193))) q ∧
      q≤301+refreshFee u (x,y) ∧ m+1≤l ∧ l≤m+1+addRows x y ∧
      Hot tab u sc y V' M' l K (freshTop x bill top) m G ∧
      prog.getD (p+193) (.ordinary .abort)=.ordinary (.jump pc):=by
  unfold thaw at loc
  obtain ⟨l₀,u₁⟩:=loc.split (n:=4) rfl
  obtain ⟨l₁,l₂⟩:=u₁.split (n:=189) (rollLength _)
  have fit:Small b (m+1):=room.cap.down (by omega)
  obtain ⟨_,r₀,fee,hit,dig,flag,cfg,count⟩:=activate (C:=C) (I:=I) (σ:=σ) tr loss d.co
    d.prior.topAt d.old d.order.count d.origin sm fit (l₀.lines (n:=4) rfl (pos.down (by omega)))
  obtain ⟨root,log,photo,orig,num,tb,flags,pres,marks,order,mask,hist,routes⟩:=d.prepared en tr count
  obtain ⟨front,back,e,rfl⟩:=l₁
  obtain ⟨G,q,V',M',l,run,cost,lo,hi,rf,_,rt,stand,weak,flags',_,mark,_,k⟩:=
    root.refresh (C:=C) (I:=I) front back (pos.down (by omega))
      en input bound tr step ix log d.focus photo orig pres marks flags order mask cfg dig hit flag tb pair room free
  rw [←e,List.append_assoc] at run
  have c:=cfg.space
  have b₂:=k.other 2 (c.down (by decide)) (by decide)
  have b₃:=k.other 15 (c.down (by decide)) (by decide)
  refine ⟨G,_,V',M',l,r₀.append run,by omega,lo,hi,
    ⟨rt,rf,stand,weak,flags',mark,
      ⟨(k.fixed 6 (c.down (by decide))).trans num.topAt,(k.fixed 7 (c.down (by decide))).trans num.basis,
       (k.fixed 8 (c.down (by decide))).trans num.reals⟩,
      ⟨fun _ e=>(b₂ _ _).trans (hist.left _ e),fun _ e=>(b₂ _ _).trans (hist.right _ e),hist.bound⟩,
      fun _ e _ a=>(b₃ _ _).trans (routes _ e _ a)⟩,?_⟩
  exact (l₂.lines (n:=1) rfl pos).line 0 (by simp)
#print axioms warm

def autoAt (p pc:Nat):List Code:=[.ordinary (.mov (.reg 19) (.reg 1))]++thaw (p+1) pc
theorem autoLen (p pc:Nat):(autoAt p pc).length=195:=by
  rw [autoAt,List.length_append,thawLength];rfl

theorem capacity (tr:Debit ok D₁ y D₂ bill) (loss:Stamp.Snapshot.loss x bill=some i)
    (alloc:WordOrbit.Address.Room u D₁ top):WordOrbit.Address.Room u D₂ (freshTop x bill top):=by
  have pos : reward D₁ ≤ reward D₂:=by have:=WordOrbit.Address.charge tr; omega
  have release : bill.releases≠0:=by intro e; simp [Stamp.Snapshot.loss,e] at loss
  have h: reward D₁ + 2*(Stamp.added x bill).toNat ≤ reward D₂:=by
    cases tr.event with
    | edit | join | rise | pulse=>contradiction
    | @release δ l q t d k E closed _ _ _ _ _ _ old paid=>
      cases spent:q.result.spent
      · simpa [Stamp.added,Bill.expire,spent] using pos
      · unfold Finished at paid
        rw [ite_eq_left spent] at paid
        obtain ⟨pre,r,y,xs,app,tree,_,_,_,fee⟩:=paid
        simp [Stamp.added,Bill.expire,spent];omega
  unfold WordOrbit.Address.Room at *
  unfold freshTop
  omega

theorem transported
    (hot:Hot tab u sc y V' M' l K top d B)
    (initial:Start prog u (pack control Z p) n)
    (blank:control.result=[]) (fits:prog.length≤n) (dest:pc≤n)
    (data:Buffer tab buf nn (FiveBound.width u.n) (directory tab u.n) Z)
    (model:WordField.Model y.line name top buf)
    (dir:Pane.Directory b n (directory tab u.n) nn Z y.line name)
    (archive:Seal.kept (directory tab u.n) nn u Z)
    (a:Shelf.Atlas (lower b C (pack control Z p)) (directory tab u.n) nn (grand u))
    (space:directory tab u.n+nn*nn≤Z.ix (header tab+1))
    (en:Enabled tab sc u y)
    (tr:Tracked u y D₂)
    (alloc:WordOrbit.Address.Room u D₂ top)
    (base:baseHi≤directory tab u.n+nn*nn):
    LiveAt C prog tab sc u pc K y D₂
      (FieldCPU.state C B (pack control (setI Z 19 nn) pc))
      l n (FiveStore.width buf) baseHi:=by
  have narrow:27≤Z.ix (header tab+1):=by
    have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
    unfold directory at space;omega
  have small:top≤nn:=by have:=WordOrbit.Address.Room.bound alloc tr;have:=WordAudit.sizes en.legal;omega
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



  have atlas:Shelf.Atlas (lower b C (pack control Y pc)) (directory tab u.n) (physical u.n) (grand u):=by
    apply a.keep
    intro z lo hi
    have e:=Shelf.layout (D₀:=directory tab u.n) a.okay a.small
    unfold Shelf.rbuf Shelf.lbuf Shelf.mark at e
    have sz:Small b z:=a.room.down (by omega)
    unfold Shelf.cells at lo
    change (idx b (Y.ix (idx b z).val)).val=(idx b (Z.ix (idx b z).val)).val
    rw [idx_eq sz,eq _ (by omega)]


  refine ⟨control,B,Y,name,buf,donor B.main d,V',M',labelAtRow B.main 0,top,rfl,
    ⟨⟨en,out,model,small,⟨(eq _ ?_).trans archive.1,(eq _ ?_).trans archive.2⟩,?_,
      hot.low,hot.flags.rows,hot.flags.active⟩,hot.ready,hot.flags,hot.marks,hot.live,hot.root,
      Arena.preserve data same rfl,start,blank,fits,?_,atlas,hot.hist,hot.routes⟩,hot.nums,alloc,rfl,?_⟩
  · unfold Seal.slot;omega
  · unfold Seal.slot;omega
  · rw [eq _ (by omega)];exact narrow
  · rw [eq _ (by omega)];exact space
  rw [eq _ (by omega)];exact base.trans space


theorem readyAt
    (d:Enrolled tab u sc x y V M m K top H)
    (en:Enabled tab sc u x) (input:WordSize.Axis.Integers sc u W) (bound:3*WordSize.maxPrice u W≤K)
    (tr:Debit ok D₁ y D₂ bill) (step:ok.step=some y) (loss:Stamp.Snapshot.loss x bill=some i)
    (pair:Linear.RoomFor b 2 1 K (highWidth u) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth u) K (highRows u) (2000*grand u+10)
      (Bias.Account.Rise.priceAt u))
    (free:m+1+addRows x y≤2000*grand u+10)
    (alloc:WordOrbit.Address.Room u D₁ top)
    (initial:Start prog u (pack control Z p) n)
    (blank:control.result=[]) (fits:prog.length≤n) (dest:pc≤n)
    (data:Buffer tab buf nn (FiveBound.width u.n) (directory tab u.n) Z)
    (model:WordField.Model y.line name (freshTop x bill top) buf)
    (dir:Pane.Directory b n (directory tab u.n) nn Z y.line name)
    (archive:Seal.kept (directory tab u.n) nn u Z)
    (a:Shelf.Atlas (lower b C (pack control Z p)) (directory tab u.n) nn (grand u))
    (space:directory tab u.n+nn*nn≤Z.ix (header tab+1))
    (base:baseHi≤directory tab u.n+nn*nn)
    (loc:At p (autoAt p pc) prog) (pos:Small b (p+195)):
    ∃G l j,Run C I prog (FieldCPU.state C H (pack control Z p))
       (.step (FieldCPU.state C G (pack control (setI Z 19 nn) pc))) j ∧
       j≤303+refreshFee u (x,y) ∧
       LiveAt C prog tab sc u pc K y D₂ (FieldCPU.state C G (pack control (setI Z 19 nn) pc))
        l n (FiveStore.width buf) baseHi ∧ l≤m+1+addRows x y:=by
  have post:=capacity tr loss alloc
  have lim:=WordOrbit.Address.Room.bound post tr.next
  have sizes:=WordAudit.sizes en.legal
  have cap:=dir.cap
  have hi:=dir.hi
  have sn:Small b nn:=cap.down (by omega)
  have num:Small b (freshTop x bill top):=cap.down (by omega)
  have sm:=d.co.space
  let δ:=lower b C (pack control Z p)
  have h:=Spot.lowered C initial cap p
  have dim:Probe.index δ 1=nn:=
    (h.fixed _ (sm.down (by decide)) (.inl (by decide))).trans data.live.factors.dim
  have ix:index (WordBootCursor.write δ 19 nn) 19=nn:=by
    simp [Probe.index,WordBootCursor.write,ParityMachine.put,idx_eq sn]
  obtain ⟨r,t⟩:=loc.split (n:=1) rfl
  have q:=WordBootScanInit.movAt (C:=C) (I:=I) (σ:=δ) (H:=H) (r:=19) (a:=1) (v:=nn)
    (pos.down (show p≤p+195 by omega))
    ((r.lines (n:=1) rfl (pos.down (by omega))).line 0 (by decide)) dim
  obtain ⟨G,h,V₁,M₁,l,run,cost,_,le,hot,last⟩:=
    warm (C:=C) (I:=I) d en input bound tr step loss ix pair room free num t pos
  have e:=Run.more q run
  unfold δ at e
  rw [←wakeSwap Z control C p nn (sm.down (by decide))] at e
  have j:=jumpAt (C:=C) (I:=I) (σ:=lower b C (pack control (setI Z 19 nn) p)) (H:=G)
    (pos.down (by omega)) last
  exact ⟨G,l,_,e.append (.one j),by omega,
    transported hot initial blank fits dest data model dir archive a space (en.move step) tr.next post base,le⟩

#print axioms readyAt

end Lapse
end High
end WordAudit.Clock.Agenda.Send
