import WordPulseAxis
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

theorem PulseFrame.receipts
    (gate:PulseFrame h₀ h₁) (sm:Small b 66)
    (trail:Sweeper.Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line)
    (order:Placed h₀ x) (mask:Chrono.Index h₀ N x.book):
    Placed h₁ (x.pre.shift v₀) ∧ Chrono.Index h₁ N (x.pre.shift v₀).book:=by
  have pay:=gate.free sm
  have log:Placed h₁ x:=by
    refine ⟨fun _ i=>(pay 14 (by decide) _ _).trans (order.left _ i),
      fun _ i=>(pay 14 (by decide) _ _).trans (order.right _ i),
      fun _ i=>(pay 14 (by decide) _ _).trans (order.keys _ i),?_⟩
    exact (gate 5 0 9 (sm.down (by decide)) small_zero (sm.down (by decide))
      (by decide) (by decide) (by unfold notClock;decide)).trans order.count
  refine ⟨?_,fun _ i=>(pay 2 (by decide) _ _).trans (mask.first _ i),
    fun _ i=>(pay 2 (by decide) _ _).trans (mask.last _ i),
    fun _ i _ j=>(pay 7 (by decide) _ _).trans (mask.bits _ i _ j)⟩
  change Low32.Salary.Roster.Journal.State h₁ x.pre.line.desk.shelf.B x.pre.line.desk.shelf.N x.book.cs
  rw [trail.structural.2.2.2.2.1,rightShelf trail]
  exact log

theorem PulseFrame.remaining
    (gate:PulseFrame h₀ h₁) (sm:Small b 66)
    (trail:Sweeper.Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line)
    (nums:Numbers h₀ x top) (hist:CopyMap.History h₀ x.book N) (routes:Chrono.Record.Data h₀ N x):
    Numbers h₁ (x.pre.shift v₀) top ∧ CopyMap.History h₁ (x.pre.shift v₀).book N ∧
    Chrono.Record.Data h₁ N (x.pre.shift v₀):=by
  have pay:=gate.free sm
  have cat (j:Nat) (lo:6≤j) (hi:j≤8):get h₁ .gram 13 0 j=get h₀ .gram 13 0 j:=
    gate _ _ _ (sm.down (by decide)) small_zero (sm.down (by omega))
      (by decide) (by decide) (by unfold notClock;omega)
  refine ⟨⟨(cat 6 (by decide) (by decide)).trans nums.topAt,?_,?_⟩,
    ⟨fun _ i=>(pay 2 (by decide) _ _).trans (hist.left _ i),
      fun _ i=>(pay 2 (by decide) _ _).trans (hist.right _ i),hist.bound⟩,?_⟩
  · change get h₁ .gram 13 0 7=x.pre.line.desk.shelf.B.length
    rw [cat 7 (by decide) (by decide),trail.structural.2.2.2.2.1];exact nums.basis
  · change get h₁ .gram 13 0 8=(x.pre.line.desk.shelf.B.length+x.pre.line.desk.shelf.N.length:Nat)
    rw [cat 8 (by decide) (by decide),trail.structural.2.2.2.2.1,rightShelf trail];exact nums.reals
  intro l ml i mi
  unfold Chrono.Record.Cell;rw [pay 15 (by decide)];exact routes l ml i mi

open WordBootGate (save captureAt)
theorem pulsePhysical
    (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (tr:Debit ok D₁ (x.pre.shift v₀) D₂ bill)
    (tick:bill.ticks=1)
    (a:PulseFrame H.main B.main) (cfg:ReadyFile B (m+1))
    (tb:TripleTable B V' M' (m+1) (highRows u) (highWidth u) K)
    (sn:Small b (physical u.n)) (num:index σ 1=physical u.n)
    (loc:Lines b p (pulseSuffix pc) prog) (pos:Small b (p+2)):
    ∃G,Run C I prog (atPC σ B p) (.step (atPC σ G (p+2)))
      (43+79*physical u.n+409*x.book.cs.length) ∧
      PulseFrame H.main G.main ∧
      ReadyFile G (m+1) ∧ TripleTable G V' M' (m+1) (highRows u) (highWidth u) K ∧
      Marker.Stored G.main (x.pre.shift v₀).line ∧
      get G.main .gram 13 0 1=get B.main .gram 13 0 1:=by
  let Y:=save B .terms (physical u.n)
  let Yσ:=(atPC σ Y (p+1)).cpu
  have co:=cfg.constants
  have sm:=co.space
  have en:=r.post.en
  obtain ⟨_,_,trail,_⟩:=Bind.cleared en tr tick
  have flags:=flagsBump (v₀:=v₀) trail (a.flags (x:=x) sm r.flags)
  have valid:∀i∈(x.pre.shift v₀).line.desk.shelf.axes,i<physical u.n:=by
    change ∀i∈x.pre.line.desk.shelf.axes,i<physical u.n
    rw [trail.structural.2.2.2.1];exact (WordOrbit.Packed.high en.legal en.reached).2
  obtain ⟨order,mask⟩:=a.receipts (v₀:=v₀) sm trail r.post.bank.ordered r.post.bank.mask
  have len:atReg Y.env .terms (physical u.n):=WordBootGate.ownEnv B .terms (by exact sn)
  have c:Const Y.env:=⟨co.one,co.neg,sm⟩
  have t₀:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.terms) (a:=.reg 1)
    (pos.down (show p≤p+2 by omega)) (loc.line 0 (by simp [pulseSuffix]))
  rw [show labelAt σ (.reg 1)=physical u.n from num] at t₀
  have fetch:Native.fetch prog Yσ=.execute false Marker.mark:=by
    unfold Native.fetch
    change prog.getD (idx b (p+1)).val _=_
    rw [idx_eq (pos.down (by omega))]
    exact loc.line 1 (by simp [pulseSuffix])
  obtain ⟨h,u₁,f,marks⟩:=Marker.native (codec:=C) (I:=I) (file:=Y)
    c len flags.rows mask ⟨order.count,order.keys⟩ valid tr.after fetch
  let G:File b:={Y with main:=h}
  have e:Ordinary.next Yσ=(atPC σ G (p+2)).cpu:=by
    unfold Ordinary.next
    change {Yσ with pc:=idx b ((idx b (p+1)).val+1)}=_
    rw [idx_eq (pos.down (by omega))];rfl
  rw [e] at u₁
  have main:TripleTable G V' M' (m+1) (highRows u) (highWidth u) K:=by
    refine ⟨tb.br,tb.bw,tb.aux,?_,tb.norm,tb.size⟩
    intro i mi
    change get h .digit _ _ _=_
    unfold WordRAM.get
    rw [f.other .digit (by decide)];exact tb.main i mi
  refine ⟨G,?_,a.fix f,⟨cfg.hit,cfg.blk,cfg.dig,c⟩,main,marks,?_⟩
  · rw [show 43+79*physical u.n+409*x.book.cs.length=
      3+(40+79*physical u.n+409*x.book.cs.length) by omega]
    exact .more t₀ u₁
  exact f.gr 13 (sm.down (by decide)) 0 small_zero (.inl (by decide)) 1


theorem pulse
    (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (nums:Numbers H.main x top)
    (hist:CopyMap.History H.main x.book (physical u.n))
    (routes:Chrono.Record.Data H.main (physical u.n) x)
    (step:ok.step=some y)
    (tr:Debit ok D₁ y D₂ bill)
    (tick:bill.ticks=1) (eq:y=x.pre.shift v₀)
    (a:PulseFrame H.main B.main) (cfg:ReadyFile B (m+1))
    (tb:TripleTable B V' M' (m+1) (highRows u) (highWidth u) K)
    (ext:Intact V M m V' M') (origin:get B.main .gram 13 0 1=m)
    (focus:Bias.Focused sc u y V' M' (digits u) (m+1) m)
    (dim:Z.ix 1=physical u.n)
    (loc:At p (pulseSuffix pc) prog) (pos:Small b (p+3)):
    ∃G,Run C I prog (FieldCPU.state C B (pack control Z p))
       (.step (FieldCPU.state C G (pack control Z (p+2)))) (43+79*physical u.n+409*x.book.cs.length) ∧
       Hot tab u sc y V' M' (m+1) K top m G:=by
  subst y
  let δ:=lower b C (pack control Z p)
  have sm:=cfg.constants.space
  have sn:Small b (physical u.n):=r.post.dir.cap.down (by have:=r.post.dir.hi;omega)
  have num:index δ 1=physical u.n:=by
    change (idx b (Z.ix (idx b 1).val)).val=_
    rw [idx_eq (sm.down (show 1≤66 by decide)),dim,idx_eq sn]
  obtain ⟨G,run,fr,cfg',tb',marks,link⟩:=pulsePhysical (C:=C) (I:=I) r tr tick a cfg tb sn num
    (loc.lines (n:=3) rfl pos) (pos.down (by omega))
  obtain ⟨_,_,trail,_⟩:=Bind.cleared r.post.en tr tick
  obtain ⟨root,ledger⟩:=labelsBump r.rooted r.hist.ledger r.post.en tr tick fr sm sn ext
  have live:=root.standing (r.post.en.move step) ledger focus (link.trans origin)
  obtain ⟨ordered,mask⟩:=fr.receipts (v₀:=v₀) sm trail r.post.bank.ordered r.post.bank.mask
  obtain ⟨cnt,hst,rts⟩:=fr.remaining (v₀:=v₀) sm trail nums hist routes
  have next:=flagsBump (v₀:=v₀) trail (fr.flags (x:=x) sm r.flags)
  exact ⟨G,run,root,cfg',live,Consult.Cross.Light.ofLedger tb' live ordered mask,next,marks,cnt,hst,rts⟩


/-- On the bare clock branch the swept buffer is already the correct field
model. The marker scan is the only additional linear pass. -/
theorem reheat
    (dock:Dock C prog tab u sc x control X q H name S Q V M D₀ L U n top m K)
    (step:ok.step=some y) (tr:Debit ok D₁ y D₂ bill)
    (tick:bill.ticks=1) (eq:y=x.pre.shift v₀)
    (held:∀i,Small b i→∀j,Small b j→i≠29→(i≠8 ∨ j<30 ∨ 33 < j)→∀k,
      get h₀ .gram i j k=get H.main .gram i j k)
    (act:∀i j k,Small b i→Small b j→Small b k→notClock i j k→
      get B.main .gram i j k=get h₀ .gram i j k)
    (cfg:ReadyFile B (m+1))
    (tb:TripleTable B V' M' (m+1) (highRows u) (highWidth u) K)
    (ext:Intact V M m V' M') (origin:get B.main .gram 13 0 1=m)
    (focus:Bias.Focused sc u y V' M' (digits u) (m+1) m)
    (start:Start prog u (pack control Z p) z)
    (atlas:Shelf.Atlas (lower b C (pack control Z p)) (directory tab u.n) (physical u.n) (grand u))
    (cell:Buffer tab buf (physical u.n) (FiveBound.width u.n) (directory tab u.n) Z)
    (dir:Pane.Directory b z (directory tab u.n) (physical u.n) Z x.line name)
    (model:WordField.Model x.pre.line name top buf)
    (vault:Seal.kept (directory tab u.n) (physical u.n) u Z)
    (space:directory tab u.n+physical u.n*physical u.n≤Z.ix (header tab+1))
    (pos:Small b (p+3)) (loc:At p (pulseSuffix pc) prog)
    (alloc:WordOrbit.Address.Room u D₂ top)
    (base:baseHi≤directory tab u.n+physical u.n*physical u.n)
    (dest:pc≤z) (fits:prog.length≤z):
    ∃G, Run C I prog (FieldCPU.state C B (pack control Z p))
       (.step (FieldCPU.state C G (pack control Z (p+2)))) (43+79*physical u.n+409*x.book.cs.length) ∧
      LiveAt C prog tab sc u pc K y D₂ (FieldCPU.state C G (pack control Z pc))
        (m+1) z (FiveStore.width buf) baseHi ∧
      prog.getD (p+2) (.ordinary .abort)=.ordinary (.jump pc):=by
  have frame:PulseFrame H.main B.main:=
    fun i j k si sj sk e f v=>(act i j k si sj sk v).trans (held i si j sj e f k)
  obtain ⟨G,run,hot⟩:=pulse (C:=C) (I:=I) (control:=control) dock.res dock.counter dock.history
    dock.routes step tr tick eq frame cfg tb ext origin focus cell.live.factors.dim loc pos
  obtain ⟨_,_,trail,_⟩:=Bind.cleared dock.res.post.en tr tick
  have next:=Bind.sweptDir dir trail
  have newdir:Pane.Directory b z (directory tab u.n) (physical u.n) Z y.line name:=by
    subst y
    refine ⟨next.lo,next.hi,next.cap,?_,next.absent,next.ptr,next.list⟩
    intro i mi;have h:=next.hdr i mi
    exact ⟨h.base,h.endAt,h.cap,h.block,h.row,h.label,h.limit⟩
  have newfield:WordField.Model y.line name top buf:=by
    subst y
    exact ⟨⟨model.lt,model.inj⟩,model.eq,model.blank,model.own⟩
  have boot:Start prog u (pack control Z pc) z:=
    ⟨⟨dest,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  have newAtlas:Shelf.Atlas (lower b C (pack control Z pc)) (directory tab u.n) (physical u.n) (grand u):=
    atlas.keep (fun _ _ _=>rfl)
  have dim:=WordAudit.sizes dock.res.post.en.legal
  have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have narrow:27≤Z.ix (header tab+1):=by unfold directory at space;omega
  refine ⟨G,run,⟨control,G,Z,name,buf,donor G.main m,V',M',labelAtRow G.main 0,top,rfl,
      ⟨⟨dock.res.post.en.move step,newdir,newfield,dock.res.post.small,vault,narrow,hot.low,
       hot.flags.rows,hot.flags.active⟩,hot.ready,hot.flags,hot.marks,hot.live,hot.root,cell,
       boot,dock.blank,fits,space,newAtlas,hot.hist,hot.routes⟩,hot.nums,alloc,rfl,base.trans space⟩,?_⟩
  exact (loc.lines (n:=3) rfl pos).line 2 (by simp [pulseSuffix])

#print axioms pulse
#print axioms reheat
end High
end WordAudit.Clock.Agenda.Send
