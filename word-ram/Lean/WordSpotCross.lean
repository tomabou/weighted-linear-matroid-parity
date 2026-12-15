import WordSpotRoute
import WordHighCross
import WordGaugeLayoutComplete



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
open FieldCPU.ContactSeed.CopyMap
variable {q W maxRows:Nat}

/-- The all-planes frame through the fork and final raw-label settlement. -/
def preserve (H J:File b):Prop:=
  ∀p,Small b p→p≠13→∀i j,get J.main .gram p i j=get H.main .gram p i j

def closeCode (tab:TensorBlocks.Table) (p q:Nat) := forkAt tab q ++ tailCode 1 (p+4)
def crossCode (tab:TensorBlocks.Table) (p q:Nat) := closeCode tab p q ++ Consult.Track.preface tab

theorem closeLen (tab:TensorBlocks.Table) (p q:Nat):(closeCode tab p q).length=38:=by
  rw [closeCode,List.length_append,Bias.Pay.Cycle.tailLength];rfl
theorem crossLen (tab:TensorBlocks.Table) (p q:Nat):(crossCode tab p q).length=46:=by
  rw [crossCode,List.length_append,closeLen,Consult.Track.preface_length]

def terminalFee (u:ParityCode.Input F P) (x:Sheet F P) (maxRows:Nat):=
  180*physical u.n+43+(44+rawBill true x x (physical u.n) (highRows u) (highWidth u) maxRows)

theorem crossed (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (disp:Display C control X σ n)
    (bf:Buffer tab S (physical u.n) (FiveBound.width u.n) (directory tab u.n) X)
    (pins:Roots H x name X n (selected x))
    (hit:Contact x)
    (loc:At p (closeCode tab p q) prog)
    (pos:σ.pc.val=p) (space:Small b 66) (fitPC:Small b (p+38))
    (wt:WordSize.Axis.Integers sc u W) (fit:WordSize.maxPrice u W≤K)
    (room:Linear.RoomFor b 2 1 K (highWidth u) 1 1) (sm:Small b maxRows)
    (free:m+closeCount x (physical u.n)≤maxRows):
    let N:=physical u.n
    let l:=m+closeCount x N
    ∃B t V' M',Run C I prog ⟨σ,H⟩ (.step (atPC σ B (p+38))) t ∧
      t≤terminalFee u x maxRows ∧
      FrameIn tab u sc x name S X B n top (donor B.main Q.origin) V' M' (labelAtRow B.main 0) l K ∧
      ReadyFile B l ∧ preserve H B:=by
  obtain ⟨i,j,e⟩:=hit.2
  have ne:x.line.desk.ancestorAt i≠x.line.desk.ancestorAt j:=by
    intro same
    have z:=hit.1
    rw [Frontline.next,e] at z
    simp [same] at z
  unfold closeCode at loc
  obtain ⟨a,t⟩:=loc.split (n:=4) rfl
  have cap:Small b (p+4):=fitPC.down (by omega)
  obtain ⟨J,c,run,cost,keep,s,_⟩:=splitMeet (I:=I) r disp bf pins e (a.lines (n:=4) rfl cap) pos space
  rw [ancestor,ite_eq_right ne] at run
  have dim:index σ 1=physical u.n:=
    (disp.fixed _ (space.down (by decide)) (.inl (by decide))).trans bf.live.factors.dim
  have hi:=r.post.dir.hi
  have size:Small b (physical u.n+1):=r.post.dir.cap.down (by unfold directory at hi;omega)
  obtain ⟨front,tail,eq,L₀⟩:=t
  obtain ⟨B,c',V',M',go,fee,bank,ok,_,same⟩:=finish (C:=C) (I:=I) s.post.en s.hist s.flags
    s.active s.mark s.post.bank.ordered s.post.bank.mask wt fit room sm s.post.bank.store dim size
    space free front tail (fitPC.down (by omega))
  rw [←eq,List.append_assoc,←L₀] at go
  have h:=same.plane 8 (space.down (by decide)) (by decide)
  refine ⟨B,_,V',M',run.append go,Nat.add_le_add cost fee,
    ⟨s.post.en,s.post.dir,s.post.model,s.post.small,s.post.archive,s.post.narrow,bank,
      fun i mi=>(h _ _).trans (s.post.rows _ mi),same.live (now:=x) space s.post.live⟩,ok,?_⟩
  intro p sp ne i j
  rw [same.plane p sp ne,keep.main]

#print axioms crossed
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
open FieldCPU.ContactSeed.CopyMap
variable {q W maxRows:Nat}

open FieldCPU.ContactSeed
open Consult.Track (preface preFee prepareCache)

theorem copied (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (disp:Display C control X σ n)
    (bf:Buffer tab S (physical u.n) (FiveBound.width u.n) (directory tab u.n) X)
    (pins:Roots H x name X n (selected x))
    (hit:Contact x)
    (loc:At p (crossCode tab p q) prog)
    (pos:σ.pc.val=p) (space:Small b 66) (fitPC:p+46≤n)
    (wt:WordSize.Axis.Integers sc u W) (fit:WordSize.maxPrice u W≤K)
    (room:Linear.RoomFor b 2 1 K (highWidth u) 1 1) (sm:Small b maxRows)
    (free:m+closeCount x (physical u.n)≤maxRows)
    (start:Start prog u (pack control X p) n)
    (stamp:Small b (slot (directory tab u.n) (physical u.n)+1))
    (history:CopyMap.History H.main x.book (physical u.n))
    (routes:Chrono.Record.Data H.main (physical u.n) x):
    let N:=physical u.n
    let l:=m+closeCount x N
    ∃B t V' M' Q' D',Run C I prog ⟨σ,H⟩ (.step (atPC σ B (p+46))) t ∧
      t≤terminalFee u x maxRows+preFee u.n ∧
      (Ordinary.go σ (p+46)).pc.val=p+46 ∧
      Open tab C u sc x name S control X (Ordinary.go σ (p+46)) B n Q' V' M' D' l K ∧
      tracks B.main 0 N (Tint.number x.line.desk) ∧
      Start prog u (pack control X (p+46)) n ∧
      Display C control X (Ordinary.go σ (p+46)) n ∧
      (∀i<N,get B.main .gram 7 (N+1) i=(x.book.copied x.line.desk.vacant i:Int)+1) ∧
      CopyMap.History B.main x.book N ∧ Chrono.Record.Data B.main N x:=by
  have lim:=r.post.dir.cap
  have cap:Small b (p+46):=lim.down fitPC
  unfold crossCode at loc
  obtain ⟨c,t⟩:=loc.split (closeLen ..)
  obtain ⟨D,i,V',M',ev,cost,fr,cfg,w⟩:=crossed (I:=I) r disp bf pins hit c pos space
    (cap.down (by omega)) wt fit room sm free
  have links:CopyMap.History D.main x.book (physical u.n):=
    ⟨fun j h=>(w 2 (space.down (by decide)) (by decide) _ _).trans (history.left j h),
     fun j h=>(w 2 (space.down (by decide)) (by decide) _ _).trans (history.right j h),history.bound⟩
  have active:Chrono.Record.Data D.main (physical u.n) x:=fun k hk i hi=>
    (w 15 (space.down (by decide)) (by decide) _ _).trans (routes k hk i hi)
  have tb:=fr.bank.store
  have a:=r.prices.room
  have bank:Mixed.Banks D (m+closeCount x (physical u.n)) (highRows u) (highWidth u) K 16 M' V':=
    ⟨tb.br,tb.bw,tb.aux,tb.main,tb.size,tb.norm,r.prices.max.down (by omega),space.down (by decide),
      ⟨a.digitSum.down (by omega),a.gramSum.down (by omega),a.quadSum.down (by omega)⟩⟩
  have d₁:Display C control X (Ordinary.go σ (p+38)) n:=⟨disp.fixed,disp.data,disp.out,disp.low⟩
  have hi:=fr.dir.hi
  have h:Small b (header tab):=lim.down (by unfold directory at hi;omega)
  have size:Small b (physical u.n+1):=lim.down (by unfold directory at hi;omega)
  have dim:index σ (header tab)=physical u.n:=
    (disp.fixed _ h (.inr (.inr (StencilQuiet.low tab)))).trans bf.live.dim
  have ts:=t.lines (Consult.Track.preface_length tab) cap
  obtain ⟨B,j,run,le,frm,_,live,d₂,aux,new⟩:=prepareCache (I:=I) fr (p:=p+38)
    ⟨ts.cap,ts.line⟩ (idx_eq (cap.down (show p+38≤p+46 by omega))) links bank active d₁ space dim size
  have next:Start prog u (pack control X (p+46)) n:=
    ⟨⟨fitPC,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  exact ⟨B,_,V',M',donor D.main Q.origin,labelAtRow D.main 0,ev.append run,Nat.add_le_add cost le,
    idx_eq cap,frm.open d₂ next bf hit stamp,frm.rows,next,d₂,aux,new,live⟩

#print axioms copied
end WordAudit.Clock.Agenda.Send
