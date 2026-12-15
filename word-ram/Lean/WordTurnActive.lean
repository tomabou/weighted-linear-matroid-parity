import WordWakeVisit
import WordGiftLiteRevenue
import WordHighRenew
import WordBootScanInit
import WordGrowRoute




namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}


open WordOrbit.Stamp.Color (head)
open Chrono.Double (putAt)
open Consult.Track.Flow (Flags liftRole)

open Consult.Cross (Weak)
open WordAudit.Clock.Agenda.Send (Remaining)
open Bias.Pay.Cycle (Rooted donor labelAtRow addRows refreshFee)
open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open Low32.Salary.Roster.Journal (Placed)

open Grow (History Standing digits)
open Reentry (ReadyFile)
variable {D₀:Nat→Nat} {U₀ L₀:Nat→Nat} {W:Nat}

structure DirectMove (H G:File b) (N:Nat) (s:Sheet F P) (i j:Nat):Prop where
  aux:G.aux=H.aux
  other:∀a,a≠.gram→G.main a=H.main a
  width:G.env .width=H.env .width
  blocks:G.env .blocks=H.env .blocks
  constants:Const G.env
  flags:Flags G.main N (s.line.joining i j).desk
  marked:Marker.Stored G.main (target s i j).line
  mask:∀p,Small b p→∀q,Small b q→p≠8 ∨ (q≠4 ∧ q≠19 ∧ (q<15 ∨ 17<q))→∀z,
    get G.main .gram p q z=get H.main .gram p q z

theorem DirectMove.unchanged (a:DirectMove H G N s i j) (p:Nat) (sp:Small b p) (ne:p≠8)
    (v w:Nat):get G.main .gram p v w=get H.main .gram p v w:=by
  have e:=a.mask p sp (idx b v).val (idx b v).isLt (.inl ne) w
  unfold get at *
  rwa [show idx b (idx b v).val=idx b v from Fin.ext (idx_eq (idx b v).isLt)] at e

theorem DirectMove.table (a:DirectMove H G N s i j) (m₀:TripleTable H V M m R w K):
    TripleTable G V M m R w K:=by
  refine ⟨by unfold atReg;rw [a.blocks];exact m₀.br,
    by unfold atReg;rw [a.width];exact m₀.bw,
    by rw [a.aux];exact m₀.aux,?_,m₀.norm,m₀.size⟩
  intro l ml
  have e:=m₀.main l ml
  unfold get at *
  rw [a.other .digit (by decide)]
  exact e

theorem stampDirect (a:DirectMove H G N s i j) (src:get H.main .gram 13 0 5=m)
    (dim:Probe.index σ 1=N) (site:Lines b p stampCode prog):
    ∃B,Run C I prog (atPC σ G p) (.step (atPC (WordBootCursor.write σ 19 N) B (p+4))) 45 ∧
      DirectMove H B N s i j ∧ atReg B.env .hit m ∧ atReg B.env .blk 0 ∧ atReg B.env .dig 0:=by
  have pc:Small b (p+4):=site.cap
  have cfg:=a.constants
  have e: get G.main .gram 13 0 5=m:=(a.unchanged 13 (cfg.space.down (by decide)) (by decide) _ _).trans src
  have layer:Eval G.main G.env (.load .gram (lit 13) .zero (lit 5)) m 40:=by
    rw [←e]
    exact .load (cfg.literal _ (by decide)) .zero (cfg.literal _ (by decide))
  have fits:Fits b m:=by rw [←e];exact Subtype.property _
  have hi:Fits b 0:=cfg.space.down (by decide)
  let E:=WordBootGate.save G .hit m
  let L:=WordBootGate.save E .blk 0
  have t₀:=WordBootScanInit.movAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=19) (a:=1) (v:=N)
    (pc.down (show p≤p+4 by omega)) (site.line 0 (by decide)) dim
  have t₁:=compAt (C:=C) (I:=I) (σ:=WordBootCursor.write σ 19 N) (H:=G) (r:=.hit)
    (pc.down (show p+1≤p+4 by omega)) (site.line 1 (by decide)) layer fits
  have t₂:=litAt (C:=C) (I:=I) (σ:=WordBootCursor.write σ 19 N) (H:=E) (dst:=.blk)
    (pc.down (show p+2≤p+4 by omega)) (site.line 2 (by decide)) hi
  have t₃:=litAt (C:=C) (I:=I) (σ:=WordBootCursor.write σ 19 N) (H:=L) (dst:=.dig)
    (pc.down (show p+3≤p+4 by omega)) (site.line 3 (by decide)) hi
  exact ⟨WordBootGate.save L .dig 0,.more t₀ (.more t₁ (.more t₂ (.one t₃))),⟨a.aux,a.other,a.width,a.blocks,
    ⟨cfg.one,cfg.neg,cfg.space⟩,a.flags,a.marked,a.mask⟩,ownEnv G .hit fits,ownEnv E .blk hi,
      ownEnv L .dig hi⟩


theorem DirectMove.registered (v:DirectMove H G (physical inp.n) s i j)
    (a:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ U₀)
    (h:Stayed s (target s i j)):
    let t:=target s i j
    Rooted T sc inp s V M m G ∧ History G sc inp s V M m Q.origin ∧
      Present G.main (physical inp.n) (axes t) ∧ Marker.Stored G.main t.line ∧
      Placed G.main t ∧ Chrono.Index G.main (physical inp.n) t.book ∧
      get G.main .gram 13 0 1=Q.origin:=by
  have sm:=v.constants.space
  have b:=a.post.bank
  have e: (target s i j).book=s.book:=h.book
  have q:=v.unchanged 13 (sm.down (by decide)) (by decide)
  have k:=v.unchanged 2 (sm.down (by decide)) (by decide)
  have L:=v.unchanged 14 (sm.down (by decide)) (by decide)
  have x:=v.unchanged 7 (sm.down (by decide)) (by decide)
  refine ⟨a.rooted.carry (fun _ _ _=>q _ _),a.hist.move sm v.unchanged,?_,?_,?_,?_,(q _ _).trans b.saved⟩
  · intro l ml
    rw [h.axesEq]
    exact (v.mask 8 (sm.down (by decide)) 3 (sm.down (by decide)) (by decide) _).trans (a.active l ml)
  · exact v.marked
  · unfold Salary.Roster.Journal.Placed;rw [h.left,h.right]
    refine ⟨fun _ mi=>(L _ _).trans (b.ordered.left _ mi),fun _ mi=>(L _ _).trans (b.ordered.right _ mi),?_,?_⟩
    · rw [e];exact fun _ mi=>(L _ _).trans (b.ordered.keys _ mi)
    · rw [e];exact (v.unchanged 5 (sm.down (by decide)) (by decide) _ _).trans b.ordered.count
  · rw [e]
    exact ⟨fun _ mi=>(k _ _).trans (b.mask.first _ mi),fun _ mi=>(k _ _).trans (b.mask.last _ mi),
      fun _ mi _ ml=>(x _ _).trans (b.mask.bits _ mi _ ml)⟩
#print axioms DirectMove.registered
end Flow
end WordRAM.Native.Consult.Track


namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}


open WordOrbit.Stamp.Color (head)
open Chrono.Double (putAt)
open Consult.Track.Flow (Flags liftRole)

open Consult.Cross (Weak)
open WordAudit.Clock.Agenda.Send (Remaining)
open Bias.Pay.Cycle (Rooted donor labelAtRow addRows refreshFee)
open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open Low32.Salary.Roster.Journal (Placed)

open Grow (History Standing digits)
open Reentry (ReadyFile)
variable {D₀:Nat→Nat} {U₀ L₀:Nat→Nat} {W:Nat}

open Consult.Track.Flow.Fuse.Counter (Numbers)
open WordOrbit
open PortChart.Exit.Chronicle
open Bias.Account.Rise (Anchors rollAt rollLength)
open PortController (grand)
open FieldCPU.ContactSeed
variable {stage:Nat} {ok:Ready sc inp s} {D₁ E₅:PortLedger.Record}

theorem DirectMove.ready (a:DirectMove H G (physical inp.n) s i j)
    (r:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ U₀)
    (nums:Numbers H.main s top)
    (hist:CopyMap.History H.main s.book (physical inp.n))
    (routes:Chrono.Record.Data H.main (physical inp.n) s)
    (meet:s.line.desk.meet=some (i,j)) (no:arc s.line i j≠.fuse)
    (step:ok.step=some (target s i j))
    (tr:Debit ok D₁ (target s i j) E₅ .edit)
    (ix:Probe.index σ 19=physical inp.n)
    (hit:atReg G.env .hit m) (blk:atReg G.env .blk 0) (dig:atReg G.env .dig 0)
    (input:WordSize.Axis.Integers sc inp W)
    (bound:3*WordSize.maxPrice inp W≤K)
    (pair:Linear.RoomFor b 2 1 K (highWidth inp) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth inp) K (highRows inp) (2000*grand inp+10)
      (Bias.Account.Rise.priceAt inp))
    (free:m+addRows s (target s i j)≤2000*grand inp+10)
    (loc:FieldCPU.Repair.Reseat.At p (rollAt p) prog) (size:Small b (p+189)):
    ∃D q V' M' l,Run C I prog (atPC σ G p) (.step (atPC σ D (p+189))) q ∧
      q≤refreshFee inp (s,target s i j) ∧ m≤l ∧ l≤m+addRows s (target s i j) ∧
      Hot T inp sc (target s i j) V' M' l K top Q.origin D:=by
  have stable:=stays meet no
  obtain ⟨root,archive,present,marks,keys,mask,origin⟩:=a.registered r stable
  have birth:atReg G.env .blk (Stamp.added s .edit).toNat:=by
    have h:=Stamp.meets (t:=0) (d:=0) (x:=s) meet
    rw [←h]
    simp only [Stamp.created]
    unfold arc at no
    cases e:s.line.desk.route s.line.mark (s.line.desk.indexedFork i j) with
    | fuse=>contradiction
    | scrub | swing=>exact blk
  have focus:Bias.Focused sc inp (target s i j) V M (digits inp) m Q.origin:=
    by
      refine ⟨archive.focus.live,?_⟩
      unfold WordClockMin.o
      rw [stable.wallet,stable.left]
      exact archive.focus.value
  have tab:=a.table r.post.bank.store
  obtain ⟨front,tail,e,rfl⟩:=loc
  obtain ⟨D,q,V',M',l,run,cost,low,high,rf,_,rt,standing,weak,flags,_,mark,_,k⟩:=
    root.refresh (C:=C) (I:=I) front tail (size.down (by omega))
      r.post.en input bound tr step ix archive.ledger focus archive.photo origin present marks
      a.flags keys mask a.constants dig hit birth tab pair room free
  rw [←e,List.append_assoc] at run
  have sm:=a.constants.space
  have e₂ (p:Nat) (sp:Small b p) (h₁:p≠13) (h₂:p≠8) (i j:Nat):
      get D.main .gram p i j=get H.main .gram p i j:=
    (k.other p sp h₁ i j).trans (a.unchanged p sp h₂ i j)
  have b₂:=e₂ 2 (sm.down (by decide)) (by decide) (by decide)
  have b₃:=e₂ 15 (sm.down (by decide)) (by decide) (by decide)
  have fixed (p:Nat) (le:p≤8):get D.main .gram 13 0 p=get H.main .gram 13 0 p:=
    (k.fixed p (sm.down (by omega))).trans (a.unchanged 13 (sm.down (by decide)) (by decide) 0 p)
  have old:=stable.book
  refine ⟨_,_,_,_,l,run,cost,low,high,rt,rf,standing,weak,flags,mark,
    ⟨(fixed 6 (by decide)).trans nums.topAt,by rw [stable.left];exact (fixed 7 (by decide)).trans nums.basis,
      by rw [stable.left,stable.right];exact (fixed 8 (by decide)).trans nums.reals⟩,?_,?_⟩
  · rw [old]
    exact ⟨fun _ m=>(b₂ _ _).trans (hist.left _ m),fun _ m=>(b₂ _ _).trans (hist.right _ m),hist.bound⟩
  · unfold Chrono.Record.Data;rw [old]
    intro t m l n
    unfold Chrono.Record.Cell
    have eq:(target s i j).routes t=s.routes t:=by
      change PortChart.Exit.Reopen.Gauge.Stack.update s.line s.book s.routes t=_
      rw [PortChart.Exit.Reopen.Gauge.Stack.update,meet]
      exact PortChart.Exit.Reopen.Gauge.Stack.retained m
    rw [eq,b₃]
    exact routes _ m _ n

#print axioms DirectMove.ready
end Flow
end WordRAM.Native.Consult.Track


namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}


open WordOrbit.Stamp.Color (head)
open Chrono.Double (putAt)
open Consult.Track.Flow (Flags liftRole)

open Consult.Cross (Weak)
open WordAudit.Clock.Agenda.Send (Remaining)
open Bias.Pay.Cycle (Rooted donor labelAtRow addRows refreshFee)
open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open Low32.Salary.Roster.Journal (Placed)

open Grow (History Standing digits)
open Reentry (ReadyFile)
variable {D₀:Nat→Nat} {U₀ L₀:Nat→Nat} {W:Nat}

open Consult.Track.Flow.Fuse.Counter (Numbers)
open WordOrbit
open PortChart.Exit.Chronicle
open Bias.Account.Rise (Anchors rollAt rollLength)
open PortController (grand)
open FieldCPU.ContactSeed
variable {stage:Nat} {ok:Ready sc inp s} {D₁ E₅:PortLedger.Record}

open WordBootAuxCPU (jumpAt)
open FieldCPU.Repair.Reseat (At)
open RollCode (setI)

def turnAt (p dest:Nat):List Code:=stampCode++(rollAt (p+4)++[.ordinary (.jump dest)])
theorem turnLen (p dest:Nat):(turnAt p dest).length=194:=by
  rw [turnAt,List.length_append,List.length_append,rollLength]
  rfl

variable {dest:Nat}

theorem turnToLoop
    (r:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ U₀)
    (nums:Numbers H.main s top) (hist:CopyMap.History H.main s.book (physical inp.n))
    (routes:Chrono.Record.Data H.main (physical inp.n) s)
    (a:DirectMove H G (physical inp.n) s i j)
    (meet:s.line.desk.meet=some (i,j)) (no:arc s.line i j≠.fuse)
    (step:ok.step=some (target s i j))
    (tr:Debit ok D₁ (target s i j) E₅ .edit)
    (dim:Probe.index σ 1=physical inp.n)
    (input:WordSize.Axis.Integers sc inp W)
    (bound:3*WordSize.maxPrice inp W≤K)
    (pair:Linear.RoomFor b 2 1 K (highWidth inp) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth inp) K (highRows inp) (2000*grand inp+10)
      (Bias.Account.Rise.priceAt inp))
    (free:m+addRows s (target s i j)≤2000*grand inp+10)
    (loc:At p (turnAt p dest) prog) (size:Small b (p+194)):
    ∃D q V' M' l,Run C I prog (atPC σ G p) (.step (atPC (WordBootCursor.write σ 19 (physical inp.n)) D dest)) q ∧
      q≤46+refreshFee inp (s,target s i j) ∧ m≤l ∧ l≤m+addRows s (target s i j) ∧
      Hot T inp sc (target s i j) V' M' l K top Q.origin D:=by
  unfold turnAt at loc
  obtain ⟨l₂,loc⟩:=loc.split (n:=4) rfl
  obtain ⟨l₃,l₄⟩:=loc.split (n:=189) (rollLength _)
  obtain ⟨B,go,woke,head,blk,dig⟩:=stampDirect (C:=C) (I:=I) a r.hist.head dim
    (l₂.lines (n:=4) rfl (size.down (by omega)))
  have ix:Probe.index (WordBootCursor.write σ 19 (physical inp.n)) 19=physical inp.n:=by
    have sm:Small b (physical inp.n):=r.post.dir.cap.down (by have:=r.post.dir.hi;omega)
    simp [Probe.index,WordBootCursor.write,ParityMachine.put,idx_eq sm]
  obtain ⟨D,q,V',M',l,ev,bill,le,hi,out⟩:=woke.ready (I:=I) (C:=C) r nums hist routes
    meet no step tr ix head blk dig input bound pair room free l₃ (size.down (by omega))
  have pos:=l₄.lines (n:=1) rfl size
  have last:=jumpAt (C:=C) (I:=I) (σ:=WordBootCursor.write σ 19 (physical inp.n)) (H:=D)
    (dest:=dest) (size.down (show p+193≤p+194 by omega)) (pos.line 0 (by simp))
  exact ⟨D,_,V',M',l,go.append (ev.append (.one last)),
    by omega,le,hi,out⟩

#print axioms turnToLoop
end Flow
end WordRAM.Native.Consult.Track



namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}


open WordOrbit.Stamp.Color (head)
open Chrono.Double (putAt)
open Consult.Track.Flow (Flags liftRole)

open Consult.Cross (Weak)
open WordAudit.Clock.Agenda.Send (Remaining)
open Bias.Pay.Cycle (Rooted donor labelAtRow addRows refreshFee)
open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open Low32.Salary.Roster.Journal (Placed)

open Grow (History Standing digits)
open Reentry (ReadyFile)
variable {D₀:Nat→Nat} {U₀ L₀:Nat→Nat} {W:Nat}

open Consult.Track.Flow.Fuse.Counter (Numbers)
open WordOrbit
open PortChart.Exit.Chronicle
open Bias.Account.Rise (Anchors rollAt rollLength)
open PortController (grand)
open FieldCPU.ContactSeed
variable {stage:Nat} {ok:Ready sc inp s} {D₁ E₅:PortLedger.Record}

open WordBootAuxCPU (jumpAt)
open FieldCPU.Repair.Reseat (At)
open RollCode (setI)


theorem cannotFuse (en:Enabled T sc inp s) (meet:s.line.desk.meet=some (i,j))
    (same:s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (job:Directed s i j name H a front ex exit p prog):arc s.line i j≠.fuse:=by
  intro arcF
  obtain ⟨_,_,_,_,_,_,act,_,_⟩:=job
  have v:=en.reached.authorized.1.state.mounted.st
  have live:=v.armed.ready.live
  obtain ⟨r,pr⟩:=v.plain.normal live (live.forkRead meet same) (live.found meet).2.2
  have left:=congrArg List.length act.rows
  have v₁:=Fuse.shapes arcF (r:=r) pr
  dsimp only at v₁
  rw [v₁.1] at left
  change (_ ++ _::_).length=(s.line.desk.shelf.B++s.line.desk.shelf.D).length at left
  simp only [List.length_append,List.length_cons] at left
  omega

theorem rankToMove (r:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ U₀)
    (names:Names H s X name n i j) (_meet:s.line.desk.meet=some (i,j))
    (no:arc s.line i j≠.fuse)
    (keep:Hold H J) (st:Persist J G)
    (g:Flags G.main (physical inp.n) (target s i j).line.desk):
    DirectMove H G (physical inp.n) s i j:=by
  have c:=names.const
  have outside (p:Reg) (a:p≠.terms) (b:p≠.ti) (d:p≠.tj) (e:p≠.outer):
      G.env p=H.env p:=(st.same p a b d e).trans (keep.same p a)
  refine ⟨st.aux.trans keep.aux,fun a h=>(st.data a h).trans (congrFun keep.main a),
    outside _ (by decide) (by decide) (by decide) (by decide),
    outside _ (by decide) (by decide) (by decide) (by decide),
    ⟨?_,?_,c.space⟩,g,?_,?_⟩
  · unfold atReg;rw [outside _ (by decide) (by decide) (by decide) (by decide)];exact c.one
  · unfold atReg;rw [outside _ (by decide) (by decide) (by decide) (by decide)];exact c.neg
  · have a:Marker.Stored G.main s.line:=by
      intro i mi
      rw [st.pages 8 (c.space.down (by decide)) 18 (c.space.down (by decide)) (by decide),keep.main]
      exact r.mark _ mi
    simp only [target,Sheet.next,←Frontline.sameFuse,Frontline.fuseAt]
    change Marker.Stored _ ⟨(arc s.line i j).apply _ _ _ _,(arc s.line i j).next _ _ _ _,_⟩
    cases eq:arc s.line i j with
    | fuse=>contradiction
    | swing | scrub=>exact fun i mi=>a i mi
  · intro k sk u su ne v
    rw [st.pages k sk u su ne,keep.main]

#print axioms cannotFuse
#print axioms rankToMove
end Flow
end WordRAM.Native.Consult.Track



namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}


open WordOrbit.Stamp.Color (head)
open Chrono.Double (putAt)
open Consult.Track.Flow (Flags liftRole)

open Consult.Cross (Weak)
open WordAudit.Clock.Agenda.Send (Remaining)
open Bias.Pay.Cycle (Rooted donor labelAtRow addRows refreshFee)
open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open Low32.Salary.Roster.Journal (Placed)

open Grow (History Standing digits)
open Reentry (ReadyFile)
variable {D₀:Nat→Nat} {U₀ L₀:Nat→Nat} {W:Nat}

open Consult.Track.Flow.Fuse.Counter (Numbers)
open WordOrbit
open PortChart.Exit.Chronicle
open Bias.Account.Rise (Anchors rollAt rollLength)
open PortController (grand)
open FieldCPU.ContactSeed
variable {stage:Nat} {ok:Ready sc inp s} {D₁ E₅:PortLedger.Record}

open WordBootAuxCPU (jumpAt)
open FieldCPU.Repair.Reseat (At)
open RollCode (setI)


open Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap unitPrice flushPrice commonPrice flushEnough fees)
open WordAudit.Foreign.Weave (lanePrice)

def turnBase (n:Nat) := 500000*(physical n+1)

theorem turnFees (n:Nat) (me:e∈menu):
    price e (physical n)+maskCharge n+(45+rotateFee (physical n))≤turnBase n:=by
  let cost (e:Feed):=Tint.load e.row+Tint.load e.col+Tint.load e.item+Tint.load e.direction+51
  have l:cost e≤10000:=by
    simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at me
    rcases me with rfl|rfl|rfl|rfl <;> decide
  have d:(turn false).rate≤10000:=by decide
  have h:=Nat.mul_le_mul_right (physical n+1) l
  have f:=Nat.mul_le_mul_left (physical n) d
  unfold price chargeRig lanePrice maskCharge rotateFee turnBase
  change _+cost e*(physical n+1)+_+_≤_
  omega

theorem turnPaid {v w t:Nat} (a:Recipe .rect (2*k) (4*k+1)) (n:Nat) (hn:0<n)
    (me:e∈menu) (net:t*width n+v≤w+1):
    bound a e n t+(45+rotateFee (physical n))+v*flushUnit a n≤
      turnBase n+flatPrice a n+w*flushUnit a n:=by
  have h:=turnFees n me
  have c:=Nat.mul_le_mul_left t (flushEnough a n hn)
  rw [←Nat.mul_assoc] at c
  have d:=Nat.mul_le_mul_right (flushUnit a n) net
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at d
  unfold bound rankBill flatPrice commonPrice unitPrice
  unfold flushPrice at c
  omega

theorem turnSmall (a:Recipe .rect (2*k) (4*k+1)) (n:Nat) (hn:0<n)
    (me:e∈menu):
    bound a e n 1≤turnBase n+flatPrice a n+wordCap a n:=by
  have w:width n≤n:=FiveBound.width_iff.mpr (by
    rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ hn)
  have l:=turnPaid a n hn me (t:=1) (w:=n) (v:=0) (by omega)
  have d:=Nat.mul_le_mul_left n (fees a hn).2.2
  unfold wordCap
  rw [Nat.mul_assoc 26]
  omega

#print axioms turnPaid
end Flow
end WordRAM.Native.Consult.Track
