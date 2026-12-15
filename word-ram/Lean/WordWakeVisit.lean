import WordWakeCode
import WordHighRenew
import WordBootScanInit
import WordSpotReaction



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

theorem Woke.unchanged (a:Woke H G N s i j) (p:Nat) (sp:Small b p) (ne:p≠8)
    (v w:Nat):get G.main .gram p v w=get H.main .gram p v w:=by
  have e:=a.mask p sp (idx b v).val (idx b v).isLt (.inl ne) w
  unfold get at *
  rwa [show idx b (idx b v).val=idx b v from Fin.ext (idx_eq (idx b v).isLt)] at e

theorem Woke.table (a:Woke H G N s i j) (m₀:TripleTable H V M m R w K):
    TripleTable G V M m R w K:=by
  refine ⟨by unfold atReg;rw [a.blocks];exact m₀.br,
    by unfold atReg;rw [a.width];exact m₀.bw,
    by rw [a.aux];exact m₀.aux,?_,m₀.norm,m₀.size⟩
  intro l ml
  have e:=m₀.main l ml
  unfold get at *
  rw [a.other .digit (by decide)]
  exact e

def stampCode:List Code:=[.ordinary (.mov (.reg 19) (.reg 1)),
  .compute false .hit (.load .gram (lit 13) .zero (lit 5)),.lit .blk 0,.lit .dig 0]

theorem stamp (a:Woke H G N s i j) (src:get H.main .gram 13 0 5=m)
    (dim:Probe.index σ 1=N) (site:Lines b p stampCode prog):
    ∃B,Run C I prog (atPC σ G p) (.step (atPC (WordBootCursor.write σ 19 N) B (p+4))) 45 ∧
      Woke H B N s i j ∧ atReg B.env .hit m ∧ atReg B.env .blk 0 ∧ atReg B.env .dig 0:=by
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
    ⟨cfg.one,cfg.neg,cfg.space⟩,a.len,a.flags,a.mask⟩,ownEnv G .hit fits,ownEnv E .blk hi,
      ownEnv L .dig hi⟩

def awakenAt (s:Sheet F P) (i j:Nat):=s.next (s.line.rising i j)

theorem Woke.registered (v:Woke H G (physical inp.n) s i j)
    (a:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ U₀)
    (nil:s.line.desk.meet=none):
    let t:=awakenAt s i j
    Rooted T sc inp s V M m G ∧ History G sc inp s V M m Q.origin ∧
      Present G.main (physical inp.n) (axes t) ∧ Marker.Stored G.main t.line ∧
      Placed G.main t ∧ Chrono.Index G.main (physical inp.n) t.book ∧
      get G.main .gram 13 0 1=Q.origin:=by
  have sm:=v.constants.space
  have b:=a.post.bank
  have e: (awakenAt s i j).book=s.book:=by change s.book.next s.line=_;rw [Books.next,nil]
  have q:=v.unchanged 13 (sm.down (by decide)) (by decide)
  have k:=v.unchanged 2 (sm.down (by decide)) (by decide)
  have h:=v.unchanged 14 (sm.down (by decide)) (by decide)
  have x:=v.unchanged 7 (sm.down (by decide)) (by decide)
  refine ⟨a.rooted.carry (fun _ _ _=>q _ _),a.hist.move sm v.unchanged,?_,?_,?_,?_,(q _ _).trans b.saved⟩
  · intro l ml
    exact (v.mask 8 (sm.down (by decide)) 3 (sm.down (by decide)) (by decide) _).trans (a.active l ml)
  · intro l ml
    exact (v.mask 8 (sm.down (by decide)) 18 (sm.down (by decide)) (by decide) _).trans (a.mark l ml)
  · refine ⟨fun _ mi=>(h _ _).trans (b.ordered.left _ mi),fun _ mi=>(h _ _).trans (b.ordered.right _ mi),?_,?_⟩
    · rw [e];exact fun _ mi=>(h _ _).trans (b.ordered.keys _ mi)
    · rw [e];exact (v.unchanged 5 (sm.down (by decide)) (by decide) _ _).trans b.ordered.count
  · rw [e]
    exact ⟨fun _ mi=>(k _ _).trans (b.mask.first _ mi),fun _ mi=>(k _ _).trans (b.mask.last _ mi),
      fun _ mi _ ml=>(x _ _).trans (b.mask.bits _ mi _ ml)⟩
#print axioms Woke.registered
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

structure Hot (T:TensorBlocks.Table) (inp:Input F P) (sc:Scalars P) (s:Sheet F P)
    (V:Store) (M:Nat→Int) (m K top d:Nat) (D:File b):Prop where
  root:Rooted T sc inp s V M m D
  ready:ReadyFile D m
  live:Standing D sc inp s V M m d
  low:Consult.Cross.Light D sc inp s V M m (highRows inp) (highWidth inp) K (donor D.main d) (labelAtRow D.main 0)
  flags:Flags D.main (physical inp.n) s.line.desk
  marks:Marker.Stored D.main s.line
  nums:Numbers D.main s top
  hist:CopyMap.History D.main s.book (physical inp.n)
  routes:Chrono.Record.Data D.main (physical inp.n) s

theorem Woke.ready (a:Woke H G (physical inp.n) s i j)
    (r:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ U₀)
    (nums:Numbers H.main s top)
    (hist:CopyMap.History H.main s.book (physical inp.n))
    (routes:Chrono.Record.Data H.main (physical inp.n) s)
    (nil:s.line.desk.meet=none)
    (step:ok.step=some (awakenAt s i j))
    (tr:Debit ok D₁ (awakenAt s i j) E₅ .edit)
    (ix:Probe.index σ 19=physical inp.n)
    (hit:atReg G.env .hit m) (blk:atReg G.env .blk 0) (dig:atReg G.env .dig 0)
    (input:WordSize.Axis.Integers sc inp W)
    (bound:3*WordSize.maxPrice inp W≤K)
    (pair:Linear.RoomFor b 2 1 K (highWidth inp) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth inp) K (highRows inp) (2000*grand inp+10)
      (Bias.Account.Rise.priceAt inp))
    (free:m+addRows s (awakenAt s i j)≤2000*grand inp+10)
    (loc:FieldCPU.Repair.Reseat.At p (rollAt p) prog) (size:Small b (p+189)):
    ∃D q V' M' l,Run C I prog (atPC σ G p) (.step (atPC σ D (p+189))) q ∧
      q≤refreshFee inp (s,awakenAt s i j) ∧ m≤l ∧ l≤m+addRows s (awakenAt s i j) ∧
      Hot T inp sc (awakenAt s i j) V' M' l K top Q.origin D:=by
  obtain ⟨root,archive,present,marks,keys,mask,origin⟩:=a.registered r nil
  have birth:atReg G.env .blk (Stamp.added s .edit).toNat:=by
    simpa [Stamp.added,Bill.edit,nil] using blk
  have focus:Bias.Focused sc inp (awakenAt s i j) V M (digits inp) m Q.origin:=
    ⟨archive.focus.live,archive.focus.value⟩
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
  have old:(awakenAt s i j).book=s.book:=by change s.book.next s.line=_;rw [Books.next,nil]
  have ro:(awakenAt s i j).routes=s.routes:=by
    change PortChart.Exit.Reopen.Gauge.Stack.update s.line s.book s.routes=_
    rw [PortChart.Exit.Reopen.Gauge.Stack.update,nil]
  refine ⟨_,_,_,_,l,run,cost,low,high,rt,rf,standing,weak,flags,mark,
    ⟨(fixed 6 (by decide)).trans nums.topAt,(fixed 7 (by decide)).trans nums.basis,
      (fixed 8 (by decide)).trans nums.reals⟩,?_,?_⟩
  · rw [old]
    exact ⟨fun _ m=>(b₂ _ _).trans (hist.left _ m),fun _ m=>(b₂ _ _).trans (hist.right _ m),hist.bound⟩
  · unfold Chrono.Record.Data;rw [old,ro]
    exact fun _ m _ n=>(b₃ _ _).trans (routes _ m _ n)

#print axioms Woke.ready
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

theorem wakeSwap (X:RollCode.Tape F) (x:Ctrl F P) (C:Codec F f) (p k:Nat) (sm:Small b 19):
    Ordinary.lower b C (pack x (setI X 19 k) p)=WordBootCursor.write (Ordinary.lower b C (pack x X p)) 19 k:=by
  have e:(fun i:Ix b=>idx b ((setI X 19 k).ix i.val))=
      ParityMachine.put (fun i:Ix b=>idx b (X.ix i.val)) (idx b 19) (idx b k):=by
    funext i
    have eq:i=idx b 19 ↔ i.val=19:=by rw [Fin.ext_iff,idx_eq sm]
    simp [setI,ParityMachine.put,eq]
    split <;>rfl
  unfold Ordinary.lower WordBootCursor.write pack
  rw [e];rfl

def wakeAt (p dest:Nat):List Code:=wakeCode++(stampCode++(rollAt (p+14)++[.ordinary (.jump dest)]))
theorem wakeLen (p dest:Nat):(wakeAt p dest).length=204:=by
  rw [wakeAt,List.length_append,List.length_append,List.length_append,rollLength]
  rfl

def awakeFee (u:Input F P):=wakeFee (physical u.n)+46
variable {dest:Nat}

theorem returnToLoop
    (r:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ U₀)
    (nums:Numbers H.main s top) (hist:CopyMap.History H.main s.book (physical inp.n))
    (routes:Chrono.Record.Data H.main (physical inp.n) s)
    (nil:s.line.desk.meet=none) (hit:s.line.desk.discover=some (i,j))
    (pinned:Roots H s name X n s.line.desk.discover)
    (step:ok.step=some (awakenAt s i j))
    (tr:Debit ok D₁ (awakenAt s i j) E₅ .edit)
    (dim:Probe.index σ 1=physical inp.n)
    (input:WordSize.Axis.Integers sc inp W)
    (bound:3*WordSize.maxPrice inp W≤K)
    (pair:Linear.RoomFor b 2 1 K (highWidth inp) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth inp) K (highRows inp) (2000*grand inp+10)
      (Bias.Account.Rise.priceAt inp))
    (free:m+addRows s (awakenAt s i j)≤2000*grand inp+10)
    (loc:At p (wakeAt p dest) prog) (size:Small b (p+204)):
    ∃D q V' M' l,Run C I prog (atPC σ H p) (.step (atPC (WordBootCursor.write σ 19 (physical inp.n)) D dest)) q ∧
      q≤awakeFee inp+refreshFee inp (s,awakenAt s i j) ∧ m≤l ∧ l≤m+addRows s (awakenAt s i j) ∧
      Hot T inp sc (awakenAt s i j) V' M' l K top Q.origin D:=by
  unfold wakeAt at loc
  obtain ⟨l₁,loc⟩:=loc.split (n:=10) rfl
  obtain ⟨l₂,loc⟩:=loc.split (n:=4) rfl
  obtain ⟨l₃,l₄⟩:=loc.split (n:=189) (rollLength _)
  have cap:Small b 66:=r.post.dir.cap.down (by
    have:=r.post.dir.hi
    have ht:=r.post.en.big
    have f:=r.post.en.legal.2.1
    unfold physical at *
    omega)
  obtain ⟨J,t,run,cost,a⟩:=wakeNative (C:=C) (I:=I) r hit pinned
    (l₁.lines (n:=10) rfl (size.down (by omega))) dim cap
  obtain ⟨B,go,woke,head,blk,dig⟩:=stamp (C:=C) (I:=I) a r.hist.head dim
    (l₂.lines (n:=4) rfl (size.down (by omega)))
  have ix:Probe.index (WordBootCursor.write σ 19 (physical inp.n)) 19=physical inp.n:=by
    have sm:Small b (physical inp.n):=r.post.dir.cap.down (by have:=r.post.dir.hi;omega)
    simp [Probe.index,WordBootCursor.write,ParityMachine.put,idx_eq sm]
  obtain ⟨D,q,V',M',l,ev,bill,le,hi,out⟩:=woke.ready (I:=I) (C:=C) r nums hist routes
    nil step tr ix head blk dig input bound pair room free l₃ (size.down (by omega))
  have pos:=l₄.lines (n:=1) rfl size
  have last:=jumpAt (C:=C) (I:=I) (σ:=WordBootCursor.write σ 19 (physical inp.n)) (H:=D)
    (dest:=dest) (size.down (show p+203≤p+204 by omega)) (pos.line 0 (by simp))
  exact ⟨D,_,V',M',l,run.append (go.append (ev.append (.one last))),
    by unfold awakeFee;omega,le,hi,out⟩

#print axioms returnToLoop
end Flow
end WordRAM.Native.Consult.Track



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

variable {V':Store} {M':Nat → Int} {l:Nat}
theorem Dock.returned
    (a:Dock C prog tab u sc x control X p H name S Q V M D₀ L U n top m K)
    (hot:Hot tab u sc (awakenAt x i j) V' M' l K top d B)
    (step:ok.step=some (awakenAt x i j))
    (dest:pc≤n):
    Packet C prog tab sc u pc K (awakenAt x i j) control B (setI X 19 (physical u.n))
      name S (donor B.main d) V' M' (labelAtRow B.main 0) top l n:=by
  let Y:=setI X 19 (physical u.n)
  have r:=a.res.post
  have sm:=r.dir.cap
  have ht:49≤header tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have high:header tab≤directory tab u.n:=by unfold directory;omega
  have eq (z:Nat) (ne:z≠19):Y.ix z=X.ix z:=by simp [Y,setI,ParityMachine.put,ne]
  have same (z:Nat) (hz:Arena.pinned tab (physical u.n) (directory tab u.n) X z):
      Y.ix z=X.ix z:=by
    apply eq;have:=r.narrow;unfold Arena.pinned at hz;omega
  have old:=a.start
  have dim:=r.dir.hi
  have start:Start prog u (pack control Y pc) n:=by
    refine ⟨⟨dest,?_⟩,old.prog,old.rows,old.pairs,old.columns⟩
    intro z
    change Y.ix z≤n
    by_cases h:z=19
    · simp [Y,h,setI,ParityMachine.put];omega
    rw [eq _ h];exact old.moves.2 _
  have atlas:Shelf.Atlas (lower b C (pack control Y pc)) (directory tab u.n) (physical u.n) (grand u):=by
    apply a.atlas.keep
    intro z lo hi
    have e:=Shelf.layout (D₀:=directory tab u.n) a.atlas.okay a.atlas.small
    unfold Shelf.rbuf Shelf.lbuf Shelf.mark at e
    have sz:Small b z:=a.atlas.room.down (by omega)
    unfold Shelf.cells at lo
    change (idx b (Y.ix (idx b z).val)).val=(idx b (X.ix (idx b z).val)).val
    rw [idx_eq sz,eq _ (by omega)]

  obtain ⟨ready,_,_,_,_,act⟩:=r.en.reached.authorized
  have names (k : Nat) (mi : k∈x.line.desk.shelf.axes) :=
    Nat.lt_of_lt_of_le (r.model.lt _ mi) r.small
  have dims:=WordAudit.sizes r.en.legal
  have len : x.line.desk.shelf.axes.length≤physical u.n:=by
    have sz : x.line.desk.shelf.axes.length≤6*grand u:=(ready.state.bounded act).2
    omega
  have bounds:=WordOrbit.Packed.high r.en.legal r.en.reached
  have dir:=WordContactView.directory (Y:=Y) r.dir names bounds.2 len
    (fun i l _=>eq i (by omega))


  refine ⟨⟨r.en.move step,⟨dir.lo,dir.hi,dir.cap,?_,dir.absent,dir.ptr,dir.list⟩,⟨⟨r.model.lt,r.model.inj⟩,r.model.eq,r.model.blank,r.model.own⟩,r.small,
    ⟨(eq _ ?_).trans r.archive.1,(eq _ ?_).trans r.archive.2⟩,?_,
      hot.low,hot.flags.rows,hot.flags.active⟩,
    hot.ready,hot.flags,hot.marks,hot.live,hot.root,Arena.preserve a.buf same rfl,
    start,a.blank,a.fits,?_,atlas,hot.hist,hot.routes⟩
  · intro t mem
    have h:=dir.hdr t mem
    exact ⟨h.base,h.endAt,h.cap,h.block,h.row,h.label,h.limit⟩
  · unfold Seal.slot;omega
  · unfold Seal.slot;omega
  · rw [eq _ (by omega)];exact r.narrow
  · rw [eq _ (by omega)];exact a.space

#print axioms Dock.returned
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

def wakeTicket (u:ParityCode.Input F P) (x y:Sheet F P):= awakeFee u+refreshFee u (x,y)

theorem Dock.discovered
    (a:Dock C prog tab u sc x control X p H name S Q V M D₀ L U n top m K)
    (nil:x.line.desk.meet=none) (hit:x.line.desk.discover=some (i,j))
    (pinned:Roots H x name X n x.line.desk.discover)
    (step:ok.step=some (awakenAt x i j))
    (tracked:Tracked u x D₁)
    (input:WordSize.Axis.Integers sc u W)
    (allow:Allow b tab u W K)
    (room:Bias.Account.Rise.Room b (highWidth u) K (highRows u) (hardMax u)
      (Bias.Account.Rise.priceAt u))
    (free:m+addRows x (awakenAt x i j)≤hardMax u)
    (loc:At p (wakeAt p pc) prog) (dest:pc≤n):
    ∃B q V' M' l,
      Run C I prog (FieldCPU.state C H (pack control X p))
        (.step (FieldCPU.state C B (pack control (setI X 19 (physical u.n)) pc))) q ∧
      q≤wakeTicket u x (awakenAt x i j) ∧ m≤l ∧ l≤m+addRows x (awakenAt x i j) ∧
      Packet C prog tab sc u pc K (awakenAt x i j) control B (setI X 19 (physical u.n))
        name S (donor B.main Q.origin) V' M' (labelAtRow B.main 0) top l n ∧
      Numbers B.main (awakenAt x i j) top:=by
  have le:p+204≤n:=by
    have len:=a.fits
    obtain ⟨fr,back,eq,pos⟩:=loc
    rw [pos] at len
    simp only [List.length_append,wakeLen] at len
    omega
  have sm:=a.res.post.dir.cap
  have sp:=sm.down le
  have f:=Spot.lowered C a.start sm p
  have dim:Probe.index (lower b C (pack control X p)) 1=physical u.n:=
    (f.fixed _ (sp.down (by omega)) (.inl (by decide))).trans a.buf.live.factors.dim
  have next:x.line.next=some (x.line.rising i j):=by rw [Frontline.next,nil];simp [hit]
  obtain ⟨_,act⟩:=tracked
  obtain ⟨_,tr⟩:=ok.edited act next
  obtain ⟨D,q,V',M',l,run,cost,lo,hi,h⟩:=returnToLoop (C:=C) (I:=I)
    a.res a.counter a.history a.routes nil hit pinned step tr dim input allow.primary allow.pair room
    free loc sp
  refine ⟨D,q,V',M',l,?_,cost,lo,hi,a.returned h step dest,h.nums⟩
  rw [←wakeSwap X control C p (physical u.n) (sp.down (by omega))] at run
  exact run

theorem wakePrice {cold e:Nat} (legal:u.Legal) (pay:W≤(u.n+2)^e)
    (lim:Small cold 5000):
    let b:=WordGlobalWidth.bits cold e u.n
    let K:=WordRenewRoom.cap u W
    Allow b tab u W K ∧ Bias.Account.Rise.Room b (highWidth u) K (highRows u) (hardMax u)
      (Bias.Account.Rise.priceAt u):=
  ⟨Allow.physical legal pay lim tab,(Bias.Account.Rise.roomAt legal pay lim).1⟩

#print axioms Dock.discovered
#print axioms wakePrice
end WordAudit.Clock.Agenda.Send
