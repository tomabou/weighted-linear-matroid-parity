import WordGrowReceipt
import WordWakeVisit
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


open Cross (Weak Light)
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

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

namespace Stage

variable {R₀' L₀':Nat}


namespace Warm
open WordBootGate (save)
open Chrono.Tint.Merge (stamp)
def fetchKey (i:Nat) : Expr := .load .gram (lit 8) (lit 21) (lit i)
def keysAt:List Code := [
  .lit .labels 1,.lit .scale (-1),.capture .terms (.reg 19),.compute false .old (.reg .ti),
  .compute false .outer (fetchKey 0),.compute false .seen (fetchKey 1),
  .compute false .hit (fetchKey 2),.compute false .dig (fetchKey 3),
  .compute false .ti (Ingest.inc .dig),.compute false .tj (.reg .ti),.lit .blk 1]
structure Spawn (H G:File b) (N k:Nat) (g:Birth F P):Prop where
  same:G.main=H.main
  aux:G.aux=H.aux
  width:G.env .width=H.env .width
  blocks:G.env .blocks=H.env .blocks
  cfg:Merge.Program G.env N g
  key:atReg G.env .outer (Merge.stamp g)
  prev:atReg G.env .hit g.root
  slot:atReg G.env .old k
  one:atReg G.env .blk 1


structure Inherited (H G:File b) (N k:Nat):Prop where
  same:G.main=H.main
  aux:G.aux=H.aux
  width:G.env .width=H.env .width
  blocks:G.env .blocks=H.env .blocks
  cfg:Const G.env
  len:atReg G.env .terms N
  slot:atReg G.env .old k

theorem firstFour (C:Codec F f) (I:InputROM b f)
    (sl:atReg H.env .ti k) (sm:Small b 66)
    (ix:index σ 19=N) (site:Lines b p keysAt prog):
    ∃G,Run C I prog (atPC σ H p) (.step (atPC σ G (p+4))) 8 ∧ Inherited H G N k:=by
  have sn:Small b (p+11):=site.cap
  have one:Fits b 1:=sm.down (by decide)
  have neg:Fits b (-1):=sm.down (by decide)
  let A:=WordBootGate.save H .labels 1
  let B:=WordBootGate.save A .scale (-1)
  let D:=WordBootGate.save B .terms N
  let E:=WordBootGate.save D .old k
  have base:Const E.env:=⟨ownEnv H .labels one,ownEnv A .scale neg,sm⟩
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels)
    (sn.down (show p+0≤p+11 by omega)) (site.line 0 (by decide)) one
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale)
    (sn.down (show p+1≤p+11 by omega)) (site.line 1 (by decide)) neg
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.terms) (a:=.reg 19)
    (sn.down (show p+2≤p+11 by omega)) (site.line 2 (by decide))
  have eq:labelAt σ (.reg 19)=N:=ix
  have dim:=WordBootGate.captured σ (.reg 19)
  rw [eq] at dim t₂
  have t₃:=compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.old)
    (sn.down (show p+3≤p+11 by omega)) (site.line 3 (by decide))
      (var_read (show atReg D.env .ti k from sl)) sl.fit

  exact ⟨E,.more t₀ (.more t₁ (.more t₂ (.one t₃))),rfl,rfl,rfl,rfl,base,ownEnv B .terms dim,
    ownEnv D .old sl.fit⟩

structure Loaded (H G:File b) (N k:Nat) (g:Birth F P) : Prop extends Inherited H G N k where
  key:atReg G.env .outer (Merge.stamp g)
  gate:atReg G.env .seen (g.desk.s.mouth g.fork)
  prev:atReg G.env .hit g.root
  tip:atReg G.env .dig g.tip

theorem nextFour (C:Codec F f) (I:InputROM b f)
    (c:Cache H.main g) (v:Inherited H G N k) (site:Lines b p keysAt prog):
    ∃L,Run C I prog (atPC σ G (p+4)) (.step (atPC σ L (p+8))) 268 ∧ Loaded H L N k g:=by
  have sn:Small b (p+11):=site.cap
  let E:=G
  have sm:=v.cfg.space
  have base:=v.cfg
  let V:=WordBootGate.save E .outer (Merge.stamp g)
  let W:=WordBootGate.save V .seen (g.desk.s.mouth g.fork)
  let R:=WordBootGate.save W .hit g.root
  let L:=WordBootGate.save R .dig g.tip
  have env (j:Nat) (h:j≤3) {v:Nat} (eq:get H.main .gram 8 21 j=v) (Y:File b)
      (f:Y.main=H.main) (a:Const Y.env):
      Eval Y.main Y.env (fetchKey j) v (17+43+(1+2*j)+1) ∧ Fits b v:=by
    rw [f,←eq]
    exact ⟨.load (a.literal (8:Nat) (by decide)) (a.literal (21:Nat) (by decide)) (a.literal (j:Nat) (by omega)),Subtype.property _⟩
  have cn:Const L.env:=⟨base.one,base.neg,sm⟩
  obtain ⟨q₄,s₄⟩:=env 0 (by decide) c.key E v.same base
  obtain ⟨q₅,s₅⟩:=env 1 (by decide) c.gate V v.same ⟨base.one,base.neg,sm⟩
  obtain ⟨q₆,s₆⟩:=env 2 (by decide) c.prev W v.same ⟨base.one,base.neg,sm⟩
  obtain ⟨q₇,s₇⟩:=env 3 (by decide) c.tip R v.same ⟨base.one,base.neg,sm⟩
  have ht:atReg L.env .dig g.tip:=ownEnv R .dig s₇
  have t₄:=compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.outer)
    (sn.down (show p+4≤p+11 by omega)) (site.line 4 (by decide)) q₄ s₄
  have t₅:=compAt (C:=C) (I:=I) (σ:=σ) (H:=V) (r:=.seen)
    (sn.down (show p+5≤p+11 by omega)) (site.line 5 (by decide)) q₅ s₅
  have t₆:=compAt (C:=C) (I:=I) (σ:=σ) (H:=W) (r:=.hit)
    (sn.down (show p+6≤p+11 by omega)) (site.line 6 (by decide)) q₆ s₆
  have t₇:=compAt (C:=C) (I:=I) (σ:=σ) (H:=R) (r:=.dig)
    (sn.down (show p+7≤p+11 by omega)) (site.line 7 (by decide)) q₇ s₇

  exact ⟨L,.more t₄ (.more t₅ (.more t₆ (.one t₇))),⟨v.same,v.aux,v.width,v.blocks,cn,v.len,v.slot⟩,
    ownEnv E .outer s₄,ownEnv V .seen s₅,ownEnv W .hit s₆,ht⟩

theorem lastThree (C:Codec F f) (I:InputROM b f)
    (bud:g.bud=g.tip+1) (armed:g.desk.s.before g.fork=some g.root)
    (fit:Small b g.bud) (v:Loaded H B N k g) (site:Lines b p keysAt prog):
    ∃G,Run C I prog (atPC σ B (p+8)) (.step (atPC σ G (p+11))) 9 ∧ Spawn H G N k g:=by
  have sn:Small b (p+11):=site.cap
  have cn:=v.cfg
  have ht:=v.tip
  have one:=cn.one.fit
  let L:=B
  let U:=WordBootGate.save L .ti g.bud
  let Z:=WordBootGate.save U .tj g.bud
  let G:=WordBootGate.save Z .blk 1
  have q₈:Eval L.main L.env (Ingest.inc .dig) g.bud 3:=by
    rw [bud];exact Ingest.Const.incAt cn _ ht (bud ▸ fit)
  have hb:atReg U.env .ti g.bud:=ownEnv L .ti (nat_fits fit)
  have t₈:=compAt (C:=C) (I:=I) (σ:=σ) (H:=L) (r:=.ti)
    (sn.down (show p+8≤p+11 by omega)) (site.line 8 (by decide)) q₈ (nat_fits fit)
  have t₉:=compAt (C:=C) (I:=I) (σ:=σ) (H:=U) (r:=.tj)
    (sn.down (show p+9≤p+11 by omega)) (site.line 9 (by decide)) (var_read hb) hb.fit
  have t₁₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=Z) (dst:=.blk)
    (sn.down (show p+10≤p+11 by omega)) (site.line 10 (by decide)) one
  have aa:atReg G.env .blk (bit (Chamber.armed g)):=by
    rw [Chamber.armed,armed];exact ownEnv Z .blk one

  exact ⟨G,.more t₈ (.more t₉ (.one t₁₀)),v.same,v.aux,v.width,v.blocks,
    ⟨⟨cn.one,cn.neg,cn.space⟩,v.len,hb,ownEnv U .tj hb.fit,ht,aa,fun _=>v.gate⟩,
    v.key,v.prev,v.slot,ownEnv Z .blk one⟩

theorem keys (C:Codec F f) (I:InputROM b f)
    (c:Cache H.main g) (sl:atReg H.env .ti k) (sm:Small b 66)
    (bud:g.bud=g.tip+1) (armed:g.desk.s.before g.fork=some g.root)
    (fit:Small b g.bud) (ix:index σ 19=N) (site:Lines b p keysAt prog):
    ∃G,Run C I prog (atPC σ H p) (.step (atPC σ G (p+11))) 285 ∧ Spawn H G N k g:=by

  obtain ⟨A,r₀,w⟩:=firstFour C I sl sm ix site
  obtain ⟨B,r₁,v⟩:=nextFour (σ:=σ) C I c w site
  obtain ⟨G,r₂,a⟩:=lastThree (σ:=σ) C I bud armed fit v site
  exact ⟨G,(r₀.append r₁).append r₂,a⟩
#print axioms keys
end Warm
end Stage
end Fuse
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


open Cross (Weak Light)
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

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

namespace Stage

variable {R₀' L₀':Nat}


namespace Warm
open WordOrbit.Stamp (Patch)
variable {rd:Ready sc inp s}
def sealAt:List Code:=[
  .execute false Merge.mount,.compute false .ti (.reg .old),
  .execute false Chrono.Record.cmd,.compute false .hit (.load .gram (lit 13) .zero (lit 5)),.lit .dig 0]
def sealCost (N a:Nat):=Merge.fee N a+1+3+(4+N*110+1)+42+1

structure Minted (h o:Mem b) (N:Nat) (s:Sheet F P):Prop where
  flags:Flags o N s.line.desk
  marks:Marker.Stored o s.line
  present:Present o N (axes s)
  routes:Chrono.Record.Data o N s
  other:∀a,a≠.gram→ o a=h a
  keep:∀p,Small b p→p≠8→p≠15→∀j z,get o .gram p j z=get h .gram p j z

theorem minted (a:Merge.Tagged Y Y₀ N s) (f:Chrono.Frame Y₀ Y₁ 15 k)
    (sm:Small b 66) (q:Chrono.Record.Data Y₁ N s):
    Minted Y Y₁ N s:=by
  have ss:Small b 8:=sm.down (by decide)
  have e (p:Nat) (hp:p≤19) :=f.gr 8 ss p (sm.down (by omega)) (.inl (by decide))
  have live:Relay.Live Y₁ N s.line.desk.s:=by
    refine ⟨fun i mi=>?_,?_,a.flags.active.room⟩
    · rw [e _ (by decide)];exact a.flags.active.toTable i mi
    intro i mi;unfold Relay.parent Relay.key;rw [e _ (by decide)];exact a.flags.active.valid i mi
  have gate:Entry.Wired Y₁ s.line.desk.s:=by
    intro i mi;unfold Entry.view;rw [e _ (by decide)];exact a.flags.gate i mi
  refine ⟨⟨fun i m=>(e _ (by decide) _).trans (a.flags.rows i m),live,gate,
    liftRole a.flags.role (fun p _ _=>e p (by omega))⟩,
    fun i mi=>(e _ (by decide) _).trans (a.marker i mi),
    fun i mi=>(e _ (by decide) _).trans (a.present i mi),q,
    fun _ ne=>(f.other _ ne).trans (a.other _ ne),?_⟩
  intro p sp n t j z
  refine Eq.trans ?_ (a.keep _ sp n j z)
  have sj:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
  have h:=f.gr p sp _ sj (.inl t) z
  unfold get at h
  rw [show WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j from Fin.ext (idx_eq sj)] at h
  exact h

theorem invoice (C:Codec F f) (I:InputROM b f)
    (en:Enabled T sc inp s) (en':Enabled T sc inp (target s i j))
    (arcF:arc s.line i j=.fuse) (stem:s.line.desk.s.before (cell s.line i j)=some r)
    (step:Debit rd D₁ (target s i j) E₅ .edit) (patch:Patch s.book (target s i j).book none (some (event s.line i j r)))
    (pre:SealAfter J H (physical inp.n) s i j top R₀' L₀')
    (proof:Proof H.main (physical inp.n) s i j r)
    (routes:Chrono.Record.Data H.main (physical inp.n) s)
    (head:get H.main .gram 13 0 5=m)
    (reg:Spawn H G (physical inp.n) (Chrono.slot s.book none) (event s.line i j r))
    (site:Lines b p sealAt prog):
    ∃B t,Run C I prog (atPC σ G p) (.step (atPC σ B (p+5))) t ∧
      t≤sealCost (physical inp.n) (target s i j).book.cs.length ∧
      Receipt H B (target s i j) (physical inp.n) m:=by
  have sn:Small b (p+5):=site.cap
  let y:=target s i j
  let g:=event s.line i j r
  let k:=Chrono.slot s.book none
  have mk:k∈y.book.cs:=patch.new
  have notOld:k∉s.book.cs:=by
    intro h;exact (Nat.lt_irrefl _ (Desk.spareGt h))
  have same:y.line.desk=Merge.page g:=by
    change (s.line.joining i j).desk=_
    rw [hosted arcF];rfl
  have cfg:=reg.cfg
  have c:=cfg.toConst
  have flags:Flags H.main (physical inp.n) g.desk:=
    ⟨proof.forest.rows,pre.live,proof.gate,proof.role⟩
  obtain ⟨o,⟨q,e,fee⟩,a⟩:=Merge.mounted reg.cfg stem reg.key reg.prev reg.slot
    en.reached.authorized.1.state.mounted.st.armed.ready.live (s.line.desk.fresh (cell s.line i j))
    flags proof.forest step.after same (WordOrbit.Packed.high en'.legal en'.reached).2 mk
    (patch.born _ rfl).1 pre.index pre.present pre.placed
  rw [←reg.same] at e
  let P₀:File b:={G with main:=o}
  let P₁:=WordBootGate.save P₀ .ti k
  have c₁:Const P₁.env:=⟨c.one,c.neg,c.space⟩
  have ck:atReg P₁.env .ti k:=ownEnv P₀ .ti reg.slot.fit
  have ro:Chrono.Record.Data o (physical inp.n) s:=
    fun _ mi _ l=>(a.keep 15 (c.space.down (by decide)) (by decide) _ _).trans (routes _ mi _ l)
  obtain ⟨z,exec,fr,v⟩:=Chrono.Record.edited step ro a.idx mk notOld
    (a.flags.role.route step.after mk) c₁ cfg.len ck
  have w:=minted a fr c.space v
  let P₂:File b:={P₁ with main:=z}
  have c₂:Const P₂.env:=c₁
  have eq:get z .gram 13 0 5=m:=(w.keep 13 (c.space.down (by decide)) (by decide) (by decide) _ _).trans head
  have layer:Eval P₂.main P₂.env (.load .gram (lit 13) .zero (lit 5)) m 40:=by
    rw [←eq];exact .load (c₂.literal _ (by decide)) .zero (c₂.literal _ (by decide))
  have fit:Fits b m:=by rw [←eq];exact Subtype.property _
  let P₃:=WordBootGate.save P₂ .hit m
  let B:=WordBootGate.save P₃ .dig 0
  have t₀:=Salary.Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=G)
    (sn.down (show p+0≤p+5 by omega)) (site.line 0 (by decide)) e
  have t₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=P₀) (r:=.ti)
    (sn.down (show p+1≤p+5 by omega)) (site.line 1 (by decide)) (var_read reg.slot) reg.slot.fit
  have t₂:=Salary.Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=P₁)
    (sn.down (show p+2≤p+5 by omega)) (site.line 2 (by decide)) exec
  have t₃:=compAt (C:=C) (I:=I) (σ:=σ) (H:=P₂) (r:=.hit)
    (sn.down (show p+3≤p+5 by omega)) (site.line 3 (by decide)) layer fit
  have t₄:=litAt (C:=C) (I:=I) (σ:=σ) (H:=P₃) (dst:=.dig)
    (sn.down (show p+4≤p+5 by omega)) (site.line 4 (by decide)) fits_zero
  exact ⟨B,_,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.one t₄)))),by unfold sealCost;omega,
    w.flags,w.marks,w.present,w.routes,⟨c₂.one,c₂.neg,c.space⟩,ownEnv P₃ .dig fits_zero,
    ownEnv P₂ .hit fit,reg.one,reg.blocks,reg.width,reg.aux,w.other,w.keep⟩
#print axioms invoice
end Warm
end Stage
end Fuse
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


open Cross (Weak Light)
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

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

namespace Stage

variable {R₀' L₀':Nat}


namespace Warm
open Bias.Pay.Cycle (Rooted donor labelAtRow addRows refreshFee)
open Grow (digits)
open WordOrbit
open Bias.Account.Rise (Anchors rollAt rollLength)
open FieldCPU.ContactSeed
variable {W:Nat} {rd:Ready sc inp s}

theorem Receipt.price (a:Receipt H B (target s i j) N m)
    (hist:Grow.History H sc inp s V M m d):
    Grow.History B sc inp s V M m d:=by
  have sm:=a.cfg.space
  have h:=a.keep 13 (sm.down (by decide)) (by decide) (by decide)
  have q:=a.keep 28 (sm.down (by decide)) (by decide) (by decide)
  have r:=hist.photo
  have u:=hist.ledger
  refine ⟨?_,hist.focus,⟨?_,?_⟩,⟨⟨?_,?_,?_,?_⟩,?_⟩,(h _ _).trans hist.head⟩
  · obtain ⟨z,u,base,t,c,a,k,b,p,w⟩:=hist.prior
    exact ⟨z,u,base,t,c,a,k,b,p,(h _ _).trans w.anchor,(h _ _).trans w.focus,
      fun i mi s=>(h _ _).trans (w.price i mi s),fun i mi s y=>(h _ _).trans (w.paired i mi s y),
      fun i mi y=>(h _ _).trans (w.tip i mi y)⟩
  · intro i a z;unfold Bias.Account.Seen;rw [h,h];exact u.send _ a z
  · intro k mk;unfold Bias.Account.Seen;rw [h];exact u.price _ mk
  · exact fun i m=>(q _ _).trans (r.plus _ m)
  · exact fun i m=>(q _ _).trans (r.idle _ m)
  · exact fun i m=>(q _ _).trans (r.mark _ m)
  · exact fun i m j a e=>(q _ _).trans (r.prev _ m j a e)
  exact fun i m=>(q _ _).trans (r.present _ m)
theorem Receipt.table (a:Receipt H B (target s i j) N m)
    (v:TripleTable H V M m R w K):TripleTable B V M m R w K:=by
  refine ⟨?_,?_,?_,?_,v.norm,v.size⟩
  · unfold atReg;rw [a.blocks];exact v.br
  · unfold atReg;rw [a.width];exact v.bw
  · rw [a.aux];exact v.aux
  intro l lt
  unfold get;rw [a.other _ (by decide)];exact v.main l lt

theorem Receipt.hot (a:Receipt H B (target s i j) (physical inp.n) m)
    (en:Enabled T sc inp s)
    (v:Stable T sc J H inp s i j top V M m K d L₀ R₀)
    (step:rd.step=some (target s i j))
    (tr:Debit rd D₁ (target s i j) E₅ .edit)
    (ix:Probe.index σ 19=physical inp.n)
    (input:WordSize.Axis.Integers sc inp W)
    (bound:3*WordSize.maxPrice inp W≤K)
    (pair:Linear.RoomFor b 2 1 K (highWidth inp) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth inp) K (highRows inp) (2000*grand inp+10)
      (Bias.Account.Rise.priceAt inp))
    (free:m+addRows s (target s i j)≤2000*grand inp+10)
    (loc:FieldCPU.Repair.Reseat.At p (rollAt p) prog) (size:Small b (p+189)):
    ∃D q V' M' l,Run C I prog (atPC σ B p) (.step (atPC σ D (p+189))) q ∧
      q≤refreshFee inp (s,target s i j) ∧ m≤l ∧ l≤m+addRows s (target s i j) ∧
      Hot T inp sc (target s i j) V' M' l K (top+2) d D:=by
  have sm:=a.cfg.space
  have gr:=a.keep 13 (sm.down (by decide)) (by decide) (by decide)
  have root:=v.initial.carry (D:=B) (fun _ _ _=>gr _ _)
  have archive:=a.price v.hist
  have ⟨keys₀,mask₀,nums,hist⟩:=a.pull v.files.signed
  have birth:atReg B.env .blk (Stamp.added s .edit).toNat:=by rw [v.create];exact a.blk
  obtain ⟨front,tail,e,rfl⟩:=loc
  obtain ⟨D,q,V',M',l,run,cost,low,high,rf,_,rt,standing,weak,flags,_,mark,_,k⟩:=
    root.refresh (C:=C) (I:=I) front tail (size.down (by omega))
      en input bound tr step ix archive.ledger v.focus archive.photo ((gr _ _).trans v.mark) a.prs a.marks
      a.flags keys₀ mask₀ a.cfg a.dig a.hit birth (a.table v.files.registers) pair room free
  rw [←e,List.append_assoc] at run
  have b₂:=k.other 2 (sm.down (by decide)) (by decide)
  have b₃:=k.other 15 (sm.down (by decide)) (by decide)
  refine ⟨_,_,_,_,l,run,cost,low,high,rt,rf,standing,weak,flags,mark,
    ⟨(k.fixed 6 (sm.down (by decide))).trans nums.topAt,(k.fixed 7 (sm.down (by decide))).trans nums.basis,
      (k.fixed 8 (sm.down (by decide))).trans nums.reals⟩,?_,?_⟩
  · exact ⟨fun _ m=>(b₂ _ _).trans (hist.left _ m),fun _ m=>(b₂ _ _).trans (hist.right _ m),hist.bound⟩
  exact fun _ m _ n=>(b₃ _ _).trans (a.routes _ m _ n)
#print axioms Receipt.hot
end Warm
end Stage
end Fuse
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


open Cross (Weak Light)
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

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

namespace Stage

variable {R₀' L₀':Nat}


namespace Warm
open Bias.Pay.Cycle (Rooted donor labelAtRow addRows refreshFee)
open Bias.Account.Rise (Anchors rollAt rollLength)
open FieldCPU.Repair.Reseat (At)
open WordOrbit
variable {W dest:Nat} {rd:Ready sc inp s} {e:Exits} {out:Nat} {extra:List Code}

def afterAt (p dest:Nat):List Code:=keysAt++(sealAt++(rollAt (p+16)++[.ordinary (.jump dest)]))
theorem afterLen (p dest:Nat):(afterAt p dest).length=206:=by
  rw [afterAt,List.length_append,List.length_append,List.length_append,rollLength];rfl

theorem seat (image:prog=Joint.code a front (afterAt (finishAt a front.length) dest++rest)
      extra back ex e exit out resume) (sm:Small b n) (fits:prog.length≤n):
    At (finishAt a front.length) (afterAt (finishAt a front.length) dest) prog ∧
      finishAt a front.length+206≤n:=by
  have region:Layout.Region prog (finishAt a front.length) (afterAt (finishAt a front.length) dest++rest):=by
    subst prog
    exact (Joint.place a front _ extra back ex e exit out resume sm fits).landing
  have at₀:Layout.Region prog (finishAt a front.length) (afterAt (finishAt a front.length) dest):=
    (region.part (q:=finishAt a front.length+206) (by rw [afterLen])).1
  have q:=at₀.high fits
  rw [afterLen] at q
  obtain ⟨f,t,l,g⟩:=at₀
  exact ⟨⟨f,t,g,l.trans (List.append_assoc _ _ _)⟩,q⟩

theorem landing (C:Codec F f) (I:InputROM b f)
    (en:Enabled T sc inp s) (en':Enabled T sc inp (target s i j))
    (meet:s.line.desk.meet=some (i,j))
    (arcF:arc s.line i j=.fuse) (stem:s.line.desk.s.before (cell s.line i j)=some r)
    (step:rd.step=some (target s i j))
    (tr:Debit rd D₁ (target s i j) E₅ .edit)
    (proof:Proof H.main (physical inp.n) s i j r)
    (v:Stable T sc J H inp s i j top V M m K d L₀ R₀)
    (ix:Probe.index σ 19=physical inp.n)
    (input:WordSize.Axis.Integers sc inp W)
    (bound:3*WordSize.maxPrice inp W≤K)
    (pair:Linear.RoomFor b 2 1 K (highWidth inp) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth inp) K (highRows inp) (2000*grand inp+10)
      (Bias.Account.Rise.priceAt inp))
    (free:m+addRows s (target s i j)≤2000*grand inp+10)
    (loc:At p (afterAt p dest) prog) (size:Small b (p+206)):
    ∃D q V' M' l,Run C I prog (atPC σ H p) (.step (atPC σ D (p+205))) q ∧
      265+q+1≤extraFuse (physical inp.n)+refreshFee inp (s,target s i j) ∧
      m≤l ∧ l≤m+addRows s (target s i j) ∧
      Hot T inp sc (target s i j) V' M' l K (top+2) d D ∧
      prog.getD (p+205) (.ordinary .abort)=.ordinary (.jump dest):=by
  unfold afterAt at loc
  obtain ⟨l₁,loc⟩:=loc.split (n:=11) rfl
  obtain ⟨l₂,loc⟩:=loc.split (n:=5) rfl
  obtain ⟨l₃,l₄⟩:=loc.split (n:=189) (rollLength _)
  have patch:=targetPatch meet arcF stem
  have fit:Small b (physical inp.n):=by
    rw [←ix];exact (σ.ix (WordRAM.idx b 19)).isLt
  obtain ⟨G,r₀,w⟩:=keys C I proof.cache v.files.signed.slot (size.down (by omega)) rfl stem
    (fit.down (Nat.le_of_lt (patch.bounds en'.legal en'.reached).2.2.2.2)) ix
      (l₁.lines (n:=11) rfl (size.down (by omega)))
  obtain ⟨B,t,r₁,fe,u⟩:=invoice (σ:=σ) C I en en' arcF stem tr patch v.files.signed proof
    v.files.routes v.hist.head w (l₂.lines (n:=5) rfl (size.down (by omega)))
  obtain ⟨D,q,V',M',l,r₂,bill,lo,hi,hot⟩:=u.hot (C:=C) (I:=I) en v step tr ix input bound pair room free l₃
    (size.down (by omega))
  have final:=l₄.lines (n:=1) rfl size
  have bound₀:=cap _ _ (sizeOfBook en')
  exact ⟨D,_,V',M',l,(r₀.append r₁).append r₂,by unfold sealCost at fe;omega,
    lo,hi,hot,final.line 0 (by simp)⟩
#print axioms landing
end Warm
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
