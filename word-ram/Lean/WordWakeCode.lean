import WordSpotLast
import WordGiftWatermark
import WordBasisLaunch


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

def riseWrite:=putAt 4 (.reg .blocks) (.reg .old)

theorem relayWake (g:Flags Y N s.line.desk) (c:Const ρ)
    (blk:atReg ρ .blocks (s.line.desk.s.g.block i+1:Nat))
    (arg:atReg ρ .old l):
    ∃Y₀,Exec Y ρ riseWrite Y₀ 29 ∧ Chrono.Frame Y Y₀ 8 4 ∧
      Relay.Live Y₀ N (s.line.desk.s.wake (s.line.pool i) l i):=by
  let A:=s.line.desk
  have room (j:Nat) (hj:(A.s.wake (s.line.pool i) l i).g.role j=.plus):
      Small b (A.s.g.block j+1):=by
    by_cases e:A.s.g.block j=A.s.g.block i
    · rw [e];exact blk.small
    exact g.active.room _ (by simp only [Book.wake,ite_eq_right e] at hj;exact hj)
  obtain ⟨tab,upd⟩:=Relay.Table.write (k:=A.s.g.block i+1) g.active.toTable
    (c.space.down (by decide)) arg.small
  refine ⟨Relay.putKey Y (A.s.g.block i+1) l,
    .store (c.literal 8 (by decide)) (c.literal 4 (by decide)) (var_read blk) (var_read arg),
    Chrono.Frame.id.put _ _,tab,?_,room⟩
  intro j hj
  have p:=WordOrbit.Parent.wake (r:=l) (i:=i) g.active.valid (s.line.pool i) j hj
  refine (upd _ (room _ hj)).trans (Eq.trans ?_ p)
  change (if A.s.g.block j+1=A.s.g.block i+1 then l else Relay.key Y (A.s.g.block j+1))=
    WordOrbit.Parent.set (Relay.parent Y) (A.s.g.block i) l (A.s.g.block j)
  by_cases h:A.s.g.block j=A.s.g.block i <;> simp [WordOrbit.Parent.set,Relay.parent,h]

def wakeCmd := Cmd.both Entry.setCmd (turn true).op

theorem wakePost (g : Flags Y N s.line.desk) (c : Const ρ)
    (len : atReg ρ .terms N) (blk : atReg ρ .blocks (s.line.desk.s.g.block i+1:Nat))
    (arg : atReg ρ .ti i) (dup : atReg ρ .tj (head s.line i))
    (re:Enabled T sc inp s) (mi:i∈s.line.desk.shelf.axes) (idle:s.line.desk.s.g.role i=.idle)
    (l:Nat)
    (fr : Chrono.Frame Y Y₀ 8 4) (m : Relay.Live Y₀ N (s.line.desk.s.wake (s.line.pool i) l i)) :
    ∃Y₁ Y₂ t,Exec Y₀ ρ wakeCmd Y₂ t ∧ t≤63+N*(turn true).rate ∧
      Chrono.Frame Y₀ Y₁ 8 19 ∧ UpTo Y₁ Y₂ N ∧ Flags Y₂ N (s.line.rising l i).desk:=by
  obtain ⟨o,set,r,w⟩:=Entry.put (h:=Y₀) c blk arg
  have a (p : Nat) (hp : p<19) (ne : p≠4) (j : Nat) :
      get o .gram 8 p j=get Y .gram 8 p j:=
    (r.gr 8 (c.space.down (by decide)) _ (c.space.down (by omega)) (by omega) j).trans
      (fr.gr 8 (c.space.down (by decide)) _ (c.space.down (by omega)) (by omega) j)
  have data:=liftRole (Y₀:=o) g.role (fun p lp up=>a p (by omega) (by omega))
  have rows : tracks o 0 N (number s.line.desk):=fun j mj=>(a 0 (by decide) (by decide) j).trans (g.rows _ mj)
  obtain ⟨f,v,e⟩:=data
  obtain ⟨z,⟨d,op,fee⟩,fresh,roles⟩:=Tint.change c len (turning c len blk rows arg dup v true)
  have ke (p : Nat) (hp : p≤19) (ne : p<15 ∨ p>17) (j : Nat) :
      get z .gram 8 p j=get o .gram 8 p j:=
    fresh.gr 8 (c.space.down (by decide)) _ (c.space.down (by omega)) j (by omega)
  have ph (j : Nat) : get z .gram 8 4 j=get Y₀ .gram 8 4 j:=
    (ke 4 (by decide) (by decide) j).trans (r.gr _ (c.space.down (by decide)) _
      (c.space.down (by decide)) (by decide) j)
  have gate : Entry.Wired Y₀ s.line.desk.s:=by
    intro j sj
    unfold Entry.view
    rw [fr.gr 8 (c.space.down (by decide)) 19 (c.space.down (by decide)) (by decide)]
    exact g.gate j sj
  refine ⟨o,z,_,.both set op,by omega,r,fresh,fun j mj=>(ke 0 (by decide) (by decide) j).trans
    (rows _ mj),⟨?_,?_,m.room⟩,?_,_,roles,?_⟩
  · intro j sj;rw [ph];exact m.toTable j sj
  · intro j sj;unfold Relay.parent Relay.key;rw [ph];exact m.valid j sj
  · intro j sj
    unfold Entry.view;rw [ke 19 (by decide) (by decide)]
    exact (w _ (m.room _ sj)).trans (Entry.wake (r:=l) (i:=i) gate (s.line.pool i) _ sj)
  intro j mj
  change j∈s.line.desk.shelf.axes at mj
  rw [WordOrbit.Stamp.Color.wake re.reached mi idle mj]
  simp [Tint.replace,Tint.same,number,mj,e _ mj,Tint.eligible]



#print axioms relayWake
#print axioms wakePost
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

open WordBootGate (save)
open Consult.Cross (Weak)
open WordAudit.Clock.Agenda.Send (Remaining)
variable {D₀:Nat→Nat} {U₀ L₀:Nat→Nat}
def crown:Expr:=.test (fetch8 18 (.reg .blocks)) (.reg .ti)
  (.add (fetch8 18 (.reg .blocks)) (.reg .scale))

theorem markCrown (data:Marker.Stored Y s.line) (c:Const ρ) (mi:i∈s.line.desk.shelf.axes)
    (key:atReg ρ .blocks (s.line.desk.s.g.block i+1:Nat)) (self:atReg ρ .ti i):
    Reads Y ρ crown (head s.line i) ∧ Small b (head s.line i):=by
  have h:=fetch8Read (Y:=Y) c (.reg key) (k:=18) (by decide)
  have e:=data _ mi
  unfold head crown
  rw [e] at h
  cases y:s.line.mark (s.line.desk.s.g.block i) with
  | none=>
    rw [y] at h
    exact ⟨h.yes (.reg self),self.small⟩
  | some k=>
    rw [y] at h e
    change get Y .gram 8 18 (s.line.desk.s.g.block i+1)=((k+1:Nat):Int) at e
    have sm:Fits b ↑(k+1:Nat):=by rw [←e];exact Subtype.property _
    change Reads Y ρ _ (k+1:Nat) at h
    have tt:Fits b ((k+1:Nat)+(-1:Int)):=by unfold Fits at *;omega
    have z:=h.added (.reg c.neg) tt
    rw [show ((k+1:Nat)+(-1:Int))=(k:Int) by omega] at z
    exact ⟨h.no (by omega) z,by simp only [Option.getD_some];unfold Fits at sm;unfold Small;omega⟩

def risePrepare:List Code:=[
  .lit .labels 1,.lit .scale (-1),.capture .terms (.reg 1),
  .compute false .old (fetch8 12 (.reg .ti)),.compute false .ti (fetch8 12 (.reg .tj)),
  .compute false .blk (.reg .blocks),.compute false .blocks (moreE .outer),.compute false .tj crown]

structure Ignited (H J:File b) (s:Sheet F P) (N i j:Nat):Prop where
  main:J.main=H.main
  aux:J.aux=H.aux
  width:J.env .width=H.env .width
  keep:J.env .blk=H.env .blocks
  const:Const J.env
  len:atReg J.env .terms N
  fromL:atReg J.env .old i
  toR:atReg J.env .ti j
  blk:atReg J.env .blocks (s.line.desk.s.g.block j+1:Nat)
  tip:atReg J.env .tj (head s.line j)

theorem ignite (r:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ U₀)
    (hit:s.line.desk.discover=some (i,j))
    (pinned:Roots H s name X n s.line.desk.discover)
    (site:Lines b p risePrepare prog)
    (size:Probe.index σ 1=physical inp.n) (room:Small b 66):
    ∃G t,Run C I prog (atPC σ H p) (.step (atPC σ G (p+8))) t ∧ t≤400 ∧
      Ignited H G s (physical inp.n) i j:=by
  let A:=WordBootGate.save H .labels 1
  let B:=WordBootGate.save A .scale (-1)
  let D:=WordBootGate.save B .terms (physical inp.n)
  let E:=WordBootGate.save D .old i
  let J:=WordBootGate.save E .ti j
  let R:=WordBootGate.save J .blk (J.env .blocks).val
  let W:=WordBootGate.save R .blocks (s.line.desk.s.g.block j+1:Nat)
  have a:Fits b 1:=room.down (show (1:Int).natAbs≤66 by decide)
  have d:Fits b (-1):=room.down (show (-1:Int).natAbs≤66 by decide)
  have cap:Small b (p+8):=site.cap
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels)
    (cap.down (show p≤p+8 by omega)) (site.line 0 (by decide)) a
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale)
    (cap.down (show p+1≤p+8 by omega)) (site.line 1 (by decide)) d
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.terms) (a:=.reg 1)
    (cap.down (show p+2≤p+8 by omega)) (site.line 2 (by decide))
  have s₂:labelAt σ (.reg 1)=physical inp.n:=size
  rw [s₂] at t₂
  have c:Const D.env:=⟨ownEnv H .labels a,ownEnv A .scale d,room⟩
  have v:=r.post.en.reached.authorized.1.state.mounted.st.armed.ready.live
  obtain ⟨_,hp,hq,he,hf⟩:=v.discovered hit
  have entry:Desk.Discovery s.line.desk i j:=⟨hp,hq,hf,he⟩
  have mj:=entry.real v
  obtain ⟨_,w,_,u₁,u₂⟩:=pinned i j hit
  have ai:=(r.decoded i (v.live hp)).inv
  have aj:=(r.decoded j mj).inv
  have fi:Fits b i:=by rw [←ai];exact Subtype.property _
  have fj:Fits b j:=by rw [←aj];exact Subtype.property _
  have readI:Eval D.main D.env (fetch8 12 (.reg .ti)) i 44:=by
    rw [←ai]
    exact .load (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read (show atReg D.env .ti (name i) from u₁))
  have readJ:Eval E.main E.env (fetch8 12 (.reg .tj)) j 44:=by
    rw [←aj];have c':Const E.env:=⟨c.one,c.neg,room⟩
    exact .load (c'.literal _ (by decide)) (c'.literal _ (by decide)) (var_read (show atReg E.env .tj (name j) from u₂))
  have t₃:=compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.old)
    (cap.down (show p+3≤p+8 by omega)) (site.line 3 (by decide)) readI fi
  have t₄:=compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.ti)
    (cap.down (show p+4≤p+8 by omega)) (site.line 4 (by decide)) readJ fj
  have t₅:=compAt (C:=C) (I:=I) (σ:=σ) (H:=J) (r:=.blk)
    (cap.down (show p+5≤p+8 by omega)) (site.line 5 (by decide))
    (var_read (show atReg J.env .blocks (J.env .blocks).val from rfl)) (J.env .blocks).property
  have hj:=(WordOrbit.Packed.high r.post.en.legal r.post.en.reached).2 j mj
  have hb:=r.flags.rows j hj
  rw [number,ite_eq_left mj] at hb
  have bm:Fits b (s.line.desk.s.g.block j+1:Nat):=by rw [←hb];exact Subtype.property _
  obtain ⟨e₁,b₁,g₁⟩:=shifted (Y:=R.main) (show Const R.env from ⟨c.one,c.neg,room⟩)
    (show atReg R.env .outer (s.line.desk.s.g.block j) from w) (show Small b _ from bm)
  have t₆:=compAt (C:=C) (I:=I) (σ:=σ) (H:=R) (r:=.blocks)
    (cap.down (show p+6≤p+8 by omega)) (site.line 6 (by decide)) b₁ bm
  have sj:atReg W.env .ti j:=ownEnv E .ti fj
  have sca:atReg W.env .blocks (s.line.desk.s.g.block j+1:Nat):=ownEnv R .blocks bm
  obtain ⟨⟨e₂,b₂,g₂⟩,small⟩:=markCrown (Y:=W.main) r.mark (show Const W.env from ⟨c.one,c.neg,room⟩) mj sca sj
  have t₇:=compAt (C:=C) (I:=I) (σ:=σ) (H:=W) (r:=.tj)
    (cap.down (show p+7≤p+8 by omega)) (site.line 7 (by decide)) b₂ (nat_fits small)
  have n₀:Small b (physical inp.n):=r.post.dir.cap.down (by have:=r.post.dir.hi;omega)
  have k₀:R.env .blk=H.env .blocks:=by
    apply Subtype.ext
    exact ownEnv J .blk (J.env .blocks).property
  have l₁:=g₁.trans (show Tint.load (moreE .outer)≤5 by decide)
  have l₂:=g₂.trans (show Tint.load crown≤200 by decide)
  exact ⟨_,_,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄ (.more t₅ (.more t₆ (.one t₇))))))),
    by omega,rfl,rfl,rfl,k₀,⟨c.one,c.neg,room⟩,ownEnv B .terms (nat_fits n₀),
      ownEnv D .old fi,sj,sca,ownEnv W .tj (nat_fits small)⟩

#print axioms ignite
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
variable {D₀:Nat→Nat} {U₀ L₀:Nat→Nat}

structure Woke (H G:File b) (N:Nat) (s:Sheet F P) (i j:Nat):Prop where
  aux:G.aux=H.aux
  other:∀a,a≠.gram→G.main a=H.main a
  width:G.env .width=H.env .width
  blocks:G.env .blocks=H.env .blocks
  constants:Const G.env
  len:atReg G.env .terms N
  flags:Flags G.main N (s.line.rising i j).desk
  mask:∀p,Small b p→∀q,Small b q→p≠8 ∨ (q≠4 ∧ q≠19 ∧ (q<15 ∨ 17<q))→∀z,
    get G.main .gram p q z=get H.main .gram p q z

def riseApply:List Code:=[
  .execute false (.both riseWrite wakeCmd),
  .compute false .blocks (.reg .blk)]
def wakeCode:=risePrepare++riseApply
def wakeFee (N:Nat):=500+N*(turn true).rate

theorem awake (r:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ U₀)
    (hit:s.line.desk.discover=some (i,j)) (pre:Ignited H J s (physical inp.n) i j)
    (site:Lines b p riseApply prog):
    ∃G t,Run C I prog (atPC σ J p) (.step (atPC σ G (p+2))) t ∧
      t≤100+physical inp.n*(turn true).rate ∧ Woke H G (physical inp.n) s i j:=by
  have v:=r.post.en.reached.authorized.1.state.mounted.st.armed.ready.live
  obtain ⟨_,hp,hq,he,hf⟩:=v.discovered hit
  have entry:Desk.Discovery s.line.desk i j:=⟨hp,hq,hf,he⟩
  have mj:=entry.real v
  have c:=pre.const
  have roles:Flags J.main (physical inp.n) s.line.desk:=pre.main.symm ▸ r.flags
  obtain ⟨M₀,e,f,a⟩:=relayWake roles c pre.blk pre.fromL
  obtain ⟨M₁,M₂,t,op,le,g,k,done⟩:=wakePost roles c pre.len pre.blk pre.toR pre.tip
    r.post.en mj hq i f a
  have space:Small b (p+2):=site.cap
  have t₀:=Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=J) (l:=false) (c:=.both riseWrite wakeCmd)
    (space.down (show p≤p+2 by omega)) (site.line 0 (by decide)) (.both e op)
  let L:=J.save false M₂
  have hold:atReg L.env .blk (H.env .blocks).val:=congrArg Subtype.val pre.keep
  have t₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=L) (r:=.blocks)
    (space.down (show p+1≤p+2 by omega)) (site.line 1 (by decide)) (var_read hold) (H.env .blocks).property
  refine ⟨_,_,.more t₀ (.one t₁),by omega,pre.aux,?_,pre.width,
    Subtype.ext (ownEnv L .blocks (H.env .blocks).property),⟨c.one,c.neg,c.space⟩,pre.len,done,?_⟩
  · intro a₀ ne
    exact (k.other a₀ ne).trans ((g.other a₀ ne).trans ((f.other a₀ ne).trans
      (congrFun pre.main a₀)))
  intro p' sp q' sq ne z
  change get M₂ .gram p' q' z=_
  rw [k.gr p' sp q' sq z (by omega),g.gr _ sp _ sq (by omega),f.gr _ sp _ sq (by omega),pre.main]

theorem wakeNative (r:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ U₀)
    (hit:s.line.desk.discover=some (i,j))
    (pinned:Roots H s name X n s.line.desk.discover)
    (site:Lines b p wakeCode prog)
    (size:Probe.index σ 1=physical inp.n) (room:Small b 66):
    ∃G t,Run C I prog (atPC σ H p) (.step (atPC σ G (p+10))) t ∧ t≤wakeFee (physical inp.n) ∧
      Woke H G (physical inp.n) s i j:=by
  unfold wakeCode at site
  obtain ⟨a,d⟩:=Sweep.split site
  obtain ⟨J,t,run,cost,pre⟩:=ignite (C:=C) (I:=I) r hit pinned a size room
  obtain ⟨G,l,next,bill,wake⟩:=awake (C:=C) (I:=I) (σ:=σ) r hit pre d
  exact ⟨G,_,run.append next,by unfold wakeFee;omega,wake⟩

#print axioms wakeNative
end Flow
end WordRAM.Native.Consult.Track
