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
open WordAudit.Clock.Agenda.Send (Remaining)
open Bias.Pay.Cycle (Rooted ArchiveFrame)
open Virtual.Feed (rows)
open WordAudit.Clock.Agenda (shift)

theorem Recovery.low (r:Recovery H B inp s i j top V M m K) (sm:Small b 66) (x d:Nat) (hd:d≤5):
    get B.main .gram 13 x d=get H.main .gram 13 x d:=by
  apply r.signed.kept _ (sm.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [idx_eq (sm.down (show d≤66 by omega))];omega

theorem Recovery.archive (r:Recovery H B inp s i j top V M m K) (sm:Small b 66):
    ArchiveFrame H B:=by
  intro k hk i;exact r.low sm _ _ (by omega)

theorem Recovery.history (r:Recovery H B inp s i j top V M m K) (sm:Small b 66)
    (hist:Grow.History H sc inp s V M m d):
    Grow.History B sc inp s V M m d:=by
  have q:=r.signed.kept 28 (sm.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z:∀i j,get B.main .gram 28 i j=get H.main .gram 28 i j:=fun i j=>q i j (.inl (by decide))
  have p:=hist.photo
  have u:=hist.ledger
  refine ⟨?_,hist.focus,⟨?_,?_⟩,⟨⟨?_,?_,?_,?_⟩,?_⟩,(r.low sm _ _ (by decide)).trans hist.head⟩
  · obtain ⟨z,u,base,t,c,a,k,b,f,w⟩:=hist.prior
    exact ⟨z,u,base,t,c,a,k,b,f,(r.low sm _ _ (by decide)).trans w.anchor,
      (r.low sm _ _ (by decide)).trans w.focus,
      fun i mi s=>(r.low sm _ _ (by decide)).trans (w.price i mi s),
      fun i mi s y=>(r.low sm _ _ (by decide)).trans (w.paired i mi s y),
      fun i mi y=>(r.low sm _ _ (by decide)).trans (w.tip i mi y)⟩
  · intro i a h;unfold Bias.Account.Seen
    rw [r.low sm _ _ (by decide),r.low sm _ _ (by decide)]
    exact u.send _ a h
  · intro k mk;unfold Bias.Account.Seen;rw [r.low sm _ _ (by decide)];exact u.price _ mk
  · exact fun i m=>(z _ _).trans (p.plus _ m)
  · exact fun i m=>(z _ _).trans (p.idle _ m)
  · exact fun i m=>(z _ _).trans (p.mark _ m)
  · exact fun i m j a e=>(z _ _).trans (p.prev _ m j a e)
  exact fun i m=>(z _ _).trans (p.present _ m)

theorem Recovery.panel (r:Recovery H B inp s i j top V M m K)
    (h:Track.Live.Panel H V M m (highRows inp) (highWidth inp) K L₀ R₀ N):
    Track.Live.Panel B V M m (highRows inp) (highWidth inp) K L₀ R₀ N:=by
  have y:=h.tags.tags
  refine ⟨⟨r.registers,⟨y.slots,?_,?_,?_⟩,by rw [r.signed.aux];exact h.tags.aux⟩,h.max,h.room⟩
  · intro i l u;unfold get;rw [r.signed.other _ (by decide)];exact y.flags i l u
  · intro i l u;unfold get;rw [r.signed.other _ (by decide)];exact y.left i l u
  intro i l u;unfold get;rw [r.signed.other _ (by decide)];exact y.right i l u

/-- The entire pre-birth high and comparator snapshot survives both the ordinary
matrix update and the signed journal, despite uses of the nearby counter cells. -/
theorem Recovery.prices (r:Recovery H B inp s i j top V M m K) (sm:Small b 66)
    (res:Remaining T inp sc s name S X H n top Q V M D₀ m K L₀ R₀):
    Grow.History B sc inp s V M m Q.origin ∧ Rooted T sc inp s V M m B ∧
      Track.Live.Panel B V M m (highRows inp) (highWidth inp) K L₀ R₀
        (rows (WordAudit.Clock.Agenda.shift (directory T inp.n) (physical inp.n)) (physical inp.n)) ∧
      get B.main .gram 13 0 1=Q.origin:=
  ⟨r.history sm res.hist,res.rooted.carry (r.archive sm),r.panel res.prices,
    (r.low sm _ _ (by decide)).trans res.post.bank.saved⟩
#print axioms Recovery.prices
variable {rd : Ready sc inp s}
theorem alarm (meet : s.line.desk.meet=some (i,j))
    (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF:arc s.line i j=.fuse) (step:Debit rd D₁ (target s i j) E₅ .edit)
    (focus:Bias.Focused sc inp s V M dec m d):
    rd.step=some (target s i j) ∧ Bias.Focused sc inp (target s i j) V M dec m d:=by
  have next:s.line.next=some (s.line.joining i j):=by
    simp only [Frontline.next,meet,ite_eq_left same]
  obtain ⟨β,o,v,w⟩:=focus.value
  refine ⟨rd.stepEdit next,focus.live,β,?_,v,?_⟩
  · have eq:WordClockMin.o (target s i j)=WordClockMin.o s:=by
      unfold WordClockMin.o
      change (s.line.joining i j).desk.s.origin=_
      rw [hosted arcF];rfl
    rw [eq];exact o
  rw [step.basis];exact w
#print axioms alarm
open WordOrbit.Stamp (Patch added meets created)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
variable {e:Exits} {extra:List Code} {out:Nat}

theorem birthAt (en:Enabled T sc inp s) (meet:s.line.desk.meet=some (i,j))
    (same:s.line.desk.ancestorAt i=s.line.desk.ancestorAt j) (arcF:arc s.line i j=.fuse):
    added s .edit=true ∧ ∃r,s.line.desk.s.before (cell s.line i j)=some r ∧
      Patch s.book (target s i j).book none (some (event s.line i j r)):=by
  have a₀:=en.reached.authorized.1.state.mounted.st
  have v:=a₀.armed.ready.live
  obtain ⟨r,pr⟩:=a₀.plain.normal v (v.forkRead meet same) (v.found meet).2.2
  have found:s.line.desk.s.before (s.line.desk.indexedFork i j)=some r:=pr
  have fuse:s.line.desk.route s.line.mark (s.line.desk.indexedFork i j)=.fuse:=arcF
  have made:created s.line i j s.line.desk.vacant (s.line.desk.vacant+1)=some (event s.line i j r):=by
    simp only [created,fuse,WordOrbit.Stamp.fresh,found,Option.map_some];rfl
  refine ⟨?_,r,pr,?_⟩
  · rw [←meets (t:=s.line.desk.vacant) (d:=s.line.desk.vacant+1) meet,made];rfl
  change Patch s.book (s.book.next s.line) none _
  rw [Books.next,meet,←made]
  exact WordOrbit.Stamp.join ..

/-- Information directly available at the signed refresh seam. The comparator
panel and the old fee/price ledgers are recovered, not hypotheses on the future. -/
structure Stable (T:TensorBlocks.Table) (sc:Scalars P) (H B:File b) (inp:Input F P)
    (s:Sheet F P) (i j top:Nat) (V:Store) (M:Nat→Int) (m K d:Nat) (L U:Nat→Nat):Prop where
  files:Recovery H B inp s i j top V M m K
  hist:Grow.History B sc inp s V M m d
  initial:Rooted T sc inp s V M m B
  prices:Track.Live.Panel B V M m (highRows inp) (highWidth inp) K L U
    (rows (WordAudit.Clock.Agenda.shift (directory T inp.n) (physical inp.n)) (physical inp.n))
  mark:get B.main .gram 13 0 1=d
  focus:Bias.Focused sc inp (target s i j) V M (Grow.digits inp) m d
  create:added s .edit=true
  book:∃r,s.line.desk.s.before (cell s.line i j)=some r ∧
    Patch s.book (target s i j).book none (some (event s.line i j r))

/-- Actual subroutine, common ROM, static word bound and post-edit pricing ABI. -/
theorem joint (C : Codec F f) (weights : Ix b→Word b)
    (res:Remaining a.tab inp sc s name S X H n top Q V M D₀ m K L₀ R₀)
    (names:Names H s X name n i j)
    (nums:Counter.Numbers H.main s top)
    (hist:History H.main s.book (physical inp.n))
    (routes:Chrono.Record.Data H.main (physical inp.n) s)
    (start:Start prog inp (pack x X p) n)
    (buf:Buffer a.tab S (physical inp.n) (width inp.n) (directory a.tab inp.n) X)
    (space:directory a.tab inp.n+physical inp.n*physical inp.n≤X.ix (header a.tab+1))
    (fits:prog.length≤n) (image:prog=Joint.code a front rest extra back ex e exit out resume)
    (room:Small b (n+wordCap a inp.n))
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (tr : Tracked inp s D₁) (allocated:WordOrbit.Address.Room inp D₁ top) :
    ∃E Z B U cost,
      let z:=n+roomPrice a inp (FiveStore.width S)
      let D:=directory a.tab inp.n
      z≤n+wordCap a inp.n ∧ res.post.en.reached.authorized.1.step=some (target s i j) ∧
      Debit res.post.en.reached.authorized.1 D₁ (target s i j) E .edit ∧
      WordOrbit.Address.Room inp E (top+2) ∧ Enabled a.tab sc inp (target s i j) ∧
      Run C (env C inp weights) prog (atPC (lower b C (pack x X p)) H front.length)
        (.step (state C B (pack x Z (Layout.finishAt a front.length)))) cost ∧
      cost+FiveStore.width U*flushUnit a inp.n+reward D₁*guardPrice a inp.n≤
        flatPrice a inp.n +FiveStore.width S*flushUnit a inp.n+reward E*guardPrice a inp.n ∧
      Stable a.tab sc H B inp s i j top V M m K Q.origin L₀ R₀ ∧
      Start prog inp (pack x Z (Layout.finishAt a front.length)) z ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧
      Model (s.line.joining i j) (next s i j name top) (top+2) U ∧
      Directory b z D (physical inp.n) Z (s.line.joining i j) (next s i j name top) ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀u,D+16*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u:=by
  have fixed:∃tail,prog=Layout.programAt a front rest tail ex exit:=by
    subst prog
    exact (Joint.place a front rest extra back ex e exit out resume res.post.dir.cap fits).fuse
  obtain ⟨_,im⟩:=fixed
  have hi:=Nat.add_le_add_left (roomBound a res.post.en.legal buf) n
  obtain ⟨E,Z,B,U,cost,step,fit,post,path,bill,r,pre,bf,u,dr,high,keep⟩:=
    route C weights res names nums hist routes start buf space fits im (room.down hi) meet same arcF tr allocated
  obtain ⟨ledger,rooted,panel,key⟩:=r.prices names.const.space res
  have ⟨p₀,p₁⟩:=alarm meet same arcF step ledger.focus
  have ⟨g₀,g₁⟩:=birthAt res.post.en meet same arcF
  exact ⟨E,Z,B,U,cost,hi,p₀,step,fit,post,path,bill,⟨r,ledger,rooted,panel,key,p₁,g₀,g₁⟩,
    pre,bf,u,dr,high,keep⟩
#print axioms joint
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
