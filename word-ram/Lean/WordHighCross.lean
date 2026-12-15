import WordHighWeak
import WordHighFinish
namespace WordRAM.Native.Consult.Cross
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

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


open Track.Flow (Flags)
open Track.Flow.Grow (Standing History digits)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow assignedAt finish)
open WordOrbit.Address (axes)
open Reentry (ReadyFile)
open Virtual.Feed (keep)
variable {front tail:List Code} {L W:Nat}

theorem Light.ofLedger (tab:TripleTable H V M m R (highWidth inp) K)
    (labels:Standing H sc inp s V M m d)
    (top:Low32.Salary.Roster.Journal.Placed H.main s)
    (mask:Chrono.Index H.main (physical inp.n) s.book):
    Light H sc inp s V M m R (highWidth inp) K (donor H.main d) D₀:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,w⟩:=labels.prior
  refine ⟨tab,⟨Bias.Pay.Cycle.location labels.focus,?_⟩,w.focus,top,mask⟩
  intro i
  obtain ⟨j,e,h⟩:=(labels.ledger.send i.val i.property (by simp)).1
  change Stitch.Resident sc (Alarm.Ground inp) V M (digits inp) m (labelAtRow H.main 1 i.val)
    (WordOrbit.Raw.offset s i.val)
  rw [assignedAt e]
  exact h.toResident

theorem Weak.afterQuotes (r:Weak T inp sc s name S X H n top Q V M D₀ m K)
    (sm:Small b 66) (tab:TripleTable G V M m (highRows inp) (highWidth inp) K)
    (fr:Virtual.Feed.keep H.main G.main):
    Weak T inp sc s name S X G n top Q V M D₀ m K:=by
  have k:=fr 14 (sm.down (by decide)) (by decide)
  have a:=fr 8 (sm.down (by decide)) (by decide)
  have msk:=fr 7 (sm.down (by decide)) (by decide)
  have links:=fr 2 (sm.down (by decide)) (by decide)
  have u:=r.bank.ordered
  have w:=r.bank.mask
  refine ⟨r.en,r.dir,r.model,r.small,r.archive,r.narrow,⟨tab,r.bank.keys,?_,?_,?_⟩,
    fun i mi=>(a _ _).trans (r.rows _ mi),⟨?_,?_,r.live.room⟩⟩
  · exact (fr 13 (sm.down (by decide)) (by decide) _ _).trans r.bank.saved
  · exact ⟨fun _ i=>(k _ _).trans (u.left _ i),fun _ i=>(k _ _).trans (u.right _ i),
      fun _ i=>(k _ _).trans (u.keys _ i),(fr 5 (sm.down (by decide)) (by decide) _ _).trans u.count⟩
  · exact ⟨fun _ i=>(links _ _).trans (w.first _ i),fun _ i=>(links _ _).trans (w.last _ i),
      fun _ i _ j=>(msk _ _).trans (w.bits _ i _ j)⟩
  · intro i hi;rw [a];exact r.live.toTable i hi
  intro i hi;unfold Relay.parent Relay.key;rw [a];exact r.live.valid i hi

theorem Weak.closing (r:Weak T inp sc s name S X H n top Q V M D₀ m K)
    (disp:Display C x X σ n) (bf:Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (hist:History H sc inp s V M m Q.origin)
    (flags:Flags H.main (physical inp.n) s.line.desk)
    (live:Present H.main (physical inp.n) (axes s)) (marks:Marker.Stored H.main s.line)
    (wt:WordSize.Axis.Integers sc inp W) (fit:WordSize.maxPrice inp W≤K)
    (room:Linear.RoomFor b 2 1 K (highWidth inp) 1 1) (sm:Small b L)
    (cap:Small b (physical inp.n+1)) (space:Small b 66)
    (free:m+closeCount s (physical inp.n)≤L)
    (front tail:List Code) (pc:Small b (front.length+33)):
    let N:=physical inp.n;let l:=m+closeCount s N
    ∃B q V' M',Run C I (front++tailCode 1 front.length++tail)
      (atPC σ H front.length) (.step (atPC σ B (front.length+34))) q ∧
      q≤44+rawBill true s s N (highRows inp) (highWidth inp) L ∧
      FrameIn T inp sc s name S X B n top (donor B.main Q.origin) V' M' (labelAtRow B.main 0) l K ∧
      ReadyFile B l ∧ Centers.Intact V M m V' M':=by
  have dim:index σ 1=physical inp.n:=
    (disp.fixed _ (space.down (by decide)) (.inl (by decide))).trans bf.live.factors.dim
  obtain ⟨B,c,V',M',run,cost,bank,ok,ext,same⟩:=finish (C:=C) (I:=I) r.en hist flags
    live marks r.bank.ordered r.bank.mask wt fit room sm r.bank.store dim cap space free front tail pc
  have h:=same.plane 8 (space.down (by decide)) (by decide)
  exact ⟨B,c,V',M',run,cost,⟨r.en,r.dir,r.model,r.small,r.archive,r.narrow,bank,
    fun i mi=>(h _ _).trans (r.rows _ mi),same.live (now:=s) space r.live⟩,ok,ext⟩

#print axioms Weak.closing
#print axioms Weak.afterQuotes
#print axioms Light.ofLedger
end WordRAM.Native.Consult.Cross
