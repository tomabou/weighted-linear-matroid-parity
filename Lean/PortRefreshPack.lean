import PortRefreshPlan
/-! Set dimension eight temporarily, so every one of the N physical
labels satisfies the sorter width check, even after reusing a freed raw name. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}

def inflate := PortScrub.atStep 38 38 8 ;;ₚ block [.mov 1 38]
def prepare (t : Table) := init t ;;ₚ stream ;;ₚ inflate

theorem inflateRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (dim : x.index 1=physical u.n)
    (zero : x.index 38=0) :
    ∃ y,Runs sc u inflate x y (11*physical u.n+4) ∧
      y.index 1=64*(8*u.n) ∧ (∀ i,i≠1→i≠11→i≠38→y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  obtain ⟨z,c,d⟩ := PortScrub.atRun sc u x 38 38 8 (by decide) (by decide)
  rw [dim] at c
  refine ⟨_,(c.seq (straight sc u z [.mov 1 38])).mono (by change _+1≤_;omega),?_,?_,
    d.field,d.val,d.res⟩
  · change z.index 38=_
    rw [d.sum,zero,dim];unfold physical;omega
  intro i l n m
  exact (set_ne _ _ l).trans (d.fix _ m n)

structure Stage (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) (r : Roster)
    (a : Desk F P) (cap : Option (Lex P)) : Prop where
  dim : y.index 1=64*(8*u.n)
  ready : PortClass.Start y (physical u.n) (bank u.n R) (copyBase (physical u.n) R)
    (queue (physical u.n) R) r (bits u.n R x)
  payload : Payload y (queueBase t u) R (task u.n a cap)
  addr : y.index 23=queueBase t u
  alloc : y.index 97=heap (physical u.n) R
  keep : ∀ i,(i<10 ∧ i≠1) ∨ 38<i ∧ i≠97 → i<queueBase t u ∨ positions t u≤i →
    i<queue (physical u.n) R ∨ heap (physical u.n) R≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Plan.stage (h : Plan t u R x r a) (wide : 128≤header t) (cap : Option (Lex P)) (sc : Scalars P) :
    ∃ y,Runs sc u (prepare t) x y (532*physical u.n+88) ∧ Stage t u R x y r a cap := by
  have high := h.geo wide
  obtain ⟨b,c,e,d⟩ := initRun sc h.space h.arena h.size
  have dir := h.dir.copy (y:=b) (fun i lo _=>e.fix _ (by unfold mark at lo;omega))
  obtain ⟨z,g,m⟩ := streamRun sc u (h.room wide) dir d.dim d.ptr d.roster d.dirs d.tmp
  have room := PortScanArena.order t u
  have size := (m.keep 1 (by decide) (by omega) (by unfold copyBase;omega)).trans d.dim
  obtain ⟨y,l,n,fix,f₁,v₁,r₁⟩ := inflateRun sc u z size m.zero
  have low (i : Nat) (lo : 18<i) (hi : i≤97) (ex : i≠23 ∧ i≠35 ∧ i≠38) :
      y.index i=b.index i :=
    (fix i (by omega) (by omega) (by omega)).trans
      (m.keep _ (by omega) (by omega) (by unfold copyBase;omega))
  have val := v₁.trans (m.val.trans e.val)
  have keep (i : Nat) (reg : i<10 ∧ i≠1 ∨ 38<i ∧ i≠97)
      (off : i<queueBase t u ∨ positions t u≤i)
      (out : i<queue (physical u.n) R ∨ heap (physical u.n) R≤i) : y.index i=x.index i := by
    unfold queue heap at out
    exact (fix i (by omega) (by omega) (by omega)).trans
      ((m.keep _ (by omega) (by omega) (by unfold copyBase;omega)).trans (e.fix i (by omega)))
  refine ⟨y,(c.seq (g.seq l)).mono (by omega),n,
    ⟨⟨(fix _ (by decide) (by decide) (by decide)).trans m.size,
       (low _ (by decide) (by decide) (by decide)).trans d.roles,
       (low _ (by decide) (by decide) (by decide)).trans d.tmp,?_,?_⟩,?_,
       (low _ (by decide) (by decide) (by decide)).trans d.output⟩,
    ⟨?_,?_⟩,(fix _ (by decide) (by decide) (by decide)).trans m.head,
    (low _ (by decide) (by decide) (by decide)).trans d.space,
    keep,f₁.trans (m.field.trans e.field),val,r₁.trans (m.res.trans e.res)⟩
  · intro i hi
    unfold bits bank
    exact keep _ (by omega) (by omega) (by unfold queue;omega)
  · intro i hi
    have low : 128≤copyBase (physical u.n) R := by unfold copyBase;omega
    exact (fix _ (by omega) (by omega) (by omega)).trans ((m.code _ hi).trans
      ((e.fix _ (by omega)).trans (h.encoded _ hi)))
  · refine ⟨?_,?_,?_,.inl ?_⟩
    all_goals simp only [bank,queue,copyBase] <;> omega
  · intro i mi
    have bound := h.bound i (h.same.subset mi)
    unfold ptr
    omega
  intro i mi
  have s := h.same.subset mi
  have bound := h.bound i s
  refine ⟨(fix _ ?_ ?_ ?_).trans (m.tag i bound),(fix _ ?_ ?_ ?_).trans (m.raw i bound),?_⟩
  all_goals try unfold ptr
  all_goals first | omega | (rw [val];exact h.prices i s)

#print axioms inflateRun
#print axioms Plan.stage

end PortRefresh
