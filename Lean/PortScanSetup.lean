import PortScanCarry
import PortRecordReload

/-! Set the scratch base and immutable-pair base from physical header
words. Chart relocation clobbers both scratch registers; neither is
silently assumed in the actual post-boot state. -/
namespace PortScanSetup
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical lines)
open PortFreshBank (top base cap Space before Loaded Meter Session)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open TensorBlocks (Table)
open FiveBound (width)
open PortPivot (phase2 Bid)
open PortRoster (Roster Layout Encoded)
open PortPrefix (Book)
open PortWalkPath (Prepared)
open PortRawPath (Resident)
open PortLedger (Record)
open BoardCalendar (Log)
open PortFreshPairs (queue)
open RollKernel (Recipe)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {i j p n w N R : Nat} {s : FiveStore.Store F} {d : Bid} {L : Labels}
    {v : Book F P} {e : Record} {q : Log F P} {r : Roster} {xs B C : List Nat}

open PortChart.Replay (Untouched hop jumped hopRun)
open PortScanArena (Kept Frame Arena Guard order below)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

def point (t : Table) := ((PortRoster.entry t ;;ₚ PortRoster.addCount) ;;ₚ
  block [.mov 23 10]) ;;ₚ hop 23 1 1

theorem pointRun (sc : Scalars P) (h : Layout t u x) (n : x.index 1=physical u.n) :
    ∃ y, Runs sc u (point t) x y (45*physical u.n+21) ∧ Untouched x y 10 23 ∧
      y.index 23=queueBase t u+physical u.n := by
  obtain ⟨v,a,g,l,r,c⟩ := PortRoster.entryRun sc h
  obtain ⟨w,b,k,m,_,_⟩ := PortRoster.addCountRun sc l r c
  let z := setI w 23 (w.index 10)
  have dim : z.index 1=physical u.n :=
    (k.same _ (by decide)).trans ((g.same _ (by decide)).trans n)
  have go := hopRun sc u z 23 1 1 (by decide) (by decide) (by decide)
  rw [dim] at go
  refine ⟨jumped z 23 1 (physical u.n),(((a.seq b).seq
    (straight sc u w [.mov 23 10])).seq go).mono ?_,⟨?_,
      k.field.trans g.field,k.val.trans g.val,k.res.trans g.res⟩,?_⟩
  · have sm := h.small
    change 32*(64*u.n)+13+(9*ParityPriceDigits.count u+5)+1+(physical u.n*(1+3)+2)≤_
    unfold physical;omega
  · intro i hi
    unfold jumped z
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      k.same _ (by omega),g.same _ (by omega)]
  change w.index 10+physical u.n*1=_
  rw [m,Nat.mul_one]

def cmd (t : Table) := point t ;;ₚ PortScanMeta.fetch t
def fee (N : Nat) := 165*N+58

theorem load (sc : Scalars P) (h : Space t u x) (safety : Arena t u R x)
    (wide : 128≤header t) (b : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape x)) :
    ∃ y, Runs sc u (cmd t) x y (fee (physical u.n)) ∧
      y.index 23=queueBase t u+physical u.n ∧ y.index 97=R ∧ Untouched x y 10 97 ∧
      Arena t u R y ∧ Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape y) := by
  obtain ⟨v,a,k,l⟩ := pointRun sc h.toLayout b.live.factors.dim
  have lo := below t u
  have f : Kept t u x v :=
    ⟨Nat.le_of_eq (k.same _ (by omega)).symm,fun _ hi _ => k.same _ (by omega),k.res⟩
  have h' := f.space h ((k.same _ (by omega)).trans h.dim)
  obtain ⟨y,g,j,m,fix⟩ := PortScanMeta.fetchRun sc h'
  have ff : Untouched x y 10 97 :=
    ⟨fun i e => (j.same i e).trans (k.same i (by omega)),j.field.trans k.field,
      j.val.trans k.val,j.res.trans k.res⟩
  have guard : Guard t u x y :=
    Guard.far (fun _ _=>ff.same _ (by omega)) (ff.same _ (by omega))
  refine ⟨y,(a.seq g).mono (by unfold fee PortScanMeta.fee;omega),
    (fix _ (by decide) (by decide)).trans l,
    m.trans ((k.same _ (by omega)).trans safety.first),ff,guard.keep safety,?_⟩
  apply StencilPivotWindow.keep b
  · intro i c
    have hi := safety.bounds.2
    change i<7 ∨ i=9 ∨ _ ∨ x.index (header t+1)≤i at c
    exact ff.same i (by omega)
  · intro i _;exact congrFun ff.field i

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem extend (f : Frame t u x y) (wide : 128≤header t)
    (k : Untouched y z 10 97) : Frame t u x z := by
  have := below t u
  refine ⟨Nat.le_trans f.alloc (Nat.le_of_eq (k.same _ (by omega)).symm),
    fun _ i l => (k.same _ (by omega)).trans (f.keep _ i l),?_,
    k.val.trans f.val,k.res.trans f.res⟩
  intro i lo hi
  exact (congrFun k.field _).trans (f.field i lo hi)

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}

theorem run (h : PortScanBoot.Ready a price D z)
    (prior : PortRosterBootPC.Ready a.tab price D x) (g : Frame a.tab D.u x z)
    (safe : Arena a.tab D.u (x.index 2) z) (ht : 128≤header a.tab) :
    ∃ y, Runs D.sc D.u (cmd a.tab) z y (fee D.N) ∧
      PortRecordStart.Reload a.tab D x y ∧ Frame a.tab D.u x y ∧
      Arena a.tab D.u (x.index 2) y ∧ y.index 97=x.index 2 ∧
      Buffer a.tab (FiveStore.initial (phase2 D.u D.d).M) D.N
        (width D.u.n) (directory a.tab D.u.n) (tape y) := by
  have space := g.kept.space prior.opened.loaded.space h.buffer.live.dim
  obtain ⟨y,r,p,l,f,ar,b⟩ := load D.sc space safe ht h.buffer
  have keep := extend g ht f
  have bounds := order a.tab D.u
  have dim : D.N=physical D.u.n := rfl
  refine ⟨y,r,⟨keep.kept.layout prior.layout b.live.dim,b.live.factors.dim,p,?_,?_,keep.val⟩,
    keep,ar,l,b⟩
  · rw [p,l]
    have := safe.above
    omega
  intro i lo hi
  exact keep.keep _ (by omega) (by omega)

#print axioms load
#print axioms run
end PortScanSetup

