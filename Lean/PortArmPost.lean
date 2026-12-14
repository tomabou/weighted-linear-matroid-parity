import PortArmDeliver
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Charge the pointer recovery, queue writes, WHILE branch overhead,
actual row/column removals, all materializations and the final failed
test. The only caller words possibly changed are the two exchange
cursor cells directly below the archive. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open PortChart.Exit.Sweeper.Evict (roster pick pairs)
open PortRoster.Stem (encode)
namespace Donor
variable {tag : Nat→Option Nat} {keys ds : List Nat} {seat : Option Nat} {a d : Nat}

open StencilStartup (directory)
open PortFreshBank (Space)
open FiveStore (Store)
open FiveBound (width)
open PortScanArena (lift liftRun Guard below order)
open PortChart.Exit.Sweeper.Evict (Trace calls execute)
open RollKernel (Recipe)
variable {s post : Store F} {l : Nat}

structure Restored (tab : Table) (u : Input F P) (post : Store F) (x y : Ctrl F P)
    [Field F] : Prop where
  live : PortClip.Live tab u post y
  base : x.index (header tab+1)≤y.index (header tab+1)
  same : ∀ i,archive tab u.n≤i→i<x.index (header tab+1)→y.index i=x.index i
  val : y.value=x.value
  res : y.result=x.result

def discharge (a : Recipe .rect (2*l) (4*l+1)) :=
  activate a.tab ;;ₚ lift (PortChart.Exit.Sweeper.Evict.issue a)
def fee (a : Recipe .rect (2*l) (4*l+1)) (n q j : Nat) :=
  850*physical n+25+calls a (physical n) (width n) q j

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Restored.guard (h : Restored tab u post x y) : Guard tab u x y := by
  have := order tab u
  exact ⟨h.base,fun _ lo hi=>h.same _ (by omega) hi⟩

theorem dischargeRun (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (h : Space a.tab u x) (ar : Arena a.tab u R x)
    (buf : PortClip.Live a.tab u s x)
    (parcel : Parcel (mark u.n R) (physical u.n) ds x)
    (size : ∀ i∈ds,i<physical u.n)
    (tr : Trace (width u.n) s ds post j) :
    ∃ y,Runs sc u (discharge a) x y (fee a u.n ds.length j) ∧ Restored a.tab u post x y := by
  obtain ⟨v,r,e,b,q⟩ := activateRun sc h ar buf parcel
  obtain ⟨w,m,l',p⟩ := execute a (PortDispatch.padded _) (PortDispatch.capacity _) b q size tr
  let y := RollCode.pack v w v.pc
  have g : Runs sc u (lift (PortChart.Exit.Sweeper.Evict.issue a)) v y
      (StencilPivotFetch.fee (physical u.n)+(calls a (physical u.n) (width u.n) ds.length j+1)) :=
    liftRun sc u m
  have lo := below a.tab u
  have high := StencilPivotWindow.ceiling a.tab
  have addr : StencilPivotCursor.key (directory a.tab u.n) (physical u.n)=
      PortScanArena.key a.tab u.n := rfl
  have eq := e.keep (header a.tab+1) (by omega) (by omega)
  have hn : 0<physical u.n := Nat.lt_of_lt_of_le buf.live.positive buf.live.narrow
  refine ⟨y,(r.seq g).mono (by unfold fee StencilPivotFetch.fee;omega),l',?_,?_,e.val,e.res⟩
  · rw [←eq];exact p.base
  intro i a' d
  have u' : i<(tape v).ix (header a.tab+1) := by change i<v.index _;omega
  exact (p.free _ (by omega) u').trans (e.keep _ (by omega) (by omega))

#print axioms Restored.guard
#print axioms dischargeRun
end Donor
end PortArm
