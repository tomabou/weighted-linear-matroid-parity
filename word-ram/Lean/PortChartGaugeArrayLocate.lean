import PortChartGaugeSequence

/-! Recover either the retired transport queue or the actual position array through the permanent manifest. The archived-stream cursors are never consulted. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Polish
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate Pivot useR useC coeffR coeffC)
open ParityInsertFlow (rows cols)
open FiveStoreBudget (tick)
open PortTwin (Cursor)
variable {g : Gate Nat} {gs : List (Gate Nat)} {col : Bool}

open ParityPriceDigits (count)
open PortBatchArchive (Banks)
variable {d₀ : Bid} {S₀ : Labels}

abbrev Silent (x y : Ctrl F P) := Untouched x y 10 35

theorem Silent.join (a : Silent x y) (b : Silent y z) : Silent x z :=
  ⟨fun _ l=>(b.same _ l).trans (a.same _ l),b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

def locate (t : Table) (pos : Bool) :=
  Replay.bases t ;;ₚ block [.mov 21 10,.mov 27 (if pos then 12 else 10)] ;;ₚ
    Replay.retreat 21 5 ;;ₚ block [.get 21 21] ;;ₚ hop 27 21 1
def locateFee (n g : Nat) := 32*physical n+6+(2+(5+(1+(g*4+2))))

theorem archived (t : Table) (n : Nat) : archive t n=key t n+2 := archiveDir t n
theorem lowFlag (t : Table) (n : Nat) : 49≤PortChart.flags t n := by
  have := Deck.floor t n
  rw [PortChart.flags,archived];omega

variable [Field F]
theorem Silent.live (h : Silent x y) (b : Live t u s x) : Live t u s y := by
  have hd := ceiling t
  have bound := bounds b
  change header t+8≤key t u.n ∧ key t u.n≤x.index (header t+1) at bound
  refine StencilPivotWindow.keep b ?_ (fun i _=>congrFun h.field i)
  intro i k
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at k
  exact h.same _ (by omega)

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem locateRun (sc : Scalars P) (pos : Bool)
    (dim : x.index (header t)=physical u.n) (given : x.index (archive t u.n+1)=count u) :
    ∃ y,Runs sc u (locate t pos) x y (locateFee u.n (count u)) ∧ Silent x y ∧
      y.index 27=(if pos then positions t u else queueBase t u) ∧ y.index 21=count u := by
  obtain ⟨v,p,f,left,right⟩ := Replay.basesRun sc t u dim
  let start : List Atom := [.mov 21 10,.mov 27 (if pos then 12 else 10)]
  let w := after sc v start
  let n := setI w 21 (w.index 21-5)
  let z := setI n 21 (n.index (n.index 21))
  let y := jumped z 27 1 (count u)
  have lo := Deck.floor t u.n
  have hi := archived t u.n
  have w21 : w.index 21=PortChart.flags t u.n := left
  have n21 : n.index 21=archive t u.n+1 := by
    rw [show n=setI w 21 (w.index 21-5) from rfl,set_eq,w21,PortChart.flags];omega
  have keep (i : Nat) (e : i<10 ∨ 35<i) : n.index i=x.index i := by
    simp only [n,w,start,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact f.same _ (by omega)
  have size : z.index 21=count u := by
    rw [show z=setI n 21 (n.index (n.index 21)) from rfl,set_eq,n21,keep _ (by omega),given]
  have hop₁ := hopRun sc u z 27 21 1 (by decide) (by decide) (by decide)
  rw [size] at hop₁
  have l := straight sc u v start
  have m := Replay.retreatRun sc u w 21 5
  have r : Runs sc u (block [.get 21 21]) n z 1 := straight sc u n _
  have a : z.index 27=(if pos then PortChart.flags t u.n+2*(64*u.n) else PortChart.flags t u.n) := by
    cases pos
    · exact left
    exact right
  refine ⟨y,p.seq (l.seq (m.seq (r.seq hop₁))),⟨?_,f.field,f.val,f.res⟩,?_,?_⟩
  · intro i h
    simp only [y,jumped,z]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]
    exact keep i h
  · rw [show y=jumped z 27 1 (count u) from rfl,jumped,set_ne _ _ (by decide),set_eq,a]
    unfold positions queueBase;cases pos <;>simp only [Bool.false_eq_true,↓reduceIte] <;>omega
  rw [show y=jumped z 27 1 (count u) from rfl,jumped,set_ne _ _ (by decide),set_ne _ _ (by decide),size]

#print axioms locateRun
end Polish
end PortGauge
