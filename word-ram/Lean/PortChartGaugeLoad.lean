import PortChartGaugePull

/-! A straight reader for one seven-word card. The only non-register store writes the precomputed next card pointer back to K. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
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
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Deck
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

def fields := pull 24 ;;ₚ pull 25 ;;ₚ pull 28 ;;ₚ pull 37 ;;ₚ pull 30 ;;ₚ pull 36 ;;ₚ pull 27 ;;ₚ fill
def advance := block [.save 40 41]
def load := fields ;;ₚ advance
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem fieldsRun (sc : Scalars P) (h : Anchor t u x J E) (lo : 49≤J) :
    ∃ y, Runs sc u fields x y 19 ∧ Untouched x y 11 44 ∧
      y.index 40=key t u.n ∧ y.index 41=J+7 ∧ Focus y J := by
  obtain ⟨m0,p0,w0,c0,r0,k0⟩ := pullRun sc u 24 (by decide) h.cursor
  obtain ⟨m1,p1,w1,c1,r1,k1⟩ := pullRun sc u 25 (by decide) c0
  obtain ⟨m2,p2,w2,c2,r2,k2⟩ := pullRun sc u 28 (by decide) c1
  obtain ⟨m3,p3,w3,c3,r3,k3⟩ := pullRun sc u 37 (by decide) c2
  obtain ⟨m4,p4,w4,c4,r4,k4⟩ := pullRun sc u 30 (by decide) c3
  obtain ⟨m5,p5,w5,c5,r5,k5⟩ := pullRun sc u 36 (by decide) c4
  obtain ⟨m6,p6,w6,c6,r6,k6⟩ := pullRun sc u 27 (by decide) c5
  have all := linked w0 (linked w1 (linked w2 (linked w3 (linked w4 (linked w5 (w6))))))
  have loaded : Loaded m6 J := by
    constructor
    · rw [k6 24 (by decide) (by decide),k5 24 (by decide) (by decide),k4 24 (by decide) (by decide),k3 24 (by decide) (by decide),k2 24 (by decide) (by decide),k1 24 (by decide) (by decide),r0,w6.same _ (by omega),w5.same _ (by omega),w4.same _ (by omega),w3.same _ (by omega),w2.same _ (by omega),w1.same _ (by omega),w0.same _ (by omega)]
    · rw [k6 25 (by decide) (by decide),k5 25 (by decide) (by decide),k4 25 (by decide) (by decide),k3 25 (by decide) (by decide),k2 25 (by decide) (by decide),r1,w6.same _ (by omega),w5.same _ (by omega),w4.same _ (by omega),w3.same _ (by omega),w2.same _ (by omega),w1.same _ (by omega)]
    · rw [k6 28 (by decide) (by decide),k5 28 (by decide) (by decide),k4 28 (by decide) (by decide),k3 28 (by decide) (by decide),r2,w6.same _ (by omega),w5.same _ (by omega),w4.same _ (by omega),w3.same _ (by omega),w2.same _ (by omega)]
    · rw [k6 37 (by decide) (by decide),k5 37 (by decide) (by decide),k4 37 (by decide) (by decide),r3,w6.same _ (by omega),w5.same _ (by omega),w4.same _ (by omega),w3.same _ (by omega)]
    · rw [k6 30 (by decide) (by decide),k5 30 (by decide) (by decide),r4,w6.same _ (by omega),w5.same _ (by omega),w4.same _ (by omega)]
    · rw [k6 36 (by decide) (by decide),r5,w6.same _ (by omega),w5.same _ (by omega)]
    · rw [r6,w6.same _ (by omega)]
  obtain ⟨y,done,untouched,eq,rest,f⟩ := fillRun sc u loaded lo
  exact ⟨y,p0.seq (p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq (done))))))),linked all untouched,
    eq.trans (by rw [k6 40 (by decide) (by decide),k5 40 (by decide) (by decide),k4 40 (by decide) (by decide),k3 40 (by decide) (by decide),k2 40 (by decide) (by decide),k1 40 (by decide) (by decide),k0 40 (by decide) (by decide)];exact h.index),
    rest.trans c6,f⟩

theorem loadRun (sc : Scalars P) (h : Anchor t u x J E) (le : key t u.n+2≤J) (M : Nat) :
    ∃ y, Runs sc u load x y 20 ∧ Changes t u M x y ∧
      y.index (key t u.n)=J+7 ∧ Focus y J := by
  have high := floor t u.n
  obtain ⟨m,p,a,e,r,f⟩ := fieldsRun sc h (by omega)
  let y := setI m (key t u.n) (J+7)
  have q : Runs sc u advance m y 1 := by
    rw [show y=setI m (m.index 40) (m.index 41) by rw [e,r]]
    exact straight sc u m [.save 40 41]
  have c : Changes t u M m y := ⟨fun _ _ ne _=>set_ne _ _ ne,rfl,rfl,rfl⟩
  refine ⟨y,p.seq q,(spare a).trans c,set_eq _ _ _,?_⟩
  have same (i : Nat) (ne : i≠key t u.n) : y.index i=m.index i := set_ne _ _ ne
  rcases f with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩
  constructor <;> simp (disch:=omega) only [same] <;> assumption

#print axioms loadRun
end Deck
end PortGauge

