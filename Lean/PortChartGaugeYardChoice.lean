import PortChartGaugeYardConvert

/-! The hit bit is computed from the actual walk, and the branch writes exactly one of the two stable subsequences. -/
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
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}

def take (new : Bool) (w : Books P) (ys : List Nat) (k : Nat) :=
  if new then decide ((w.link k).1∈ys) else decide ((w.link k).1∉ys)
def choice (new : Bool) :=
  if new then fork (.le 19 12) convert skip else fork (.le 19 12) skip convert
def bump := block [.inc 36,.inc 36,.inc 36,.inc 36]
def step (new : Bool) := (inspect ;;ₚ choice new) ;;ₚ bump

theorem Part.pre (v : Part y z w₀ N n O J D ks) (g : Untouched x y 10 19)
    (low : 49≤O) : Part x z w₀ N n O J D ks := by
  refine ⟨⟨fun _ h a b c=>(v.keep _ h a b c).trans (g.same _ (by unfold cold at h;omega)),
    fun _ h=>(v.val _ h).trans (congrFun g.val _),v.field.trans g.field,v.res.trans g.res,
    ?_,v.cards,v.prices⟩,v.endJ,v.endD,?_⟩
  · intro i l
    rw [v.pairAt _ l,pairMove (x:=x) (y:=y) (O:=O) (N:=N) (fun _ _ _=>g.same _ (by omega)) l]
  rw [v.amount,g.same _ (by decide)]

theorem Part.skip (dst : x.index 23=J) (mask : x.index 38=D) :
    Part x x w₀ N n O J D [] :=
  ⟨Stroke.zero _ _ _ _ _ _ _,by simpa using dst,by simpa using mask,by simp⟩

theorem Part.bumped (f : Part x y w₀ N n O J D ks) (g : Untouched y z 36 36)
    (lo : 49≤O) (l : O≤J) (m : J≤D) :
    Part x z w₀ N n O J D ks := by
  refine ⟨⟨fun _ h a b c=>(g.same _ (by unfold cold at h;omega)).trans (f.keep _ h a b c),
    fun _ h=>(congrFun g.val _).trans (f.val _ h),g.field.trans f.field,g.res.trans f.res,?_,
    f.cards.keep (fun _ _ _=>g.same _ (by omega)) (fun _ _ _=>g.same _ (by omega)),
    f.prices.move g.val⟩,(g.same _ (by decide)).trans f.endJ,(g.same _ (by decide)).trans f.endD,
    (g.same _ (by decide)).trans f.amount⟩
  intro i h
  exact (pairMove (N:=N) (fun _ _ _=>g.same _ (by omega)) h).trans (f.pairAt _ h)


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem choiceRun (sc : Scalars P) (u : Input F P) (new : Bool)
    (v : Source x w₀ T N n H₀ k Q M) (a : Loaded x w₀ k Q M)
    (hit : test x (.le 19 12) ↔ (w₀.link k).1∈ys)
    (dim : x.index 1=N) (ptr : x.index 21=O) (dst : x.index 23=J) (mask : x.index 38=D)
    (low : 49≤O) (start : T≤O) (sep : O+N≤J) (room : J+7≤D) :
    ∃y,Runs sc u (choice new) x y (12*N+34) ∧
      Part x y w₀ N n O J D (if take new w₀ ys k then [k] else []) ∧ y.index 36=x.index 36 := by
  by_cases e : take new w₀ ys k=true
  · rw [ite_eq_left e]
    obtain ⟨y,p,f,d⟩:=convertRun sc u v a dim ptr dst mask low start sep room
    refine ⟨y,?_,f,d⟩
    cases new
    · exact Runs.no (d:=.le 19 12) (by simpa [hit] using (show (w₀.link k).1∉ys from by simpa [take] using e)) p skip
    exact (Runs.yes (d:=.le 19 12) (hit.mpr (by simpa [take] using e)) p skip).mono (by omega)
  rw [ite_eq_right e]
  refine ⟨x,?_,Part.skip dst mask,rfl⟩
  cases new
  · exact (Runs.yes (d:=.le 19 12) (hit.mpr (by simpa [take] using e)) (Runs.skip sc u x) convert).mono (by omega)
  exact (Runs.no (d:=.le 19 12) (by rw [hit];simpa [take] using e) (Runs.skip sc u x) convert).mono (by omega)

theorem stepRun (sc : Scalars P) (u : Input F P) (new : Bool)
    (v : Source x w₀ T N n H₀ k Q M) (addr : x.index 36=H₀)
    (g : Raw x Y ys) (lo : 49≤Y) (cur : x.index 28=Y) (last : x.index 20=Y+ys.length)
    (dim : x.index 1=N) (ptr : x.index 21=O) (dst : x.index 23=J) (mask : x.index 38=D)
    (low : 49≤O) (start : T≤O) (sep : O+N≤J) (room : J+7≤D) :
    ∃y,Runs sc u (step new) x y (12*N+7*ys.length+51) ∧
      Span x y w₀ N n O J D (if take new w₀ ys k then [k] else []) (H₀+4) := by
  obtain ⟨z,p,f,a,b⟩:=inspectRun sc u v addr g lo cur last
  obtain ⟨m,q,r,s⟩:=choiceRun sc u new (v.move (fun _ _ _=>f.same _ (by omega))
    (fun _ _=>congrFun f.val _)) a b ((f.same _ (by decide)).trans dim)
    ((f.same _ (by decide)).trans ptr) ((f.same _ (by decide)).trans dst)
    ((f.same _ (by decide)).trans mask) low start sep room
  let y:=after sc m [.inc 36,.inc 36,.inc 36,.inc 36]
  have d : Untouched m y 36 36 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i h
    simp only [y,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have run : Runs sc u bump m y 4 := straight sc u m _
  refine ⟨y,((p.seq q).seq run).mono (by omega),(r.pre f low).bumped d low (by omega) (by omega),?_⟩
  exact congrArg (·+4) (s.trans ((f.same _ (by decide)).trans addr))

#print axioms stepRun

end Ink

end Yard
end Trim
end PortGauge
