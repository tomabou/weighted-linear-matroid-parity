import WordQuadEvent
import WordOrbit
import PortChartRoundEvent
namespace WordRelative
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk PortChart.Exit
open PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open ParityDefect (single)
open RebuildMove (bud tip)
open ForestLine.Executable.Desk (Response)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {l a : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

open ParityPriceRead ParityRoute
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : Lex P}


open PortController SinglePortStart PortChart PortEvent ParityMachine ParityRectRun
open ParityPriceDigits (count)
variable {y : Ctrl F P} {D : Job F P} {T : TensorBlocks.Table}

theorem pair32 (m : j < grand D.u) :
    Enc D.sc (pairPrice D.x j)
      (ParityRoute.code (PortLaunch.mark j 1) (List.range (grand D.u))) := by
  have code : ParityRoute.code (PortLaunch.mark j 1) (List.range (grand D.u)) = 32^j := by
    rw [List.range_eq_range']
    simpa only [Nat.zero_add,Int.one_mul,PortLaunch.mark] using! ParityPriceDigits.digit j _ 0 1 m
  rw [code]
  exact PortLaunch.taggedPair D m

theorem gap32 (n : j<count D.u) (m : i<D.u.m) :
    ∃ f, Enc D.sc (PortEvent.gap D.u D.x i j) (ParityRoute.code f (List.range (grand D.u))) := by
  have h := pair32 (D:=D) (j:=j) (by unfold grand;omega)
  have k := pair32 (D:=D) (j:=count D.u+i) (by unfold grand;omega)
  unfold PortEvent.gap
  rw [show pairPrice D.x j - pairPrice D.x (count D.u + i) =
    pairPrice D.x j + -pairPrice D.x (count D.u + i) by grind]
  exact ⟨_,joined h (negative k)⟩

theorem stamp32 (D : Job F P) :
    Quad D.sc (List.range (grand D.u)) (PortLaunch.stamp D) := by
  obtain ⟨_,a⟩ := gap32 D.offer.line D.offer.row
  obtain ⟨_,b⟩ := gap32 D.offer.line D.offer.col
  have e := joined a b
  rw [←clock_eq D.sc] at e
  exact ⟨_,e⟩

theorem launch32 (m : i<span D.u) :
    Quad D.sc (List.range (grand D.u)) (PortPivot.resumeH D.u D.sc D.x D.d i) := by
  have g := pair32 (D:=D) (j:=i/2) (by have := totalColumns D.u D.even;omega)
  have z : Quad D.sc (List.range (grand D.u)) (pairPrice D.x (i/2)) := ⟨_,joined g g⟩
  suffices exactPrice : Quad D.sc (List.range (grand D.u)) (atPrice D.u D.x (PortLaunch.stamp D) i) by
    unfold resumeH
    split
    · exact exactPrice.neg
    exact exactPrice
  unfold atPrice
  dsimp only
  split
  next live =>
    have ok : PortPivot.gate D.u (i/2) < D.u.m := by
      have h := last_spec (Live D.u (i/2)) D.u.m
      unfold PortPivot.gate PortPivot.sender
      cases e : PortPivot.last (Live D.u (i/2)) D.u.m with
      | none => exact D.legal.1
      | some r => rw [e] at h;exact h.1
    obtain ⟨_,a⟩ := gap32 live ok
    have u : Quad D.sc (List.range (grand D.u)) (PortPivot.shift D.u D.x (PortLaunch.stamp D) (i/2)) := by
      unfold PortPivot.shift
      split
      · exact (stamp32 D).sub ⟨_,joined a a⟩
      exact Quad.zero _ _
    split
    · exact z.add u
    exact z.sub u
  split
  · exact z.add (stamp32 D)
  exact z.sub (stamp32 D)

/-- Canonical extension of the finite price bank. No additional writes:
this only supplies semantics to indices outside the reported range. -/
def trim (D : Job F P) (y : Ctrl F P) : Ctrl F P :=
  {y with value := fun a => if a < D.bank + 2*D.N then y.value a else 0}

theorem sameBank (D : Job F P) (y : Ctrl F P) (m : i < D.N) :
    PortLaunch.read D.u (trim D y) i = PortLaunch.read D.u y i := by
  change (⟨(trim D y).value (D.bank+2*i),(trim D y).value (D.bank+2*i+1)⟩ : Lex P) =
    ⟨y.value (D.bank+2*i),y.value (D.bank+2*i+1)⟩
  simp only [trim,ite_eq_left (show D.bank+2*i<D.bank+2*D.N by omega),
    ite_eq_left (show D.bank+2*i+1<D.bank+2*D.N by omega)]

theorem normalized {program : Cmd} (a : PortWeighted.Started T program D y) :
    PortWeighted.Started T program D (trim D y) := by
  have b := a.fresh
  refine PortWeighted.started a.pc ⟨?_,b.result,b.live,b.indexed,b.ptr,b.base,b.data⟩
  exact fun i m => (sameBank D y m).trans (b.signed i m)

theorem trimmed (a : Signed D y) (i : Nat) :
    Quad D.sc (List.range (grand D.u)) (PortLaunch.read D.u (trim D y) i) := by
  by_cases m : i < D.N
  · rw [sameBank D y m]
    have v : PortLaunch.read D.u y i =
        if i<span D.u then resumeH D.u D.sc D.x D.d i else 0 := a i m
    rw [v]
    split
    · exact launch32 (by assumption)
    exact Quad.zero _ _
  change Quad D.sc _ ⟨(trim D y).value (D.bank+2*i),(trim D y).value (D.bank+2*i+1)⟩
  simp only [trim,ite_eq_right (show ¬D.bank+2*i<D.bank+2*D.N by omega),
    ite_eq_right (show ¬D.bank+2*i+1<D.bank+2*D.N by omega)]
  exact Quad.zero _ _

theorem launch (a : Signed D y) :
    Safe D.sc D.u ⟨PortLaunch.frontline D.u D.sc T (trim D y),
      PortChart.Exit.initial D.u (trim D y),routes,storage⟩ := by
  have b : Signed D (trim D y) := fun i m => (sameBank D y m).trans (a i m)
  refine ⟨⟨trimmed a,fun _ => Quad.zero _ _⟩,?_,trimmed a⟩
  change Quad D.sc _ (-PortLaunch.signedTime D.u D.sc (trim D y))
  rw [PortLaunch.exactTime b]
  exact (stamp32 D).neg

#print axioms normalized
#print axioms launch
end WordRelative
