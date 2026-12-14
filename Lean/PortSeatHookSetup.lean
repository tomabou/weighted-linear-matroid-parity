import PortSeatChain
/-! Set up a physical pull or publish pass. No preloaded address registers. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)
open PortGauge.Trim.Yard (Fenced vault)
open PortGauge.Trim.Pack (Seal)
open PortGauge.Trim.Yard (vaultFee locate locateRun)
open FiveBound (width)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortChart.Exit.Compact (axis cut accounts routed chart Indexed)
open PortController (span)
open PortRefresh (Plan Prices)
open PortShadow (Signed)
open PortChart.Replay (many manyRun)
variable {G : Nat} {way : Bool}
open PortGauge.Reroll (seek seekRun seekFee controlEq)

def findHook (t : Table) := (locate t ;;ₚ block [.mov 25 31]) ;;ₚ hop 25 1 13

theorem findHookRun (sc : Scalars P) (sp : Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n) :
    ∃y,Runs sc u (findHook t) x y (vaultFee u.n+physical u.n*16+3) ∧
      Untouched x y 10 39 ∧ y.index 25=handle u.n R := by
  obtain ⟨v,b,f,_,k⟩:=locateRun sc sp ar dim inner
  let z:=setI v 25 (v.index 31)
  have c : Runs sc u (block [.mov 25 31]) v z 1:=straight sc u v _
  have d:=hopRun sc u z 25 1 13 (by decide) (by decide) (by decide)
  have size : z.index 1=physical u.n:=(f.same _ (by decide)).trans dim
  rw [size] at d
  refine ⟨_,((b.seq c).seq d).mono (by omega),⟨?_,f.field,f.val,f.res⟩,?_⟩
  · intro i m
    unfold jumped z
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),f.same _ m]
  change v.index 31+physical u.n*13=_
  rw [k,Nat.mul_comm,handle]

def readCard (t : Table) :=
  (((seek t ;;ₚ takeWord 0 23) ;;ₚ takeWord 1 29) ;;ₚ takeWord 1 22) ;;ₚ takeWord 5 24

theorem readCardRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=physical u.n)
    (p : PortGauge.Trim.Words x (control t u.n) p₀) (a : x.index 25=G) :
    ∃y,Runs sc u (readCard t) x y (PortGauge.Reroll.seekFee u.n+11) ∧ Untouched x y 11 35 ∧
      Pin y G p₀.B p₀.J p₀.X ∧ y.index 29=p₀.E := by
  have low : 49≤control t u.n:=by have:=StencilPivotWindow.ceiling t;rw [controlEq];omega
  obtain ⟨v,k,f,c,hf⟩:=seekRun sc t u dim
  obtain ⟨v₀,p₀',f₀,c₀,d₀,h₀⟩:=takeWordRun sc u 23 0 (by decide) c low
  obtain ⟨v₁,p₁,f₁,c₁,d₁,h₁⟩:=takeWordRun sc u 29 1 (by decide) c₀ (by omega)
  obtain ⟨v₂,p₂,f₂,c₂,d₂,h₂⟩:=takeWordRun sc u 22 1 (by decide) c₁ (by omega)
  obtain ⟨v₃,p₃,f₃,_,d₃,h₃⟩:=takeWordRun sc u 24 5 (by decide) c₂ (by omega)
  have all := PortGauge.Reroll.Same.link f (f₀.link (f₁.link (f₂.link f₃)))
  refine ⟨v₃,((((k.seq p₀').seq p₁).seq p₂).seq p₃).mono (by omega),all,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [h₃ _ (by decide) (by decide),d₂,f₁.same _ (by omega),f₀.same _ (by omega),f.same _ (by omega)]
    exact p.old
  · rw [h₃ _ (by decide) (by decide),h₂ _ (by decide) (by decide),h₁ _ (by decide) (by decide),
      d₀,f.same _ (by omega)]
    exact p.start
  · rw [d₃,f₂.same _ (by omega),f₁.same _ (by omega),f₀.same _ (by omega),f.same _ (by omega)]
    exact p.labels
  · rw [h₃ _ (by decide) (by decide),h₂ _ (by decide) (by decide),h₁ _ (by decide) (by decide),
      h₀ _ (by decide) (by decide)]
    exact (hf _ (by decide) (by decide)).trans a
  rw [h₃ _ (by decide) (by decide),h₂ _ (by decide) (by decide),d₁,f₀.same _ (by omega),f.same _ (by omega)]
  exact p.stop

def alignPin (way : Bool) := if way then block [.mov 23 29,.mov 24 22] ;;ₚ many 24 6
  else hop 24 1 1 ;;ₚ block [.inc 24]

theorem alignPinRun (sc : Scalars P) (u : Input F P) (way : Bool) (dim : x.index 1=N)
    (p : Pin x G B J X) (e : x.index 29=E) :
    ∃y,Runs sc u (alignPin way) x y (N*4+8) ∧ Untouched x y 11 35 ∧
      Pin y G B (if way then E else J) (if way then B+6 else X+N+1) := by
  cases way with
  | false =>
    have c:=hopRun sc u x 24 1 1 (by decide) (by decide) (by decide)
    rw [dim] at c
    let v := jumped x 24 1 N
    have d:=straight sc u v [.inc 24]
    refine ⟨_,(c.seq d).mono (by simp),⟨?_,rfl,rfl,rfl⟩,⟨p.card,p.stop,?_,p.hook⟩⟩
    · intro j l
      simp only [after,act,v,jumped]
      repeat rw [set_ne _ _ (by omega)]
    change x.index 24+N*1+1=X+N+1
    rw [p.bud,Nat.mul_one]
  | true =>
    let v:=after sc x [.mov 23 29,.mov 24 22]
    have d:=straight sc u x [.mov 23 29,.mov 24 22]
    have c:=manyRun sc u v 24 6
    refine ⟨_,(d.seq c).mono (by simp),⟨?_,rfl,rfl,rfl⟩,⟨p.card,e,?_,p.hook⟩⟩
    · intro j l
      simp only [after,act,v]
      repeat rw [set_ne _ _ (by omega)]
    exact congrArg (·+6) p.card
#print axioms findHookRun
#print axioms readCardRun
#print axioms alignPinRun

end PortSeat
