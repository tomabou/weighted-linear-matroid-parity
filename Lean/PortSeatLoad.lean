import PortSeatRain
/-! Dereference the current seven-word card, including the old or freshly generated birth route. -/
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
structure Control (u : Input F P) (R B E : Nat) (x : Ctrl F P) : Prop where
  dim : x.index 1=physical u.n
  here : x.index 10=B
  stop : x.index 12=E
  start : x.index 13=mark u.n R
  words : x.index 14=bank u.n R
  lead : x.index 15=owner (mark u.n R) (physical u.n) (grand u)
  tag : x.index 16=tagBank (mark u.n R) (physical u.n)+grand u

theorem Control.move (c : Control u R B E x) (f : ∀j,j≤16→j≠11→y.index j=x.index j) :
    Control u R B E y :=
  ⟨(f _ (by decide) (by decide)).trans c.dim,(f _ (by decide) (by decide)).trans c.here,
    (f _ (by decide) (by decide)).trans c.stop,(f _ (by decide) (by decide)).trans c.start,
    (f _ (by decide) (by decide)).trans c.words,(f _ (by decide) (by decide)).trans c.lead,
    (f _ (by decide) (by decide)).trans c.tag⟩

structure Mounted (u : Input F P) (R : Nat) (x y : Ctrl F P) (B : Nat) (w : Books P) (k : Nat) : Prop where
  quiet : Untouched x y 11 35
  keep : ∀j,j≤16→j≠11→y.index j=x.index j
  route : y.index 24=x.index (B+1)
  mask : y.index 23=x.index (B+3)
  name : y.index 28=k
  bud : y.index 26=bud w k

def mount :=
  (((block [.mov 35 10] ;;ₚ takeWord 1 24) ;;ₚ takeWord 2 23) ;;ₚ takeWord 1 28) ;;ₚ takeWord 2 26

theorem mountRun (sc : Scalars P)
    (c : Control u R B E x) (l : 128≤R) (a : Face u.n R x B w routes k) :
    ∃y,Runs sc u mount x y 11 ∧ Mounted u R x y B w k := by
  have low:=a.low
  let b:=setI x 35 (x.index 10)
  have z : Runs sc u (block [.mov 35 10]) x b 1:=straight sc u _ _
  have ix : b.index 35=B:=(set_eq _ _ _).trans c.here
  obtain ⟨v₀,p₀,f₀,c₀,d₀,h₀⟩:=takeWordRun sc u 24 1 (by decide) ix (by omega)
  obtain ⟨v₁,p₁,f₁,c₁,d₁,h₁⟩:=takeWordRun sc u 23 2 (by decide) c₀ (by omega)
  obtain ⟨v₂,p₂,f₂,c₂,d₂,h₂⟩:=takeWordRun sc u 28 1 (by decide) c₁ (by omega)
  obtain ⟨v₃,p₃,f₃,_,d₃,h₃⟩:=takeWordRun sc u 26 2 (by decide) c₂ (by omega)
  have all := f₀.link (f₁.link (f₂.link f₃))
  refine ⟨v₃,(((z.seq p₀).seq p₁).seq p₂).seq p₃,
    ⟨fun i r=>(all.same _ r).trans (set_ne _ _ (by omega)),all.field,all.val,all.res⟩,
    ?_,?_,?_,?_,?_⟩
  · intro j e h
    rw [h₃ _ (by omega) (by omega),h₂ _ (by omega) (by omega),h₁ _ (by omega) (by omega),
      h₀ _ (by omega) (by omega)]
    exact set_ne _ _ (by omega)
  · rw [h₃ _ (by decide) (by decide),h₂ _ (by decide) (by decide),h₁ _ (by decide) (by decide),d₀]
    exact set_ne _ _ (by omega)
  · rw [h₃ _ (by decide) (by decide),h₂ _ (by decide) (by decide),d₁,f₀.same _ (by omega)]
    exact set_ne _ _ (by omega)
  · rw [h₃ _ (by decide) (by decide),d₂,f₁.same _ (by omega),f₀.same _ (by omega)]
    exact (set_ne _ _ (by omega)).trans a.key
  rw [d₃,f₂.same _ (by omega),f₁.same _ (by omega),f₀.same _ (by omega)]
  exact (set_ne _ _ (by omega)).trans a.donor

#print axioms Control.move
#print axioms mountRun

end PortSeat
