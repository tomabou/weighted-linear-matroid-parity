import PortSeatBadge
/-! Emit the physical bud tag if, and only if, its owner remains maximal. -/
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
open PortChart.Replay (many)
def sign := equal 33 25 (block [.save 34 35]) (block [.save 34 27])
def place := (inspect ;;ₚ sign) ;;ₚ many 10 7

theorem signRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    Runs sc u sign x (setI x (x.index 34)
      (if x.index 33=x.index 25 then x.index 35 else x.index 27)) 4 := by
  by_cases e : x.index 33=x.index 25
  · rw [ite_eq_left e]
    exact (Runs.eq e (straight sc u x [.save 34 35]) _).mono (by decide)
  rw [ite_eq_right e]
  exact Runs.ne e (straight sc u x [.save 34 27]) _

abbrev tagsAt (n R : Nat) := tagBank (mark n R) (physical n)
abbrev TagFrame (n R : Nat) (x y : Ctrl F P) :=
  Keep x y 10 35 (tagsAt n R) (tagsAt n R+physical n)

theorem placeRun (sc : Scalars P) (c : Control u R B E x) (a : Face u.n R x B w routes k)
    (h : Fits u R w) (m : k∈w.cs) (vault : Vault sc u g w) (even : u.m%2=0)
    (q : Directory (mark u.n R) (physical u.n) x (desk u g w origin routes).s) :
    ∃y,Runs sc u place x y (16*physical u.n+37) ∧ Control u R (B+7) E y ∧
      TagFrame u.n R x y ∧
      ∀j<physical u.n,y.index (tagsAt u.n R+j)=
        if j=grand u+k then encode (marker u w j) else x.index (tagsAt u.n R+j) := by
  obtain ⟨v,e,f⟩ := inspectRun sc c a h m
  have marker := admitted vault even m q (h.buds _ m)
  have r := signRun sc u v
  rw [f.loc,f.name,f.actual,f.who,f.zero,←marker] at r
  have lo := h.room
  have lim := h.bound _ m
  have above : 128≤tagsAt u.n R := by unfold tagsAt tagBank mark;omega
  have addr : tag u R k=tagsAt u.n R+(grand u+k) := rfl
  let b := setI v (tag u R k) (encode (PortChart.Exit.Reopen.marker u w (grand u+k)))
  have bc : Control u R B E b := f.setup.move
    (fun _ l _=>set_ne _ _ (by rw [addr];omega))
  obtain ⟨y,mr,d,keep,field,val,res⟩:=bc.advance sc
  refine ⟨y,((e.seq r).seq mr).mono (by omega),d,
    ⟨?_,field.trans f.quiet.field,val.trans f.quiet.val,res.trans f.quiet.res⟩,?_⟩
  · intro i l b'
    rw [keep _ (by omega)];unfold b
    rw [set_ne _ _ (by rw [addr];omega)]
    exact f.quiet.same _ (by omega)
  intro j l
  rw [keep _ (by omega)]
  unfold b
  rw [addr]
  by_cases eq : j=grand u+k
  · subst j;rw [ite_eq_left rfl,set_eq]
  rw [ite_eq_right eq,set_ne _ _ (by omega)]
  exact f.quiet.same _ (by omega)

theorem tagAlter (h : TagFrame n R x y) : Alter n R x y := by
  refine ⟨?_,h.field,h.val,h.res⟩
  intro i l b
  exact h.same _ (by omega) (by have := b.1;unfold tagsAt tagBank;omega)

theorem tagDirectory (h : TagFrame n R x y) (lo : 128≤R) {s : Book P}
    (q : Directory (mark n R) (physical n) x s) :
    Directory (mark n R) (physical n) y s :=
  h.directory (by unfold mark;omega) (by unfold PortArm.limit tagsAt tagBank;omega) q

#print axioms signRun
#print axioms placeRun
#print axioms tagAlter
#print axioms tagDirectory

end PortSeat
