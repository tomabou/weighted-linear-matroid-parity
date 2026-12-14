import PortSeatFeed
/-! Advance a seven-word card in place and install its immutable route pointer at offset 1 only. -/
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

def jumpLog := fork (.le 23 22) (block [.inc 25]) skip

def advanceLog (B J A : Nat) := if J≤B then A+1 else A

theorem jumpLogRun (sc : Scalars P) (u : Input F P) (p : Pegs x N B J E A T U I V O) :
    ∃y,Runs sc u jumpLog x y 3 ∧ Untouched x y 25 25 ∧
      Pegs y N B J E (advanceLog B J A) T U I V O := by
  by_cases e : J≤B
  · have g : test x (.le 23 22):=by rw [test,p.fresh,p.card];exact e
    have a : Runs sc u (block [.inc 25]) x (setI x 25 (x.index 25+1)) 1:=straight sc u x _
    rw [advanceLog,ite_eq_left e]
    exact ⟨_,(Runs.yes g a _).mono (by decide),⟨fun _ m=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,
      p.dim,p.card,p.fresh,p.endCard,congrArg (·+1) p.selector,p.map,p.raw,p.lookup,p.visible,p.post⟩
  have g : ¬test x (.le 23 22):=by rw [test,p.fresh,p.card];exact e
  rw [advanceLog,ite_eq_right e]
  exact ⟨_,(Runs.no g (Runs.skip sc u x) _).mono (by decide),⟨fun _ _=>rfl,rfl,rfl,rfl⟩,p⟩

open PortChart.Replay (many manyRun)
def closeOps : List Atom := [.mov 31 22,.inc 31,.save 31 30,.mov 30 38]

def closeCard := jumpLog ;;ₚ (block closeOps ;;ₚ many 22 7)

theorem closeRun (sc : Scalars P) (u : Input F P) (p : Pegs x N B J E A T U I V O)
    (lo : 49≤B) (endAt : x.index 38=O+N) :
    ∃y,Runs sc u closeCard x y 14 ∧
      PortArm.Stack.Keep x y 22 31 (B+1) (B+2) ∧
      Pegs y N (B+7) J E (advanceLog B J A) T U I V (O+N) ∧ y.index (B+1)=O := by
  obtain ⟨z,e,f,g⟩:=jumpLogRun sc u p
  let b:=setI (setI (setI z 31 B) 31 (B+1)) (B+1) O
  let a:=setI b 30 (b.index 38)
  have d : Runs sc u (block closeOps) z a 4:=by
    have s:=straight sc u z closeOps
    let h:=setI (setI (setI z 31 (z.index 22)) 31 (z.index 22+1))
      (z.index 22+1) (z.index 30)
    change Runs _ _ _ _ (setI h 30 (h.index 38)) _ at s
    unfold h at s
    rw [g.card,g.post] at s
    exact s
  let y:=setI a 22 (a.index 22+7)
  have step:=manyRun sc u a 22 7
  have keep (i : Nat) (l : i≠22) (m : i≠30) : y.index i=b.index i := by
    unfold y a
    rw [set_ne _ _ l,set_ne _ _ m]
  have same (i : Nat) (l : i≠31) (m : i≠B+1) : b.index i=z.index i := by
    unfold b;rw [set_ne _ _ m,set_ne _ _ l,set_ne _ _ l]
  have short (i : Nat) (m : i=1 ∨ 23≤i ∧ i≤29) : y.index i=z.index i :=
    (keep _ (by omega) (by omega)).trans (same _ (by omega) (by omega))
  refine ⟨y,e.seq (d.seq step),⟨?_,f.field,f.val,f.res⟩,⟨(short _ (by decide)).trans g.dim,?_,
    (short _ (by decide)).trans g.fresh,(short _ (by decide)).trans g.endCard,
    (short _ (by decide)).trans g.selector,(short _ (by decide)).trans g.map,
    (short _ (by decide)).trans g.raw,(short _ (by decide)).trans g.lookup,
    (short _ (by decide)).trans g.visible,?_⟩,?_⟩
  · intro j l m
    rw [keep _ (by omega) (by omega),same _ (by omega) (by omega),f.same _ (by omega)]
  · change b.index 22+7=_
    rw [same _ (by decide) (by omega),g.card]
  · change b.index 38=_
    rw [same _ (by decide) (by omega),f.same _ (by decide),endAt]
  rw [keep _ (by omega) (by omega)];unfold b;rw [set_eq]
#print axioms jumpLogRun
#print axioms closeRun

end PortSeat
