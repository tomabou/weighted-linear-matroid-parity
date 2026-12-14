import PortSeatLamp
/-! A synchronized raw mask, inverse site, visibility, and destination pass. -/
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

theorem modeMove (a : mode x pick) (p : y.index 34=x.index 34) (q : y.index 35=x.index 35) :
    mode y pick := by
  cases pick with
  | none => exact p.trans a
  | some r => exact ⟨p.trans a.1,q.trans a.2⟩

structure Pen (x : Ctrl F P) (M I V O d i : Nat) (pick : Option Nat) : Prop where
  mark : x.index 32=M+i
  tip : x.index 33=d
  style : mode x pick
  atRaw : x.index 36=I+i
  visible : x.index 37=V+i
  target : x.index 38=O+i
  cursor : x.index 39=i
  zero : x.index 40=0

def reading := block [.get 41 32,.get 42 37] ;;ₚ lamp

theorem readRun (sc : Scalars P) (u : Input F P) (p : Pen x M I V O (tip w k) i pick)
    (lo : 49≤V) (ii : 49≤I)
    (on : x.index (V+i)=(vis i).toNat) (bit : x.index (M+i)=(w.sets k i).toNat)
    (a : stencil w routes vis k pick)
    (look : pick=none → w.sets k i=true →
      49≤x.index (I+i) ∧ x.index (x.index (I+i))=(decide (i∈routes k)).toNat) :
    ∃y,Runs sc u reading x y 15 ∧ Untouched x y 41 43 ∧
      y.index 42=(shine w routes vis k i).toNat := by
  let z:=after sc x [.get 41 32,.get 42 37]
  have g : Runs sc u (block [.get 41 32,.get 42 37]) x z 2:=straight sc u _ _
  have same (j : Nat) (l : j<41 ∨ 42<j) : z.index j=x.index j := by
    simp only [z,after,act];repeat rw [set_ne _ _ (by omega)]
  have ready : z.index 42=(vis i).toNat := by
    change (setI x 41 _).index (x.index 37)=_
    rw [p.visible,set_ne _ _ (by omega),on]
  have mask : z.index 41=(w.sets k i).toNat := by
    change x.index (x.index 32)=_
    rw [p.mark,bit]
  have access (e : pick=none) (s : w.sets k i=true) :
      49≤z.index (z.index 36) ∧ z.index (z.index (z.index 36))=(decide (i∈routes k)).toNat := by
    have m:=look e s
    rw [same 36 (by decide),p.atRaw,same _ (by omega),same _ (by omega)]
    exact m
  obtain ⟨y,r,f,b⟩:=lampRun sc u (x:=z) p.cursor p.tip p.zero
    (modeMove p.style rfl rfl) ready mask a access
  exact ⟨y,g.seq r,⟨fun i l=>(f.same _ (by omega)).trans (same _ (by omega)),
    f.field,f.val,f.res⟩,b⟩

def draw := block [.save 37 42,.save 38 42]
def advance := block [.inc 32,.inc 36,.inc 37,.inc 38,.inc 39]
def stroke := reading ;;ₚ (draw ;;ₚ advance)

structure Stroke (x y : Ctrl F P) (V O i : Nat) : Prop where
  keep : ∀j,j<32 ∨ 43<j → j≠V+i → j≠O+i → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem drawRun (sc : Scalars P) (u : Input F P) (p : Pen x M I V O d i pick)
    (lo : 49≤O) (sep : O+i<V) :
    ∃y,Runs sc u (draw ;;ₚ advance) x y 7 ∧ Stroke x y V O i ∧
      Pen y M I V O d (i+1) pick ∧ y.index (V+i)=x.index 42 ∧ y.index (O+i)=x.index 42 := by
  let b:=setI (setI x (V+i) (x.index 42)) (O+i) (x.index 42)
  have g : Runs sc u draw x b 2 := by
    have t:=straight sc u x [.save 37 42,.save 38 42]
    simp only [after,act,p.visible] at t
    rw [set_ne _ _ (show 38≠V+i by omega),set_ne _ _ (show 42≠V+i by omega),p.target] at t
    exact t
  have same (j : Nat) (l : j≠V+i) (m : j≠O+i) : b.index j=x.index j := by
    unfold b;rw [set_ne _ _ m,set_ne _ _ l]
  let y:=after sc b [.inc 32,.inc 36,.inc 37,.inc 38,.inc 39]
  have q : Runs sc u advance b y 5:=straight sc u b _
  have f (j : Nat) (r : j<32 ∨ 32<j ∧ j<36 ∨ 39<j) : y.index j=b.index j := by
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
  have e (j : Nat) (l : j<49) : b.index j=x.index j:=same _ (by omega) (by omega)
  have k (j : Nat) (l : 33≤j ∧ j<36 ∨ 39<j ∧ j<49) : y.index j=x.index j:=
    (f _ (by omega)).trans (e _ (by omega))
  refine ⟨y,g.seq q,⟨fun i l a r=>(f _ (by omega)).trans (same _ a r),rfl,rfl,rfl⟩,
    ⟨?_,(k _ (by decide)).trans p.tip,modeMove p.style (k _ (by decide)) (k _ (by decide)),?_,?_,?_,?_,
      (k _ (by decide)).trans p.zero⟩,?_,?_⟩
  · change b.index 32+1=_;rw [e _ (by decide),p.mark];omega
  · change b.index 36+1=_;rw [e _ (by decide),p.atRaw];omega
  · change b.index 37+1=_;rw [e _ (by decide),p.visible];omega
  · change b.index 38+1=_;rw [e _ (by decide),p.target];omega
  · change b.index 39+1=_;rw [e _ (by decide),p.cursor]
  · rw [f _ (by omega)];unfold b;rw [set_ne _ _ (by omega),set_eq]
  rw [f _ (by omega)];unfold b;rw [set_eq]
#print axioms modeMove
#print axioms readRun
#print axioms drawRun

end PortSeat
