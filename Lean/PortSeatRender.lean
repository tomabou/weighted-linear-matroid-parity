import PortSeatPixel
/-! Stream through the two masks and update only the indicated owner and role slots. -/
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
def applySeat := block [.save 21 31,.save 22 32]
def stride := block [.inc 20,.inc 21,.inc 21,.inc 22,.inc 23,.inc 24]
def dot := mix ;;ₚ (applySeat ;;ₚ stride)

structure Brush (x : Ctrl F P) (T A M L O d i : Nat) : Prop where
  n : x.index 20=i
  atSlot : x.index 21=slot T i
  atWord : x.index 22=A+i
  atMask : x.index 23=M+i
  atList : x.index 24=L+i
  who : x.index 25=O
  donor : x.index 26=d
  zero : x.index 27=0

structure Touch (x y : Ctrl F P) (T A i : Nat) : Prop where
  keep : ∀j,j<20 ∨ 24<j ∧ j<29 ∨ 32<j → j≠slot T i → j≠A+i → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem applyRun (sc : Scalars P) (u : Input F P)
    (h : Brush x T A M L O d i) (lo : 49≤T) (ap : slot T i<A) :
    ∃y,Runs sc u (applySeat ;;ₚ stride) x y 8 ∧
      Touch x y T A i ∧ Brush y T A M L O d (i+1) ∧
      y.index (slot T i)=x.index 31 ∧ y.index (A+i)=x.index 32 := by
  have hi : 49≤slot T i := by unfold slot;omega
  let b := setI (setI x (slot T i) (x.index 31)) (A+i) (x.index 32)
  have e : Runs sc u applySeat x b 2 := by
    have z := straight sc u x [.save 21 31,.save 22 32]
    simp only [after,act,h.atSlot] at z
    rw [set_ne _ _ (show 22≠slot T i by omega),set_ne _ _ (show 32≠slot T i by omega),
      h.atWord] at z
    exact z
  have hold (j : Nat) (n : j<49) : b.index j=x.index j := by
    unfold b;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  let y := after sc b [.inc 20,.inc 21,.inc 21,.inc 22,.inc 23,.inc 24]
  have s : Runs sc u stride b y 6 := straight sc u b _
  have same (j : Nat) (r : j<20 ∨ 24<j) : y.index j=b.index j := by
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
  have frame : Touch x y T A i := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j r n m
    rw [same _ (by omega)]
    unfold b;rw [set_ne _ _ m,set_ne _ _ n]
  refine ⟨y,e.seq s,frame,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change b.index 20+1=_
      rw [hold _ (by decide),h.n]
    · change b.index 21+1+1=_
      rw [hold _ (by decide),h.atSlot];unfold slot;omega
    · change b.index 22+1=_
      rw [hold _ (by decide),h.atWord];omega
    · change b.index 23+1=_
      rw [hold _ (by decide),h.atMask];omega
    · change b.index 24+1=_
      rw [hold _ (by decide),h.atList];omega
    · exact (hold _ (by decide)).trans h.who
    · exact (hold _ (by decide)).trans h.donor
    exact (hold _ (by decide)).trans h.zero
  · rw [same _ (by omega)];unfold b;rw [set_ne _ _ (by omega),set_eq]
  rw [same _ (by omega)];unfold b;rw [set_eq]

theorem dotRun (sc : Scalars P) (u : Input F P)
    (h : Brush x T A M L O (bud w k) i) (lo : 49≤T) (ap : slot T i<A) (rl : 49≤L)
    (bit : x.index (M+i)=(w.sets k i).toNat)
    (lit : w.sets k i=true → x.index (L+i)=(decide (i∈routes k)).toNat) :
    ∃y,Runs sc u dot x y 22 ∧ Touch x y T A i ∧ Brush y T A M L O (bud w k) (i+1) ∧
      y.index (slot T i)=(if cabin w k i then O else x.index (slot T i)) ∧
      y.index (A+i)=(if cabin w k i then localCode w routes k i else x.index (A+i)) := by
  have hi : 49≤slot T i := by unfold slot;omega
  obtain ⟨b,p,f,b₁,b₂⟩:=mixRun sc u (routes:=routes) h.n h.donor h.zero
    (by rw [h.atSlot];omega) (by rw [h.atWord];omega) (by rw [h.atList];omega)
    (by rw [h.atMask];exact bit) (by rw [h.atList];exact lit)
  have g : Brush b T A M L O (bud w k) i :=
    ⟨(f.same _ (by decide)).trans h.n,(f.same _ (by decide)).trans h.atSlot,
      (f.same _ (by decide)).trans h.atWord,(f.same _ (by decide)).trans h.atMask,
      (f.same _ (by decide)).trans h.atList,(f.same _ (by decide)).trans h.who,
      (f.same _ (by decide)).trans h.donor,(f.same _ (by decide)).trans h.zero⟩
  obtain ⟨y,q,c,z,v₁,v₂⟩:=applyRun sc u g lo ap
  refine ⟨y,?_,⟨fun _ l a b=>(c.keep _ l a b).trans (f.same _ (by omega)),c.field.trans f.field,
    c.val.trans f.val,c.res.trans f.res⟩,z,by rw [v₁,b₁,h.who,h.atSlot],by rw [v₂,b₂,h.atWord]⟩
  exact p.seq q
#print axioms applyRun
#print axioms dotRun

end PortSeat
