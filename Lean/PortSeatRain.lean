import PortSeatRender
/-! All mask rows and old visibility addresses stay resident throughout the bounded focus loop. -/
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
variable {O : Nat}
def rain := loop (.le 1 20) dot

def safe (j : Nat) := j<20 ∨ 24<j ∧ j<29 ∨ 32<j

structure Paint (x y : Ctrl F P) (T A i : Nat) : Prop where
  keep : ∀j,safe j → (∀r<i,j≠slot T r) → j<A ∨ A+i≤j → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Art (x y : Ctrl F P) (T A O : Nat) (w : Books P) (routes : Nat→List Nat) (k i : Nat)
    : Prop extends Paint x y T A i where
  owner : ∀j<i,y.index (slot T j)=(if cabin w k j then O else x.index (slot T j))
  seat : ∀j<i,y.index (A+j)=(if cabin w k j then localCode w routes k j else x.index (A+j))

theorem Paint.small (h : Paint x y T A i) (lo : 49≤T) (hi : T+2*i≤A) (s : safe j) (l : j<49) :
    y.index j=x.index j :=
  h.keep j s (fun _ _=>by unfold slot;omega) (by omega)

theorem Art.next (b : Art x y T A O w routes k i) (lo : 49≤T) (sep : T+2*N≤A)
    (lt : i<N) (f : Touch y z T A i)
    (one : z.index (slot T i)=(if cabin w k i then O else y.index (slot T i)))
    (two : z.index (A+i)=(if cabin w k i then localCode w routes k i else y.index (A+i))) :
    Art x z T A O w routes k (i+1) := by
  refine ⟨⟨?_,f.field.trans b.field,f.val.trans b.val,f.res.trans b.res⟩,?_,?_⟩
  · intro j r k l
    exact (f.keep _ r (k i (by omega)) (by omega)).trans
      (b.keep _ r (fun _ m=>k _ (by omega)) (by omega))
  · intro j l
    by_cases e : j=i
    · subst j
      rw [one,b.keep _ (by unfold slot safe;omega) (by intros;unfold slot;omega)
        (by unfold slot;omega)]
    rw [f.keep _ (by unfold slot;omega) (by unfold slot;omega) (by unfold slot;omega),
      b.owner _ (by omega)]
  intro j l
  by_cases e : j=i
  · subst j
    rw [two,b.keep _ (by unfold safe;omega) (by intros;unfold slot;omega) (by omega)]
  rw [f.keep _ (by omega) (by unfold slot;omega) (by omega),b.seat _ (by omega)]

theorem rainRun (sc : Scalars P) (u : Input F P) (h : Brush x T A M L O (bud w k) 0)
    (dim : x.index 1=N) (lo : 49≤T) (sep : T+2*N≤A) (hi : A+N≤M) (on : A+N≤L)
    (mask : ∀i<N,x.index (M+i)=(w.sets k i).toNat)
    (lit : ∀i<N,w.sets k i=true → x.index (L+i)=(decide (i∈routes k)).toNat) :
    ∃y,Runs sc u rain x y (N*24+1) ∧ Art x y T A O w routes k N := by
  let I (i : Nat) (y : Ctrl F P) := Brush y T A M L O (bud w k) i ∧
    Art x y T A O w routes k i
  have init : I 0 x :=
    ⟨h,⟨⟨fun _ _ _ _=>rfl,rfl,rfl,rfl⟩,fun _ l=>False.elim (by omega),
      fun _ l=>False.elim (by omega)⟩⟩
  have step (i) (l : i<N) (y : Ctrl F P) (r : I i y) :
      ¬test y (.le 1 20) ∧ ∃z,Runs sc u dot y z 22 ∧ I (i+1) z := by
    have m : y.index (M+i)=x.index (M+i) :=
      r.2.keep _ (by unfold safe;omega) (by intros;unfold slot;omega) (by omega)
    have e : y.index (L+i)=x.index (L+i) :=
      r.2.keep _ (by unfold safe;omega) (by intros;unfold slot;omega) (by omega)
    obtain ⟨z,t,s,a,b,c⟩:=dotRun sc u (routes:=routes) r.1 lo (by unfold slot;omega)
      (by omega) (m.trans (mask i l)) (fun d=>e.trans (lit i l d))
    refine ⟨?_,z,t,a,r.2.next lo sep l s b c⟩
    rw [test,r.1.n,r.2.small lo (by omega) (by unfold safe;omega) (by omega),dim];omega
  have done (y) (r : I N y) : test y (.le 1 20) := by
    rw [test,r.1.n,r.2.small lo sep (by unfold safe;omega) (by omega),dim];omega
  obtain ⟨y,p,d⟩:=iterate I init step done
  exact ⟨y,p,d.2⟩

#print axioms Paint.small
#print axioms Art.next
#print axioms rainRun

end PortSeat
