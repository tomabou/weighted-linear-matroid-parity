import PortSeatFace
/-! A current cut owns its whole cabin. Its bud and recorded routes, and only those, are idle seats. -/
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
def replace (c : Nat) := block [.mov 31 25,.lit 32 c]
def decideSeat :=
  equal 20 26 (replace 2)
    (fork (.le 29 27) skip (fork (.le 30 27) (replace 0) (replace 2)))

theorem decideRun (sc : Scalars P) (u : Input F P)
    (idx : x.index 20=i) (d : x.index 26=bud w k) (zero : x.index 27=0)
    (on : x.index 29=(w.sets k i).toNat)
    (eligible : w.sets k i=true→x.index 30=(decide (i∈routes k)).toNat) :
    ∃y,Runs sc u decideSeat x y 10 ∧ Untouched x y 31 32 ∧
      y.index 31=(if cabin w k i then x.index 25 else x.index 31) ∧
      y.index 32=(if cabin w k i then localCode w routes k i else x.index 32) := by
  have go (c : Nat) : ∃y,Runs sc u (replace c) x y 2 ∧ Untouched x y 31 32 ∧
      y.index 31=x.index 25 ∧ y.index 32=c :=
    ⟨_,straight sc u x [.mov 31 25,.lit 32 c],
      ⟨fun _ b=>(set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)),rfl,rfl,rfl⟩,rfl,rfl⟩
  by_cases b : i=bud w k
  · obtain ⟨y,l,g,v,e⟩ := go 2
    refine ⟨y,(Runs.eq (by rw [idx,d,b]) l _).mono (by decide),g,?_,?_⟩
    · simp [cabin,b,v]
    simp [cabin,localCode,b,e]
  have ne : x.index 20≠x.index 26 := by rw [idx,d];exact b
  cases bit : w.sets k i with
  | false =>
    have h : test x (.le 29 27) := by rw [test,on,zero,bit];decide
    refine ⟨x,(Runs.ne ne (Runs.yes h (Runs.skip sc u x) _) _).mono (by decide),
      ⟨fun _ _=>rfl,rfl,rfl,rfl⟩,?_,?_⟩ <;> simp [cabin,bit,b]
  | true =>
    have h : ¬test x (.le 29 27) := by rw [test,on,zero,bit];decide
    by_cases r : i∈routes k
    · have ready : ¬test x (.le 30 27) := by rw [test,eligible bit,zero,decide_eq_true r];decide
      obtain ⟨y,l,g,v,e⟩ := go 2
      refine ⟨y,(Runs.ne ne (Runs.no h (Runs.no ready l _) _) _).mono (by decide),g,?_,?_⟩
      · simp [cabin,bit,v]
      simp [cabin,bit,localCode,r,e]
    have off : test x (.le 30 27) := by rw [test,eligible bit,zero,decide_eq_false r];decide
    obtain ⟨y,l,g,v,e⟩ := go 0
    refine ⟨y,(Runs.ne ne (Runs.no h (Runs.yes off l _) _) _).mono (by decide),g,?_,?_⟩
    · simp [cabin,bit,v]
    simp [cabin,bit,localCode,r,b,e]

def sample : List Atom := [.get 29 23,.get 30 24,.get 31 21,.get 32 22]
def mix := block sample ;;ₚ decideSeat

theorem mixRun (sc : Scalars P) (u : Input F P)
    (idx : x.index 20=i) (d : x.index 26=bud w k) (zero : x.index 27=0)
    (s : 49≤x.index 21) (r : 49≤x.index 22) (f : 49≤x.index 24)
    (on : x.index (x.index 23)=(w.sets k i).toNat)
    (eligible : w.sets k i=true→x.index (x.index 24)=(decide (i∈routes k)).toNat) :
    ∃y,Runs sc u mix x y 14 ∧ Untouched x y 29 32 ∧
      y.index 31=(if cabin w k i then x.index 25 else x.index (x.index 21)) ∧
      y.index 32=(if cabin w k i then localCode w routes k i else x.index (x.index 22)) := by
  let z := after sc x sample
  have a : Untouched x z 29 32 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j lo;simp only [z,sample,after,act];repeat rw [set_ne _ _ (by omega)]
  have c : z.index 30=x.index (x.index 24) := by
    change (setI x 29 (x.index (x.index 23))).index (x.index 24)=_
    rw [set_ne _ _ (by omega)]
  have first : z.index 31=x.index (x.index 21) := by
    simp [z,sample,after,act,setI,put,show x.index 21≠29 by omega,show x.index 21≠30 by omega]
  have next : z.index 32=x.index (x.index 22) := by
    simp [z,sample,after,act,setI,put,show x.index 22≠29 by omega,show x.index 22≠30 by omega,show x.index 22≠31 by omega]
  obtain ⟨y,p,m,h,k⟩ := decideRun sc u (x:=z) idx d zero on
    (fun h=>c.trans (eligible h))
  exact ⟨y,(straight sc u x sample).seq p,⟨fun i l=>(m.same i (by omega)).trans (a.same i l),
    m.field,m.val,m.res⟩,by rw [h,first,a.same 25 (by decide)],by rw [k,next]⟩

#print axioms decideRun
#print axioms mixRun

end PortSeat
