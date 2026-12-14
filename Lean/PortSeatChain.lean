import PortSeatLatch
/-! Bidirectional low-address handoff: pull old immutable route starts, or publish them at the compact buds. -/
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
structure Linked (way : Bool) (x y : Ctrl F P) (G B : Nat) (xs : List Nat) : Prop where
  keep : ∀j,j<11 ∨ 24<j → (∀i (hi : i<xs.length),j≠toCell way G xs[i] (B+7*i)) → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  hit : ∀i (hi : i<xs.length),y.index (toCell way G xs[i] (B+7*i))=
    x.index (fromCell way G xs[i] (B+7*i))

theorem Linked.cons (h : Linked way y z G (B+7) xs) (c : Click way x y G d B)
    (lo : 49≤G) (sep : G+d<B) (fresh : way=true → d∉xs) (rest : ∀i∈xs,G+i<B) :
    Linked way x z G B (d::xs) := by
  refine ⟨?_,h.field.trans c.field,h.val.trans c.val,h.res.trans c.res,?_⟩
  · intro j w a
    refine (h.keep j w ?_).trans (c.keep j w ?_)
    · intro i hi
      have q:=a (i+1) (by simpa only [List.length_cons,Nat.succ_lt_succ_iff])
      rw [List.getElem_cons_succ,Nat.mul_succ,show B+(7*i+7)=B+7+7*i by omega] at q
      exact q
    simpa only [List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero] using! a 0 (by simp)
  intro i hi
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero]
    refine (h.keep _ ?_ ?_).trans c.hit
    · unfold toCell;split <;>omega
    intro i hi
    have mem:=List.getElem_mem (l:=xs) hi
    cases way
    · simp only [toCell,Bool.false_eq_true,ite_false];omega
    have ne : d≠xs[i]:=fun e=>fresh rfl (e ▸ mem)
    simp only [toCell,ite_true];omega
  | succ i =>
    rw [List.getElem_cons_succ,Nat.mul_succ,show B+(7*i+7)=B+7+7*i by omega]
    refine (h.hit i _).trans (c.keep _ ?_ ?_)
    · unfold fromCell;split <;>omega
    have a:=rest _ (List.getElem_mem (l:=xs) (n:=i) (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using! hi))
    cases way <;>simp only [fromCell,toCell,Bool.false_eq_true,ite_false,ite_true] <;>omega

def chain (way : Bool) := loop (.le 23 22) (latch way)

theorem chainRun (sc : Scalars P) (u : Input F P) (way : Bool)
    (p : Pin x G B E D) (lo : 49≤G) (sep : G+N≤B) (endAt : B+7*xs.length=E)
    (start : if way then D=B+6 else E≤D)
    (names : ∀i (hi : i<xs.length),x.index (D+pitch way*i)=xs[i])
    (bound : ∀d∈xs,d<N) (unique : way=true → xs.Nodup) :
    ∃y,Runs sc u (chain way) x y (xs.length*(N*4+24)+1) ∧ Linked way x y G B xs := by
  induction xs generalizing x B D with
  | nil =>
    rw [List.length_nil] at endAt ⊢
    have done : test x (.le 23 22):=by rw [test,p.stop,p.card];omega
    exact ⟨x,(Runs.stop sc u done (latch way)).mono (by omega),
      ⟨fun _ _ _=>rfl,rfl,rfl,rfl,fun _ m=>False.elim (by simp at m)⟩⟩
  | cons d xs ih =>
    rw [List.length_cons] at endAt
    have go : ¬test x (.le 23 22):=by rw [test,p.stop,p.card];omega
    have key : x.index D=d:=by
      simpa only [List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero] using! names 0 (by simp)
    have small:=bound d (by simp)
    have low : B≤D:=by split at start <;>omega
    obtain ⟨v,a,c,p'⟩:=latchRun sc u way p key lo (by omega) (by omega)
    have survive : ∀i (hi : i<xs.length),v.index (D+pitch way+pitch way*i)=xs[i]:=by
      intro i hi
      rw [c.keep _ (by omega) (by cases way <;>simp only [toCell,pitch,Bool.false_eq_true,ite_false,ite_true] at start ⊢ <;>omega)]
      have e:=names (i+1) (by simp only [List.length_cons,Nat.succ_lt_succ_iff,hi])
      rw [List.getElem_cons_succ,Nat.mul_succ] at e
      rwa [show D+pitch way+pitch way*i=D+(pitch way*i+pitch way) by omega]
    obtain ⟨y,r,h⟩:=ih p' (by omega) (by omega)
      (by cases way <;>simp only [Bool.false_eq_true,ite_false,ite_true,pitch] at start ⊢ <;>omega)
      survive (fun i hi=>bound _ (List.mem_cons_of_mem _ hi))
      (fun w=>(List.nodup_cons.mp (unique w)).2)
    refine ⟨y,(Runs.again go a r).mono ?_,h.cons c lo (by omega)
      (fun w=>(List.nodup_cons.mp (unique w)).1) (fun i hi=>by have :=bound _ (List.mem_cons_of_mem d hi);omega)⟩
    rw [List.length_cons,Nat.succ_mul];omega

theorem Linked.readKeep (h : Linked false x y G B xs) (endAt : B+7*xs.length=E) :
    Shift x y G G B E := by
  refine ⟨?_,h.field,h.val,h.res⟩
  intro j l _ m
  apply h.keep j (by omega)
  intro i hi
  change j≠B+7*i+1
  omega

theorem Linked.writeKeep (h : Linked true x y G B xs) (bound : ∀d∈xs,d<N) :
    Keep x y 11 24 G (G+N) := by
  refine ⟨?_,h.field,h.val,h.res⟩
  intro j l m
  apply h.keep j l
  intro i hi
  change j≠G+xs[i]
  have b:=bound xs[i] (List.getElem_mem hi)
  omega
#print axioms Linked.cons
#print axioms chainRun
#print axioms Linked.readKeep
#print axioms Linked.writeKeep

end PortSeat
