import PortSeatOrders
/-! Count back two square windows from the alias table using legal unit steps only. -/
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

def retreats := block [.dec 30,.dec 30,.dec 27,.inc 11]
def rewind := block [.lit 11 0] ;;ₚ loop (.le 1 11) retreats

structure Window (x y : Ctrl F P) (l : Nat) : Prop where
  post : y.index 30=x.index 30-2*l
  old : y.index 27=x.index 27-l
  keep : ∀i,i≠11→i≠27→i≠30→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem rewindRun (sc : Scalars P) (u : Input F P) (d : x.index 1=N) :
    ∃y,Runs sc u rewind x y (N*6+2) ∧ Window x y N := by
  let z:=setI x 11 0
  have g : Runs sc u (block [.lit 11 0]) x z 1:=straight sc u x _
  let Inv (i : Nat) (y : Ctrl F P) := Window x y i ∧ y.index 11=i
  have start : Inv 0 z := by
    refine ⟨⟨?_,?_,fun _ l _ _=>set_ne _ _ l,rfl,rfl,rfl⟩,rfl⟩ <;> rfl
  have step (i) (h : i<N) (y : Ctrl F P) (p : Inv i y) :
      ¬test y (.le 1 11) ∧ ∃v,Runs sc u retreats y v 4 ∧ Inv (i+1) v := by
    let v:=after sc y [.dec 30,.dec 30,.dec 27,.inc 11]
    refine ⟨?_,v,straight sc u y _,⟨?_,?_,?_,p.1.field,p.1.val,p.1.res⟩,?_⟩
    · rw [test,p.1.keep _ (by decide) (by decide) (by decide),d,p.2];omega
    · change y.index 30-1-1=_
      rw [p.1.post];omega
    · change y.index 27-1=_
      rw [p.1.old];omega
    · intro j a b c
      simp only [v,after,act]
      repeat rw [set_ne _ _ (by omega)]
      exact p.1.keep _ a b c
    change y.index 11+1=_
    rw [p.2]
  have done (y) (p : Inv N y) : test y (.le 1 11):=by
    rw [test,p.1.keep _ (by decide) (by decide) (by decide),d,p.2];exact Nat.le_refl _
  obtain ⟨y,q,f⟩:=iterate Inv start step done
  exact ⟨y,(g.seq q).mono (by omega),f.1⟩

def reverseSquare := block [.mov 30 26,.mov 27 26,.lit 10 0] ;;ₚ
  loop (.le 1 10) (rewind ;;ₚ block [.inc 10])

structure Squares (x y : Ctrl F P) (T N l : Nat) : Prop where
  post : y.index 30=T-2*(l*N)
  old : y.index 27=T-l*N
  cnt : y.index 10=l
  keep : ∀i,i≠10→i≠11→i≠27→i≠30→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem reverseRun (sc : Scalars P) (u : Input F P) (d : x.index 1=N) (top : x.index 26=T) :
    ∃y,Runs sc u reverseSquare x y (N*(N*6+5)+4) ∧ Squares x y T N N := by
  let z:=after sc x [.mov 30 26,.mov 27 26,.lit 10 0]
  have g : Runs sc u (block [.mov 30 26,.mov 27 26,.lit 10 0]) x z 3:=straight sc u x _
  let Inv (i : Nat) (y : Ctrl F P) := Squares x y T N i
  have start : Inv 0 z := by
    refine ⟨?_,?_,rfl,?_,rfl,rfl,rfl⟩
    · change x.index 26=_
      rw [top,Nat.zero_mul,Nat.mul_zero,Nat.sub_zero]
    · change x.index 26=_
      rw [top,Nat.zero_mul,Nat.sub_zero]
    intro j a b c e
    simp only [z,after,act];repeat rw [set_ne _ _ (by omega)]
  have dim (y : Ctrl F P) (i : Nat) (p : Inv i y) : y.index 1=N :=
    (p.keep _ (by decide) (by decide) (by decide) (by decide)).trans d
  have step (i) (h : i<N) (y : Ctrl F P) (p : Inv i y) :
      ¬test y (.le 1 10) ∧ ∃v,Runs sc u (rewind ;;ₚ block [.inc 10]) y v (N*6+3) ∧ Inv (i+1) v := by
    obtain ⟨v,r,b⟩:=rewindRun sc u (dim _ _ p)
    have one : Runs sc u (block [.inc 10]) v (setI v 10 (v.index 10+1)) 1:=straight sc u v _
    refine ⟨?_,_,r.seq one,?_,?_,?_,?_,b.field.trans p.field,b.val.trans p.val,b.res.trans p.res⟩
    · rw [test,p.cnt,dim _ _ p];omega
    · rw [set_ne _ _ (by decide),b.post,p.post,Nat.succ_mul i N];omega
    · rw [set_ne _ _ (by decide),b.old,p.old,Nat.succ_mul];omega
    · rw [set_eq,b.keep _ (by decide) (by decide) (by decide),p.cnt]
    intro j a₁ a₂ a₃ a₄
    rw [set_ne _ _ a₁,b.keep _ a₂ a₃ a₄,p.keep _ a₁ a₂ a₃ a₄]
  have done (y) (p : Inv N y) : test y (.le 1 10):=by
    rw [test,p.cnt,dim _ _ p];exact Nat.le_refl _
  obtain ⟨y,q,f⟩:=iterate Inv start step done
  exact ⟨y,(g.seq q).mono (by change 3+(N*(N*6+5)+1)≤_;omega),f⟩
#print axioms rewindRun
#print axioms reverseRun

end PortSeat
