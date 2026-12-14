import PortSeatDescending
/-! One-time physical installation of the non-aliasing pointer table. -/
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
open PortGauge.Trim.Pack (Numbered)
variable {s₀ : FiveStore.Store F} {d₀ : PortPivot.Bid}
variable {storage : Nat→Nat→List Nat}
open PortGauge.Trim.Pack (Finished)
open PortBatchArchive (Banks)
theorem Down.run (sc : Scalars P) (u : Input F P) (a : Down x n R H)
    (lo : 49≤table n R) (l : H≤physical n) :
    ∃y,Runs sc u descendHooks x y (H*(physical n*8+12)+1) ∧
      Keep x y 10 39 (table n R) (table n R+2*H) ∧
      (∀k<H,y.index (table n R+2*k)=freshStripe n R k) ∧
      (∀k<H,y.index (table n R+2*k+1)=freshMask n R k) := by
  induction H generalizing x with
  | zero =>
    have done : test x (.le 33 10):=by rw [test,a.zero,a.count];omega
    exact ⟨x,(Runs.stop sc u done fillOne).mono (by omega),
      ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩,fun _ m=>False.elim (by omega),fun _ m=>False.elim (by omega)⟩
  | succ k ih =>
    have go : ¬test x (.le 33 10):=by rw [test,a.zero,a.count];omega
    obtain ⟨v,p,b,f,x₀,x₁⟩:=a.one sc u lo (by omega)
    obtain ⟨y,q,g,y₀,y₁⟩:=ih b (by omega)
    refine ⟨y,(Runs.again go p q).mono (by rw [Nat.succ_mul];omega),
      ⟨fun i f₀ f₁=>(g.same _ f₀ (by omega)).trans (f.same _ f₀ (by omega)),g.field.trans f.field,
        g.val.trans f.val,g.res.trans f.res⟩,?_,?_⟩
    · intro i m
      by_cases h : i=k
      · subst i;exact (g.same _ (by omega) (by omega)).trans x₀
      exact y₀ _ (by omega)
    intro i m
    by_cases h : i=k
    · subst i;exact (g.same _ (by omega) (by omega)).trans x₁
    exact y₁ _ (by omega)

def installLocator (t : Table) := ((locate t ;;ₚ arm) ;;ₚ halfWay) ;;ₚ descendHooks
def installFee (n : Nat) := 1320*(physical n*(physical n*width n))

theorem installBound (pos : 0<n) (sz : 2*H=physical n) :
    vaultFee n+(physical n*35+7)+(H*(physical n*8+8)+1)+(H*(physical n*8+12)+1)≤installFee n := by
  have a : 64≤physical n:=by unfold physical;omega
  have b:=Nat.mul_le_mul_right (physical n) a
  have c:=Nat.mul_le_mul_left (physical n) (Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos pos))
  have d:=Nat.mul_le_mul_right (physical n) (show H≤physical n by omega)
  unfold vaultFee installFee
  simp only [Nat.mul_add,←Nat.mul_assoc H (physical n) 8]
  omega

theorem installLocatorRun (sc : Scalars P) (sp : Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n) :
    ∃y,Runs sc u (installLocator t) x y (installFee u.n) ∧
      Keep x y 10 48 (table u.n R) (handle u.n R) ∧ Locator y u.n R := by
  have pos:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have a : 64≤physical u.n:=by unfold physical;omega
  have m : 2*(32*u.n)=physical u.n:=by unfold physical;omega
  have low : 49≤table u.n R:=by unfold table;omega
  obtain ⟨b,j,g,d,l⟩:=locateRun sc sp ar dim inner
  obtain ⟨v,p,f,h⟩:=armRun sc u ((g.same _ (by decide)).trans dim) d l
  obtain ⟨w,q,e,i⟩:=halfWayRun sc u h m
  have start : Down w u.n R (32*u.n):=by
    have eq : physical u.n-32*u.n=32*u.n:=by omega
    exact ⟨i.dim,i.zero,by rw [eq,i.dep],by rw [eq,i.target],
      by rw [i.head];unfold handle table;omega,i.count⟩
  obtain ⟨y,s,o,r,c⟩:=start.run sc u low (by omega)
  refine ⟨y,(((j.seq p).seq q).seq s).mono (installBound pos m),
    ⟨?_,o.field.trans (e.field.trans (f.field.trans g.field)),
    o.val.trans (e.val.trans (f.val.trans g.val)),o.res.trans (e.res.trans (f.res.trans g.res))⟩,
    ⟨fun i l=>r _ (by omega),fun i l=>c _ (by omega)⟩⟩
  intro i b d
  have h : i<10∨39<i:=by omega
  rw [o.same _ h (by unfold handle table at *;omega),e.same _ h,f.same _ h,g.same _ h]
#print axioms Down.run
#print axioms installBound
#print axioms installLocatorRun

end PortSeat
