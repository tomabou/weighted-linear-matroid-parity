import PortSeatLocate
/-! Populate the direct fresh-pair directory, descending in k and ascending in physical stripe. -/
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
def spillOps : List Atom := [.dec 32,.save 32 31,.dec 32,.save 32 30,.dec 33,.dec 33]
def spill := block spillOps
def fillOne := spill ;;ₚ basePair
def descendHooks := loop (.le 33 10) fillOne

theorem spillRun (sc : Scalars P) (u : Input F P) (j : x.index 32=J+2) (l : 49≤J) :
    ∃y,Runs sc u spill x y 6 ∧ Keep x y 32 33 J (J+2) ∧
      y.index J=x.index 30 ∧ y.index (J+1)=x.index 31 ∧
      y.index 32=J ∧ y.index 33=x.index 33-2 := by
  let a:=setI x 32 (J+1)
  let b:=setI a (J+1) (x.index 31)
  let c:=setI b 32 J
  let d:=setI c J (x.index 30)
  let e:=setI d 33 (x.index 33-1)
  let y:=setI e 33 (x.index 33-1-1)
  have one : b.index 32=J+1:=(set_ne _ _ (by omega)).trans (set_eq _ _ _)
  have two : c.index 30=x.index 30:=by unfold c b a;repeat rw [set_ne _ _ (by omega)]
  have three : d.index 33=x.index 33:=by unfold d c b a;repeat rw [set_ne _ _ (by omega)]
  have go:=straight sc u x spillOps
  have h : after sc x spillOps=y := by
    simp only [spillOps,after,act]
    rw [show x.index 32-1=J+1 by omega]
    change after sc b [.dec 32,.save 32 30,.dec 33,.dec 33]=y
    simp only [after,act,one,Nat.add_sub_cancel]
    change after sc c [.save 32 30,.dec 33,.dec 33]=y
    simp only [after,act,two,show c.index 32=J from set_eq _ _ _]
    change after sc d [.dec 33,.dec 33]=y
    simp only [after,act,three,set_eq]
    rfl
  rw [h] at go
  have low : ∀i,i≠33→y.index i=d.index i:=by intro i k;unfold y e;rw [set_ne _ _ k,set_ne _ _ k]
  refine ⟨y,go,⟨?_,rfl,rfl,rfl⟩,?_,?_,?_,rfl⟩
  · intro i w g;rw [low i (by omega)]
    unfold d c b a;repeat rw [set_ne _ _ (by omega)]
  · rw [low _ (by omega)];exact set_eq _ _ _
  · rw [low _ (by omega)];unfold d c
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    exact set_eq _ _ _
  rw [low _ (by decide)]
  unfold d;rw [set_ne _ _ (by omega)]
  exact set_eq _ _ _

structure Down (x : Ctrl F P) (n R i : Nat) : Prop where
  dim : x.index 1=physical n
  zero : x.index 10=0
  dep : x.index 30=depot n R+physical n*(physical n-i)
  target : x.index 31=headMasks n R+physical n*(physical n-i)
  head : x.index 32=table n R+2*i
  count : x.index 33=2*i

theorem Down.one (sc : Scalars P) (u : Input F P) (a : Down x n R (k+1))
    (lo : 49≤table n R) (l : k<physical n) :
    ∃y,Runs sc u fillOne x y (physical n*8+10) ∧ Down y n R k ∧
      Keep x y 10 39 (table n R+2*k) (table n R+2*k+2) ∧
      y.index (table n R+2*k)=freshStripe n R k ∧
      y.index (table n R+2*k+1)=freshMask n R k := by
  obtain ⟨v,e,f,r,s,c,d⟩:=spillRun sc u
    (x:=x) (J:=table n R+2*k) (by rw [a.head];omega) (by omega)
  obtain ⟨y,g,h,t,b⟩:=stepPair sc u ((f.same _ (by decide) (by omega)).trans a.dim)
  have dep : v.index 30=depot n R+physical n*(physical n-(k+1)) :=
    (f.same _ (by decide) (by omega)).trans a.dep
  have target : v.index 31=headMasks n R+physical n*(physical n-(k+1)) :=
    (f.same _ (by decide) (by omega)).trans a.target
  have curve : physical n-k=physical n-(k+1)+1:=by omega
  have name : physical n-(k+1)=ownerIndex (physical n) k:=by unfold ownerIndex;omega
  refine ⟨y,(e.seq g).mono (by omega),⟨?_,?_,?_,?_,(h.same _ (by decide)).trans c,?_⟩,
    ⟨fun j m a=>(h.same _ (by omega)).trans (f.same _ (by omega) a),h.field.trans f.field,
      h.val.trans f.val,h.res.trans f.res⟩,?_,?_⟩
  · rw [h.same _ (by decide),f.same _ (by decide) (by omega),a.dim]
  · rw [h.same _ (by decide),f.same _ (by decide) (by omega),a.zero]
  · rw [t,dep,curve,Nat.mul_succ,Nat.add_assoc]
  · rw [b,target,curve,Nat.mul_succ,Nat.add_assoc]
  · rw [h.same _ (by decide),d,a.count];omega
  · rw [h.same _ (by omega),r,a.dep,name];rfl
  rw [h.same _ (by omega),s,a.target,name];rfl
#print axioms spillRun
#print axioms Down.one

end PortSeat
