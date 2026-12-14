import PortAtlasRoot
import PortOrderProgram
/-! Place the whole ordinary loop and physical ancestry flag at the
common post-ordered-probe PC. Only the ancestor comparison is the
branch condition, so there are exactly two destinations. -/
namespace PortAtlasPC
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortBill (physical)
open ParityPrice (Lex)
open PortDiscoveryWake (Lit front land motion)
open PortPrimePC (Landed fee)
open PortAtlas (Cycle End charge core)
open PortClip (rootsFee)
open PortPrimePanel (landAt prefixAt place)
open PortZeroBill (log)
open PortNative (Interior)
open PortOrder (probe detect Observed)
open PortChart.PriceBank (program)
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}

open PortOrderProgram (left entry)
open PortOrderPanel (lead resume)
open PortNativePC (beginAt)


open PortTracked (debit start)
open PortResidual (period)
variable {u : Input F P} {c C : Nat}

open PortPrefix (spent diff)
open PortResidual (tariff)
open PortDispatchLedger (kernel)

def next (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (same cross : Nat) (right : Program) :=
  PortSplitPC.chunk (beginAt a price (left a price)) (core a.tab) (.le 18 11) cross same ++ right

def prefixCode (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (same cross : Nat) (right : Program) :=
  lead a price ++ next a price same cross right

def site (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (same cross : Nat) (right : Program) :=
  middle a price (prefixCode a price same cross right)

def land (b : Cycle F P) (i j same cross : Nat) :=
  if b.desk.ancestorAt i=b.desk.ancestorAt j then same else cross

structure Reached (prior : PortRosterBootPC.Ready t price D z) (b : Cycle F P) (y : Ctrl F P)
    (i j same cross : Nat) : Prop extends End t D z (log prior) b y i j where
  pc : y.pc=land b i j same cross

theorem align (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (same cross : Nat) (right : Program) :
    PortSplitPC.install a price (left a price) (core a.tab) (.le 18 11) cross same right=
      site a price same cross right := by
  simp only [site,middle,prefixCode,next,PortSplitPC.install,left,List.append_assoc]

theorem segment (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (wide : 128≤header a.tab) (reject ret same cross : Nat)
    (right gap tail : Program) (pc : x.pc=resume a price) (h : Observed prior δ x i j trees) :
    ∃ (y : Ctrl F P) (b : Cycle F P) (l r n : Nat),
      Segment (step (body a price reject ret (site a price same cross right) gap tail) D.sc D.u) x y n ∧
      n≤charge a.tab D (log prior) b.ledger+rootsFee D.u.n+2 ∧ Reached prior b y l r same cross := by
  obtain ⟨v,b,l,r,run,out⟩ := PortAtlas.coreRun wide h
  have trueEdge : test v (.le 18 11) → land b l r same cross=cross := by
    intro e
    simp only [land,out.tested.mp e,↓reduceIte]
  have falseEdge : ¬test v (.le 18 11) → land b l r same cross=same := by
    intro e
    have p : b.desk.ancestorAt l=b.desk.ancestorAt r :=
      Decidable.of_not_not (mt out.tested.mpr e)
    simp only [land,p,↓reduceIte]
  obtain ⟨n,w,k⟩ := PortSplitPC.segment a price reject ret cross same (left a price)
    right gap tail (.le 18 11) run (pc.trans (entry a price).symm) _ trueEdge falseEdge
  rw [align] at w
  exact ⟨_,b,l,r,n,w,k,out.relocate wide _,rfl⟩

theorem run (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab) (reject ret same cross : Nat)
    (right gap tail : Program) (pc : x.pc=cursor a price) :
    ∃ (y : Ctrl F P) (b : Cycle F P) (l r n : Nat),
      Segment (step (body a price reject ret (site a price same cross right) gap tail) D.sc D.u) x y n ∧
      n≤fee prior 16+(charge a.tab D (log prior) b.ledger+rootsFee D.u.n+2) ∧
      Reached prior b y l r same cross := by
  obtain ⟨v,_,walk,lim,loc,_,_,_,_,hit⟩ :=
    PortOrderPanel.run a h wide reject ret (next a price same cross right) gap tail pc
  obtain ⟨y,b,l,r,n,k,p,e⟩ := segment a wide reject ret same cross right gap tail loc hit
  exact ⟨y,b,l,r,_,join walk k,by rw [Nat.add_comm];exact Nat.add_le_add lim p,e⟩

#print axioms segment
#print axioms run
end PortAtlasPC
