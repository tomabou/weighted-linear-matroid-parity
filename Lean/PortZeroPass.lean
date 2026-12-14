import PortZeroLane

/-! Four physical rails with immediate short-circuit, no oracle and
no tie relaxation. The receipt is the ordered pointer pair in registers
92 and 42, or 92=0. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

open StencilPort (header)
open StencilRelink (Buffer)
open PortScanArena (Arena Protected)
open PortBill (physical)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval)
variable {tab : Table} {s : Store F} {row : Bool} {R : Nat}
    {u : Input F P}

open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open ParityGuard (Role covered)
variable {p : Nat} {a : Desk F P}

open BoardCalendar (Sample)
open PortRecordBank (Trees top start labels tag)
open PortRecordStart (Banks)
open PeelArray (Block)
variable [Field F] [IntModule P] [LE P] [DecidableLE P]
    {sample : Sample F P} {trees : Trees}

open PortScanTariff (packet)
variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P}

variable {φ : Role}

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Hold.id (x : Ctrl F P) : Hold x x := (Outer.refl x).hold

def Checks (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (op : Cmd)
    (k : Nat) (out : Outcome) : Prop :=
  ∀ y, Hold x y → ∃ z, Runs sc u op y z k ∧ Hold y z ∧ answer z=out

def thenTry (a b : Cmd) := a ;;ₚ block [.lit 90 0] ;;ₚ fork (.le 92 90) b skip

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Checks.thenTry {op op' : Cmd} {k k' : Nat} {r s : Outcome}
    (l : Checks sc u x op k r) (g : Checks sc u x op' k' s) :
    Checks sc u x (thenTry op op') (k+(k'+3)) (links r s) := by
  intro y ex
  obtain ⟨v,c,f,e⟩ := l y ex
  let w := after sc v [.lit 90 0]
  have keep : Hold v w := by
    refine ⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩
    intro i h _
    exact set_ne _ _ (by unfold fixed at h;omega)
  have cmb := f.trans keep
  have d := straight sc u v [.lit 90 0]
  rw [←e]
  by_cases z : v.index 92=0
  · obtain ⟨t0,cost,f',e'⟩ := g _ (ex.trans cmb)
    have stop : test w (.le 92 90) := by change v.index 92≤0;omega
    refine ⟨t0,(c.seq (d.seq (Runs.yes stop cost skip))).mono ?_,cmb.trans f',?_⟩
    · simp only [List.length_cons,List.length_nil];omega
    rw [e'];simp only [answer,pair,z,↓reduceIte,links]
  have stop : ¬test w (.le 92 90) := by change ¬v.index 92≤0;omega
  refine ⟨w,(c.seq (d.seq (Runs.no stop (Runs.skip sc u w) op'))).mono ?_,cmb,?_⟩
  · simp only [List.length_cons,List.length_nil];omega
  change answer v=_
  simp only [answer,pair,z,↓reduceIte,links]

theorem railChecks (h : Account tab u R s a p x) (v : a.LiveState sc)
    (bank : Bank a p row t x) (receivers : ListAt a p row φ r x)
    (price : depth t≤PortDeadlineBudget.height (physical u.n)) :
    Checks sc u x (rail tab row r) ((lanes a p row φ).length*packet tab u.n+5)
      (first (offer a p) (lanes a p row φ)) :=
  fun _ g=>runRail (h.next g) v (bank.next g) (receivers.next g) price

structure Queue (a : Desk F P) (p : Nat) (x : Ctrl F P) : Prop where
  ppR : ListAt a p false .plus 49 x
  ppC : ListAt a p true .plus 50 x
  piR : ListAt a p false .idle 51 x
  piC : ListAt a p true .idle 52 x

structure Market (a : Desk F P) (p n : Nat) (trees : Trees) (x : Ctrl F P) : Prop where
  plus : ∀ r, Bank a p r (trees true r) x
  price : ∀ r, depth (trees true r)≤PortDeadlineBudget.height (physical n)

def immediate (tab : Table) :=
  thenTry (rail tab false 49) (thenTry (rail tab true 50)
    (thenTry (rail tab false 51) (rail tab true 52)))

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem total (a : Desk F P) (p : Nat) :
    (lanes a p false .plus).length+(lanes a p true .plus).length+
      (lanes a p false .idle).length+(lanes a p true .idle).length≤a.shelf.axes.length := by
  simp only [lanes,List.length_map]
  have plus := congrArg List.length (audienceEq a .plus)
  have idle := congrArg List.length (audienceEq a .idle)
  rw [List.length_append] at plus idle
  have avail : (a.domain .plus).length+(a.domain .idle).length≤a.shelf.axes.length := by
    unfold Desk.domain
    induction a.shelf.axes with
    | nil => simp
    | cons i xs ih => cases h : a.s.g.role i <;> simp [h] <;> omega
  omega

theorem execute (h : Account tab u R s a p x) (v : a.LiveState sc)
    (b : Market a p u.n trees x) (q : Queue a p x) :
    ∃ y, Runs sc u (immediate tab) x y (a.shelf.axes.length*packet tab u.n+29) ∧
      Hold x y ∧ answer y=(post a).map (PortScanLift.edge p) := by
  have d := railChecks h v (b.plus false) q.ppR (b.price false)
  have e := railChecks h v (b.plus true) q.ppC (b.price true)
  have f := railChecks h v (b.plus false) q.piR (b.price false)
  have g := railChecks h v (b.plus true) q.piC (b.price true)
  obtain ⟨y,c,k,z⟩ := d.thenTry (e.thenTry (f.thenTry g)) x (.id x)
  refine ⟨y,c.mono ?_,k,z.trans (priority a p)⟩
  have le := Nat.mul_le_mul_right (packet tab u.n) (total a p)
  simp only [Nat.add_mul] at le
  omega

#print axioms execute
end PortZero
