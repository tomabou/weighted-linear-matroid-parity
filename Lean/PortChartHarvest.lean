import PortChartWordHook

/-!
# Deterministic augmentation from the actual post-launch controller

Both read endpoints, every local word, and the selected basis come
from finite raw functions of the charged chart and controller alone.
The stated counters count transitions and maintenance visits, not the
time to evaluate those functions on a random-access machine.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR ParityBRUnique ParitySenderCuts
variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  {z : Frontline F P} {v : Books P} {n m l : Nat}

theorem Sweeper.Travel.basis (trail : Sweeper.Travel sc u s w z v n m l) :
    z.desk.shelf.B=s.desk.shelf.B := by
  induction trail with
  | finish watch => cases watch <;> rfl
  | proceed watch old _ step fix _ ih =>
    have stem := Journey.basis (.zero old.base step)
    rw [ih]
    cases fix with
    | free => rw [stem];cases watch <;> rfl
    | sweep tr => rw [tr.structural.2.2.2.2.1,stem];cases watch <;> rfl

structure Harvest (F P : Type) where
  front : Frontline F P
  ledger : Books P
  diary : Diary
  v : Nat
  z : Nat

def harvest (sc : Scalars P) (s : Frontline F P) (w : Books P) (xs : Nat→List Nat) : Harvest F P :=
  let out := Sweeper.solve sc s w
  let ij := out.1.desk.meet.getD (0,0)
  ⟨out.1,out.2,transcript sc s w xs,ij.1,ij.2⟩

def Harvest.walk (h : Harvest F P) := h.diary.walk h.front.desk h.v h.z
def Harvest.board (h : Harvest F P) := h.ledger.propose h.front h.diary h.v h.z

structure Harvest.Sound (sc : Scalars P) (u : Input F P) (s : Frontline F P)
    (w : Books P) (h : Harvest F P) : Prop where
  phase : OpenPhase sc u h.front h.ledger
  cards : Cards u h.front h.ledger h.diary
  paid : h.ledger.paidAll
  collision : h.front.desk.meet=some (h.v,h.z)
  distinct : h.front.desk.ancestorAt h.v≠h.front.desk.ancestorAt h.z
  old : h.board.B=s.desk.shelf.B
  width : h.front.width≤7*s.width
  measure : ∃ n p k,Sweeper.Travel sc u s w h.front h.ledger n p k ∧ n ≤ 3*s.width ∧
    p ≤ 3*s.width+1 ∧ k ≤ 21*s.width*s.width

variable [LT P] [Std.LawfulOrderLT P]

theorem harvestSound (base : OpenPhase sc u s w) (cl : Sweeper.Clear s)
    (cab : Cabinet s w) (paid : w.paidAll) (prev : Wards u s.desk s.mark w xs) :
    (harvest sc s w xs).Sound sc u s w := by
  obtain ⟨cards,pay,_⟩ := prev.transcriptReady base cl cab paid
  obtain ⟨n,p,k,go,ea,eb,ec,wd,phase,_,i,j,hit,ne⟩ := Sweeper.solveOk base cl
  have read : (Sweeper.solve sc s w).1.desk.meet.getD (0,0)=(i,j) := by rw [hit];rfl
  refine ⟨phase,cards,pay,?_,?_,go.basis,wd,n,p,k,go,ea,eb,ec⟩
  · simpa only [harvest,read] using hit
  simpa only [harvest,read] using ne

variable {h : Harvest F P}

theorem Harvest.Sound.exact (a : h.Sound sc u s w) :
    Basis (normalized u) u.rows h.board.B' ∧
      defect h.board.B (graph u) = defect h.board.B' (graph u) + 2 ∧
      h.walk.Perm (h.board.X++h.board.Y) ∧ (h.board.X++h.board.Y).Nodup ∧ h.board.X ≠ [] ∧
      ParityNonzero.Only h.board.M h.board.X h.board.Y h.board.matching :=
  a.cards.verified a.phase.base.escrow a.phase.base.armed.ready a.collision a.distinct

theorem Harvest.Sound.after (a : h.Sound sc u s w) :
    let b := h.board
    ParityRound.Output
      (a.phase.base.escrow.nextDual a.phase.base.armed.ready.live.sparse h.walk)
      (normalized u) u.rows b.M b.B b.N b.B' b.N' b.D b.E b.U b.W b.R b.Z b.oldGates b.newGates :=
  a.cards.after a.phase.base.escrow a.phase.base.armed.ready a.collision a.distinct

variable {T : TensorBlocks.Table} {program : Cmd} {D : Job F P} {y₀ : Ctrl F P}

def readHarvest (T : TensorBlocks.Table) (u : Input F P) (sc : Scalars P) (y : Ctrl F P) :=
  harvest sc (PortLaunch.frontline u sc T y) (initial u y) (fun _=>[])

theorem readSound (boot : PortWeighted.Started T program D y₀) :
    (readHarvest T D.u D.sc y₀).Sound D.sc D.u
      (PortLaunch.frontline D.u D.sc T y₀) (initial D.u y₀) := by
  have stage := OpenPhase.actual boot
  apply harvestSound stage _ (Cabinet.empty rfl) _ (Wards.atStart stage.base.ports rfl)
  · intro i r ok;exact nomatch ok.2.2
  intro k m;exact nomatch m

/-- The first nontrivial post-launch augmentation is obtained with no
extra search premise, syntactic terminal certificate or choice of matching. -/
theorem secondExposure (boot : PortWeighted.Started T program D y₀) :
    let h := readHarvest T D.u D.sc y₀
    let b := h.board
    Basis (normalized D.u) D.u.rows b.B' ∧
      defect b.B' (graph D.u) + 4 = D.u.m ∧
      h.walk.Perm (b.X++b.Y) ∧ (b.X++b.Y).Nodup ∧ b.X≠[] ∧
      ParityNonzero.Only b.M b.X b.Y b.matching := by
  have a := readSound boot
  obtain ⟨basis,drop,perm,nd,nonempty,only⟩ := a.exact
  refine ⟨basis,?_,perm,nd,nonempty,only⟩
  have start : defect (readHarvest T D.u D.sc y₀).board.B (graph D.u) + 2 = D.u.m := by
    rw [a.old]; exact (PortLaunch.startCost boot).2.1
  rw [drop] at start
  exact start

#print axioms Sweeper.Travel.basis
#print axioms harvestSound
#print axioms Harvest.Sound.exact
#print axioms Harvest.Sound.after
#print axioms readSound
#print axioms secondExposure
end PortChart.Exit
