import WordGaugeLookup
import PortChartRoundRank
/-! One classifier for the full changing-matrix Gauge traversal.
The tape deliberately queries every internal position rather than
stopping at the first successful candidate. The pivot is shared by
the route-table update and the matrix edit. -/
namespace PortChart.Exit.Reopen.Gauge.Word
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel} {sc : Scalars P} {z : Disc}


theorem dimensions (a : h.Contact sc u) (car : Chronicle.carried u h.ledger) :
    (reserve h.board).cs.length≤2*grand u ∧ (rack h.board).axes.length≤6*grand u ∧
      (pool h).length≤8*grand u := by
  obtain ⟨_,_,place,valid⟩ := car
  have bound := place.bound valid a.phase.base.escrow.unique
  have key : (reserve h.board).cs.length = h.ledger.cs.length := by
    change (h.board.old++h.board.new).reverse.length = _
    rw [List.length_reverse]; exact a.annotation.all.length_eq
  have part := a.vault.grounded.part.length_eq
  rw [ends_len,RoundState.realCount _ a.phase.even,List.length_append] at part
  obtain ⟨r,c⟩ := a.vault.layout
  have rows:=congrArg List.length r
  have cols:=congrArg List.length c
  simp only [dr,dc,Books.ds,List.length_map] at rows cols
  have size : (rack h.board).axes.length = 2*(grand u+(reserve h.board).cs.length) := by
    simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append]
    omega
  rw [pool_size];omega

/-- Only one result used by both consumers. Neither recomputes prices. -/
def once (w : Books P) (a : Log F) (k : Nat) (r : Option Nat) : Log F :=
  let xs := match r with
    | some i => a.tray.axes.filter (port w a k i)
    | none => a.table k
  let mark := Heritage.marker xs
  let g := match r with
    | none => a.tray
    | some i => clear a.tray w k i
  ⟨g,(fun j=>if j=k then xs else a.table j),
    (fun i=>if w.sets k i then mark i else a.visible i)⟩

def scan (w : Books P) (ks : List Nat) (ok : Nat→Nat→Bool) (a : Log F) (k : Nat) : Log F :=
  once w a k (choose w ks ok a.tray k)

theorem once_eq {a : Log F} (v : Vault sc u a.tray w) (mk : k∈w.cs)
    {ok : Nat→Nat→Bool} {ks : List Nat} (eq : choose (F:=F) w ks ok=Spine.first w ks) :
    scan w ks ok a k = record w (Spine.first w ks) a k := by
  rw [scan,eq]
  unfold record listAt visit
  cases c : Spine.first w ks a.tray k with
  | none => rfl
  | some i =>
    have yes := c
    unfold Spine.first Spine.pick at yes
    split at yes
    · have piv := (Spine.recognize v mk (fun _ _=>rfl)).mp (List.find?_some yes)
      simp only [once,ite_eq_left (Gauge.test.mpr piv)]
    contradiction

def queries (w : Books P) (a : Log F) (k : Nat) :=
  (a.tray.axes.filter (w.sets k)).map fun i=>(k,i)

def tape (w : Books P) (ks : List Nat) (ok : Nat→Nat→Bool) :
    Log F → List Nat → List (Nat×Nat)
  | _, [] => []
  | a,k::ls => queries w a k ++ tape w ks ok (scan w ks ok a k) ls

theorem whole {a : Log F} {ls ks : List Nat} {ok : Nat→Nat→Bool}
    (v : Vault sc u a.tray w) (sub : ls⊆w.cs)
    (eq : choose (F:=F) w ks ok=Spine.first w ks) :
    ls.foldl (scan w ks ok) a = write w (Spine.first w ks) a ls ∧
      (tape w ks ok a ls).length ≤ ls.length*a.tray.axes.length ∧
      (∀ p∈tape w ks ok a ls,p.1∈w.cs ∧ w.sets p.1 p.2=true) := by
  induction ls generalizing a with
  | nil => exact ⟨rfl,by simp [tape],by simp [tape]⟩
  | cons k ls ih =>
    have mk := sub List.mem_cons_self
    have st := advance v (Spine.first w ks) k
    have aux := ih (a:=record w (Spine.first w ks) a k) st.vault
      (fun _ m=>sub (List.mem_cons_of_mem _ m))
    rw [List.foldl_cons,tape,once_eq v mk eq,List.length_append,List.length_cons,Nat.succ_mul]
    refine ⟨aux.1,?_,?_⟩
    · have length : (record w (Spine.first w ks) a k).tray.axes=a.tray.axes := st.toLayout.axes
      have bound := aux.2.1
      rw [length] at bound
      rw [queries,List.length_map,Nat.add_comm (ls.length*_)]
      exact Nat.add_le_add (List.length_filter_le _ _) bound
    intro p m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp h
      exact ⟨mk,(List.mem_filter.mp mi).2⟩
    exact aux.2.2 _ h

open WordRAM (atReg Small Mem Env Exec Eval)
open WordRAM.GaugeClass (Ranks diff build classify)
variable {bits : Nat} {mem : Mem bits} {env : Env bits}

def readTape (h : Harvest F P) (routes : MapBook) (ok : Nat→Nat→Bool) :=
  tape (reserve h.board) h.board.new ok (initialLog (rack h.board) routes) (reserve h.board).cs.reverse

def replay (h : Harvest F P) (routes : MapBook) (ok : Nat→Nat→Bool) :=
  (reserve h.board).cs.reverse.foldl (scan (reserve h.board) h.board.new ok)
    (initialLog (rack h.board) routes)

theorem charged (a : h.Contact sc u) (busy : h.Busy u)
    (pos : PositionedAll sc u h.front.desk.shelf h.ledger)
    (car : Chronicle.carried u h.ledger)
    (mreg : atReg env .labels (pool h).length)
    (nreg : atReg env .width (grand u))
    (room : Small bits 16)
    (data : ∀ i<(pool h).length,∀ d<grand u,
      WordRAM.get mem .digit i d 0=chars sc (grand u) h i d) :
    ∃ y ok c, Exec mem env build y c ∧ Answers h y ok ∧
      ∀ routes, (replay h routes ok).tray = post h routes ∧
        (replay h routes ok).table = nextRoutes h routes ∧
        (∀p∈readTape h routes ok,p.1∈(reserve h.board).cs ∧
          (reserve h.board).sets p.1 p.2=true) ∧
        c+11*(readTape h routes ok).length ≤ 8+75*grand u+380*(grand u*grand u) := by
  obtain ⟨y,ok,buildRun,ans,eq⟩ := compiled a busy pos mreg nreg room data
  refine ⟨y,ok,_,buildRun,ans,?_⟩
  intro routes
  obtain ⟨tr,l,valid⟩ := whole (a:=initialLog (rack h.board) routes)
    (ls:=(reserve h.board).cs.reverse) (ks:=h.board.new) (ok:=ok)
    a.vault (fun _ m=>List.mem_reverse.mp m) eq
  refine ⟨congrArg Log.tray tr,congrArg Log.table tr,valid,?_⟩
  rw [List.length_reverse] at l
  obtain ⟨keys,axes,labels⟩ := dimensions a car
  have q : (readTape h routes ok).length ≤ 2*grand u*(6*grand u) :=
    Nat.le_trans l (Nat.mul_le_mul keys axes)
  have price := Nat.mul_le_mul_left (grand u) (Nat.add_le_add_left (Nat.mul_le_mul_left 31 labels) 11)
  rw [Nat.mul_add (grand u) 11 (31*(8*grand u)),Nat.mul_left_comm (grand u) 31 (8*grand u),Nat.mul_left_comm (grand u) 8] at price
  rw [Nat.mul_assoc,Nat.mul_left_comm (grand u) 6] at q
  omega
#print axioms charged
end PortChart.Exit.Reopen.Gauge.Word
