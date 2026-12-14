import PortChartContact
import PortChartAccrued
import PortChartRealWeight
import PortChartHarvestSeal
import PortChartRackVault
import PortChartRackRelay

set_option linter.unusedSectionVars false

/-!
# Signed, traversal-independent Foundation transport

The contact proofs below use the same cut, table and gauge operations
as the forward-only development but need no forward traversal witness.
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

variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}

def Harvest.Contact.annotation (a : h.Contact sc u) :
    Annotated h.board (h.ledger.reservedGraph h.front.desk) := by
  let e := a.phase.base.escrow
  let r := a.phase.base.armed.ready
  let v := r.live
  refine ⟨e.nextDual v.sparse h.walk,rfl,rfl,rfl,rfl,?_,
    a.cards.plan e r a.collision a.distinct,a.exact.2.2.2.2.2,e.unique,
    h.ledger.slots a.paid h.walk⟩
  have sub := v.onShelf (e.window v a.cards.openEdges) a.cards.ports a.collision a.distinct
  have cut := e.transaction v a.cards.openEdges a.cards.ports a.collision a.distinct
  exact e.layoutBoard v.sparse a.cards.secure a.cards.shape cut sub
    (a.cards.saved.walkWord v a.collision) (a.cards.oddPath e r a.collision a.distinct)

theorem Harvest.Contact.capital (a : h.Contact sc u) :
    Capital (normalized u) u.rows h.board := a.annotation.capital a.after

end PortChart.Exit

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

variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}
open ParityPivotDual (col)

theorem Harvest.Contact.part (a : h.Contact sc u) :
    (ends (graph u)).Perm (h.board.B'++h.board.N') :=
  a.phase.base.armed.ready.table.part.trans a.annotation.labels.labels.live.symm

theorem Harvest.Contact.weight (a : h.Contact sc u) (mi : i∈ends (graph u)) :
    col h.board.rows h.board.signed i =
      col h.front.desk.shelf.rows h.ledger.p i := by
  let b := h.board
  have real : i ∈ b.B ++ b.N := a.phase.base.armed.ready.table.part.subset mi
  have before : i ∈ b.beforeRows ++ b.beforeCols := by
    simp only [Proposal.beforeRows,Proposal.beforeCols,List.mem_append] at real ⊢
    grind
  have off : i ∉ b.C := by
    have nd := (List.nodup_append.mp (ParityConnect.relabel a.annotation.labels).nd).2.2
    exact fun m=>nd i (List.mem_append_left _ (List.mem_append_left _ real)) i
      (List.mem_append_left _ m) rfl
  have eq : h.front.desk.shelf.rows.Perm b.beforeRows :=
    (swapOrder h.front.desk.shelf.D h.walk).append_left _
  have coeff : i∈b.src ↔ i∈h.front.desk.shelf.rows := by
    rw [Proposal.src,List.mem_append,←eq.mem_iff,or_iff_left off]
  change col b.rows b.signed i = col h.front.desk.shelf.rows b.a i
  have same : b.copied i=b.a i := a.capital.same i before
  simp only [Proposal.signed,Proposal.prices,col,ParityDecode.signed,coeff,same]
  split <;> grind

theorem Harvest.Contact.df1 (a : h.Contact sc u) :
    ∀ e∈graph u,col h.board.rows h.board.signed e.1 +
      col h.board.rows h.board.signed e.2 = tagged sc u e := by
  intro e m
  have l : e.1 ∈ ends (graph u) :=
    (split_dummy _).subset (List.mem_append_left _ (List.mem_map_of_mem m))
  have r : e.2 ∈ ends (graph u) :=
    (split_dummy _).subset (List.mem_append_right _ (List.mem_map_of_mem m))
  rw [a.weight l,a.weight r];exact a.phase.base.escrow.ff _ m

end PortChart.Exit

namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}

namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

open ForestLine.Executable (Proposal)
open TensorBlocks (Table)
variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P}
variable {T : Table} {program : Cmd} {D : Job F P} {y₀ : Ctrl F P}

omit [LT P] [Std.LawfulOrderLT P] in
theorem Harvest.Contact.keepReal (a : h.Contact sc u) (m : k∈h.board.cs)
    (e : Nat × Nat) (he : e∈graph u) :
    h.board.zones k e.1 = h.board.zones k e.2 := by
  have part := a.phase.base.armed.ready.table.part
  have both := bothEnds he
  have l := Desk.realAxis (a:=h.front.desk) (part.subset both.1)
  have r := Desk.realAxis (a:=h.front.desk) (part.subset both.2)
  exact (h.ledger.oldZone l k).trans
    ((a.phase.base.escrow.real k m e he).trans (h.ledger.oldZone r k).symm)

theorem Harvest.Contact.seal (a : h.Contact sc u) :
    let b := h.board
    Feasible sc u b.B' b.N' b.dummyRows b.dummyCols b.table b.fit b.zones b.p b.cs b.signed := by
  let cap := a.capital
  let key := a.annotation
  refine ⟨⟨a.part,cap.basis,cap.rep,HarvestProof.distinct key,key.fits.2.2⟩,
    ⟨a.df1,fun _ m _=>a.keepReal m,?_,HarvestProof.paid key cap⟩,
    a.phase.base.escrow.ledger.nonneg,cap.df2⟩
  exact fun _ m _=>HarvestProof.odd key a.part m (a.keepReal m)

def Harvest.Contact.certificate (a : h.Contact sc u)
    (done : defect h.board.B' (graph u)=0) :
    TerminalOddCertificate.Proof (normalized u) u.rows (graph u)
      (tagged sc u) (chosen u h.board.B') Nat :=
  witness a.phase.even a.seal.shelf a.seal.charges a.seal.nn a.seal.bound done

theorem Harvest.Contact.correct (a : h.Contact sc u)
    (done : defect h.board.B' (graph u)=0) :
    u.right (h.result sc u) :=
  SinglePortStart.finish u sc a.phase.even (PortPivot.shear_minimum (aligned a.phase.even)
    (forgetPrice sc (TerminalOddCertificate.minimum (a.certificate done))))

end Exit
end PortChart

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

variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}
open ParityPivotDual (col)
variable {g : ForestLine.Executable.Shelf F}

theorem Harvest.Contact.vault (a : h.Contact sc u) :
    Vault sc u (rack h.board) (reserve h.board) := by
  let b := h.board
  let q := a.annotation
  let c := a.capital
  have g : (rack b).Grounded (normalized u) u.rows (ends (graph u)) := q.grounded c a.part
  have axis : ∀ x∈ends (graph u), x∈(rack b).axes := by
    intro x m
    rcases List.mem_append.mp (g.part.subset m) with r|l
    · exact List.mem_append_left _ (List.mem_append_left _ r)
    exact List.mem_append_right _ (List.mem_append_left _ l)
  refine ⟨g,q.layout,⟨q.laminar,q.nesting⟩,?_,?_,?_,?_,?_,
    q.rosterOrder.nodup_iff.mpr q.ids,fun _ m _ n => q.own m n,?_,?_⟩
  · exact fun _ mk=>a.paid _ (q.rosterOrder.subset mk)
  · intro k mk
    have m : k∈b.cs := q.rosterOrder.subset mk
    obtain ⟨port,loc⟩ := q.indexed m
    obtain ⟨nz,left,right⟩ := c.full _ port
    refine ⟨nz,?_⟩
    change if mask b k (twin b k).1 then
       ∀ j,mask b k j=false → b.table (twin b k).1 j≠0 → j=(twin b k).2
      else ∀ i,mask b k i=false → b.table i (twin b k).2≠0 → i=(twin b k).1
    rw [maskAxis b k (q.twinIn m).1]
    unfold twin
    rw [(ParityConnectGate.side loc).1]
    split
    next tip =>
      intro j off ne
      have live : j∈(rack b).axes := List.mem_append_right _ (g.sparse.2 _ _ ne).2
      rw [maskAxis b k live] at off
      have n : (b.active k).mark j=false := by
        apply Bool.eq_false_iff.mpr
        intro eq;exact Bool.false_ne_true (off.symm.trans ((loc.same j).mp (eq.trans tip.symm)))
      exact Classical.byContradiction (fun d=>ne (left j n d))
    next side =>
      have tip := Bool.eq_false_iff.mpr side
      intro i off ne
      have live : i∈(rack b).axes := List.mem_append_left _ (g.sparse.2 _ _ ne).1
      rw [maskAxis b k live] at off
      have n : (b.active k).mark i=true := by
        cases eq : (b.active k).mark i with
        | true => rfl
        | false => exact False.elim <| Bool.false_ne_true (off.symm.trans ((loc.same i).mp (eq.trans tip.symm)))
      exact Classical.byContradiction (fun d=>ne (right i n d))
  · intro e me
    change col (rack b).rows b.signed e.1 + col (rack b).rows b.signed e.2 = tagged sc u e
    simp only [col,(rackRows b).mem_iff]
    exact a.df1 _ me
  · exact fun _ m=>c.df3 _ (q.rosterOrder.subset m)
  · intro i j nz
    have ⟨l,r⟩:=g.sparse.2 i j nz
    have e:=q.separation (List.mem_append_left _ l) (List.mem_append_right _ r)
    exact e.symm ▸ c.df2 _ _ nz
  · intro k mk e me
    have l := axis e.1 (ParityTight.ends_iff.mpr ⟨e,me,.inl rfl⟩)
    have r := axis e.2 (ParityTight.ends_iff.mpr ⟨e,me,.inr rfl⟩)
    exact (maskAxis b k l).trans ((a.keepReal (q.rosterOrder.subset mk) e me).trans
      (maskAxis b k r).symm)
  exact fun _ _ _ mi=>(maskLive b mi).1

end PortChart.Exit

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
   ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  {z : Frontline F P} {v : Books P} {n m l : Nat}

variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}
open ParityPivotDual (col)
variable {g : ForestLine.Executable.Shelf F}

open ParityPriceRead (Enc)
open ParityGrowth (sign)
open ForestLine (coeff mate)
variable {e : Nat×Nat} {t : Nat}

variable {T : TensorBlocks.Table} {program : Cmd} {D : Job F P} {y₀ : Ctrl F P}

theorem Harvest.Contact.leftover (a : h.Contact sc u) (me : e∈graph u)
    (one : single h.board.B' e=true) :
    single h.board.B e=true ∧ e.1∉h.board.R++h.board.Z ∧ e.2∉h.board.R++h.board.Z := by
  let q := a.annotation
  obtain ⟨x,y,_,eq,l,r⟩ := (a.cards.twoLess a.phase.base.escrow a.phase.base.armed.ready
    a.collision a.distinct).1
  change (graph u).filter (single (h.board.R++h.board.Z)) = [x,y] at eq
  have unchosen : single (h.board.R++h.board.Z) e=false := by
    apply Bool.eq_false_iff.mpr
    intro crossed
    have m : e ∈ (graph u).filter (single (h.board.R++h.board.Z)) := List.mem_filter.mpr ⟨me,crossed⟩
    rw [eq] at m
    have yes : single h.board.B e=true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact l
      exact r
    rw [toggle_pair q.plan.labels,yes,crossed] at one
    contradiction
  rw [toggle_pair q.plan.labels,unchosen,Bool.xor_false] at one
  have quiet := a.phase.mute me one
  have silent : Mute h.board.M e.2:=quiet
  have off : e.2∉h.board.R++h.board.Z := by
    intro m
    rcases List.mem_append.mp m with r|z
    · exact (q.only.1.row _ (List.mem_append_left _ r)).2.2 (silent _).1
    obtain ⟨m,eq⟩ := q.only.1.col _ (List.mem_append_left _ z)
    have ne := (q.only.1.row _ m).2.2
    rw [eq] at ne
    exact ne (silent _).2
  rw [single,_root_.decide_eq_false off,Bool.xor_false] at unchosen
  exact ⟨one,of_decide_eq_false unchosen,off⟩

theorem Harvest.Contact.unchanged (a : h.Contact sc u) (me : e∈graph u)
    (one : single h.board.B' e=true) (mi : i=e.1 ∨ i=e.2) :
    (i∈h.board.B' ↔ i∈h.board.B) ∧ h.board.signed i=h.front.desk.s.g.h i := by
  obtain ⟨old,nx,ny⟩ := a.leftover me one
  have absent : i∉h.board.R++h.board.Z := by rcases mi with rfl|rfl <;> assumption
  have eq := toggle a.annotation.plan.labels i
  rw [_root_.decide_eq_false absent,Bool.xor_false] at eq
  have r : i∈h.board.B' ↔ i∈h.board.B := of_decide_eq_true (by simp [eq])
  have m := ParityTight.ends_iff.mpr ⟨e,me,mi⟩
  have paid := a.weight m
  have prior := a.phase.preserved me old mi
  have marked := a.phase.base.escrow.flag a.phase.base.armed.ready.table a.phase.base.armed.ready.side m
  have inside : i∈h.front.desk.shelf.rows ↔ i∈h.board.B :=
    (rowBit a.phase.base.armed.ready.side
      (Desk.realAxis (a.phase.base.armed.ready.table.part.subset m))).trans
      (by rw [←marked,decide_eq_true_eq]; rfl)
  have fresh : i∈h.board.rows ↔ i∈h.board.B' :=
    (rackRows h.board).mem_iff.symm.trans (a.vault.realRow m)
  refine ⟨r,?_⟩
  simp only [col,fresh,r,inside] at paid
  split at paid <;> grind only

theorem Harvest.Contact.residual (a : h.Contact sc u) :
    Residual sc u (rack h.board) (reserve h.board) h.front.desk.s.origin := by
  have atMeet:=a.roots
  intro e me one
  have q:=a.annotation
  have old:=(a.leftover me one).1
  have ⟨out,p⟩:=atMeet e me old
  have previous:=a.phase.base.armed.ready.table
  have mem := bothEnds me
  refine ⟨?_,fun v=>out ((a.unchanged me one (.inr rfl)).1.mp v),?_,?_⟩
  · intro k mk
    have x := (a.vault.grounded.part.subset mem.1)
    have here : e.1∈(rack h.board).axes := by
      rcases List.mem_append.mp x with m|m
      · exact List.mem_append_left _ (List.mem_append_left _ m)
      exact List.mem_append_right _ (List.mem_append_left _ m)
    have bare := a.phase.base.ports.unmarked a.phase.base.escrow.toNetwork
      (a.phase.free _ me old) (q.rosterOrder.subset mk)
    have q₀ := h.ledger.oldZone (a:=h.front.desk) (Desk.realAxis (previous.part.subset mem.1)) k
    exact (maskAxis h.board k here).trans (q₀.trans bare)
  · have dead := q.mute a.capital (previous.part.subset mem.2) (a.phase.mute me old)
    exact fun i=>(dead i).2
  intro i mi
  have ⟨same,eq⟩:=a.unchanged me one mi
  obtain ⟨k,mk⟩ := PortPivot.aligned a.phase.even e me
  have key : e=pair (i/2) := by
    rw [mk] at mi ⊢
    simp only [pair] at mi
    rw [show i/2=k by omega]
  have yes : ParityGrowth.source h.board.B' (i/2)=true := by
    rw [ParityGrowth.source,←key];exact one
  have was : ParityGrowth.source h.board.B (i/2)=true := by
    rw [ParityGrowth.source,←key];exact old
  have equal : ForestPlain.piece h.board.B' i = ForestPlain.piece h.board.B i := by
    simp only [ForestPlain.piece,yes,was,ite_true,sign,same]
  change Enc sc (h.board.signed i-h.front.desk.s.origin)
    (ParityRoute.code (ForestPlain.piece h.board.B' i) _)
  rw [eq,equal]
  exact p i mi

end PortChart.Exit

#print axioms PortChart.Exit.Harvest.Contact.annotation
#print axioms PortChart.Exit.Harvest.Contact.capital
#print axioms PortChart.Exit.Harvest.Contact.part
#print axioms PortChart.Exit.Harvest.Contact.weight
#print axioms PortChart.Exit.Harvest.Contact.df1
#print axioms PortChart.Exit.Harvest.Contact.keepReal
#print axioms PortChart.Exit.Harvest.Contact.seal
#print axioms PortChart.Exit.Harvest.Contact.certificate
#print axioms PortChart.Exit.Harvest.Contact.correct
#print axioms PortChart.Exit.Harvest.Contact.vault
#print axioms PortChart.Exit.Harvest.Contact.leftover
#print axioms PortChart.Exit.Harvest.Contact.unchanged
#print axioms PortChart.Exit.Harvest.Contact.residual
