import PortChartBoundaryPeel
import PortChartBoundaryRaw
import PortChartContactGuard
/-! In a funded, doubly-shielded signed contact the actual peel program
preserves **all** raw tight cells, including selected real-real cells
at the boundaries of two touched cuts. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


open ParityShieldPort (depth)
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (mk : k∈h.board.new) (ext : h.board.zones k (copies h.board side k)=false)
local notation "B" => h.board
local notation "D" => copies h.board side k
local notation "T" => copies h.board (!side) k
local notation "X₀" => shadow h.board side k
local notation "Y₀" => shadow h.board (!side) k
local notation "depth₀" => depth h.board.zones h.board.p h.board.cs

open ParityPeelMixed (pad)
open Reopen.Gauge.Shielded

theorem faceRows (_pkt : Packet b M v) (mi : i∈b.rows) :
    amt b v i= -col b.src v i :=
  ite_eq_left (List.mem_append_left _ mi : i∈b.target)
theorem faceCols (ann : Annotated b G) (v : Nat→Lex P) (mi : i∈b.cols) :
    amt b v i=col b.src v i := ite_eq_right (ann.plan.post _ mi)

include a busy p
theorem freshSilent (pkt : Packet (B) M v) (zero : Zero (B) v)
    (d : Gate Nat) (md : d∈(B).newGates) :
    NoLeak (pad (B).rows (B).cols M) (B).amount (col (B).src v) d := by
  obtain ⟨m,left,right⟩:=tables a pkt zero
  obtain ⟨k,mem,rfl⟩:=List.mem_map.mp md
  change NoLeak _ _ _ ((B).active k)
  constructor
  · intro i use tight
    unfold pad
    split
    · next z =>
      apply vanishRow a pkt busy p mem right z.1 use
      rw [faceRows pkt z.1,faceCols a.annotation v z.2]
      exact tight
    rfl
  intro i use tight
  unfold pad
  split
  · next z =>
    apply vanishCol a pkt busy p mem left z.2 use
    rw [faceRows pkt z.1,faceCols a.annotation v z.2]
    exact tight
  rfl

def Stable (b : Proposal F (Lex P)) (M : Nat→Nat→F) (v : Nat→Lex P) :=
  ∀ i∈b.rows,∀ j∈b.cols,b.amount i j=amt b v i+amt b v j → b.table i j=M i j

theorem normalized (both : Double h.front.desk.shelf h.ledger) :
    ∃M v,Packet h.board M v ∧ Zero h.board v ∧ Stable h.board M v := by
  let b := h.board
  let z := a.annotation
  obtain ⟨_,f,mat,only,sch,full,M,v,upd,prod,_,_,valid,legal,_⟩:=a.after
  obtain ⟨good,zero,ev⟩:=ParityConnectWitness.priced z.plan mat only sch upd
  have l:=ParityPeel.split_before z.plan.labels
  have r:=ParityPeel.split_after z.plan.labels
  have fr:=ParityPeel.outside z.plan.labels
  have ex : Exchange b.src b.target (b.X++b.C) (b.Y++b.T) := ⟨⟨_,l,r⟩,fr⟩
  have sz := (ParityConnectPivot.length ex).mp z.sized.2.2
  have same : b.installed b.matching=b.installed f := b.sameInstallation (z.same only) z.schedule
  have pkt : Packet b M v := by
    refine ⟨?_,ex,?_,?_,?_,z.table only prod,?_,?_⟩
    · rw [same]
      exact ParityPeel.chart_basis l r z.sized.1 z.sized.2.1 sz fr full
    · rw [same]
      exact prod
    · exact fun i mi=>(upd.1 i mi).trans (congrFun z.price _)
    · intro i mi
      rw [z.readPrice only upd i mi]
      rcases List.mem_append.mp mi with m|m
      · exact (ite_eq_left (List.mem_append_left _ m : i∈b.target)).trans (ite_eq_left m).symm
      have ne : i∉b.target:=z.plan.post _ m
      exact (ite_eq_right ne).trans (ite_eq_right (fun e=>ne (List.mem_append_left _ e))).symm
    · rw [same]
      unfold Proposal.amount
      rw [←z.S,←z.q,←z.cs]
      exact good
    · intro i mi j mj nj ne
      unfold Proposal.amount
      rw [←z.S,←z.q,←z.cs]
      refine ParityPivotDual.pivot (ParityCopyDual.complete z.d v) l r
        z.sized.1 z.sized.2.1 sz fr full (prod (surround b))
        ?_ (.refl _) zero ev mi mj nj ne
      intro x mx y my ny nz
      apply good x mx y _ nz
      rcases List.mem_append.mp my with h₀|h₀
      · exact active z h₀ ny
      exact (List.mem_append.mp h₀).resolve_left ny
  refine ⟨M,v,pkt,zero,?_⟩
  intro i mi j mj tight
  rw [faceRows pkt mi,faceCols z v mj] at tight
  have fee : sep z.d.S z.d.q z.d.cs i j= -col b.src v i+col b.src v j := by
    rw [z.S,z.q,z.cs]
    exact tight
  have fresh : ∀g∈b.newGates,NoLeak (pad b.rows b.cols M)
      (sep z.d.S z.d.q z.d.cs) (col b.src v) g := by
    rw [z.S,z.q,z.cs]
    exact freshSilent a busy p pkt zero
  have old := ParityShieldRound.quiet z.d z.plan only sch full (prod _) upd (a.guard p both)
  have keep := stableProgram z.d.nonneg z.plan.shape upd.2.2 valid legal old fresh fee
  rw [pkt.normalized]
  exact keep.trans (ite_eq_left ⟨mi,mj⟩)

#print axioms faceRows
#print axioms faceCols
#print axioms freshSilent
#print axioms normalized
end PortChart.Exit.Boundary
