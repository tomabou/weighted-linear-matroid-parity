import PortChartBoundarySpares
/-! A selected crossing of two old high faces cannot be the cause
of a missing post-augmentation lead. The proof also covers arbitrarily
deep chains of retired child buds below the two principal faces. -/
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
open PortPivot
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (zero : Zero h.board v)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

variable {m : Nat→Nat} {N : Nat→Nat→F}
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (mk : k∈h.board.new) (c : Child (reserve h.board) j k)
  (one : Only (h.board.installed h.board.matching) (h.board.X++h.board.C)
    (h.board.Y++h.board.T) m)
local notation "R₀" => reserve h.board
local notation "A₀" => h.restarted u routes

open Harvest.Contact

include a pkt zero busy p both prior guarded mk c

theorem compensatesLead (comp : Compensates h k) :
    Slice.Lead (A₀) (R₀) k j := by
  apply Classical.byContradiction
  intro no
  have kc:=(a.visitedFee mk).1
  obtain ⟨n,only⟩:=a.installedOnly
  obtain ⟨x,cx,_⟩:=a.crossing mk
  rcases a.counterPair mk cx comp with ⟨l,ml,d,hx⟩ | ⟨l,ml,r,mr,d,e,ne,hx⟩
  · subst x
    have tipFree:=tipSpare a busy p mk
    have chosen:=terminalProjection a pkt zero mk only d cx
    have ⟨raw,fee⟩:=preStable a pkt zero guarded only cx.1 chosen tipFree
    obtain ⟨z,mz,on,zw,cost,_⟩:=restoreAfter a pkt guarded.ret both ml
      (externalTip a mk d) (tipFree l ml) raw fee
    have post : k∈(R₀).cs := a.annotation.rosterOrder.mem_iff.mpr kc
    have mt:=(rackAxes (B)).subset (maskLive _ (exclusive a.vault post).2).1
    have inner : (R₀).sets l z=true := (maskAxis _ _ ((rackAxes (B)).symm.subset mz)).trans on
    exact a.noTip busy p both prior mk c no ((childrenContact a kc).mpr d) inner
      (guarded.stable mz mt zw cost)
  have chosen:=budProjection a pkt zero mk only d e ml hx
  have spare:=siteSpare a (a.newBud mr)
  have ⟨raw,fee⟩:=preStable a pkt zero guarded only (a.newBud ml) chosen spare
  have out : (B).zones l (bud (W) r)=false :=
    (central a mk e d.key).trans (externalTip a mk d)
  obtain ⟨z,mz,on,zw,cost,_⟩:=restoreAfter a pkt guarded.ret both ml out (spare l ml) raw fee
  have u₁ := (childrenContact a kc).mpr d
  have u₂ := (childrenContact a kc).mpr e
  have inner : (R₀).sets l z=true := (maskAxis _ _ ((rackAxes (B)).symm.subset mz)).trans on
  have outside₀ : (B).zones r z=false := by
    rw [←maskAxis _ _ ((rackAxes (B)).symm.subset mz)]
    exact Bool.eq_false_iff.mpr (fun act=>ne (u₁.unique a.vault.top.lam u₂ inner act))
  have diff : z≠bud (R₀) r := by
    intro eq
    rw [eq] at inner
    exact Bool.false_ne_true ((childFree a.vault u₂ _ u₁).symm.trans inner)
  have second : (B).amount (bud (W) r) z=amt (B) v (bud (W) r)+amt (B) v z := by
    rw [reflectSep,cost,AddCommMonoid.add_comm]
  obtain ⟨y,my,yes,yz,bill,_⟩:=restoreAfter a pkt guarded.ret both mr outside₀ diff zw.swap second
  have restored : (R₀).sets r y=true := (maskAxis _ _ ((rackAxes (B)).symm.subset my)).trans yes
  exact a.noBridge busy p both prior mk c no u₂ u₁ ne.symm restored inner
    (guarded.stable my mz yz bill)

#print axioms compensatesLead
end PortChart.Exit.Boundary
