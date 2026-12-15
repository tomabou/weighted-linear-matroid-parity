import WordAuditPairMixed
import WordAuditPairSchur
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

/- Survivors and row orientation adapted from PortChartReleaseTouch and ReleaseRelay. -/
theorem links (a : Station sc u X w) (mk:k∈w.cs) :
    (w.link k).1∈X.desk.shelf.rows ∧ (w.link k).2∈X.desk.shelf.cols := by
  obtain ⟨rows,cols⟩:=RebuildRep.order (RebuildRetire.ext (s:=a.board) mk)
  refine ⟨List.mem_append_right _ ?_,List.mem_append_right _ ?_⟩
  · rw [a.escrow.layout.1];exact rows.mem_iff.mpr (List.mem_cons_self)
  rw [a.escrow.layout.2];exact cols.mem_iff.mpr (List.mem_cons_self)


abbrev parent (X:Frontline F P) (w:Books P) (k:Nat) := Station.father X.desk (w.stalk k)
abbrev gate (X:Frontline F P) (w:Books P) (k:Nat) := X.desk.s.entry (w.stalk k)

theorem survived (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) :
    Touch X.desk.shelf.M (parent X w k) (gate X w k) ∧
      parent X w k∈shorter a.board.w k ∧ gate X w k∈shorter a.board.w k := by
  let d:=w.stalk k
  let p:=parent X w k
  let g:=gate X w k
  have v:=a.armed.ready.live
  have sender : X.desk.s.g.role d=.plus := (a.flag mk pay).2
  have pred:X.desk.s.prev (X.desk.s.g.block d)=some p:=(a.returning mk pay).1
  have touch : Touch X.desk.shelf.M p g:=v.links _ _ sender pred
  obtain ⟨on,off⟩:=Shelf.places v.sparse touch
  have parentStep:=v.book.parent _ _ sender pred
  have no : X.desk.s.g.block p≠X.desk.s.g.block d := by
    intro m
    have lt:=parentStep.2.1
    rw [m] at lt
    exact Nat.lt_irrefl _ lt
  have ng : g≠d:=fun eq=>parentStep.2.2.1 ((congrArg X.desk.s.g.role eq).trans sender)
  refine ⟨touch,a.survives mk on (a.oldOutside mk no),a.survives mk off ?_⟩
  intro mem
  have kind : g=d ∨ g=w.tip k:=by
    change g=(w.link k).1 ∨ g=(w.link k).2 at mem
    unfold d Books.stalk Books.tip
    split <;> grind
  have at0:=kind.resolve_left ng
  have common:X.desk.s.g.block g=X.desk.s.g.block p:=by
    rw [at0]
    exact cab.kept.enclosed a.escrow.toNetwork v.sparse mk p (at0 ▸ touch.symm)
  exact no (common.symm.trans (v.book.entrance sender pred).2)


local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k

structure Physical (S:Store F) (N d' r' p' g':Nat) : Prop where
  row:d'<N
  col:r'<N
  incoming:p'<N
  entry:g'<N
  nz:eval S d' r'≠0

theorem physical (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) (m:WordField.Model X name top S) (high:top≤N) (δ:ParityPrice.Lex P):
    let M:=(retired (a.shiftBoard δ) k mk).M
    let U:=schur (eval S) (name d₀) (name r₀)
    Physical S N (name d₀) (name r₀) (name p₀) (name g₀) ∧
      M p₀ g₀=U (name p₀) (name g₀) ∧ M g₀ p₀=U (name g₀) (name p₀):=by
  obtain ⟨edge,rp,rg⟩:=survived a mk pay cab
  obtain ⟨hp,hg⟩:=Shelf.places a.armed.ready.live.sparse edge
  obtain ⟨ld,lr⟩:=links a mk
  have hd:WordField.live X d₀:=List.mem_append_left _ ld
  have hr:WordField.live X r₀:=List.mem_append_right _ lr
  have fit (i:Nat) (h:WordField.live X i):name i<N:=Nat.lt_of_lt_of_le (m.lt i h) high
  have nz:eval S (name d₀) (name r₀)≠0:=by
    rw [←m.eq _ hd _ hr]
    exact (a.sealed cab mk).1
  refine ⟨⟨fit _ hd,fit _ hr,fit _ hp,fit _ hg,nz⟩,?_⟩
  change (if p₀∈shorter a.board.w k ∧ g₀∈shorter a.board.w k then schur X.desk.shelf.M
    d₀ r₀ p₀ g₀ else 0)=_ ∧ (if g₀∈shorter a.board.w k ∧ p₀∈shorter a.board.w k
      then schur X.desk.shelf.M d₀ r₀ g₀ p₀ else 0)=_
  rw [ite_eq_left (And.intro rp rg),ite_eq_left (And.intro rg rp)]
  simp only [schur,m.eq _ hp _ hg,m.eq _ hg _ hp,m.eq _ hp _ hr,m.eq _ hg _ hr,
    m.eq _ hd _ hp,m.eq _ hd _ hg,m.eq _ hd _ hr,and_self]

#print axioms physical
end WordAudit.Schur
