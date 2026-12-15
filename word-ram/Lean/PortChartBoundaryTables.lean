import PortChartBoundaryPaid

/-! The two generalized shadow tables are extracted from the very same
physical packet. No alternative dual solution is assumed. -/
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

def contraZone (b : Proposal F (Lex P)) := (surround b).filter (fun j=>decide (j∉b.target))

def Zero (b : Proposal F (Lex P)) (v : Nat→Lex P) :=
  price v ((b.X++b.C)++(b.Y++b.T))=0

theorem harvest (a : h.Contact sc u) : ∃ M v, Packet h.board M v ∧ Zero h.board v := by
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
  refine ⟨M,v,⟨?_,ex,?_,?_,?_,z.table only prod,?_,?_⟩,zero⟩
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

def Left (b : Proposal F (Lex P)) (M : Nat→Nat→F) (v : Nat→Lex P) (m : Nat→Nat) :=
  TightTable (b.installed b.matching) M (b.X++b.C) (b.Y++b.T) (b.beforeCols++b.T)
    (contraZone b) b.zones b.p b.cs v (amt b v) m

def Right (b : Proposal F (Lex P)) (M : Nat→Nat→F) (v : Nat→Lex P) (m : Nat→Nat) :=
  TightTable (PortChart.Boundary.dual (b.installed b.matching)) (contra M)
    (b.Y++b.T) (b.X++b.C) b.src b.target b.zones b.p b.cs v (amt b v) m

theorem tables (a : h.Contact sc u) (w : Packet h.board M v) (zero : Zero h.board v) :
    ∃m,Left h.board M v m ∧ Right h.board M v m := by
  let b:=h.board
  let z:=a.annotation
  obtain ⟨m,one⟩:=a.installedOnly
  have pos : ∀k∈b.cs,0<b.p k := a.paid
  have nn : ∀k∈b.cs,0≤b.p k := by
    intro k mk
    exact (pos k mk).1
  have rows : b.X++b.C⊆b.src:=z.extendedCut.2.2.1
  have cols : b.Y++b.T⊆b.beforeCols++b.T:=z.extendedCut.2.2.2
  have nd : ((b.X++b.C)++(b.Y++b.T)).Nodup:=ParityAugment.disjoint z.plan.labels
  have prices : ParityCopyDual.Good (b.installed b.matching) (b.X++b.C)
      (b.beforeCols++b.T) b.amount v := fun _ mi=>w.fe _ (rows mi)
  have l (x) (mx:x∈b.X++b.C) :=flat pos prices cols nd one zero mx
  refine ⟨m,⟨nd,one,l,?_,prices,?_,nn,cols⟩,
    ⟨List.perm_append_comm.nodup_iff.mp nd,dualOnly one,?_,?_,?_,?_,nn,rows⟩⟩
  · exact leftLaw w.exchange z.sized.1 w.prod (fun _ e=>(List.mem_filter.mp e).1)
      (fun _ e=>of_decide_eq_true (List.mem_filter.mp e).2)
      (fun j mj f=>(List.nodup_append.mp z.grid).2.2 j f j mj rfl)
  · intro i mi j mj hit
    have hi : i∈b.target := by
      obtain ⟨L,_,r⟩:=w.exchange.parts
      exact r.symm.subset (List.mem_append_right _ mi)
    have xi := w.exchange.fresh i mi
    have next : j∉b.target := of_decide_eq_true (List.mem_filter.mp mj).2
    have ok:=w.raw i hi j (List.mem_filter.mp mj).1 next hit
    change b.amount i j ≤ -v i + moved b.src b.target v j
    unfold PortChart.Boundary.moved col
    rw [ite_eq_right next]
    rw [col,ite_eq_right xi] at ok
    exact ok
  · intro y my
    have d:=one.1.col _ my
    have ⟨f,q⟩:=l (m y) d.1
    rw [d.2] at f q
    exact ⟨by grind only,fun k mk=>(q _ mk).symm⟩
  · exact rightLaw w.exchange z.sized.1 w.basis w.prod
  · intro j mj i mi nz
    rw [ParityTight.sep_symm]
    have e : sep b.zones b.p b.cs i j ≤ v i+v j := w.fe i mi j (cols mj) nz
    grind only
  · intro i mi j mj nz
    have ij : i∈b.src := rows mi
    have ni := (source w.exchange z.sized.1 mi).2
    have ne : M j i ≠ 0 := by
      intro e
      apply nz
      unfold contra
      rw [e]
      grind only
    have ok:=w.raw j mj i (List.mem_append_left _ ij) ni ne
    rw [ParityTight.sep_symm]
    change b.amount j i ≤ -v i + moved b.src b.target v j
    unfold PortChart.Boundary.moved col
    rw [ite_eq_left mj]
    rw [show col b.src v i= -v i from ite_eq_left ij] at ok
    grind only [col]

#print axioms harvest
#print axioms tables
end PortChart.Exit.Boundary
