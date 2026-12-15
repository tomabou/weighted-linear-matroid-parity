import WordGaugeRoute
/-! A marked idle group is a common translation of the *same*
phase-initial true-height array, with both primary and auxiliary exact. -/
namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}

open WordOrbit.Address (axes)
open ParityBud
open WordRelative.Source WordRelative
variable {w₀ : Books P} {ls : List (Invoice F P)} {ts : List (WordAudit.Tick F P)}
  {c₀ : Cursor sc u}

theorem markedStart (a : Ready sc u x) (_mk : k∈x.book.cs)
    (eq : bud x.book k=d) (mark : x.line.mark (x.line.desk.s.g.block i)=some d) :
    Gauge.start x.book k = -x.book.p d := by
  have net:=(a.state.mounted.st.escrow.marks _ _ mark)
  have void : H x.book d=x.book.p d := WordSize.uncovered net.2.2
  have zero : ancestorPay x.book k=0 := by
    rw [ancestorPay,eq]
    change x.book.p d-ParityShieldPort.depth x.book.sets x.book.q x.book.cs d=x.book.p d at void
    grind only
  rw [Gauge.start,zero,eq,void]
  grind only

theorem atMark (a : Ready sc u x) (h : Stable w₀ x)
    (mi : i∈axes x) (idle : x.line.desk.s.g.role i=.idle)
    (own : x.line.mark (x.line.desk.s.g.block i)=some d) :
    ∃k∈w₀.cs,w₀.stalk k=d ∧
      ∀j∈axes x,x.line.desk.s.g.block j=x.line.desk.s.g.block i →
        j≠d → x.line.desk.s.g.role j=.idle →
          w₀.sets k j=true ∧ x.line.desk.s.g.h j+x.book.p d=relPrice w₀ k j := by
  have st := a.state.mounted.st
  have z := WordRelative.Signed.leaf a.state.toRoundInvariant mi idle own
  obtain ⟨k,mk,eq,_,cover⟩:=Gauge.Signed.markTop st own
  have cost:=markedStart a mk eq own
  change x.book.stalk k=d at eq
  have marker := st.escrow.marks _ _ own
  have id := (st.escrow.toNetwork.stalk mk).2.1
  rw [eq] at id
  have live : ¬Sealed x.line x.book k := by
    rintro ⟨_,e,me,minus⟩
    have de := Option.some.inj (own.symm.trans ((congrArg x.line.mark
      (marker.2.1.symm.trans id)).trans me))
    exact Role.noConfusion (z.1.symm.trans ((congrArg x.line.desk.s.g.role de).trans minus))
  obtain ⟨m,s,l⟩:=h.1 k mk live
  refine ⟨k,m,by unfold Books.stalk at eq ⊢;rwa [s,l] at eq,?_⟩
  intro j mj near ne ij
  have on := (cover _ mj).mpr ⟨near,ne⟩
  have dk:=Slice.docket st a.state.mounted.stock.cab
  have vis : x.line.desk.s.g.h j=H x.book j:=st.escrow.passive _ mj ij
  refine ⟨by rwa [s] at on,?_⟩
  rw [←h.2 _ mk live j on,relPrice,dk.fromTip mk,cost,vis]
  grind only

def translated (w₀ : Books P) (x : Sheet F P) (k i : Nat) :=
  H w₀ i - (H w₀ (tip w₀ k) + x.book.p (w₀.stalk k))

theorem actual (a₀ : Ready sc u z) (a : Ready sc u x) (h : Stable z.book x)
    (mi : i∈axes x) (idle : x.line.desk.s.g.role i=.idle) :
    (i,x.line.desk.s.g.h i)∈centers x ∨
    ∃k∈z.book.cs,z.book.sets k i=true ∧
      (z.book.stalk k,x.book.p (z.book.stalk k))∈centers x ∧
      x.line.desk.s.g.h i=translated z.book x k i ∧
      ∃ f,Tagged sc (List.range (grand u)) (relPrice z.book k i) f ∧
        ∀l,f l≠0 → l<grand u ∧ z.book.sets k (2*l)=true ∧
        f l=2*ForestLine.coeff x.line.desk.shelf.B l := by
  rcases router a mi idle with q|⟨d,own,tag,f,valid,bound⟩
  · exact .inl q
  by_cases e : i=d
  · left;rw [e,(share a mi idle own).2.2.2];exact tag
  obtain ⟨k,mk,eq,prices⟩:=atMark a h mi idle own
  obtain ⟨on,fee⟩:=prices i mi rfl e idle
  obtain ⟨l,ml,ed,scope⟩:=fixedMask a h.1 mi idle own
  have uniq : k=l := by
    exact stalkUnique a₀ mk ml (eq.trans ed.symm)
  subst l
  right
  refine ⟨k,mk,on,by rw [eq];exact tag,?_,f,by rwa [←fee],?_⟩
  · unfold translated
    rw [eq]
    unfold relPrice at fee
    grind only
  intro l ne
  obtain ⟨v,own,sig⟩:=bound l ne
  exact ⟨v,(scope l v).mp own,sig⟩

#print axioms atMark
#print axioms actual
end WordOrbit.Raw
