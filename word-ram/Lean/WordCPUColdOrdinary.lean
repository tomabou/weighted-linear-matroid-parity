import WordBootComputedHigh
import WordContactView
import WordGiftOpen

namespace WordRAM.FieldCPU.Cold
open Lean.Grind WordRAM Ordinary Native ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.RoundState.Rotor
open WordRelative.Source (Good boot seed)
open PortController (span grand)
open PortChart (Job)
open PortBill (physical)
open StencilPort (header)
open StencilStartup (directory)
open RollCode (Tape pack)
open Arena (Shown liftTape pinned)
open Gauss (Result Base high)
open WordAudit.Foreign.Weave (OnHeader)
open WordBootBoardAt (Archived)
set_option maxHeartbeats 1300000
set_option maxRecDepth 10600
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {T : TensorBlocks.Table} {ok : Good T sc u (boot T sc u)}
  {b f pc n old base initial : Nat} {C : Codec F f} {σ : State b f} {prog : List Code}
  {x : Ctrl F P} {X : Tape F} {J : Job F P}

theorem ordinary (legal : u.Legal) (even : u.m%2=0)
    (ju : J.u=u) (jh : J.header=header T)
    (h : Result T u x b old (seed ok).x.line X)
    (top : X.ix (header T+1)=high J)
    (showing : Shown C x T (physical u.n) (directory T u.n) X σ base)
    (archive : Archived σ u (directory T u.n) (physical u.n))
    (on : OnHeader σ X (directory T u.n) (physical u.n))
    (pre : ∃q,Start prog u (pack x X q) initial)
    (pos : σ.pc.val=pc) (le : old≤n) (cl : base≤n) (stle : initial≤n) (p : pc≤n)
    (room : Small b n) :
    let Y:=liftTape X σ
    lower b C (pack x Y pc)=σ ∧ Start prog u (pack x Y pc) n ∧
      StencilRelink.Buffer T (Base u x) (physical u.n) (FiveBound.width u.n) (directory T u.n) Y ∧
      Pane.Directory b n (directory T u.n) (physical u.n) Y (seed ok).x.line id ∧
      Seal.kept (directory T u.n) (physical u.n) u Y ∧
      Y.ix (header T+1)=high J ∧ directory T u.n+physical u.n*physical u.n≤Y.ix (header T+1) ∧
      WordField.Model (seed ok).x.line id (PortController.span u) (Base u x) := by
  intro Y
  let D:=directory T u.n
  let N:=physical u.n
  have large : 64≤N := by
    have h:=legal.1
    have q:=legal.2.1
    unfold N physical
    omega
  have d₀ : header T+1<D+N*9 := by
    unfold D directory
    change header T+1<header T+8+3*N+N*9
    omega
  have eqHigh : Y.ix (header T+1)=high J := by
    have sm : Small b (header T+1) := room.down (by
      have z := h.1.hi
      change D+16*N≤old at z
      omega)
    change (if header T+1<2^b then Probe.index σ (header T+1) else X.ix (header T+1))=_
    rw [ite_eq_left (show header T+1<2^b from sm),showing.keep _ sm (.inr (.inr (.inl ⟨by omega,d₀⟩))),top]
  have hHigh : D+N*N≤high J := by
    unfold high Job.base Job.N D directory N physical
    rw [ju,jh]
    omega
  obtain ⟨q,start⟩:=pre
  have pre' : Start prog u (pack x X pc) n :=
    ⟨⟨p,fun i=>(start.moves.2 i).trans stle⟩,start.prog.trans stle,start.rows.trans stle,
      start.pairs.trans stle,start.columns.trans stle⟩
  have obs : Shown C x T N D X σ n :=
    ⟨showing.keep,showing.data,showing.out,fun i hi=>(showing.low i hi).trans cl⟩
  have sealRoom : Small b (Seal.slot D N+1) := room.down (by
    have hh:=h.2.2.1
    have bnd: X.ix (header T+1)≤ initial:= start.moves.2 _
    unfold Seal.slot at *
    omega)
  have ax : ∀i∈(seed ok).x.line.desk.shelf.axes,i<N :=
    fun i hi=>Nat.lt_of_lt_of_le (h.2.2.2.lt i hi) (by
      have t:=legal.2.1
      unfold PortController.span N physical
      omega)
  have sz : (seed ok).x.line.desk.shelf.axes.length≤N := by
    have x := RoundState.countAxes (seed ok).ok.state.mounted.st even
    have e:(seed ok).x.book.cs=[]:=rfl
    rw [e,List.length_nil,Nat.add_zero] at x
    rw [x]
    have t:=legal.2.1
    unfold PortController.grand ParityPriceDigits.count Input.n at *
    unfold N physical Input.n
    omega
  have dir := Gift.Restore.raiseDir h.1 le room
  obtain ⟨eq,next,buffer,ordinary,sealKeep⟩:=
    WordContactView.from_native obs pos pre' h.2.1 dir ax ax sz on sealRoom archive.1 archive.2
  exact ⟨eq,next,buffer,ordinary,sealKeep,eqHigh,eqHigh.symm ▸ hHigh,h.2.2.2⟩

#print axioms ordinary
end WordRAM.FieldCPU.Cold
