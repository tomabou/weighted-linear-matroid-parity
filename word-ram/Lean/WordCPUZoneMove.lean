import WordGrowCampus
import WordGaugeOutputCampus
import WordLapseSettle
namespace WordAudit.Clock.Agenda.Send.High.Grid
open WordRAM Native Ordinary FieldCPU
open RollKernel (Recipe)
open WordRAM.Native.Flow (Dry Ext Piece Good Masked)
open Repair.Reseat (At)
set_option maxRecDepth 14000
set_option maxHeartbeats 3600000

private def marker : Code := .ordinary (.mov (.reg 7) (.reg 9))
private def testMove : Code → Bool
  | .ordinary (.mov (.reg 7) (.reg 9)) => false
  | _ => true

private theorem markerAt {k p pc:Nat} {prog:List Code} (a:Recipe .rect (2*k) (4*k+1))
    (loc:At p (Lapse.settle a p pc) prog) : prog.getD p (.ordinary .abort)=marker := by
  obtain ⟨f,t,rfl,rfl⟩:=loc
  rw [List.getD,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

private theorem coldMarker {prog:List Code} (boot:∃t, prog=WordBootLinked.front++t) :
    prog.getD 478 (.ordinary .abort)≠marker := by
  obtain ⟨t,rfl⟩:=boot
  have lt : 478<WordBootLinked.front.length := by rw [WordBootLinked.length]; decide
  rw [List.getD,List.getElem?_append_left lt,WordBootLinked.front]
  let xs:= WordBootWinner.front ++ WordBootPivotLayout.code WordBootWinner.front.length
  have size:xs.length=474:=by
    rw [show xs=WordBootWinner.front ++ WordBootPivotLayout.code WordBootWinner.front.length by rfl,
      List.length_append,WordBootWinner.frontSize,WordBootPivotLayout.length]
  rw [List.getElem?_append_right (show xs.length≤478 by omega), size]
  change (Code.ordinary .yes) ≠ Code.ordinary (.mov (.reg 7) (.reg 9))
  intro e
  cases e

private theorem emitMarker {i q:Nat} {prog:List Code}
    (loc:At q (Terminal.emit q) prog) (hit:Masked q 24 i) :
    prog.getD i (.ordinary .abort)≠marker := by
  obtain ⟨f,t,rfl,rfl⟩:=loc
  have cap : i-f.length<(Terminal.emit f.length).length := by
    rw [Terminal.length]; unfold Masked at hit; omega
  rw [List.getD,List.getElem?_append_right hit.1,List.getElem?_append_left cap,List.getElem?_eq_getElem cap]
  have test : (Terminal.emit f.length).all testMove=true:=rfl
  have yes:=(List.all_eq_true.mp test) _ (List.getElem_mem cap)
  intro e
  change (Terminal.emit f.length)[i-f.length]=marker at e
  rw [e] at yes
  exact Bool.false_ne_true yes

private theorem sealMove {b k : Nat} (a:Recipe .rect (2*k) (4*k+1)) (T:TensorBlocks.Table) (f front prog:List Code)
    (cold:Piece b 0 f (fun i=>i=478)) (near:Ext f front)
    (rest:Ext (Gift.Restore.exit T front) prog) (width:Small b prog.length)
    (boot:∃t, prog=WordBootLinked.front++t) :
    ∃zone:Nat→Prop, Good b zone 0 prog ∧ ∀p pc, At p (Lapse.settle a p pc) prog →¬zone p := by
  have html:=Piece.exit T (near.piece cold) (width.down rest.weaker)
  refine ⟨_,(rest.piece html).good,?_⟩
  intro j pc loc
  have eq := markerAt a loc
  rintro (rfl|m)
  · exact coldMarker boot eq
  refine emitMarker ?_ m eq
  obtain ⟨mid,image,_⟩:=Native.Flow.around T front
  obtain ⟨t,r,_⟩:=rest
  let u:=Native.Flow.atGate T front
  refine ⟨u++Pull.codeAt u.length,mid++t,?_,?_⟩
  · rw [List.length_append]; rfl
  simp only [r,image,u,List.append_assoc]

theorem moveZone {k b:Nat} (a:Recipe .rect (2*k) (4*k+1)) (g:Design)
    (width:Small b (binary a g).length) (first:Small b 478)
    (init:Dry g.init) (middle:Dry g.middle) (through:Dry g.through)
    (tail:Ext (lead a g) (binary a g))
    (boot:∃t, binary a g=WordBootLinked.front++t) :
    ∃zone:Nat→Prop, Good b zone 0 (binary a g) ∧
      ∀p pc,At p (Lapse.settle a p pc) (binary a g)→¬zone p := by
  let f:=WordAudit.Clock.Agenda.Send.campusFront a g.ex g.resume g.halt g.alt g.init g.middle g.through
  let pc:=f.length
  let head:=f++WordAudit.Clock.Agenda.Send.block a pc (risePC a g) g.seedPc
  let front:=Consult.Track.crossed a.tab head (routePC a g)
  have cold : Piece b 0 f (fun i=>i=478) :=
    Piece.campus a g.ex g.resume g.halt g.alt g.init g.middle g.through first init middle through
  have begin : Ext f head :=
    (Ext.refl f).extend (Native.Flow.Dry.block a pc (risePC a g) g.seedPc)
  have near : Ext f front :=
    begin.extend (Native.Flow.Dry.cross a.tab head.length (routePC a g))
  have placed : lead a g =
      ContactSeed.Returning.ramp a g.d (Consult.Track.sendBase a.tab front)
        [.ordinary (.jump g.dest)] [] :=
    (WordAudit.Clock.Agenda.Send.onClock a g.d g.ex g.resume g.halt g.alt (routePC a g)
      g.dest (risePC a g) g.seedPc g.init g.middle g.through []).1
  have rest₀ : Ext (Gift.Restore.exit a.tab front) (lead a g) := by
    rw [placed]
    exact Native.Flow.sendTail a g.d g.dest front [] Native.Flow.nilDry
  have rest : Ext (Gift.Restore.exit a.tab front) (binary a g) := rest₀.trans tail
  exact sealMove a a.tab f front (binary a g) cold near rest width boot

#print axioms moveZone
end WordAudit.Clock.Agenda.Send.High.Grid
