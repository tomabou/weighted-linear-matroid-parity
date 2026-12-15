import WordClockCarouselGap
import WordClockCarouselProof
import WordClockTemplateAll
import WordSpotLast
import WordGaugeOutputWindow
import WordClockTransientSite
import WordBiasWired

namespace WordRAM.Native.Flow
open Ordinary ParityCode ParityRectRun WordRAM.FieldCPU RollKernel
open WordAudit.Clock.Agenda
open WordAudit.Foreign.Weave (emit Plot instr)
open WordRAM.FieldCPU.Repair.Reseat
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
variable {k:Nat}

theorem Dry.weave (c:Plot) (p:Nat):Dry (emit c p):=by
  induction c generalizing p with
  | op a=>cases a <;> exact byScan rfl
  | join a b h j=>exact (h _).cat (j _)
  | loop _ _ _ ih=>exact Dry.cat (byScan rfl) ((ih _).cat (byScan rfl))
  | test _ _ _ _ a b=>exact Dry.cat (byScan rfl) ((b _).cat (Dry.cat (byScan rfl) (a _)))

theorem Dry.label (p:Nat):Dry (LabelMap.code p):=by
  unfold LabelMap.code
  exact (Dry.weave _ _).cat (Dry.cat (byScan rfl) (Dry.weave _ _))

theorem Dry.lanes (p:Nat):Dry (laneCode p):=by
  unfold laneCode
  exact (Dry.weave _ _).cat (Dry.cat (byScan rfl)
    (Dry.cat (byScan rfl) (Dry.cat (byScan rfl) (Dry.weave _ _))))

theorem Dry.allLanes (p:Nat):Dry (laneCodeAll p):=by
  unfold laneCodeAll
  exact (Dry.weave _ _).cat (Dry.cat (byScan rfl)
    (Dry.cat (byScan rfl) (Dry.cat (byScan rfl) (Dry.weave _ _))))

theorem Dry.upgraded (a:Recipe .rect (2*k) (4*k+1)) (done:Nat) {extra:List Code}
    (h:Dry extra):Dry (Origin.upgrade++(Campus.exit a done++extra)):=by
  unfold Campus.exit
  exact Dry.cat (byScan rfl) ((Dry.weave _ _).cat h)

theorem Dry.tape (p h i:Nat):Dry (Carousel.tape p h i):=by
  induction i with
  | zero=>exact Dry.weave _ _
  | succ i ih=>
    rw [Carousel.tape,Carousel.source,WordAudit.Clock.Agenda.image]
    exact ih.cat ((Dry.weave _ _).cat (((Dry.lanes _).cat ((Dry.weave _ _).cat (Dry.label _))).cat (Dry.weave _ _)))

theorem Dry.gap (p:Nat) (x y:Bool):Dry (Gap.code p x y):=by
  cases x <;> cases y <;> exact byScan rfl

theorem Dry.burst (p i:Nat):Dry (Carousel.burst p i):=by
  induction i with
  | zero=>exact (Dry.weave _ _).cat (Dry.weave _ _)
  | succ i ih=>
    rw [Carousel.burst,Carousel.shot]
    exact ih.cat ((Dry.weave _ _).cat (Dry.gap _ _ _))

theorem Dry.gapSheet (p h:Nat):Dry (Carousel.sheet p h):=by
  unfold Carousel.sheet Carousel.postClock Carousel.naming Carousel.finalizing
  exact (Dry.burst _ _).cat (((Dry.weave _ _).cat (Dry.weave _ _)).cat
    ((Dry.weave _ _).cat (Dry.weave _ _)))

open SeedStage.Full.Preorder (imageAt)
theorem Dry.atTree (T:TensorBlocks.Table) (p:Nat):Dry (imageAt T p):=by
  unfold imageAt SeedStage.Full.Preorder.setup
  exact ((Dry.weave _ _).cat (Dry.weave _ _)).cat (Dry.cat (byScan rfl) (byScan rfl))


/-- The exact shape of Bind.mountedAt. The three programs are arbitrary
index-only plots; their numeric addresses may depend on the tensor table. -/
theorem Dry.calendar (T:TensorBlocks.Table) (a b c:Plot) (p q r s h g t u v:Nat):
    Dry ([.lit .labels 1,.lit .scale (-1)] ++
      (emit a p ++ (emit b q ++ (Low32.Deck.code r ++
      (Carousel.tape s h 4 ++ (Carousel.sheet g h ++
      (imageAt T t ++ (emit c u ++ Low32.Deck.Back.code v)))))))):=by
  refine Dry.cat ?_ (Dry.cat (Dry.weave _ _) (Dry.cat (Dry.weave _ _)
    (Dry.cat ?_ (Dry.cat (Dry.tape _ _ _) (Dry.cat (Dry.gapSheet _ _)
    (Dry.cat (Dry.atTree _ _) (Dry.cat (Dry.weave _ _) ?_))))))) <;> exact byScan rfl

#print axioms Dry.calendar

#print axioms Dry.upgraded
#print axioms Dry.tape
#print axioms Dry.atTree
end WordRAM.Native.Flow
