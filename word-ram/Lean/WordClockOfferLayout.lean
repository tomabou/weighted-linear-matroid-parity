import WordClockReceiptHit
import WordClockOfferLength
import WordBootWiredImage
namespace WordBootWiredImage
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Repair.Reseat (At image returnPc bundle offerCode sizeOfRead placeLen)
open Native.Probe (Lines)
open RollKernel (Recipe)
set_option maxRecDepth 9100
set_option maxHeartbeats 95000
variable {b k resume stop done hit : Nat} {a : Recipe .rect (2*k) (4*k+1)}
  {o:Exits} {init beforeContact back text extra gap:List Code} {tail:Tail}

theorem hitLength (a : Recipe .rect (2*k) (4*k+1)) (o:Exits)
    (resume stop done:Nat) (init:List Code):
    (hitStart a o resume stop done init).length=
      returnPc a (clockStart a o resume stop init).length+1:=by
  exact (show (hitStart a o resume stop done init).length=
      (clockStart a o resume stop init).length+(image a (clockStart a o resume stop init).length done).length
     from List.length_append).trans (imageLength a _ _)

theorem jumpAt (a : Recipe .rect (2*k) (4*k+1)) (o:Exits)
    (resume stop done hit:Nat) (tail:Tail) (init beforeContact back:List Code):
    At (returnPc a (clockStart a o resume stop init).length+1) [Code.ordinary (.jump hit)]
      (code a o resume stop done hit tail init beforeContact back):=by
  let c:=contactStart a o resume stop done hit init beforeContact
  obtain ⟨rest,eq⟩:=tail.keeps a.tab c back
  refine ⟨hitStart a o resume stop done init,beforeContact++rest,
    (hitLength a o resume stop done init).symm,?_⟩
  unfold code
  change tail.build a.tab c back=_
  rw [←eq]
  unfold c contactStart
  simp only [List.append_assoc]

theorem tally (head gap:List Code) (z hit:Nat) (len:head.length=z+1):
    z+2+gap.length=((head++[Code.ordinary (.jump hit)])++gap).length:=by
  simp only [List.length_append,List.length_cons,List.length_nil,len]

theorem beforeAt (a : Recipe .rect (2*k) (4*k+1)) (o:Exits)
    (resume stop done hit:Nat) (tail:Tail) (init gap text extra back:List Code):
    At (returnPc a (clockStart a o resume stop init).length+2+gap.length) text
      (code a o resume stop done hit tail init (gap++text++extra) back):=by
  let c:=contactStart a o resume stop done hit init (gap++text++extra)
  obtain ⟨rest,eq⟩:=tail.keeps a.tab c back
  refine ⟨(hitStart a o resume stop done init++[Code.ordinary (.jump hit)])++gap,extra++rest,?_,?_⟩
  · exact tally (hitStart a o resume stop done init) gap (returnPc a (clockStart a o resume stop init).length) hit (hitLength a o resume stop done init)
  unfold code
  change tail.build a.tab c back=_
  rw [←eq]
  unfold c contactStart
  simp only [List.append_assoc]

def selected (a : Recipe .rect (2*k) (4*k+1)) (o:Exits) (resume stop:Nat) (init gap:List Code):=
  returnPc a (clockStart a o resume stop init).length+2+gap.length

def routed (a : Recipe .rect (2*k) (4*k+1)) (o:Exits)
    (resume stop done:Nat) (tail:Tail) (init gap extra back:List Code):=
  code a o resume stop done (selected a o resume stop init gap) tail init (gap++offerCode++extra) back

theorem routedAt (done:Nat) (tail:Tail) (extra back:List Code)
    (small:Small b (selected a o resume stop init gap+3)):
    let pc:=(clockStart a o resume stop init).length
    let dest:=selected a o resume stop init gap
    let q:=routed a o resume stop done tail init gap extra back
    (∃ rest,q=bundle a (clockStart a o resume stop init) done rest) ∧
    Lines b (returnPc a pc+1) [Code.ordinary (.jump dest)] q ∧
    Lines b dest offerCode q ∧ At (dest+3) extra q:=by
  intro pc dest q
  have cap:Small b (returnPc a pc+1+1):=
    small.down (Nat.le_trans (Nat.le_add_right _ gap.length) (Nat.le_add_right _ _))
  have before:=beforeAt a o resume stop done dest tail init gap (offerCode++extra) [] back
  rw [List.append_nil,←List.append_assoc gap offerCode extra] at before
  have h:=before.split (n:=3) rfl
  exact ⟨clock_layout a o resume stop done dest tail init (gap++offerCode++extra) back,
    (jumpAt a o resume stop done dest tail init (gap++offerCode++extra) back).lines (n:=1) rfl cap,
    h.1.lines (n:=3) rfl small,h.2⟩

#print axioms routedAt
end WordBootWiredImage

