import WordGaugeOutputWindow
import WordGaugeLayoutComplete
namespace WordRAM.Native.Flow
open Ordinary ParityCode ParityRectRun WordRAM.FieldCPU RollKernel
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Repair.Reseat
open WordRAM.FieldCPU.Portal.Loop (anchor stationed fullProgram writers)
open WordBootWiredImage (clockStart hitStart)
set_option maxRecDepth 14400
set_option maxHeartbeats 4400000
set_option linter.unusedSectionVars false

variable {b l p n d h:Nat} {xs ys zs back:List Code} {S U:Nat→Prop}

theorem Dry.assembly (pc:Nat) (ls:List FieldCPU.Piece):Dry (FieldCPU.assemble pc ls):=by
  induction ls generalizing pc with
  | nil =>exact nilDry
  | cons v vs ih =>
    obtain ⟨c,r⟩:=v
    exact (Dry.place c _ r).cat (ih _)



/-- At rank two, emitting anything immediately enters the halting instruction at 478. -/
theorem coldArm (r:Small b 478): Piece b 0 WordBootLinked.front (fun i=>i=478):=by
  let pre:List Code:=WordBootWinner.front++WordBootPivotLayout.code WordBootWinner.front.length++
    [.ordinary (.lit (.reg 36) 3),.ordinary (.le (.reg 36) (.reg 0) 480),
     .ordinary (.le (.reg 1) (.reg 30) 479)]
  have d:Dry pre:=byScan rfl
  have eq:pre.length=477:=by
    unfold pre
    rw [List.length_append,List.length_append,WordBootWinner.frontSize,WordBootPivotLayout.length]
    rfl
  have e:=last (a:=.reg 30) (show Small b (0+pre.length+1) by rw [eq];exact r)
  have h:Piece b 0 (pre++[.ordinary (.emit (.reg 30)),.ordinary .yes]) (fun i=>i=478):=by
    have g:=(d.piece b 0).cat e
    simpa only [eq,Nat.zero_add,false_or] using g
  have u:Ext (pre++[.ordinary (.emit (.reg 30)),.ordinary .yes]) WordBootLinked.front:=by
    refine ⟨[.ordinary .no],?_,byScan rfl⟩
    simp only [pre,WordBootLinked.front,WordBootRankTwo.code,List.append_assoc,List.cons_append,List.nil_append]
  exact u.piece h

theorem Dry.gauss (T:TensorBlocks.Table) (p r:Nat) (z:Dry back):
    Dry (Gauss.suffix T p r back):=by
  unfold Gauss.suffix
  exact Dry.cat (byScan rfl) (Dry.cons_iff.mpr ⟨rfl,(Dry.place _ _ _).cat z⟩)

theorem Ext.pre (T:TensorBlocks.Table):Ext WordBootLinked.front (WordBootComputed.prelude T):=by
  unfold WordBootComputed.prelude WordBootArranged.prelude WordBootArranged.base WordBootSealRoster.code
  rw [WordBootSealLink.exact_link]
  unfold FieldCPU.link WordBootFullWarm.code WordBootWithPrices.program
  rw [←Gauss.tail]
  unfold WordBootWithPrices.frontWith
  refine Ext.extend (Ext.extend (Ext.extend (Ext.extend (Ext.extend (Ext.refl _) ?_)
    (Dry.gauss _ _ _ ?_)) (Dry.place _ _ _)) ?_) ?_ <;> exact byScan rfl

theorem Ext.cold (a:Recipe .rect (2*l) (4*l+1)) (ex:Exits) (resume halt:Nat):
    Ext WordBootLinked.front (clockStart a ex resume halt []):=by
  unfold clockStart WordBootComputed.program Portal.Loop.computed fullProgram stationed
    Portal.Loop.program executable library anchor Portal.Loop.signals Portal.Loop.board writers
  refine Ext.extend (Ext.extend (Ext.extend (Ext.extend (Ext.extend (Ext.extend (Ext.pre a.tab)
    ?_) ?_) ?_) ?_) (Dry.assembly _ _)) ((Dry.assembly _ _).cat ((Dry.assembly _ _).cat nilDry))
  all_goals exact byScan rfl

theorem Ext.drop (a:Ext xs ys):Dry (ys.drop xs.length):=by
  obtain ⟨m,rfl,v⟩:=a
  rw [List.drop_left];exact v

theorem Dry.badge (T:TensorBlocks.Table) (front:List Code):
    Dry (Campus.badge T front):=by
  unfold Campus.badge
  apply Ext.drop (xs:=front)
  unfold Large.stop Large.head
  refine Ext.extend (Ext.extend (Ext.extend (Ext.refl front) (Dry.place _ _ _)) (Dry.place _ _ _)) ?_
  exact byScan rfl

theorem Dry.clock (a:Recipe .rect (2*l) (4*l+1)) (p done:Nat):
    Dry (Repair.Reseat.image a p done):=by
  unfold Repair.Reseat.image
  refine Dry.cat (Dry.cat (Dry.cat (Dry.cat (Dry.cat (Dry.cat ?_
    (Dry.place _ _ _)) ?_) ?_) ?_) (Dry.place _ _ _)) ?_ <;> exact byScan rfl

theorem Piece.zone (a:Recipe .rect (2*l) (4*l+1)) (cold:Exits) (resume halt alt:Nat)
    (init extra:List Code) (cap:Small b 478)
    (beginAt:Piece b (clockStart a cold resume halt []).length init S)
    (endAt:Piece b (Consult.Track.zone a cold resume halt alt init []).length extra U):
    Piece b 0 (Consult.Track.zone a cold resume halt alt init extra)
      (fun i=>((i=478 ∨ S i)∨U i)):=by
  let T:=a.tab
  let x:=clockStart a cold resume halt init
  let v:=Campus.lead a cold resume halt (init++Campus.badge T x)
  let z:=Consult.Track.zone a cold resume halt alt init []
  let d:=WordBootWiredImage.meeting a cold resume halt v
  have start:Piece b 0 x (fun i=>i=478∨S i):=by
    have eq:x=clockStart a cold resume halt []++init:=WordBootWiredImage.computed_append a cold resume halt [] init
    rw [eq]
    exact ((Ext.cold a cold resume halt).piece (coldArm cap)).cat (by simpa using beginAt)
  have e:Ext x z:=by
    have toBadge:Ext x (clockStart a cold resume halt v):=by
      unfold v Campus.lead
      rw [clockStart,WordBootWiredImage.computed_append,WordBootWiredImage.computed_append]
      exact ((Ext.refl x).extend (Dry.badge _ _)).extend (Dry.place _ _ _)
    unfold z Consult.Track.zone WordBootWiredImage.contactStart hitStart
    refine Ext.extend (Ext.extend (Ext.extend toBadge (Dry.clock _ _ _)) ?_) ?_ <;> exact byScan rfl
  have eq:Consult.Track.zone a cold resume halt alt init extra=z++extra:=by
    simp only [z,Consult.Track.zone,WordBootWiredImage.contactStart,List.append_nil,List.append_assoc]
  rw [eq]
  exact (e.piece start).cat (by simpa using endAt)

#print axioms coldArm
#print axioms Piece.zone
end WordRAM.Native.Flow
