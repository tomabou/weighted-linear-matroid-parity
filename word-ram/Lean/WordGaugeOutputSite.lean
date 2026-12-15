import WordGaugeOutputWindow
import WordGaugeLayoutComplete
import WordFieldContactDeckImage

namespace WordRAM.Native.Flow
open Ordinary ParityCode ParityRectRun WordRAM.FieldCPU RollKernel
open WordRAM.Native.Low32.Chrono.Tint
open Numeric
set_option maxRecDepth 12500
set_option maxHeartbeats 3600000
set_option linter.unusedSectionVars false

variable {b l p n d h:Nat} {xs ys zs back:List Code} {S:Nat→Prop}

theorem Dry.assembled (pc:Nat) (ls:List FieldCPU.Piece):Dry (FieldCPU.assemble pc ls):=by
  induction ls generalizing pc with
  | nil =>exact nilDry
  | cons v vs ih =>
    obtain ⟨c,r⟩:=v
    exact (Dry.place c _ r).cat (ih _)

theorem Ext.portal (e:Ext xs ys) (a:Recipe .rect (2*l) (4*l+1)) (o:Joined.Exits) (exit:Nat):
    Ext xs (Portal.Track.stationed a ys o exit []):=by
  unfold Portal.Track.stationed Portal.Track.program executable library Portal.Track.anchor
  refine Ext.extend (Ext.extend (Ext.extend (Ext.extend e ?_) ?_) (Dry.assembled _ _))
    ((Dry.assembled _ _).cat nilDry) <;> exact byScan rfl

theorem Ext.roll (e:Ext xs ys) (T:TensorBlocks.Table):
    Ext xs (Gift.entrance T (Gift.Restore.before T ys)):=by
  unfold Gift.entrance Gift.leadLow Gift.leadRank Gift.Restore.before
  refine Ext.extend (Ext.extend (Ext.extend e ?_) ?_) ?_ <;> exact byScan rfl

theorem Ext.approach (e:Ext xs ys) (T:TensorBlocks.Table) (no:Nat):
    Ext xs (Pull.before T (Gift.dest T ys no)):=by
  unfold Pull.before Gift.dest Debt.visit Debt.head Gift.lead
  refine Ext.extend (Ext.extend (Ext.extend (Ext.extend (Ext.extend e ?_) ?_) (Dry.place _ _ _)) ?_)
    (Dry.place _ _ _) <;> exact byScan rfl

/-- Literal pre-emission prefix in the simultaneous live/terminal binary. -/
def atGate (T:TensorBlocks.Table) (front:List Code):=
  let u:=Gift.entrance T (Gift.Restore.before T front)
  Pull.before T (Gift.dest T u (Gift.landing T u))

theorem around (T:TensorBlocks.Table) (front:List Code):
    ∃mid,Gift.Restore.exit T front=
      atGate T front++Pull.codeAt (atGate T front).length++
        Terminal.emit ((atGate T front).length+14)++mid ∧ Dry mid:=by
  unfold Gift.Restore.exit Gift.exitAt Gift.spend Gift.restarted Gift.prefixAt Gift.arm Pull.suffixAt
  simp only [List.append_assoc]
  refine ⟨_,rfl,?_⟩
  exact byScan rfl

theorem Piece.exit (T:TensorBlocks.Table) (s:Piece b 0 xs S)
    (cap:Small b (Gift.Restore.exit T xs).length):
    Piece b 0 (Gift.Restore.exit T xs)
      (fun i=>S i∨Masked ((atGate T xs).length+14) 24 i):=by
  obtain ⟨mid,eq,late⟩:=around T xs
  let u:=atGate T xs
  let r:=u++Pull.codeAt u.length
  have long:r.length=u.length+14:=by rw [show r=u++Pull.codeAt u.length by rfl,List.length_append];rfl
  have end₀:Ext xs u:=((Ext.refl xs).roll T).approach T _
  have a:Piece b 0 r S:=(end₀.extend (byScan rfl)).piece s
  have stop:Small b (u.length+14+24):=by
    rw [eq,List.length_append,List.length_append] at cap
    change Small b (r.length+24+mid.length) at cap
    rw [long] at cap
    exact cap.down (Nat.le_add_right ..)
  have k:=a.cat (show Piece b (0+r.length) (Terminal.emit (u.length+14)) (Masked (u.length+14) 24) by
    rw [Nat.zero_add,long]; exact closing stop)
  rw [eq]
  exact ((Ext.refl _).extend late).piece k

theorem Dry.rebase (T:TensorBlocks.Table) (front:List Code):Dry (ContactSeed.rebaseCode T front):=by
  unfold ContactSeed.rebaseCode
  refine ((((((Dry.cat ?_ ((mapSetupDry _).body _)).cat ?_).cat ?_).cat
    ((indexDry _).body _)).cat ?_).cat ?_) <;> exact byScan rfl

theorem Dry.beforeCards (T:TensorBlocks.Table) (front:List Code) (q:Nat):
    Dry (Consult.Track.beforeCards T front q):=by
  unfold Consult.Track.beforeCards Consult.Track.bridge
  refine Dry.cat (Dry.cat ?_ (Dry.cat ?_ (Dry.rebase _ _))) (Dry.cat ?_ ?_) <;> exact byScan rfl

theorem Ext.card (e:Ext xs ys) (T:TensorBlocks.Table):
    Ext xs (ContactSeed.CardWords.deckFront T ys):=by
  open ContactSeed.CardWords in
    unfold deckFront afterDeck loopImage cardImage afterCard fieldsFront stub beforeDeck
  refine Ext.extend (Ext.extend (Ext.code
    (Ext.extend (Ext.extend (Ext.extend (Ext.extend e ?_) ?_) ?_) ?_) materializeDry _ nilDry) ?_) ?_
  all_goals exact byScan rfl

#print axioms Piece.exit
#print axioms Ext.card
#print axioms Ext.portal
#print axioms Dry.beforeCards
end WordRAM.Native.Flow
