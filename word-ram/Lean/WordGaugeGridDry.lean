import WordGaugeOutputSite
import WordGaugeOutputPlot
import WordGrowCampus

/-! Non-printing suffixes of the actual shared edit/commit image. -/
namespace WordRAM.Native.Flow
open WordRAM.FieldCPU RollKernel
open WordAudit.Clock.Agenda.Send.High
open Consult.Track.Flow.Fuse
set_option maxRecDepth 14400
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {k:Nat} {f xs ys zs back:List Code} (a:Recipe .rect (2*k) (4*k+1))

theorem Ext.fullPortal (e:Ext xs f) (o:Joined.Exits) (exit:Nat) (s:Dry back):
    Ext xs (Portal.Track.fullProgram a f o exit back):=by
  have eq:Portal.Track.fullProgram a f o exit back=
      Portal.Track.stationed a f o exit []++Portal.Track.writers a f o exit++back:=by
    simp only [Portal.Track.fullProgram,Portal.Track.stationed,Portal.Track.program,
      executable,library,List.append_assoc,List.append_nil]
  rw [eq]
  exact ((e.portal a o exit).extend (Dry.assembled _ _)).extend s

theorem Dry.project (front:List Code) (ex:Joined.Exits) (exit p alt:Nat):
    Dry (Consult.Track.Flow.block a front ex exit p alt):=by
  simp only [Consult.Track.Flow.block,Consult.Track.Flow.lane,Consult.Track.Flow.engrave,
    Dry.cat_iff,Dry.weave,true_and]
  exact ⟨byScan rfl,byScan rfl,byScan rfl,byScan rfl,byScan rfl⟩

theorem Dry.breath (pc ret:Nat):Dry (lung a pc ret):=by
  simp only [lung,Dry.cat_iff,Dry.place,and_true]
  exact ⟨⟨⟨byScan rfl,byScan rfl⟩,byScan rfl⟩,byScan rfl⟩

theorem Dry.warmLine (p:Nat) (mask:Bool→Nat):Dry (Stage.Warm.line a p mask):=by
  simp only [Stage.Warm.line,Stage.prep,Bind.body,Dry.cat_iff,Dry.weave,Dry.place,Dry.breath,true_and]
  repeat' first | apply And.intro | exact byScan rfl

theorem Dry.layoutLine (p:Nat) (mask:Bool→Nat):Dry (Stage.Layout.line a p mask):=by
  simp only [Stage.Layout.line,Stage.prep,Bind.body,Dry.cat_iff,Dry.weave,Dry.place,Dry.breath,true_and]
  repeat' first | apply And.intro | exact byScan rfl

theorem Ext.jointBook (e:Ext xs f) (s:Dry zs) (o:Joined.Exits) (out alt resume:Nat):
    Ext xs (Stage.Joint.book a f zs o out alt resume):=by
  unfold Stage.Joint.book
  exact e.extend (Dry.cat (byScan rfl) ((Dry.project a _ _ _ _ _).cat (Dry.cat (byScan rfl) s)))

theorem Dry.gridSuffix (g:Grid.Design) (n:Nat) (s:Dry g.rest):Dry (Grid.suffixAt a g n):=by
  unfold Grid.suffixAt Grid.services
  exact Dry.cat (byScan rfl) (Dry.cat (byScan rfl) (Dry.cat (byScan rfl) s))

theorem Ext.grid (g:Grid.Design) (s:Dry g.rest) (x:Dry g.extra) (b:Dry g.back):
    Ext (Grid.lead a g) (Grid.binary a g):=by
  unfold Grid.binary Stage.Warm.Joint.code
  dsimp only
  apply Ext.fullPortal a _ _ _ b
  apply Ext.jointBook a _ x
  unfold Stage.Warm.programAt Stage.Warm.splice
  exact Ext.fullPortal a (((Ext.refl _).extend (Dry.warmLine a _ _)).extend (Dry.gridSuffix a g _ s))
    _ _ nilDry

#print axioms Ext.grid
end WordRAM.Native.Flow

