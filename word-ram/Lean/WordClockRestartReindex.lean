import WordClockRestartPhase
import WordFieldRestartEntry
namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRelative.Source (Reach contactAt after cycle)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortBill (physical)
open PortClip (Live)
open StencilPort (header)
open StencilStartup (directory)
open FiveBound (width)
open RollCode (Tape pack)
open RollKernel (Recipe)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (Stowed)
open WordRAM.Native.Consult.Track.Flow (Hold)
open Count (readCounts targets)
open WordRAM.Native.Consult.Track.Flow.Bank (series price)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes initial)
open PortController (grand)
open WordAudit.Clock.Agenda
open PortChart (tape)
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {b f n dest l R w K : Nat} {X : Ctrl F P} {H : File b} {C : Codec F f} {S : FiveStore.Store F}
local notation "NN" => physical u.n
local notation "XX" => (after c)

def lane (T:TensorBlocks.Table) (front:List Code):=
  intoWarm front++ChartNative.body (warm T) (intoWarm front).length
def destination (T:TensorBlocks.Table) (front:List Code):=(lane T front).length+1
def sky (T:TensorBlocks.Table) (front:List Code):=
  Pane.Restart.code (header T) (destination T front)
def stage (T:TensorBlocks.Table) (front:List Code):=
  (lane T front++[Code.ordinary (.jump (destination T front))])++sky T front
def imageAt (T:TensorBlocks.Table) (front back:List Code):=
  stage T front++back
def due (T:TensorBlocks.Table) (u:Input F P):=
  (15+190*physical u.n)+(price targets (physical u.n)+(warmFee T u.n+1))+Pane.Restart.bill u
theorem placed (T:TensorBlocks.Table) (front back:List Code):
    imageAt T front back=entryCode T front (sky T front++back) (destination T front):=by
  change ((lane T front++[Code.ordinary (.jump (destination T front))])++sky T front)++back =
    lane T front++(.ordinary (.jump (destination T front)))::(sky T front++back)
  rw [List.append_assoc,List.append_assoc];rfl
theorem throughStage (T:TensorBlocks.Table) (front:List Code):
    (stage T front).length=Pane.Restart.outPC (header T) (destination T front):=by
  rw [stage,List.length_append,List.length_append]
  exact Pane.Restart.spanCode _ _

theorem align (a:Recipe .rect (2*l) (4*l+1)) (weights:Ix b→Word b) (front back:List Code)
    (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x) (next:Reach a.tab sc u (after c))
    (live:Live a.tab u S X)
    (fresh:ContactSeed.Returning.Fresh sc u c H R w K)
    (deck:Stowed a.tab X c (Alumni.room a.tab u) (Alumni.block a.tab u))
    (agree:StencilClipSpec.agrees (tray c).M (FiveStore.eval S) (tray c).rows (tray c).cols)
    (pre:Start (imageAt a.tab front back) u (jump X front.length) n)
    (len:(stage a.tab front).length≤n) (wide:Small b (n+due a.tab u)):
    let D:=directory a.tab u.n
    let q:=(stage a.tab front).length
    let post:=FiveStore.initial (WordField.base (after c).line)
    ∃Y G j,Run C ⟨image b C u,weights⟩ (imageAt a.tab front back)
      (state C H (jump X front.length)) (.step (state C G (jump Y q))) j ∧
      j≤due a.tab u ∧ Live a.tab u post Y ∧ WordField.Model (after c).line (initial XX) (axes XX).length post ∧
      Start (imageAt a.tab front back) u (jump Y q) (n+due a.tab u) ∧
      Pane.Directory b (n+due a.tab u) D NN (tape Y) (after c).line (initial XX) ∧
      Shelf.Atlas (lower b C (jump Y q)) D NN (grand u) ∧ Seal.kept D NN u (tape Y) ∧
      ContactSeed.Returning.Fresh sc u c G R w K ∧ G.main=H.main ∧ G.aux=H.aux ∧
      atReg G.env .terms NN ∧ atReg G.env .ti (after c).line.desk.shelf.rows.length ∧
      atReg G.env .tj (axes XX).length ∧
      X.index (header a.tab+1)+NN*NN≤Y.index (header a.tab+1) ∧
      Y.value=X.value ∧ Y.result=X.result:=by
  intro D q post
  let T:=a.tab
  let I:InputROM b f:=⟨image b C u,weights⟩
  let d:=destination T front
  let code:=imageAt T front back
  have plen:d+(sky T front).length=q:=by
    unfold q stage
    rw [List.length_append,List.length_append];rfl
  have limit:q≤n:=len
  have len₀:(intoWarm front).length≤d:=by unfold d destination lane;rw [List.length_append];omega
  have site:Probe.Lines b d (sky T front) code:=by
    refine ⟨wide.down (by omega),?_⟩
    intro i hi
    have h:=WordBootCell.embedded (lane T front++[.ordinary (.jump d)]) (sky T front) back i hi
    rw [List.length_append,List.length_singleton] at h
    exact h
  have budget:n+warmFee T u.n+Pane.Restart.bill u≤n+due a.tab u:=by unfold due T;omega
  rw [placed] at pre
  obtain ⟨Z,J,k₁,k₂,k₃,run,c₁,c₂,c₃,mid,model,start,main,aux,f,high,value,res,r,t,_⟩:=
    entry (C:=C) a weights front _ legal re next live live fresh deck agree pre (by omega)
      (show d≤n by omega) (wide.down ((Nat.le_add_right _ _).trans budget))
  rw [←placed] at run start
  have reserve:D+64*NN≤Z.index (header T+1):=by
    obtain ⟨pos,wideN,_⟩:=WordAudit.sizes legal
    have large:64≤NN:=by unfold physical Input.n at wideN ⊢;omega
    have sq:=Nat.mul_le_mul_right NN large
    have base:D+NN*9≤X.index (header a.tab+1):=live.directory.eligible.2.1
    exact (Nat.add_le_add (by omega) sq).trans high
  have stop:Pane.Restart.outPC (header T) d=q:=(throughStage T front).symm
  have now:=Pane.Restart.handed main aux f fresh
  obtain ⟨A,G,j,ep,pay,h,terms,ti,tj,launched,buf,dir,atlas,seal₀,prepared,mem,eq,_⟩:=
    Pane.Restart.episode (B:=Z) (X:=tape Z) (pc:=d) (D:=D) (T:=T) (c:=c)
      (S:=post) (w:=width u.n) C I site rfl reserve start mid (wide.down budget)
      (by rw [stop];omega) legal next now r t
  rw [stop] at ep launched atlas
  have lift:=Consult.Track.startAt launched budget (limit.trans (Nat.le_add_right _ _))
  have directory₂:Pane.Directory b (n+due a.tab u) D NN A (after c).line (initial XX):=by
    refine ⟨dir.lo,dir.hi.trans budget,wide,?_,dir.absent,dir.ptr,dir.list⟩
    intro i mi
    have z:=dir.hdr i mi
    exact ⟨z.base,z.endAt.trans budget,z.cap,z.block,z.row,z.label,z.limit.trans budget⟩
  refine ⟨pack Z A q,G,_,run.append ep,?_,buf,model,lift,directory₂,atlas,seal₀,prepared,
    h.main.trans main.symm,h.aux.trans aux.symm,terms,ti,tj,?_,value,res⟩
  · exact Nat.add_le_add (Nat.add_le_add c₁ (Nat.add_le_add c₂ (Nat.add_le_add_right c₃ _))) pay
  exact high.trans_eq eq.symm

#print axioms align
end WordRAM.FieldCPU.Restart

