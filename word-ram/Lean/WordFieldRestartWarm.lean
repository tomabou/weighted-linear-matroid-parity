import WordFieldRestartGeometry
import WordFieldRestartMapSetup

/-! Rebuild the packed finite-field base of the next phase from the
native archived roster and the actual post-contact Store. -/
namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open PortChart (Atom act instr block seq)
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (Reach contactAt after)
open PortBill (physical)
open PortClip (Live)
open StencilPort (header)
open StencilStartup (directory)
open PortGauge.Reroll (cost Rebuilt chart)
open ChartNative (Clean)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (Stowed logical)
open WordRAM.Native.Low32.Chrono.Tint.Archive (size)
open Maps (rowAt colAt)
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
set_option linter.unusedSectionVars false

def warm (T : TensorBlocks.Table) :=
  seq (seq (Maps.words T) Maps.scan) (PortGauge.Reroll.cmd T)
def warmFee (T : TensorBlocks.Table) (n : Nat) := 142*physical n+16+cost T n

theorem mapsClean : Clean Maps.scan := by
  have code (k : Maps.Kind) : Clean (block (Maps.atoms k)) := by
    apply ContactPolish.blockClean
    cases k <;> simp [Maps.atoms,Maps.leadAtoms,Maps.suffix,instr,Address.price]
  exact Clean.loop (fun _=>rfl) (Clean.fork (fun _=>rfl) (code .blank)
    (Clean.fork (fun _=>rfl) (code .col) (code .row)))

theorem wordsClean (T : TensorBlocks.Table) : Clean (Maps.words T) := by
  have first : Clean (block (Maps.initWords T)) :=
    ContactPolish.blockClean _ (by simp [Maps.initWords,instr,Address.price])
  have last : Clean (block (Maps.finalWords T)) :=
    ContactPolish.blockClean _ (by simp [Maps.finalWords,instr,Address.price])
  exact .seq (.seq (.seq (.seq first (ContactPolish.hopClean 26 (header T) 35))
    (ContactPolish.hopClean 27 (header T) 40)) (ContactPolish.hopClean 28 (header T) 41)) last

theorem warmClean (T : TensorBlocks.Table) : Clean (warm T) :=
  .seq (.seq (wordsClean T) mapsClean) (ContactPolish.indexClean T)

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {b f n dest : Nat} {X : Ctrl F P} {H:File b} {C:Codec F f} {S : FiveStore.Store F}

theorem prepareWarm (legal : u.Legal)
    (next : Reach T sc u (after c)) (live : Live T u S X)
    (rows : X.index 20=(after c).line.desk.shelf.rows.length)
    (total : X.index 21=size c)
    (deck : Stowed T X c (Alumni.room T u) (Alumni.block T u)) :
    ∃Z,PortChart.Runs sc u (seq (Maps.words T) Maps.scan) X Z (142*physical u.n+16) ∧
      Live T u S Z ∧ PortGauge.Reroll.Maps Z (physical u.n) (rowPlan c) (colPlan c) ∧
      X.index (header T+1)=Z.index (header T+1) ∧
      (∀i,PortGauge.Deck.key T u.n≤i → (i<rowAt T u.n∨colAt T u.n+physical u.n≤i) →
        Z.index i=X.index i) ∧ Z.value=X.value ∧ Z.result=X.result := by
  let N:=physical u.n
  let D:=directory T u.n
  obtain ⟨A,first,alive,active,fields,r₀,v₀,top⟩:=Maps.prepare live rows total deck
  have bound : size c≤N := Alumni.fits legal next
  have l : (after c).line.desk.shelf.rows.length≤size c := by
    rw [←sameAxes c]
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq List.length_append.symm)
  have hd : 36<header T := by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have dl : header T≤D := by unfold D directory;omega
  have npos : 0<N := by
    have h := legal.1
    have le := legal.2.1
    unfold N physical
    omega
  have n64 : 64≤N := by unfold N physical;have h:=legal.1;have q:=legal.2.1;omega
  have r : rowAt T u.n=D+37*N := rfl
  have q : colAt T u.n=D+38*N := rfl
  have old : Alumni.room T u=D+32*N := rfl
  have h₀ : 34≤rowAt T u.n := by omega
  have h₁ : 34≤Alumni.room T u := by omega
  have h₂ : rowAt T u.n+N≤colAt T u.n := by omega
  have h₃ : Alumni.room T u+4*size c≤rowAt T u.n := by omega
  obtain ⟨Z,scan,mat⟩:=Maps.build active h₀ h₁ h₂ l bound (.inl h₃)
  have cap : D+41*N≤A.index (header T+1) := by
    rw [top _ (by omega)]
    have k:=deck.top
    change D+40*N+N≤X.index (header T+1) at k
    omega
  have same (i : Nat) (band : (i<7∨i=9)∨(header T≤i∧i<D+N*9)∨A.index (header T+1)≤i) :
      Z.index i=A.index i := by
    exact mat.other i (by omega) (by omega) (by omega)
  have packed : Live T u S Z := by
    apply Arena.preserve (Y:=PortChart.tape Z) alive _ mat.field
    intro i pin
    change i<7 ∨ i=9 ∨ (header T≤i ∧ i<D+N*9) ∨ A.index (header T+1)≤i at pin
    exact same _ (by omega)
  have map : PortGauge.Reroll.Maps Z N (rowPlan c) (colPlan c) :=
    ⟨by rw [mat.rowBase,r];omega,by rw [mat.colBase,q];omega,
      fun i hi=>by rw [mat.rowBase];exact mat.row i hi,
      fun i hi=>by rw [mat.colBase];exact mat.col i hi⟩
  have oldHigh : X.index (header T+1)=Z.index (header T+1) :=
    (top _ (by omega)).symm.trans ((same (header T+1) (.inr (.inl ⟨by omega,by omega⟩))).symm)
  have filt : 36<PortGauge.Deck.key T u.n := by have k:=PortGauge.Deck.floor T u.n;omega
  have keep (i : Nat) (k : PortGauge.Deck.key T u.n≤i) (m : i<rowAt T u.n∨colAt T u.n+N≤i) :
      Z.index i=X.index i := by
    have one : i<rowAt T u.n∨rowAt T u.n+N≤i := by omega
    have two : i<colAt T u.n∨colAt T u.n+N≤i := by omega
    exact (mat.other i (.inr (by omega)) one two).trans (top _ (by omega))
  have exec : PortChart.Runs sc u (seq (Maps.words T) Maps.scan) X Z (142*N+16) :=
    (first.seq scan).mono (by omega)
  exact ⟨Z,exec,packed,map,oldHigh,keep,mat.value.trans v₀,mat.result.trans r₀⟩

theorem warmRuns (legal : u.Legal) (re : Reach T sc u (contactAt c).x)
    (next : Reach T sc u (after c)) (live : Live T u S X)
    (rows : X.index 20=(after c).line.desk.shelf.rows.length)
    (total : X.index 21=size c)
    (deck : Stowed T X c (Alumni.room T u) (Alumni.block T u))
    (agree : StencilClipSpec.agrees (tray c).M (FiveStore.eval S) (tray c).rows (tray c).cols) :
    ∃Y,PortChart.Runs sc u (warm T) X Y (warmFee T u.n) ∧
      Live T u (FiveStore.initial (WordField.base (after c).line)) Y ∧
      WordField.Model (after c).line (WordOrbit.Address.initial (after c))
        (WordOrbit.Address.axes (after c)).length (FiveStore.initial (WordField.base (after c).line)) ∧
      X.index (header T+1)+physical u.n*physical u.n≤Y.index (header T+1) ∧
      (∀i,PortGauge.Deck.key T u.n≤i → (i<rowAt T u.n∨colAt T u.n+physical u.n≤i) →
        i<X.index (header T+1) → Y.index i=X.index i) ∧
      Y.value=X.value ∧ Y.result=X.result := by
  obtain ⟨Z,pre,packed,map,old,keep,value,result⟩ := prepareWarm legal next live rows total deck
  have geom := reindexAtContact legal re agree
  obtain ⟨Y,reroll,rebuilt⟩:=PortGauge.Reroll.run sc packed map
    (fun i _ j _=>congrFun (congrFun geom i) j)
  have high : X.index (header T+1)+physical u.n*physical u.n≤Y.index (header T+1) := by
    rw [old]
    exact rebuilt.grown
  have kept (i : Nat) (k : PortGauge.Deck.key T u.n≤i)
      (m : i<rowAt T u.n∨colAt T u.n+physical u.n≤i)
      (h : i<X.index (header T+1)) : Y.index i=X.index i := by
    exact (rebuilt.keep i k (by omega)).trans (keep i k m)
  have exec : PortChart.Runs sc u (warm T) X Y (warmFee T u.n) :=
    pre.seq reroll
  exact ⟨Y,exec,rebuilt.live,WordField.init (after c),high,kept,rebuilt.value.trans value,
    rebuilt.result.trans result⟩

theorem warmNative (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (re : Reach T sc u (contactAt c).x)
    (next : Reach T sc u (after c)) (live : Live T u S X)
    (rows : X.index 20=(after c).line.desk.shelf.rows.length)
    (total : X.index 21=size c)
    (deck : Stowed T X c (Alumni.room T u) (Alumni.block T u))
    (agree : StencilClipSpec.agrees (tray c).M (FiveStore.eval S) (tray c).rows (tray c).cols)
    (start : Start (ChartNative.code (warm T) front dest back) u (jump X front.length) n)
    (target : dest≤n) (space : Small b (n+warmFee T u.n)) :
    ∃Y q,Run C ⟨image b C u,weights⟩ (ChartNative.code (warm T) front dest back)
      (state C H (jump X front.length)) (.step (state C H (jump Y dest))) (q+1) ∧
      q≤warmFee T u.n ∧ Start (ChartNative.code (warm T) front dest back) u (jump Y dest) (n+warmFee T u.n) ∧
      Live T u (FiveStore.initial (WordField.base (after c).line)) Y ∧
      WordField.Model (after c).line (WordOrbit.Address.initial (after c))
        (WordOrbit.Address.axes (after c)).length (FiveStore.initial (WordField.base (after c).line)) ∧
      X.index (header T+1)+physical u.n*physical u.n≤Y.index (header T+1) ∧
      (∀i,PortGauge.Deck.key T u.n≤i → (i<rowAt T u.n∨colAt T u.n+physical u.n≤i) →
        i<X.index (header T+1) → Y.index i=X.index i) ∧ Y.value=X.value ∧ Y.result=X.result := by
  obtain ⟨Y,exec,live',model,high,keep,value,result⟩ :=
    warmRuns legal re next live rows total deck agree
  obtain ⟨q,fee,done,run⟩:=ChartNative.run C H weights front back dest _ (warmClean T) exec start space
  have grow (i : Nat) (h : i≤n+q) : i≤n+warmFee T u.n := by omega
  refine ⟨Y,q,run,fee,?_,live',model,high,keep,value,result⟩
  exact ⟨⟨by change dest≤_;omega,fun i=>grow _ (done.moves.2 i)⟩,
    grow _ done.prog,grow _ done.rows,grow _ done.pairs,grow _ done.columns⟩

#print axioms warmNative
end WordRAM.FieldCPU.Restart
