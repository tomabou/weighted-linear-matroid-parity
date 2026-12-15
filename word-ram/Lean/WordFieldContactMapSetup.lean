import WordFieldContactCanonical
import WordAuditScan

namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart (Atom instr block seq after set_eq set_ne)
open PortChart.Replay (hop hopRun jumped)
open ChartNative (code Clean)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortClip (Live)
set_option maxRecDepth 8900
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false

def mapArea (t : TensorBlocks.Table) (n : Nat) := directory t n+31*physical n
def mapBegin (t : TensorBlocks.Table) := block [.lit 27 (header t+8)]
def mapEnd (t : TensorBlocks.Table) := block [.mov 30 27,.lit 29 0,.mov 36 (header t)]
def mapSetup (t : TensorBlocks.Table) :=
  seq (seq (mapBegin t) (hop 27 (header t) 34)) (mapEnd t)

def mapSetupFee (n : Nat) :=37*physical n+6

theorem mapSetupClean (t : TensorBlocks.Table) : Clean (mapSetup t) := by
  have a : Clean (mapBegin t) := ContactPolish.blockClean _ (by simp [instr,Address.price])
  have b : Clean (mapEnd t) := ContactPolish.blockClean _ (by simp [instr,Address.price])
  exact .seq (.seq a (ContactPolish.hopClean 27 (header t) 34)) b

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {S : FiveStore.Store F} {X : Ctrl F P}
  {b f n ret : Nat} {H : File b}

theorem mapSetupRun (t : TensorBlocks.Table) (live : Live t u S X) :
    ∃Y,PortChart.Runs sc u (mapSetup t) X Y (mapSetupFee u.n) ∧ Live t u S Y ∧
      Y.index 27=mapArea t u.n ∧ Y.index 30=mapArea t u.n ∧ Y.index 29=0 ∧ Y.index 36=physical u.n ∧
      Y.index (header t+1)=X.index (header t+1) ∧ Y.field=X.field ∧ Y.result=X.result ∧ Y.value=X.value ∧
      (∀i,36<i→Y.index i=X.index i) := by
  let Z:=after sc X [.lit 27 (header t+8)]
  let W:=jumped Z 27 34 (Z.index (header t))
  let Y:=after sc W [.mov 30 27,.lit 29 0,.mov 36 (header t)]
  have tall:36<header t:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have begin : PortChart.Runs sc u (mapBegin t) X Z 1:=PortChart.straight sc u X _
  have middle:=hopRun sc u Z 27 (header t) 34 (by omega) (by decide) (by omega)
  have tail : PortChart.Runs sc u (mapEnd t) W Y 3:=PortChart.straight sc u W _
  have keepZ (i : Nat) (ne : i≠27) : Z.index i=X.index i := set_ne _ _ ne
  have dim : Z.index (header t)=physical u.n := (keepZ _ (by omega)).trans live.live.dim
  have middleAddr : W.index 27=mapArea t u.n := by
    unfold W jumped
    rw [set_ne _ _ (by decide : (27:Nat)≠11),set_eq,dim]
    change header t+8+physical u.n*34=mapArea t u.n
    unfold mapArea directory physical
    omega
  have keepW (i : Nat) (ne : i≠27) (off : i≠11) : W.index i=X.index i := by
    unfold W jumped
    rw [set_ne _ _ off,set_ne _ _ ne,keepZ _ ne]
  have keepEnd (i : Nat) (ne : i≠27) (off : i≠11) (a : i≠30) (b : i≠29) (c : i≠36) :
      Y.index i=X.index i := by
    simp only [Y,after,PortChart.act,set_ne _ _ a,set_ne _ _ b,set_ne _ _ c]
    exact keepW _ ne off
  have hw : W.index (header t)=physical u.n := (keepW _ (by omega) (by omega)).trans live.live.dim
  have bnd : 37≤X.index (header t+1) :=
    Nat.le_trans (Nat.le_trans (by decide : 37≤49) (PortGauge.Deck.floor t u.n)) live.directory.eligible.2.1
  have nextLive : Live t u S Y := by
    apply Arena.preserve (Y:=PortChart.tape Y) live _ rfl
    intro i pin
    change i<7 ∨ i=9 ∨ (header t≤i ∧ i<directory t u.n+physical u.n*9) ∨ X.index (header t+1)≤i at pin
    exact keepEnd _ (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨Y,((begin.seq middle).seq tail).mono (by rw [dim];unfold mapSetupFee;omega),
    nextLive,?_,?_,?_,?_,keepEnd _ (by omega) (by omega) (by omega) (by omega) (by omega),rfl,rfl,rfl,fun i hi=>keepEnd i (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · simp only [Y,after,PortChart.act,set_ne _ _ (show 27≠36 by decide),set_ne _ _ (show 27≠29 by decide),
      set_ne _ _ (show 27≠30 by decide)]
    exact middleAddr
  · simp only [Y,after,PortChart.act,set_ne _ _ (show 30≠36 by decide),set_ne _ _ (show 30≠29 by decide),set_eq]
    exact middleAddr
  · simp only [Y,after,PortChart.act,set_ne _ _ (show 29≠36 by decide),set_eq]
  · simp only [Y,after,PortChart.act,set_eq,set_ne _ _ (show header t≠29 by omega),
      set_ne _ _ (show header t≠30 by omega)]
    exact hw

#print axioms mapSetupRun
end WordRAM.FieldCPU.ContactSeed
