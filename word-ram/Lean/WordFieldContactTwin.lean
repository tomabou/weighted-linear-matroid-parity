import WordFieldContactSeedEnter
import PortTwinHarvest

/-! Construct each new gate's two finite-field updates from the
published card. Both numerical replacements, tags, rank-cost and the
installed support used by the second peel are certified together. -/
namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open ChartNative (Clean code)
open ContactPolish (blockClean fieldsClean copyClean steerClean)
open PortChart (Atom instr block)
open PortTwin
open PortClip (Live)
open StencilClipSpec (agrees)
open PortChart.Exit (Harvest)
open PortBill (physical)
open RollKernel (Recipe)
open RollCode (pack)
set_option maxRecDepth 8700
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

theorem twinClean {l : Nat} (B : Recipe .rect (2*l) (4*l+1)) : Clean (PortTwin.cmd B) := by
  have choose (col : Bool) : Clean (PortTwin.choose col) :=
    .fork (fun _=>rfl) (blockClean _ (by simp [PortTwin.pull,instr,Address.price]))
      (blockClean _ (by simp [PortTwin.pull,instr,Address.price]))
  have half (col : Bool) : Clean (PortTwin.half B col) :=
    .seq (.seq (.seq (.seq fieldsClean copyClean) (choose col)) (.seq (.lift _) (.lift _))) (steerClean B.tab)
  exact .seq (steerClean B.tab) (.loop (fun _=>rfl) (.seq (.seq (half false) (half true))
    (blockClean _ (by simp [PortTwin.inc,instr,Address.price]))))

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {l M A J b f n ret : Nat}

theorem twinNative (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b)
    (weights : Ix b→Word b) (front back : List Code)
    (contact : h.Contact sc u) (site : PortTwin.Site a.tab u S M A J X h)
    (matrix : agrees h.front.desk.shelf.M (FiveStore.eval S) h.front.desk.shelf.rows h.front.desk.shelf.cols)
    (pre : Start (code (PortTwin.cmd a) front ret back) u (jump X front.length) n)
    (retOk : ret≤n)
    (room : ∀j,j*FiveBound.width u.n≤FiveStore.width S+2*h.board.newGates.length→Small b (n+PortTwin.fee a u.n h.board.new.length j)) :
    ∃ y S' j k,Run C ⟨image b C u,weights⟩ (code (PortTwin.cmd a) front ret back)
      (state C H (jump X front.length)) (.step (state C H (jump y ret))) k ∧
      k≤PortTwin.fee a u.n h.board.new.length j+1 ∧
      PortTwin.Built a.tab u S S' M A J X y h j ∧
      agrees (h.board.installed h.board.matching) (FiveStore.eval S') h.board.src (h.board.beforeCols++h.board.T) ∧
      Start (code (PortTwin.cmd a) front ret back) u (jump y ret) (n+PortTwin.fee a u.n h.board.new.length j) := by
  obtain ⟨y,S',j,g,built,agreement⟩:=PortTwin.contactRun a contact site matrix
  obtain ⟨k,fee,last,run⟩:=ChartNative.run C H weights front back ret _ (twinClean a) g pre (room j (by have:=built.budget;omega))
  have raise (v : Nat) (q : v≤n+k) : v≤n+PortTwin.fee a u.n h.board.new.length j := by omega
  exact ⟨y,S',j,k+1,run,by omega,built,agreement,⟨⟨by change ret≤_;omega,fun i=>raise _ (last.moves.2 i)⟩,
    raise _ last.prog,raise _ last.rows,raise _ last.pairs,raise _ last.columns⟩⟩

#print axioms twinNative
end WordRAM.FieldCPU.ContactSeed
