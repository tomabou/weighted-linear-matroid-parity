import WordFieldChartNative
import PortChartGaugeProbe

/-! The field/read half of the donor scan lowers verbatim. No price
opcode survives this segment. Its original ghost price values never enter
the machine state. The following equality test operates on high labels. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind Ordinary Native ParityCode ParityRectRun
open ChartNative (Clean code)
open FiveBound (width)
open PortBill (physical)
open PortClip (Live Returned)
open PortGauge.Seek

theorem scan_clean (t : TensorBlocks.Table) : Clean (scan t) := by
  unfold scan
  apply Clean.seq
  · unfold PortGauge.Seek.fetch fetchList
    intro pc
    simp only [PortChart.block]
    repeat first | apply clean.cat | apply clean.one rfl | exact fun _ h=>False.elim (List.not_mem_nil h)
  apply Clean.seq
  · unfold orient leftward rightward
    apply Clean.fork (fun _=>rfl)
    all_goals
      intro pc
      simp only [PortChart.block]
      repeat first | apply clean.cat | apply clean.one rfl | exact fun _ h=>False.elim (List.not_mem_nil h)
  exact Clean.lift (StencilPivotBuild.probe t)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {b f n i ret : Nat} {x : Ctrl F P}
  {S : FiveStore.Store F} {is : List Nat} {q : Query P}

theorem native (t : TensorBlocks.Table) (C : Codec F f) (sc : Scalars P) (H : File b)
    (weights : Ix b→Word b) (front back : List Native.Code)
    (live : Live t u S x) (inp : Ready u q x (i::is)) (hi : i<physical u.n) (hp : q.pivot<physical u.n)
    (pre : Start (code (scan t) front ret back) u (jump x front.length) n)
    (retOk : ret≤n) (room : Small b (n+charge t (width u.n))) :
    ∃ (y : Ctrl F P) (j : Nat),
      Run C ⟨image b C u,weights⟩ (code (scan t) front ret back)
        (state C H (jump x front.length)) (.step (state C H (jump y ret))) j ∧
      j≤charge t (width u.n)+1 ∧ Window x y ∧
      Ready u q y is ∧ Packet q y i ∧ y.field 1=q.probe S i ∧
      Start (code (scan t) front ret back) u (jump y ret) (n+charge t (width u.n)) := by
  obtain ⟨y,ops,frame,adv,packed,value⟩:=scanRun sc live inp hi hp
  obtain ⟨j,fee,done,r⟩:=ChartNative.run C H weights front back ret (scan t) (scan_clean t) ops pre room
  refine ⟨y,j+1,r,Nat.add_le_add_right fee 1,frame,frame.next inp adv,packed,value,?_⟩
  have grow (s : Nat) (q : s≤n+j) : s≤n+charge t (width u.n) := by omega
  exact ⟨⟨by change ret≤_;omega,fun k=>grow _ (done.moves.2 k)⟩,
    grow _ done.prog,grow _ done.rows,grow _ done.pairs,grow _ done.columns⟩

#print axioms native
end WordRAM.FieldCPU.DonorScan
