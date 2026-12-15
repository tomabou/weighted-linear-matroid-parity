import WordHighPark
import WordGaugeRelocatedLast
namespace WordRAM.Native.Reentry
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A H B G : File b} {L : Nat→Nat→Int}


open WordBootWeightInit (litAt)

structure Frame (H B : File b) : Prop where
  aux : B.aux=H.aux
  digit : B.main .digit=H.main .digit
  high : ∀i j,get B.main .gram 13 i j=get H.main .gram 13 i j

theorem Frame.trans (e : Frame H B) (v : Frame B G) : Frame H G :=
  ⟨v.aux.trans e.aux,v.digit.trans e.digit,fun i j=>(v.high i j).trans (e.high i j)⟩

theorem Frame.normalize {y z:Mem b} {n:Nat}
    (small:Small b 13) (low:Low32.Flat.Balanced.Protected H.main y n r)
    (hi:Low32.Flat.Main.Protected y z) (fin:GaugeRelocated.FinalFrame z B.main)
    (aux:B.aux=H.aux) : Frame H B := by
  refine ⟨aux,?_,?_⟩
  · have eq:B.main .digit=z .digit:=by
      funext i j k
      exact fin.keep _ _ _ _ (.inl (by decide))
    exact eq.trans ((hi.other _ (by decide)).trans low.main)
  intro i j
  have eq:get B.main .gram 13 i j=get z .gram 13 i j:=by
    unfold get
    rw [fin.keep _ _ _ _ (.inr (by rw [idx_eq small];decide))]
  exact eq.trans ((hi.page 13 small (by decide) (by decide) (by decide) (by decide) i j).trans
    (low.rest _ small (by decide) i j))

theorem computeAux {pc fee : Nat} {r : Reg} {e : Expr} {z : Int}
    (room : Small b pc)
    (entry : prog.getD pc (.ordinary .abort) = .compute true r e)
    (v : Eval H.aux H.env e z fee) :
      Tick C I prog (atPC σ H pc) (.step (atPC σ (save H r z) (pc+1))) (fee+2) := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) H (prog.getD (idx b pc).val _) _ _
  rw [idx_eq room,entry]
  have g : onward (go σ pc) {H with env := WordRAM.bind H.env r z} =
      .step ⟨go σ (pc+1),save H r z⟩ := by simp only [onward,Ordinary.next,go,save,idx_eq room]
  rw [←g]
  exact .compute v v.fits

def unpack : List Code :=
  [.lit .labels 1,.lit .scale (-1),.lit .blk 0,.lit .dig 0,
   .compute true .blocks (.load .label (lit 26) .zero .zero),
   .compute true .width (.load .label (lit 26) .zero (.reg .labels)),
   .compute true .hit (.load .label (lit 26) .zero (lit 2))]

structure ReadyFile (B : File b) (m : Nat) : Prop where
  hit : atReg B.env .hit m
  blk : atReg B.env .blk 0
  dig : atReg B.env .dig 0
  constants : Const B.env

theorem unpackAt (front tail:List Code) (pc:Small b (front.length+6)) (room:Small b 66)
    (old:TripleTable H V M m r w K) (frame:Frame H B) (s:Saved H.aux r w m) :
    ∃D, Run C I (front++unpack++tail) (atPC σ B front.length) (.step (atPC σ D (front.length+7))) 182 ∧
      TripleTable D V M m r w K ∧ ReadyFile D m ∧ D.main=B.main ∧ D.aux=B.aux := by
  let J:=save B .labels 1
  let U:=save J .scale (-1)
  let X:=save U .blk 0
  let Y:=save X .dig 0
  let P:=save Y .blocks r
  let Q:=save P .width w
  let D:=save Q .hit m
  have ent (j : Nat) (hj : j<7) := WordBootCell.embedded front unpack tail j hj
  have ok (j : Nat) (hj : j<7) := pc.down (show front.length+j≤front.length+6 by omega)
  have f1:Fits b 1:=room.down (by decide)
  have fm:Fits b (-1):=room.down (by decide)
  have f0:Fits b 0:=room.down (by decide)
  have cn:Const Y.env:=⟨ownEnv B .labels f1,ownEnv J .scale fm,room⟩
  have t0:=litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.labels) (ok 0 (by decide)) (ent 0 (by decide)) f1
  have t1:=litAt (C:=C) (I:=I) (σ:=σ) (H:=J) (dst:=.scale) (ok 1 (by decide)) (ent 1 (by decide)) fm
  have t2:=litAt (C:=C) (I:=I) (σ:=σ) (H:=U) (dst:=.blk) (ok 2 (by decide)) (ent 2 (by decide)) f0
  have t3:=litAt (C:=C) (I:=I) (σ:=σ) (H:=X) (dst:=.dig) (ok 3 (by decide)) (ent 3 (by decide)) f0
  have e0:Eval B.aux Y.env (.load .label (lit 26) .zero .zero) r 56:=by
    rw [frame.aux,←s.rows]
    exact .load (cn.literal 26 (by decide)) zero_read zero_read
  have e1:Eval B.aux P.env (.load .label (lit 26) .zero (.reg .labels)) w 56:=by
    have cn':Const P.env:=⟨cn.one,cn.neg,room⟩
    rw [frame.aux,←s.width]
    exact .load (cn'.literal 26 (by decide)) zero_read (var_read cn'.one)
  have e2:Eval B.aux Q.env (.load .label (lit 26) .zero (lit 2)) m 60:=by
    have cn':Const Q.env:=⟨cn.one,cn.neg,room⟩
    rw [frame.aux,←s.hit]
    exact .load (cn'.literal 26 (by decide)) zero_read (cn'.literal 2 (by decide))
  have t4:=computeAux (C:=C) (I:=I) (σ:=σ) (H:=Y) (r:=.blocks) (ok 4 (by decide)) (ent 4 (by decide)) e0
  have t5:=computeAux (C:=C) (I:=I) (σ:=σ) (H:=P) (r:=.width) (ok 5 (by decide)) (ent 5 (by decide)) e1
  have t6:=computeAux (C:=C) (I:=I) (σ:=σ) (H:=Q) (r:=.hit) pc (ent 6 (by decide)) e2
  refine ⟨D,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.one t6)))))),
    ⟨ownEnv Y .blocks e0.fits,ownEnv P .width e1.fits,?_,?_,old.norm,old.size⟩,
    ⟨ownEnv Q .hit e2.fits,ownEnv U .blk f0,ownEnv X .dig f0,cn.one,cn.neg,room⟩,rfl,rfl⟩
  · change WordRAM.Table B.aux _ _ _ _
    rw [frame.aux]
    exact old.aux
  intro i hi
  change get B.main .digit 0 i 0=M i
  unfold get;rw [frame.digit]
  exact old.main i hi

#print axioms unpackAt
end WordRAM.Native.Reentry
