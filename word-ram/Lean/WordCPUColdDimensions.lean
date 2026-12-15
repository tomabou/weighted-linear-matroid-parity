import WordGaugeBitmapRise
import WordBootScanInit

namespace WordRAM.FieldCPU.Cold
open Lean.Grind WordRAM Ordinary Native ParityCode
open PortBill (physical)
open PortController (grand)
open StencilPort (header)
open StencilStartup (directory)
open WordBootAuxCPU (atPC)
open WordBootCursor (write write_read write_other)
open WordRAM.Native.Low32 (Const)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Recover (code atCell patch rise sealed)
set_option maxHeartbeats 900000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

def dims (T:TensorBlocks.Table) (p:Nat) : List Code :=
  code T true p++[.ordinary (.mov (.reg 19) (.reg (header T)))]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {b f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {H:File b}

theorem dimsAt (T : TensorBlocks.Table) (front back : List Code)
    (legal : u.Legal) (even : u.m%2=0)
    (cfg : Const H.env) (hasN : Probe.index σ (header T)=physical u.n)
    (sealedCount : Probe.index σ (Seal.slot (directory T u.n) (physical u.n)+1)=ParityPriceDigits.count u)
    (bounds : Small b (Seal.slot (directory T u.n) (physical u.n)+1))
    (pc : Small b (front.length+19)) :
    let τ:=write (patch σ T true u) 19 (physical u.n)
    ∃ G,Run C I (front++dims T front.length++back) (atPC σ H front.length)
      (.step (atPC τ G (front.length+20))) (WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Recover.fee T true u+1) ∧
      labelAt τ (.reg 16)=grand u ∧ labelAt τ (.reg 19)=physical u.n ∧
      Probe.index τ (header T)=physical u.n ∧
      (∀i,Small b i→i≠16→i≠19→Probe.index τ i=Probe.index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out ∧ G.main=H.main ∧ G.aux=H.aux ∧
      WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag.Intact H G := by
  intro τ
  let prog:=front++dims T front.length++back
  have site : DonorScan.Deck.Site prog b front.length (code T true front.length) := by
    refine ⟨pc,?_⟩
    intro j hj
    unfold prog dims
    simp only [List.append_assoc]
    simpa only [List.append_assoc] using
      WordBootCell.embedded front (code T true front.length) ([.ordinary (.mov (.reg 19) (.reg (header T)))]++back) j hj
  obtain ⟨G,run,stable,main,at16,frame⟩:=
    rise (codec:=C) (I:=I) (σ:=σ) (B:=H) (n:=front.length) (slot:=true) site legal even cfg hasN
      (by rw [sealed];exact sealedCount) (by rw [sealed];exact bounds)
  have h0 : 36<header T := by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have hh : Small b (header T):=bounds.down (by unfold Seal.slot directory;omega)
  have reg : labelAt (patch σ T true u) (.reg (header T))=physical u.n :=
    (frame _ hh (by omega)).trans hasN
  have here : prog.getD (front.length+19) (.ordinary .abort)=.ordinary (.mov (.reg 19) (.reg (header T))) := by
    unfold prog dims
    have L : (front++code T true front.length).length=front.length+19 := by rw [List.length_append];rfl
    rw [←L]
    simpa using WordBootCell.embedded (front++code T true front.length)
      [.ordinary (.mov (.reg 19) (.reg (header T)))] back 0 (Nat.zero_lt_succ 0)
  have mov:=WordBootScanInit.movAt (C:=C) (I:=I) (H:=G) pc here reg
  have d : Small b (physical u.n) := hasN ▸ (σ.ix (idx b (header T))).isLt
  have rn : Probe.index τ 19=physical u.n:=write_read _ _ d
  have oh (i : Nat) (hi : Small b i) (ne : i≠19) : Probe.index τ i=Probe.index (patch σ T true u) i :=
    write_other _ _ (cfg.space.down (by decide : 19≤66)) hi ne
  refine ⟨G,?_,(oh 16 (cfg.space.down (by decide)) (by decide)).trans at16,rn,
    (oh _ hh (by omega)).trans reg,fun i h j k=>(oh i h k).trans (frame i h j),rfl,rfl,main,stable.aux,stable⟩
  simpa only [Nat.add_assoc,show (19:Nat)+1=20 from rfl] using run.append (.one mov)

#print axioms dimsAt
end WordRAM.FieldCPU.Cold
