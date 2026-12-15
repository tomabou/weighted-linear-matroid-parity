import WordLowSeedIsolate
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}



namespace Seed.Gate.Serial.Attach
open PortController (span totalColumns loc)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootCursor (write write_read write_other)
open WordBootWinner (WinnerAt)
open ParityPriceDigits (count)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
    {p q B : Nat} {x : Ctrl F P} {T : TensorBlocks.Table} {d : PortPivot.Bid}

def remap (x : Ctrl F P) : Ctrl F P :=
  {x with index:=fun j=>if j=2 ∨ j=3 ∨ j=8 ∨ j=11 ∨ j=12 then 0 else
    if j=5 then x.index 4 else if j=40 then x.index 6 else x.index j}

theorem safe (a : WinnerAt sc u x) (l : Address.Bounded x B) :
    WinnerAt sc u (remap x) ∧ Address.Bounded (remap x) B := by
  have eq : PortPivot.record (remap x)=PortPivot.record x:=by simp [remap,PortPivot.record]
  refine ⟨⟨a.pc,a.height,a.width,rfl,a.count,a.endPtr,a.field,a.result,a.written,?_⟩,l.1,?_⟩
  · rw [eq];exact ⟨a.win.offer,a.win.least⟩
  intro j
  simp only [remap]
  repeat' first | split | exact Nat.zero_le _ | exact l.2 _

def pre (u : Input F P) (x : Ctrl F P) (σ : State b f) :=
  WordBootScanInit.output u (WordBootCursor.write σ 40 (x.index 6))

def post (x : Ctrl F P) (σ : State b f) :=
  WordBootCursor.write (WordBootCursor.write (WordBootCursor.write (WordBootCursor.write
    (WordBootCursor.write (WordBootCursor.write (WordBootCursor.write σ
      1 (x.index 1)) 4 (x.index 4)) 6 (x.index 6)) 2 0) 8 0) 11 0) 12 0

theorem read (a : WinnerAt sc u x) (reg : Small b 66) (sz : Small b B)
    (l : Address.Bounded x B)
    (same : Stable (pre u x (lower b C x)) σ) :
    labelAt σ (.reg 4)=x.index 1 ∧ labelAt σ (.reg 5)=x.index 4 ∧ labelAt σ (.reg 40)=x.index 6 := by
  have lim (i : Nat) (hi : i≤66):=(reg.down hi)
  have rd (j k : Nat) (hj : j≤66) (ne : ¬hit j)
      (e : labelAt (pre u x (lower b C x)) (.reg j)=x.index k) : labelAt σ (.reg j)=x.index k := by
    unfold labelAt socket
    rw [same _ (by rw [idx_eq (lim j hj)];exact ne)]
    exact e
  refine ⟨rd _ _ (by decide) (by decide) ?_,rd _ _ (by decide) (by decide) ?_,
    rd _ _ (by decide) (by decide) ?_⟩
  all_goals
    unfold pre WordBootScanInit.output
    repeat rw [write_other _ _ (lim _ (by decide)) (lim _ (by decide)) (by decide)]
    first
    | rw [a.width];exact write_read _ _ (by rw [←a.width];exact sz.down (l.2 _))
    | rw [a.count];exact write_read _ _ (by rw [←a.count];exact sz.down (l.2 _))
    | exact write_read _ _ (sz.down (l.2 _))

theorem point (t : State b f) (r z : Nat) (j : Ix b) (sm : Small b r) :
    (WordBootCursor.write t r z).ix j=if j.val=r then idx b z else t.ix j := by
  have e : j=idx b r ↔ j.val=r:=by rw [Fin.ext_iff,idx_eq sm]
  simp only [WordBootCursor.write,ParityMachine.put,e]

theorem restored (a : WinnerAt sc u x) (reg : Small b 66)
    (same : Stable (pre u x (lower b C x)) σ) :
    (post x σ).ix=(lower b C (remap x)).ix := by
  funext j
  have lim (i : Nat) (hi : i≤66):=(reg.down hi)
  have keep : ¬hit j.val → σ.ix j=(pre u x (lower b C x)).ix j :=same j
  unfold hit pre WordBootScanInit.output at keep
  unfold post
  repeat rw [point _ _ _ _ (lim _ (by decide))] at keep
  repeat rw [point _ _ _ _ (lim _ (by decide))]
  simp only [lower,remap,←a.width,←a.count] at keep ⊢
  grind

theorem finish (front back : List Code) (cap : Small b (front.length+7))
    (reg : Small b 66) (a : WinnerAt sc u x) (sz : Small b B) (l : Address.Bounded x B)
    (same : Stable (pre u x (lower b C x)) σ)
    (data : σ.data=(lower b C x).data) (out : σ.out=(lower b C x).out) :
    Run C I (front++leave++back) (atPC σ file front.length)
      (.step (atPC (lower b C (remap x)) (save file .outer 1) (front.length+8))) 8 := by
  obtain ⟨y,v,z⟩:=read a reg sz l same
  have src (j : Nat) (hj : j<8) := WordBootCell.embedded front leave back j (show j<8 from hj)
  have pc (j : Nat) (hj : j<8) : Small b (front.length+j) :=cap.down (by omega)
  let A:=WordBootCursor.write σ 1 (x.index 1)
  let D:=WordBootCursor.write A 4 (x.index 4)
  let E:=WordBootCursor.write D 6 (x.index 6)
  let G:=WordBootCursor.write E 2 0
  let H:=WordBootCursor.write G 8 0
  let J:=WordBootCursor.write H 11 0
  have r (j : Nat) (hj : j≤66):=reg.down hj
  have v' : labelAt A (.reg 5)=x.index 4 := by
    unfold A;rw [write_other _ _ (r 1 (by decide)) (r 5 (by decide)) (by decide)];exact v
  have z' : labelAt D (.reg 40)=x.index 6 := by
    unfold D A
    repeat rw [write_other _ _ (r _ (by decide)) (r _ (by decide)) (by decide)]
    exact z
  have t0:=WordBootScanInit.movAt (C:=C) (I:=I) (σ:=σ) (H:=file) (r:=1) (a:=4)
    (pc 0 (by decide)) (src 0 (by decide)) y
  have t1:=WordBootScanInit.movAt (C:=C) (I:=I) (σ:=A) (H:=file) (r:=4) (a:=5)
    (pc 1 (by decide)) (src 1 (by decide)) v'
  have t2:=WordBootScanInit.movAt (C:=C) (I:=I) (σ:=D) (H:=file) (r:=6) (a:=40)
    (pc 2 (by decide)) (src 2 (by decide)) z'
  have t3:=WordBootRows.litAt (C:=C) (I:=I) (σ:=E) (H:=file) (r:=2) (z:=0)
    (pc 3 (by decide)) (src 3 (by decide))
  have t4:=WordBootRows.litAt (C:=C) (I:=I) (σ:=G) (H:=file) (r:=8) (z:=0)
    (pc 4 (by decide)) (src 4 (by decide))
  have t5:=WordBootRows.litAt (C:=C) (I:=I) (σ:=H) (H:=file) (r:=11) (z:=0)
    (pc 5 (by decide)) (src 5 (by decide))
  have t6:=WordBootRows.litAt (C:=C) (I:=I) (σ:=J) (H:=file) (r:=12) (z:=0)
    (pc 6 (by decide)) (src 6 (by decide))
  have t7:=WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=post x σ) (H:=file) (dst:=.outer)
    (pc 7 (by decide)) (src 7 (by decide)) (show Fits b 1 from r 1 (by decide))
  have endEq : atPC (post x σ) (save file .outer 1) (front.length+8)=
      atPC (lower b C (remap x)) (save file .outer 1) (front.length+8) := by
    have ix:=restored a reg same
    unfold atPC go
    rw [ix,show (post x σ).data=(lower b C x).data from data,show (post x σ).out=(lower b C x).out from out]
    rfl
  rw [←endEq]
  exact .more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.more t6 (.one t7)))))))

#print axioms finish

end Seed.Gate.Serial.Attach
end WordRAM.Native.Low32

