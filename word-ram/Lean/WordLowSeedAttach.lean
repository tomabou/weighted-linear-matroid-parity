import WordLowSeedEnter
import WordLowSeedLeave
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

open Source (Good seed boot)
open WordBootPanel (Main)
open WordBootWeightSpec (weightsOK)

def before := enter++WordBootScanInit.code

theorem initial (front back : List Code) (cap : Small b (front.length+17))
    (reg : Small b 66) (even : u.m%2=0) (room : Small b ((u.m+1)*span u+2))
    (a : WinnerAt sc u x) (sz : Small b B) (l : Address.Bounded x B) :
    ∃ out,Run C I (front++before++back) (atPC (lower b C x) file front.length)
      (.step (atPC (pre u x (lower b C x)) out (front.length+18))) 44 ∧
      ABI u (PortPivot.record x) out.env ∧ out.main=file.main ∧ out.aux=file.aux ∧
      WordBootRow.Position u (pre u x (lower b C x)) 0 0 0 u.g ∧
      labelAt (pre u x (lower b C x)) (.reg 6)=u.m := by
  let σ:=lower b C x
  let y:=WordBootCursor.write σ 40 (x.index 6)
  have eq (j : Nat) (mj : j≤66) : labelAt σ (.reg j)=x.index j := by
    simp only [σ,labelAt,socket,lower,idx_eq (reg.down mj),idx_eq (sz.down (l.2 j))]
  have hd (j : Nat) (mj : j≤4) : labelAt y (.reg j)=x.index j := by
    unfold y
    rw [write_other _ _ (reg.down (by decide)) (reg.down (by omega)) (by omega)]
    exact eq j (by omega)
  obtain ⟨out,init,abi,dat,aux⟩:=start (C:=C) (I:=I) (σ:=σ) (file:=file)
    (d:=PortPivot.record x) front (WordBootScanInit.code++back) (cap.down (by omega))
    reg even room ((eq 0 (by decide)).trans a.height) ((eq 4 (by decide)).trans a.count)
    (eq 6 (by decide)) (eq 30 (by decide)) (eq 31 (by decide)) (eq 32 (by decide))
  have len : (front++enter).length=front.length+10:=by rw [List.length_append];rfl
  obtain ⟨mov,pos,endAt,_⟩:=WordBootScanInit.run (C:=C) (I:=I) (σ:=y) (H:=out)
    (front++enter) back (cap.down (by omega)) (reg.down (by decide)) ((hd 0 (by decide)).trans a.height)
    ((hd 1 (by decide)).trans a.width) ((hd 4 (by decide)).trans a.count)
    (by rw [←a.height];exact sz.down (l.2 _)) (by rw [←a.width];exact sz.down (l.2 _))
    (by rw [←a.count];exact sz.down (l.2 _))
  rw [len] at mov
  simp only [List.append_assoc] at mov init
  unfold before
  simp only [List.append_assoc]
  exact ⟨out,init.append mov,abi,dat,aux,pos,endAt⟩

theorem array (a : WinnerAt sc u x) (even : u.m%2=0)
    (room : Small b ((u.m+1)*span u+2)) : Matrix C u (pre u x (lower b C x)) := by
  intro i hi j hj
  change C.dec (C.enc (x.field (idx b (PortController.loc u i j)).val))=_
  have inBounds : j<span u := by have e := totalColumns u even; unfold grand at e; omega
  have bound := Nat.mul_le_mul_right (span u) (show i+1≤u.m by omega)
  rw [Nat.succ_mul] at bound room
  have ix : Small b (PortController.loc u i j) := room.down (by unfold PortController.loc;omega)
  rw [C.ok,idx_eq ix,a.field.done hi inBounds]

theorem weights {w : Nat→Int} {W : Nat} (a : WinnerAt sc u x)
    (words : Main u file w) (correct : weightsOK u sc w)
    (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (room : Small b (2*(2*(u.g*W)+W+1))) : Orders u x file.main := by
  refine orders a.written correct words.correct ?_
  intro j hj l hl
  rw [words.correct _ hj,words.correct _ hl]
  have e:= WordBootPanel.line_bound (u:=u) bounded j
  have v:= WordBootPanel.line_bound (u:=u) bounded l
  unfold Fits Small at *
  omega

theorem middle (front back : List Code) (cap : Small b (front.length+34))
    (a : WinnerAt sc u x)
    (big : 4≤u.m) (even : u.m%2=0) (valid : u.Legal) (ok : Good T sc u (boot T sc u))
    (abi : ABI u (PortPivot.record x) file.env) (ord : Orders u x file.main)
    (pos : WordBootRow.Position u σ 0 0 0 u.g) (size : labelAt σ (.reg 6)=u.m)
    (room : Small b ((u.m+1)*span u+2)) (data : Matrix C u σ) (high : span u<r) :
    ∃ target out fee,Run C I (front++full front.length++back)
      (atPC σ file front.length) (.step (atPC target out (front.length+35))) fee ∧
      fee≤bounds u ∧ ABI u (PortPivot.record x) out.env ∧
      InputAt sc (grand u) (seed ok).x out.main (fun i=>i+1) r 0 ∧
      out.main .digit=file.main .digit ∧ Stable σ target ∧ target.data=σ.data ∧ target.out=σ.out := by
  let blank := List.replicate front.length (Code.ordinary .abort)
  have len : blank.length=front.length:=List.length_replicate
  obtain ⟨target,out,cost,p,g,h,raw,dg,_,d,o⟩ := Serial.bridge (I:=I) big even valid ok
    blank [] (by rw [len];exact cap) a.written a.win abi ord pos size room data high
  rw [len,List.append_nil] at p
  obtain ⟨q,s⟩:=recover (C:=C) (I:=I) front back (abi.space.down (by decide)) p
  exact ⟨target,out,cost,q,g,h,raw,dg,s,d,o⟩

theorem run (front back : List Code) (cap : Small b (front.length+60))
    (reg : Small b 66) (room : Small b ((u.m+1)*span u+2))
    (a : WinnerAt sc u x) (sz : Small b B) (l : Address.Bounded x B)
    (big : 4≤u.m) (even : u.m%2=0) (valid : u.Legal) (ok : Good T sc u (boot T sc u))
    {w : Nat→Int} {W : Nat} (words : Main u file w) (correct : weightsOK u sc w)
    (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (price : Small b (2*(2*(u.g*W)+W+1))) (high : span u<r) :
    ∃ z out fee,Run C I (front++stage front.length++back)
      (atPC (lower b C x) file front.length) (.step (atPC (lower b C z) out (front.length+61))) fee ∧
      fee≤bounds u+52 ∧ WinnerAt sc u z ∧ Address.Bounded z B ∧ Main u out w ∧
      InputAt sc (grand u) (seed ok).x out.main (fun i=>i+1) r 0 := by
  let A:=front++before
  let B₀:=A++full (front.length+18)
  have la : A.length=front.length+18:=by unfold A;rw [List.length_append];rfl
  have lb : B₀.length=front.length+53:=by unfold B₀;rw [List.length_append,la,Serial.length]
  obtain ⟨f₁,e₁,abi,eq,_,pos,size⟩:=initial (C:=C) (I:=I) (file:=file) front
    (full (front.length+18)++leave++back) (cap.down (by omega)) reg even room a sz l
  have ord : Orders u x f₁.main := by rw [eq];exact weights a words correct bounded price
  obtain ⟨target,f₂,cost,e₂,le,endReg,raw,dg,s,d,o⟩:=middle (C:=C) (I:=I) A (leave++back)
    (cap.down (by omega)) a big even valid ok abi ord pos size room (array a even room) high
  have e₃:=finish (I:=I) (file:=f₂) B₀ back (cap.down (by omega)) reg a sz l s d o
  rw [la] at e₂
  rw [lb] at e₃
  simp only [B₀,A,stage,before,List.append_assoc] at e₁ e₂ e₃ ⊢
  refine ⟨remap x,save f₂ .outer 1,44+(cost+8),e₁.append (e₂.append e₃),by omega,
    (safe a l).1,(safe a l).2,⟨?_,?_,?_⟩,raw⟩
  · intro j hj
    change get f₂.main .digit j 0 0=_
    unfold get;rw [dg,eq];exact words.correct _ hj
  · exact one_saved endReg.neg (by decide)
  exact WordBootGate.ownEnv _ _ (reg.down (by decide))

#print axioms run

end Seed.Gate.Serial.Attach
end WordRAM.Native.Low32

