import WordLowSeedAttach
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

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

open PortController (slot loc Written)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootRow (Position)
variable {loop done p q z : Nat}

namespace Gate


open WordBootRow (Addr sample_eq move_position)
open WordBootCursor (bumpAll)
open WordBootRows (footer addrs)

namespace Serial

theorem publishRich {prog : PortChart.Cmd} (v : PortWeighted.Started T prog J y)
    (a : Gate.Start J file.env) (p₀ : current J file.main J.u.m 0)
    (size : span J.u<r) (room : Small b p)
    (site : code.getD p (.ordinary .abort)=.execute false publish) :
    ∃ h fee,Run C I code (atPC σ file p) (.step (atPC σ {file with main:=h} (p+1))) fee ∧
      h .digit=file.main .digit ∧
      InputAt J.sc (grand J.u) (Source.initialSheet T J.sc J.u y) h (fun i=>i+1) r 0 ∧
      Metadata J h ∧ fee ≤ 67+823*grand J.u+tariff (grand J.u) := by
  obtain ⟨g,c,ex,d,idx,le⟩ := metadata a p₀
  obtain ⟨h,q,ev,stable,data,bill⟩ := idx.exact.execute a.toHeader
  refine ⟨h,c+q+1,.one ?_,stable.main.trans d,⟨?_,by
    exact ⟨by omega,⟨_,data 0 (Nat.zero_le _),Reopen.Gauge.Word.Shadow.zero _ _⟩⟩⟩,?_,?_⟩
  · unfold Tick Native.fetch atPC
    change Do C I (go σ p) file (code.getD (WordRAM.idx b p).val _) _ _
    rw [idx_eq room,site]
    have t := Do.execute (C:=C) (I:=I) (σ:=go σ p) (H:=file) (lane:=false) (.both ex ev)
    unfold onward Ordinary.next go at t
    rw [idx_eq room] at t
    exact t
  · intro i mi
    have on := List.mem_range.mp ((PortLaunch.launchedAxes v).2.mem_iff.mpr mi)
    refine ⟨by omega,?_⟩
    change Has J.sc h _ (i+1) (PortLaunch.read J.u y i)
    rw [PortLaunch.readExact v.fresh.signed on]
    exact ⟨_,data (i+1) on,shadow on⟩
  · have e:=stable.plane 5 (a.space.down (by decide)) (by decide)
    have f:=stable.plane 6 (a.space.down (by decide)) (by decide)
    exact ⟨fun i mi=>(e _ _).trans (idx.coord i mi),fun i mi=>(e _ _).trans (idx.buddy i mi),
      fun i mi=>(e _ _).trans (idx.direct i mi),fun i mi=>(e _ _).trans (idx.indirect i mi),
      fun i mi=>(e _ _).trans (idx.swing i mi),(f _ _).trans idx.line,(f _ _).trans idx.top,(f _ _).trans idx.mate⟩
  unfold tariff
  rw [←totalColumns J.u J.even,show 193+7=200 from rfl] at bill
  omega

theorem fromRich {prog : PortChart.Cmd} (v : PortWeighted.Started T prog J y)
    (front back : List Code) (space : Small b (front.length+34))
    (s : Gate.Start J file.env) (price : Weights J file.main)
    (pos : Position J.u σ 0 0 k m) (size : labelAt σ (.reg 6)=J.u.m)
    (room : Small b ((J.u.m+1)*span J.u+2)) (data : Matrix C J.u σ)
    (high : span J.u<r) :
    ∃ target out fee,Run C I (front++full front.length++back)
      (atPC σ file front.length) (.step (atPC target out (front.length+35))) fee ∧
      fee≤bounds J.u ∧ Gate.Start J out.env ∧ Metadata J out.main ∧
      InputAt J.sc (grand J.u) (Source.initialSheet T J.sc J.u y) out.main (fun i=>i+1) r 0 ∧
      out.main .digit=file.main .digit ∧ out.aux=file.aux ∧ target.data=σ.data ∧ target.out=σ.out := by
  let P := front++full front.length++back
  have runAt : Program P front.length (front.length+34) := by
    simpa only [P,full,List.append_assoc] using
      program_placed front ([.execute false publish]++back) (front.length+34)
  have pubAt : P.getD (front.length+34) (.ordinary .abort)=.execute false publish := by
    have e := WordBootCell.embedded (front++program front.length (front.length+34))
      [.execute false publish] back 0 (by decide)
    have eq : (front++program front.length (front.length+34)).length+0=front.length+34 := by
      rw [List.length_append];rfl
    rw [eq] at e
    change _ = Code.execute false publish at e
    simpa only [P,full,List.append_assoc] using e
  obtain ⟨target,tmp,fee,run₁,fee₁,a,c,g,b',d,o⟩ :=
    Gate.run (I:=I) runAt (space.down (by omega)) s price pos size room data
  obtain ⟨_,_,run₂,dg,init,mta,fee₂⟩ := publishRich (C:=C) (I:=I) (σ:=target) v a c high space pubAt
  exact ⟨_,_,_,run₁.append run₂,by unfold bounds;omega,a,mta,init,dg.trans g,b',d,o⟩


open Source
open PortChart (fromResume fullStart)
variable {x : Ctrl F P} {d : Bid}
def Retained (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (x : Sheet F P) (h : Mem b) :=
  ∃ (J : PortChart.Job F P) (y : Ctrl F P) (prog : PortChart.Cmd),
    J.sc=sc ∧ J.u=u ∧ WordRelative.Source.initialSheet T J.sc J.u y=x ∧
    PortWeighted.Started T prog J y ∧ Seed.Metadata J h

theorem bridgeRich (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (front back : List Code) (space : Small b (front.length+34))
    (a : Written sc u x (grand u)) (win : Winner u x d)
    (s : ABI u d file.env) (price : Orders u x file.main)
    (pos : Position u σ 0 0 k m) (size : labelAt σ (.reg 6)=u.m)
    (room : Small b ((u.m+1)*span u+2)) (data : Matrix C u σ) (high : span u<r) :
    ∃ target out fee,Run C I (front++full front.length++back)
      (atPC σ file front.length) (.step (atPC target out (front.length+35))) fee ∧
      fee≤bounds u ∧ ABI u d out.env ∧ Retained T sc u (seed ok).x out.main ∧
      InputAt sc (grand u) (seed ok).x out.main (fun i=>i+1) r 0 ∧
      out.main .digit=file.main .digit ∧ out.aux=file.aux ∧ target.data=σ.data ∧ target.out=σ.out := by
  obtain ⟨pre,h,y,j,tr,rem,pc,fresh⟩ :=
    fullStart T PortChart.PriceBank.program 4 [] sc legal even big PortChart.PriceBank.uniform
  rw [List.append_nil] at tr
  have e : boot T sc u=y := atEnd tr (stopAt sc u pc) rem
  let D := fromResume T h legal even
  have eq : (seed ok).x=initialSheet T sc u (WordRelative.trim D y) := by
    change initialSheet T sc u (Source.clean u (boot T sc u))=_
    rw [e];rfl
  rw [eq]
  have ready := WordRelative.normalized (PortWeighted.started pc fresh)
  have dd : d=D.d := unique a (writtenStart D) win D.start.first.optimal
  subst d
  have en : Gate.Start D file.env := ⟨s.toHeader,s.line,s.top,s.mate,s.cols,s.rank⟩
  obtain ⟨_,_,_,run,cost,regs,mta,rest⟩ :=
    fromRich (I:=I) ready front back space en (orders_move a price) pos size room data high
  exact ⟨_,_,_,run,cost,⟨regs.toHeader,regs.line,regs.top,regs.mate,regs.cols,regs.rank⟩,⟨D,_,_,rfl,rfl,rfl,ready,mta⟩,rest⟩


#print axioms bridgeRich
end Serial
end Gate
end Seed
end WordRAM.Native.Low32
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

theorem middleRich (front back : List Code) (cap : Small b (front.length+34))
    (a : WinnerAt sc u x)
    (big : 4≤u.m) (even : u.m%2=0) (valid : u.Legal) (ok : Good T sc u (boot T sc u))
    (abi : ABI u (PortPivot.record x) file.env) (ord : Orders u x file.main)
    (pos : WordBootRow.Position u σ 0 0 0 u.g) (size : labelAt σ (.reg 6)=u.m)
    (room : Small b ((u.m+1)*span u+2)) (data : Matrix C u σ) (high : span u<r) :
    ∃ target out fee,Run C I (front++full front.length++back)
      (atPC σ file front.length) (.step (atPC target out (front.length+35))) fee ∧
      fee≤bounds u ∧ ABI u (PortPivot.record x) out.env ∧
      Retained T sc u (seed ok).x out.main ∧
      InputAt sc (grand u) (seed ok).x out.main (fun i=>i+1) r 0 ∧
      out.main .digit=file.main .digit ∧ Stable σ target ∧ target.data=σ.data ∧ target.out=σ.out := by
  let blank := List.replicate front.length (Code.ordinary .abort)
  have len : blank.length=front.length:=List.length_replicate
  obtain ⟨target,out,cost,p,g,h,mta,raw,dg,_,d,o⟩ := Serial.bridgeRich (I:=I) big even valid ok
    blank [] (by rw [len];exact cap) a.written a.win abi ord pos size room data high
  rw [len,List.append_nil] at p
  obtain ⟨q,s⟩:=recover (C:=C) (I:=I) front back (abi.space.down (by decide)) p
  exact ⟨target,out,cost,q,g,h,mta,raw,dg,s,d,o⟩

theorem runRich (front back : List Code) (cap : Small b (front.length+60))
    (reg : Small b 66) (room : Small b ((u.m+1)*span u+2))
    (a : WinnerAt sc u x) (sz : Small b B) (l : Address.Bounded x B)
    (big : 4≤u.m) (even : u.m%2=0) (valid : u.Legal) (ok : Good T sc u (boot T sc u))
    {w : Nat→Int} {W : Nat} (words : Main u file w) (correct : weightsOK u sc w)
    (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (price : Small b (2*(2*(u.g*W)+W+1))) (high : span u<r) :
    ∃ z out fee,Run C I (front++stage front.length++back)
      (atPC (lower b C x) file front.length) (.step (atPC (lower b C z) out (front.length+61))) fee ∧
      fee≤bounds u+52 ∧ WinnerAt sc u z ∧ Address.Bounded z B ∧ Main u out w ∧
      InputAt sc (grand u) (seed ok).x out.main (fun i=>i+1) r 0 ∧
      Retained T sc u (seed ok).x out.main := by
  let A:=front++before
  let B₀:=A++full (front.length+18)
  have la : A.length=front.length+18:=by unfold A;rw [List.length_append];rfl
  have lb : B₀.length=front.length+53:=by unfold B₀;rw [List.length_append,la,Serial.length]
  obtain ⟨f₁,e₁,abi,eq,_,pos,size⟩:=initial (C:=C) (I:=I) (file:=file) front
    (full (front.length+18)++leave++back) (cap.down (by omega)) reg even room a sz l
  have ord : Orders u x f₁.main := by rw [eq];exact weights a words correct bounded price
  obtain ⟨target,f₂,cost,e₂,le,endReg,mta,raw,dg,s,d,o⟩:=middleRich (C:=C) (I:=I) A (leave++back)
    (cap.down (by omega)) a big even valid ok abi ord pos size room (array a even room) high
  have e₃:=finish (I:=I) (file:=f₂) B₀ back (cap.down (by omega)) reg a sz l s d o
  rw [la] at e₂
  rw [lb] at e₃
  simp only [B₀,A,stage,before,List.append_assoc] at e₁ e₂ e₃ ⊢
  refine ⟨remap x,save f₂ .outer 1,44+(cost+8),e₁.append (e₂.append e₃),by omega,
    (safe a l).1,(safe a l).2,⟨?_,?_,?_⟩,raw,mta⟩
  · intro j hj
    change get f₂.main .digit j 0 0=_
    unfold get;rw [dg,eq];exact words.correct _ hj
  · exact one_saved endReg.neg (by decide)
  exact WordBootGate.ownEnv _ _ (reg.down (by decide))

#print axioms runRich

end Seed.Gate.Serial.Attach
end WordRAM.Native.Low32


