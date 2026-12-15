import WordBootScanInit

/-! The physical program from raw input to the first least event; the
legacy startup is used solely to interpret bounded native memory. -/
namespace WordBootSearch
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode PortEvent
open PortController (Begin span pricesLoaded)
open ParityPriceDigits (count)
open WordBootAuxCPU (atPC)

def front : List Code := WordBootMain.P2++WordBootScanInit.code
def prog (next : Nat) (tail : List Code) :=
  front++WordBootProgram.code front.length next++tail
theorem front_size : front.length=91 := rfl

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {C : Codec F f}

theorem run (next : Nat) (tail : List Code) (legal : u.Legal) (even : u.m%2=0)
    {w : Nat→Int} {W : Nat} (bounded : ∀ j<u.g,(w j).natAbs≤W)
    (interpret : WordBootWeightSpec.weightsOK u sc w)
    (room : Small b (max 128 (WordBootStart.width u)+32*u.m*u.n))
    (dataRoom : Small b ((u.m+1)*span u+2))
    (price : Small b (2*(2*(u.g*W)+W+1))) :
    ∃ x σ H i j fee, Begin sc u x ∧
      Run C (rom b C u w) (prog next tail) (cold C (rom b C u w))
        (.step (atPC σ H next)) fee ∧ fee≤100*u.m*u.n+32*u.g+16*(u.m/2)+43 ∧
      WordBootRow.Position u σ u.m 0 i j ∧ i<u.m ∧ j<count u ∧
      First u x (gap u x i j) := by
  let I := rom b C u w
  let suffix := WordBootProgram.code front.length next++tail
  have room' : Small b (max 83 (WordBootStart.width u)+32*u.m*u.n) :=
    room.down (by omega)
  have pr : Small b (2*(u.g*W)+1) := price.down (by omega)
  obtain ⟨y,σ,H,d,r,fee,load,field,_,m,g,n,words,_,_⟩ :=
    WordBootMain.input (u:=u) (C:=C) (sc:=sc) (WordBootScanInit.code++suffix) legal even bounded room' pr
  have run0 : Run C I (prog next tail) (cold C I) (.step (atPC σ H 83)) d := by
    simpa only [prog,front,WordBootMain.prog,List.append_assoc,suffix,I] using r
  have gSmall : Small b u.g := WordBootGate.captured σ (.reg 1) |> fun k => by
    rwa [g] at k
  have nSmall : Small b (count u) := WordBootGate.captured σ (.reg 4) |> fun k => by
    rwa [n] at k
  have mSmall : Small b u.m := WordBootGate.captured σ (.reg 0) |> fun k => by
    rwa [m] at k
  have pc (j : Nat) (e : j≤128) : Small b j := room.down (by omega)
  let v := WordBootScanInit.output u σ
  have stage := WordBootScanInit.run (C:=C) (I:=I) (H:=H) WordBootMain.P2 suffix
    (by rw [WordBootMain.p2]; exact pc 90 (by decide))
    (pc 12 (by decide)) m g n mSmall gSmall nSmall
  have run1 : Run C I (prog next tail) (atPC σ H 83) (.step (atPC v H front.length)) 8 := by
    have r := stage.1
    rw [WordBootMain.p2] at r
    rw [front_size]
    simpa only [prog,front,List.append_assoc,suffix,v,front_size] using r
  obtain ⟨x,_,_,_,begin⟩ := pricesLoaded [] sc u legal even load
  have panel : WordBootRows.Panel C u x v H :=
    WordBootPanel.assemble begin load (stage.2.2.2.trans field) even words interpret bounded price
      (dataRoom.down (by rw [Nat.add_mul]; omega))
  obtain ⟨z,T,i,j,t,run2,tf,pos,hi,hj,first⟩ := WordBootProgram.scan
    (C:=C) (I:=I) front tail next (by rw [front_size]; exact pc 128 (by decide))
    (pc 12 (by decide)) dataRoom begin even legal.1 legal.2.1 stage.2.1 stage.2.2.1 panel
  have e : 32*u.m*u.n+68*u.m*u.n=100*u.m*u.n := by
    rw [←Nat.add_mul,←Nat.add_mul]
  exact ⟨x,z,T,i,j,d+(8+t),begin,run0.append (run1.append run2),by omega,pos,hi,hj,first⟩

#print axioms run
end WordBootSearch
