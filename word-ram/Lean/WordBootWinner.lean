import WordBootPivotRun

/-! An alternative startup enters the fixed first-minor selector immediately
after loading the physical matrix and ordinary integer prices. The general
phase-2 seed accepts its winner, without first executing the old radix scan. -/
namespace WordBootWinner
set_option maxRecDepth 6800
set_option maxHeartbeats 1500000
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode ParityMachine ParityRectRun
open WordBootAuxCPU (atPC)
open WordBootPivotLayout (codePC)
open WordBootPivotRun (Dims)
open WordBootReloc (place)
open WordBootLoader (atNative)
open PortController (Loaded Begin Fill Written grand span)
open ParityPriceDigits (count)

def reset : List Code := [.ordinary (.lit (.reg 2) 0)]
def front := WordBootMain.P2++reset
def prog (tail : List Code) := front++WordBootPivotLayout.code front.length++tail

def budget (u : Input F P) :=
  max 400 (max 83 (WordBootStart.width u)+32*u.m*u.n)
theorem frontSize : front.length=84 := rfl
theorem outPC : codePC front.length 257=474 := rfl

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {C : Codec F f} {u : Input F P} {sc : Scalars P}

structure WinnerAt (sc : Scalars P) (u : Input F P) (z : Ctrl F P) : Prop where
  pc : z.pc=257
  height : z.index 0=u.m
  width : z.index 1=u.g
  zero : z.index 2=0
  count : z.index 4=count u
  endPtr : z.index 6=u.m*span u
  field : Fill u z.field u.m 0
  result : z.result=[]
  written : Written sc u z (grand u)
  win : PortPivot.Winner u z (PortPivot.record z)

theorem array_reset (σ : State b f) (j : Nat) (e : σ.ix (idx b 2)=idx b 0) :
    WordBootCursor.write (WordBootCursor.write (WordBootCursor.write σ 2 0) 2 j) 2 0=σ := by
  unfold WordBootCursor.write
  have g : ParityMachine.put (ParityMachine.put (ParityMachine.put σ.ix (idx b 2) (idx b 0))
    (idx b 2) (idx b j)) (idx b 2) (idx b 0)=σ.ix := by
    funext i
    by_cases h : i=idx b 2
    · subst i; simp [ParityMachine.put,e]
    · simp only [ParityMachine.put,ite_eq_right h]
  simp only [g]

theorem input (tail : List Code) (legal : u.Legal) (even : u.m%2=0)
    {w : Nat→Int} {W : Nat}
    (bounded : ∀ i<u.g,(w i).natAbs≤W) (correct : WordBootWeightSpec.weightsOK u sc w)
    (space : Small b (budget u+59*u.m*u.n)) (codeRoom : Small b 473)
    (price : Small b (2*(2*(u.g*W)+W+1))) :
    ∃ z H q, Run C (rom b C u w) (prog tail) (cold C (rom b C u w))
      (.step (atPC (lower b C z) H 474)) q ∧ q≤1743*u.m*u.n+32*u.g+16*(u.m/2)+36 ∧
      WinnerAt sc u z ∧ WordBootPanel.Main u H w ∧ Address.Bounded z (budget u+59*u.m*u.n) := by
  let I := rom b C u w
  let back := WordBootPivotLayout.code front.length++tail
  have bootroom : Small b (max 83 (WordBootStart.width u)+32*u.m*u.n) :=
    space.down (by unfold budget; omega)
  obtain ⟨y,σ,H,ini,rini,iniFee,loaded,_,_,_,_,_,panel,yBound,ix⟩ :=
    WordBootMain.input (C:=C) (sc:=sc) (reset++back) legal even bounded bootroom
      (price.down (by omega))
  obtain ⟨v,_,_,_,beg⟩ := PortController.pricesLoaded [] sc u legal even loaded
  let x : Ctrl F P := {y with pc:=192,value:=v.value}
  have wx : Written sc u x (grand u) := beg.prices
  have field := loaded.data
  have cx : x.index 4=count u := loaded.frame.count
  have bx : Address.Bounded x (budget u) := by
    refine ⟨?_,fun i => ?_⟩
    · change 192≤budget u
      unfold budget
      omega
    · change y.index i≤budget u
      have e := yBound.2 i
      unfold budget
      omega
  have sz : Dims u (budget u) := by
    have e : u.n≤WordBootStart.width u := by unfold WordBootStart.width Address.initial; omega
    have z : WordBootStart.width u≤budget u := by unfold budget; omega
    have l := Nat.le_trans e z
    exact ⟨Nat.le_trans legal.2.1 l,Nat.le_trans (by unfold Input.n; omega) l,l,Nat.le_max_left _ _⟩
  obtain ⟨z,t,s,fee,pz,win,vals,fld,out,low⟩ := WordBootPivotStart.winner (u:=u) (sc:=sc) (x:=x)
    rfl loaded.frame.height loaded.frame.width loaded.frame.zero cx loaded.endPtr field wx legal even
  have run0 : Run C I (prog tail) (cold C I) (.step (atPC σ H 83)) ini := by
    simpa only [WordBootMain.prog,front,back,prog,List.append_assoc,I] using rini
  have init := WordBootRows.litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=2) (z:=0)
    (codeRoom.down (by decide : 83≤473))
    (WordBootCell.embedded WordBootMain.P2 reset back 0 (by decide))
  have e2 : (lower b C y).ix (idx b 2)=idx b 0 := by
    have e : y.index 2=0 := loaded.frame.zero
    simp only [lower,idx_eq (codeRoom.down (by decide : 2≤473)),e]
  have resetEq : WordBootCursor.write σ 2 0 = lower b C y := by
    rw [ix]; exact array_reset _ _ e2
  have run1 : Tick C I (prog tail) (atPC σ H 83)
      (.step (place (codePC front.length) C x H)) 1 := by
    rw [resetEq] at init
    have e : place (codePC front.length) C x H=atPC (lower b C y) H 84 := rfl
    rw [e]
    simpa only [prog,front,back,List.append_assoc] using init
  have state : WordBootPivotInvariant.Safe u x := WordBootPivotInvariant.start rfl cx
  have boot := WordBootPivotRun.trace (C:=C) (weights:=I.weights) front tail s state bx sz
    (space.down (by omega)) (by rw [frontSize]; exact codeRoom) panel correct wx bounded price
  rcases boot with ⟨_,bad⟩ | ⟨T,q,run,pay,words,zb⟩
  · rw [←bad] at pz
    change (192:Nat)=257 at pz
    contradiction
  · have exitEq : place (codePC front.length) C z T=atPC (lower b C z) T 474 := by
      simp only [WordBootReloc.place,pz,outPC]
    rw [exitEq] at run
    have wz : Written sc u z (grand u) := by intro i hi; rw [vals]; exact wx i hi
    have zWin : PortPivot.Winner u z (PortPivot.record z) := by
      refine ⟨win.offer,fun a b c m => ?_⟩
      simpa only [PortPivot.score,PortEvent.gap,PortEvent.pairPrice,vals] using win.least a b c m
    have scost : 29*(59*u.m*u.n)=1711*u.m*u.n := by simp only [←Nat.mul_assoc]
    have total : 32*u.m*u.n+1711*u.m*u.n=1743*u.m*u.n := by rw [←Nat.add_mul,←Nat.add_mul]
    have qle := Nat.le_trans pay (Nat.mul_le_mul_left 29 fee)
    rw [scost] at qle
    exact ⟨z,T,ini+(1+q),run0.append (.more run1 run),by omega,
      ⟨pz,(low 0 (by decide)).trans loaded.frame.height,(low 1 (by decide)).trans loaded.frame.width,
        (low 2 (by decide)).trans loaded.frame.zero,(low 4 (by decide)).trans loaded.frame.count,
        (low 6 (by decide)).trans loaded.endPtr,(by rw [fld]; exact field),out.trans loaded.frame.empty,wz,zWin⟩,
      words,⟨by have := zb.1; omega,fun i => by have := zb.2 i; omega⟩⟩

#print axioms input
end WordBootWinner
