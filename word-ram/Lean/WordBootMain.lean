import WordBootStart
import WordBootWeightInit
import WordCPUSource

/-! Same fixed program from the physical ROM up through the complete
matrix and signed input-price panels. No exponent-width words enter it. -/
namespace WordBootMain
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)
open WordBootLoader (atNative)
open WordBootStart (width lower_reg)
open ParityPriceDigits (count)

def P0 : List Code := WordBootStart.header++WordBootLoader.ops
def P1 : List Code := P0++WordBootWeightInit.code
def P2 : List Code := P1++WordBootWeightProgram.code P1.length
def prog (rest : List Code) := P2++rest
theorem p0 : P0.length=63 := rfl
theorem p1 : P1.length=67 := rfl
theorem p2 : P2.length=83 := rfl

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [Lean.Grind.IntModule P]
  [LE P] [DecidableLE P] {C : Codec F f} {u : Input F P} {sc : Scalars P}

theorem input (rest : List Code) (legal : u.Legal) (even : u.m%2=0)
    {w : Nat→Int} {W : Nat} (bounded : ∀ i<u.g, (w i).natAbs≤W)
    (room : Small b (max 83 (width u)+32*u.m*u.n))
    (price : Small b (2*(u.g*W)+1)) :
    ∃ y σ H t, Run C (rom b C u w) (prog rest) (cold C (rom b C u w))
      (.step (atPC σ H 83)) t ∧ t≤32*u.m*u.n+32*u.g+16*(u.m/2)+35 ∧
      PortController.Loaded sc u y ∧ σ.data=(lower b C y).data ∧ σ.out=[] ∧
      labelAt σ (.reg 0)=u.m ∧ labelAt σ (.reg 1)=u.g ∧ labelAt σ (.reg 4)=count u ∧
      WordBootPanel.Main u H w ∧
      Address.Bounded y (max 83 (width u)+32*u.m*u.n) ∧
      σ = WordBootCursor.write (WordBootCursor.write (lower b C y) 2 0) 2 u.g := by
  let I := rom b C u w
  let H0 := blank b
  have cap : width u ≤ max 83 (width u)+32*u.m*u.n :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)
  have gSmall : Small b u.g := room.down (Nat.le_trans (by
    unfold width Address.initial Input.n
    omega) cap)
  have mSmall : Small b u.m := room.down (Nat.le_trans (by
    unfold width Address.initial
    omega) cap)
  have cSmall : Small b (count u) := room.down (Nat.le_trans (by
    unfold count width Address.initial Input.n
    omega) cap)
  have rg (r : Nat) (h : r≤83) : Small b r := room.down (by omega)
  let after := WordBootWeightProgram.code P1.length++rest
  obtain ⟨y,t0,r0,load,t0',yb⟩ := WordBootStart.positive (C:=C) (sc:=sc)
    (weights:=I.weights) (H:=H0) (WordBootWeightInit.code++after) legal even (room.down (by omega))
  have cold_eq : cold C I=atNative C u.start H0 := by
    unfold cold atNative lower H0 I rom image Input.start
    congr 1
    congr 1
    funext p
    change (if p.val=0 then idx b u.m else if p.val=1 then idx b u.g else idx b 0) =
      idx b (if p.val=0 then u.m else if p.val=1 then u.g else 0)
    split <;> first | rfl | split <;> rfl
  let σ0 := lower b C y
  have y0 : atNative C y H0=atPC σ0 H0 63 := by
    dsimp only [atNative,atPC,σ0,lower,go]
    rw [load.pc]
  have eq_prog : WordBootStart.prog (WordBootWeightInit.code++after)=prog rest := by
    simp only [WordBootStart.prog,P0,P1,P2,prog,after,List.append_assoc]
  rw [←cold_eq,y0,eq_prog] at r0
  have vg : labelAt σ0 (.reg 1)=u.g := lower_reg load.frame.width (rg 1 (by decide)) gSmall
  have vm : labelAt σ0 (.reg 0)=u.m := lower_reg load.frame.height small_zero mSmall
  have vn : labelAt σ0 (.reg 4)=count u := lower_reg load.frame.count (rg 4 (by decide)) cSmall
  have r1 := WordBootWeightInit.init (C:=C) (I:=I) (σ:=σ0) (H:=H0)
    P0 after (by rw [p0]; exact rg 66 (by decide)) (rg 2 (by decide)) vg w
  let σ1 := WordBootCursor.write σ0 2 0
  let H1 := WordBootWeightInit.setup H0
  have pre : Run C I (prog rest) (atPC σ0 H0 63) (.step (atPC σ1 H1 67)) 4 := by
    have actual := r1.1
    rw [p0] at actual
    simpa only [P1,P2,prog,after,List.append_assoc,σ1,H1] using actual
  have cn : labelAt σ1 (.reg 4)=count u :=
    (WordBootCursor.write_other σ0 0 (rg 2 (by decide)) (rg 4 (by decide)) (by decide)).trans vn
  have iG : I.data.g.val=u.g := idx_eq gSmall
  have Wfit (i : Nat) (h : i<u.g) : Fits b (w i) := by
    apply price.down (Nat.le_trans (bounded i h) _)
    have a := Nat.mul_le_mul_right W (show 1≤u.g by omega)
    rw [Nat.one_mul] at a
    omega
  have wload (i : Nat) (h : i<u.g) : (I.weights (idx b i)).val=w i := by
    dsimp only [I,rom]
    rw [idx_eq (gSmall.down (by omega)),ite_eq_left h,WordRAM.decode (Wfit i h)]
  obtain ⟨H,t1,r2,t1',panel,_⟩ := WordBootWeightFinish.prepare (C:=C) (I:=I) (σ:=σ1)
    (H:=H1) (u:=u) P1 rest (by rw [p1]; exact rg 82 (by decide)) cn (rg 4 (by decide)) iG
    wload bounded cSmall price r1.2
  let σ := WordBootCursor.write σ1 2 u.g
  have q2 : Run C I (prog rest) (atPC σ1 H1 67) (.step (atPC σ H 83)) t1 := by
    simpa only [p1,P2,prog,σ] using r2
  have read (j : Nat) (hj : j≤4) (ne : j≠2) :
      labelAt σ (.reg j)=labelAt σ0 (.reg j) := by
    unfold σ σ1
    rw [WordBootCursor.write_other σ1 _ (rg 2 (by decide)) (rg j (by omega)) ne,
      WordBootCursor.write_other σ0 _ (rg 2 (by decide)) (rg j (by omega)) ne]
  have out : σ.out=[] := by
    change y.result.map (row b)=[]
    have e : y.result=[] := load.frame.empty
    rw [e]
    rfl
  exact ⟨y,σ,H,t0+(4+t1),r0.append (pre.append q2),by omega,
    load,rfl,out,(read 0 (by decide) (by decide)).trans vm,
    (read 1 (by decide) (by decide)).trans vg,(read 4 (by decide) (by decide)).trans vn,panel,
    ⟨by have := yb.1; omega,fun i => by have := yb.2 i; omega⟩,rfl⟩

#print axioms input
end WordBootMain
