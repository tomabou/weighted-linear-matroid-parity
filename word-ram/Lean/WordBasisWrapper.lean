import WordBasisReady
/-! Compose physical block sizing, artificial launch weights, scalar
relocation, sparse digits and every Gram cell on a single fixed program. -/
namespace WordRAM.Native.Launch
open Ordinary ParityCode PortController WordBootWeightSpec
open ParityPriceDigits (count)
open WordBootAuxCPU (atPC)
open WordAudit (blockCount blockWidth)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] {u : Input F P} {L : Nat→Int}
  {b f r w m i j n K s : Nat}
  {H T : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}

def start (p : Nat) := WordWidthGrand.code p (p+16)++first
theorem slots (p : Nat) : (start p).length=26 := rfl

theorem price (n m : Nat) (pos : 1≤n) (mn : m≤n) :
    42*blockWidth n+20+firstFee m n (blockCount n) (blockWidth n) ≤
    1700*(n*n*blockWidth n) := by
  let r := blockCount n
  let w := blockWidth n
  let s := r*w+1
  have ⟨a,d,_,f⟩ := WordAudit.blockDims pos
  have up : r*w≤4*n := Nat.le_trans (Nat.mul_le_mul_right _ d) f
  have ws : w≤4*n := Nat.le_trans (Nat.le_mul_of_pos_left _ a) f
  have sm : s+n≤6*n := by unfold s;omega
  have gg : Basis.lineFee (s+n) w+3≤224*n := by unfold Basis.lineFee;omega
  have bound : (s+n)*(Basis.lineFee (s+n) w+3) ≤ 1344*(n*n) :=
    Nat.le_trans (Nat.mul_le_mul sm gg) (by apply Nat.le_of_eq;ring)
  have hi : 1≤n*n := Nat.mul_pos pos pos
  have fee : Basis.panelFee (s+n) w+3 ≤ 1351*(n*n) := by unfold Basis.panelFee;omega
  have mult : r*(Basis.panelFee (s+n) w+3)≤1351*(n*n*w) :=
    Nat.le_trans (Nat.mul_le_mul d fee) (by apply Nat.le_of_eq;ring)
  have z : n≤n*n*w := le_trans (Nat.le_mul_of_pos_left _ pos) (Nat.le_mul_of_pos_right _ a)
  change 42*w+20+(14+m*17+(20+Basis.primaryFee s n+Basis.initFee r (s+n) w))≤1700*(n*n*w)
  unfold Basis.primaryFee Basis.initFee
  omega

variable [Lean.Grind.IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [Lean.Grind.OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem bootstrap (front tail : List Code) (pc : Small b (front.length+25))
    {W : Nat} (big : 4≤u.m) (pos : 0<u.g) (room : Small b (6*grand u))
    (space : Small b K) (cap : 2*(u.g*W)+2≤K)
    (ms : labelAt σ (.reg 0)=u.m) (gs : labelAt σ (.reg 1)=u.g)
    (cs : labelAt σ (.reg 4)=count u)
    (stored : ∀j<count u,get H.main .digit j 0 0=line u L j)
    (bounded : ∀j<u.g,(L j).natAbs≤W) :
    ∃D q, Run C I (front++start front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+26))) q ∧ q≤1700*(grand u*grand u*blockWidth (grand u)) ∧
      Seeded u L H D (blockCount (grand u)) (blockWidth (grand u)) K := by
  let p := front.length
  let Q := WordWidthGrand.code p (p+16)
  have len : (front++Q).length=front.length+16 := by rw [List.length_append];rfl
  have e : u.m+count u=grand u := Nat.add_comm _ _
  have nn : 1≤grand u := by unfold grand;omega
  obtain ⟨T,q,r0,t0,dims,h0,a0⟩ := WordWidthGrand.run (C:=C) (I:=I) (H:=H)
    front (first++tail) (p+16) (pc.down (by omega)) ms cs (by omega) (room.down (by omega))
  rw [e] at t0 dims
  obtain ⟨lo,sh,_,sq⟩ := WordAudit.blockDims nn
  have w := Nat.le_trans (Nat.mul_le_mul_right _ sh) sq
  obtain ⟨fit,lim⟩ := weightBound bounded (space.down cap) pos
  obtain ⟨B,r1,b1⟩ := native (C:=C) (I:=I) (H:=T) (K:=K) (r:=blockCount (grand u)) (u:=u) (L:=L) (front++Q) tail (pc.down (by omega))
    big (room.down (by omega)) fit (fun j=>le_trans (lim j) cap) ms gs cs
    (by rw [h0];exact stored) dims
  rw [len] at r1
  simp only [start,Q,p,List.append_assoc] at r0 r1 ⊢
  refine ⟨B,_,r0.append r1,le_trans (Nat.add_le_add_right t0 _)
    (price _ _ nn (by unfold grand;omega)),b1.table,b1.fit,b1.out,b1.number,b1.keep.trans ?_,?_⟩
  · rw [h0]
  rw [←a0]
  exact b1.filled

#print axioms bootstrap
end WordRAM.Native.Launch
