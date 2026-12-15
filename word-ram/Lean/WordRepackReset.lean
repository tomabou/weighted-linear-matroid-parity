import WordRepackStream
import WordAliasInit

namespace WordRAM.Native.Repack
open Ordinary WordGram ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordBootWeightInit (litAt)
open Virtual (flags flagger flagRun flags_ok flagPreserve StateOf)
set_option maxHeartbeats 2200000
variable {b m r w i j n a k f : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank}
  {S : Nat→Nat} {H D : File b} {V : Store} {M : Nat→Int} {K : Nat}
  {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {σ τ ω : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}

def flagsAt : List Code := [.lit .old 1,.lit .terms 4,.execute false flagger,.execute true flagger]
def clear (H : File b) : File b :=
  ⟨flags H.main 4,flags H.aux 4,bind (bind H.env .old 1) .terms 4⟩

theorem clearStore (tab : TripleTable H V M n r w K) (small : Small b 8) :
    StateOf (clear H) V M n r w K (fun _=>0) (fun _=>0) 1 := by
  refine ⟨⟨tab.br,tab.bw,⟨?_,?_⟩,?_,tab.norm,tab.size⟩,flags_ok _ small,flags_ok _ small⟩
  · intro t ht l hl d hd;exact (flagPreserve H.aux 4 .digit (by decide) _ _ _).trans
      (tab.aux.digits t ht l hl d hd)
  · intro t ht l hl d hd;exact (flagPreserve H.aux 4 .gram (by decide) _ _ _).trans
      (tab.aux.matrix t ht l hl d hd)
  intro i hi;exact (flagPreserve H.main 4 .digit (by decide) _ _ _).trans (tab.main i hi)

theorem clearAt (front tail : List Code) (pc : Small b (front.length+3)) (size : Small b 8) :
    Run C I (front++flagsAt++tail) (atPC σ H front.length)
      (.step (atPC σ (clear H) (front.length+4))) 164 := by
  let A := save H .old 1
  let B := save A .terms 4
  have ent (j : Nat) (hj : j<4) := WordBootCell.embedded front flagsAt tail j hj
  have ok (j : Nat) (hj : j<4) := pc.down (show front.length+j≤front.length+3 by omega)
  have f1 : Fits b 1 := size.down (by decide)
  have f4 : Fits b 4 := size.down (by decide)
  have t0 := litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.old)
    (ok 0 (by decide)) (ent 0 (by decide)) f1
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.terms)
    (ok 1 (by decide)) (ent 1 (by decide)) f4
  have emit (h : Mem b) := flagRun (ρ:=B.env) h size (decode f1) (decode f4)
  have t2 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=false) (c:=flagger)
    (ok 2 (by decide)) (ent 2 (by decide)) (emit H.main)
  have t3 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B.save false (flags H.main 4)) (l:=true) (c:=flagger)
    pc (ent 3 (by decide)) (emit H.aux)
  exact .more t0 (.more t1 (.more t2 (.one t3)))

def Reserved (h g : Mem b) := ∀ j k, Small b j → j≠0 → Small b k → k≠0 →
  get g .label 0 j k=get h .label 0 j k

theorem reserved (keep : Other h g) (n : Nat) : Reserved h (flags g n) := by
  induction n with
  | zero => exact fun j k _ _ sk nz=>keep j k sk nz
  | succ n ih =>
    intro j k sj nj sk nk
    rw [←ih j k sj nj sk nk]
    simp [flags,get,put,idx_eq sj,nj]

def rebuild (p : Nat) := repack p ++ flagsAt
theorem slots (p : Nat) : (rebuild p).length=16 := rfl

theorem reset (front tail : List Code) (pc : Small b (front.length+15))
    (a : Slice σ n m) (tab : TripleTable H V M m r w K) (sm : Small b m) (sr : Small b (2*r)) :
    ∃τ B,Run C I (front++rebuild front.length++tail) (atPC σ H front.length)
      (.step (atPC τ B (front.length+16))) (210+66*n+r*(28+n*(28+29*w+32*n))) ∧
      Cursor σ τ n ∧ StateOf B (V ∘ stream σ) (M ∘ stream σ) n r w K (fun _=>0) (fun _=>0) 1 ∧
      atReg B.env .labels n ∧ B.main .gram=H.main .gram ∧ Reserved H.main B.main ∧ Reserved H.aux B.aux := by
  have len : (front++repack front.length).length=front.length+12 := by rw [List.length_append,length]
  obtain ⟨τ,D,t,h,k,l,z,e,f⟩ := compact (C:=C) (I:=I) front (flagsAt++tail)
    (pc.down (by omega)) a tab sm sr
  have u := clearAt (C:=C) (I:=I) (σ:=τ) (H:=D) (front++repack front.length) tail
    (pc.down (by rw [len])) a.scratch
  rw [len] at u
  rw [show 210+66*n+r*(28+n*(28+29*w+32*n))=46+66*n+r*(28+n*(28+29*w+32*n))+164 by omega]
  simp only [rebuild,List.append_assoc] at t u ⊢
  refine ⟨τ,clear D,t.append u,h,clearStore k a.scratch,l,?_,reserved e 4,reserved f 4⟩
  change flags D.main 4 .gram=_
  rw [←z];rfl

theorem bound (n r w A g : Nat) (pos : 1≤g) (lim : n≤A*g) (lo : 1≤w) (wide : w*w≤4*g)
    (blk : r≤w) :
    210+66*n+r*(28+n*(28+29*w+32*n)) ≤ (238+210*A+32*A*A)*(g*g*w) := by
  have wle : w≤4*g := le_trans (Nat.le_mul_of_pos_left _ lo) wide
  have sq : g≤g*g := Nat.le_mul_of_pos_left _ pos
  have gj : g≤g*g*w := le_trans sq (Nat.le_mul_of_pos_right _ lo)
  have nn : n≤A*(g*g*w) := le_trans lim (Nat.mul_le_mul_left _ gj)
  have b : 28+29*w+32*n ≤ (144+32*A)*g := by rw [Nat.add_mul,Nat.mul_assoc];omega
  have c : n*(28+29*w+32*n) ≤ A*(144+32*A)*(g*g) :=
    le_trans (Nat.mul_le_mul lim b) (by apply Nat.le_of_eq;ring)
  have l : 28+n*(28+29*w+32*n) ≤ (28+A*(144+32*A))*(g*g) := by
    rw [Nat.add_mul];omega
  have e := Nat.mul_le_mul blk l
  calc
    _ ≤ 210*(g*g*w)+66*(A*(g*g*w))+w*((28+A*(144+32*A))*(g*g)) :=
      Nat.add_le_add (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ nn)) e
    _ = _ := by ring
#print axioms reset
end WordRAM.Native.Repack
