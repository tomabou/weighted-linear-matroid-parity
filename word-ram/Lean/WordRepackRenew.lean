import WordRepackActive
import WordRepackReset
namespace WordRAM.Native.Repack.Active
open Ordinary WordGram ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
open Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle
open PortController (span grand)
open WordOrbit.Packed (previous priorAxis)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {b m r w i j n a k f : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank}
  {S : Nat→Nat} {H D : File b} {V : Store} {M : Nat→Int} {K : Nat}
  {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}
  {u : Input F P} {sc : Scalars P} {A : Harvest F P} {routes : Nat→List Nat}

theorem beginAt (front tail : List Code) (pc : Small b (front.length+1))
    (p : TripleTable H V M m r w K) (fixed : Low32.Const H.env) (len : atReg H.env .terms n) :
    ∃D,Run C I (front++beginCode++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+2))) 2 ∧ StateAt S H D V M 0 n m r w K := by
  let A := save H .old 0
  let D := save A .seen 1
  have t0 := litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.old)
    (pc.down (show front.length+0≤front.length+1 by omega))
    (WordBootCell.embedded front beginCode tail 0 (by decide)) fits_zero
  have unit : Fits b 1 := fixed.space.down (by decide)
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.seen)
    pc (WordBootCell.embedded front beginCode tail 1 (by decide)) unit
  exact ⟨D,.more t0 (.one t1),
    ⟨p.br,p.bw,p.aux,p.main,p.norm,p.size⟩,⟨by simp,by simp⟩,⟨by simp,by simp⟩,
    Frame.id _,Frame.id _,⟨fixed.one,fixed.neg,fixed.space⟩,decode unit,len,decode fits_zero⟩

theorem endAt (front tail : List Code) (pc : Small b (front.length+2))
    (p : StateAt S H D V M (n+1) n m r w K) (sm : Small b m) (sr : Small b (2*r)) (two : Small b 2) :
    ∃B,Run C I (front++endCode++tail) (atPC σ D front.length)
      (.step (atPC σ B (front.length+3))) (5+totalCharge r (n+1) w) ∧
      TripleTable B (V ∘ S) (M ∘ S) (n+1) r w K ∧
      atReg B.env .labels (n+1) ∧ B.main .gram=H.main .gram ∧ Other H.main B.main ∧ Other H.aux B.aux := by
  let E := save D .labels (n+1)
  have ent (j : Nat) (hj : j<3) := WordBootCell.embedded front endCode tail j hj
  have ok (j : Nat) (hj : j<3) := pc.down (show front.length+j≤front.length+2 by omega)
  have t0 := compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.labels)
    (ok 0 (by decide)) (ent 0 (by decide)) (var_read p.index) p.index.fit
  have tab : TripleTable E V M m r w K :=
    ⟨p.old.br,p.old.bw,p.old.aux,p.old.main,p.old.norm,p.old.size⟩
  have q : atReg E.env .labels (n+1) := ownEnv D .labels p.index.fit
  obtain ⟨a,d,e,u,z,v⟩ := materialize tab p.main p.aux sm q sr p.seen two
  have t1 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=E) (l:=false) (c:=gatherMain)
    (ok 1 (by decide)) (ent 1 (by decide)) e
  have t2 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=E.save false a) (l:=true) (c:=gatherAux)
    pc (ent 2 (by decide)) u
  rw [show 5+totalCharge r (n+1) w=3+(charge false 1 (n+1) 1+1+
    (charge false r (n+1) w+charge true r (n+1) (n+1)+1)) by unfold totalCharge;omega]
  refine ⟨_,.more t0 (.more t1 (.one t2)),z,q,v.keep.trans p.src.keep,?_,?_⟩
  · intro i j sj nz
    change get a .label 0 i j=_
    have eq : a .label=D.main .label := v.main
    unfold get;rw [eq];exact p.src.rest _ _ sj nz
  intro i j sj nz
  change get d .label 0 i j=_
  have eq : d .label=D.aux .label := v.aux
  unfold get;rw [eq];exact p.sec.rest _ _ sj nz


def refresh (p : Nat) := beginCode++loop (p+2)++endCode++flagsAt
theorem slots (p : Nat) : (refresh p).length=15 := rfl

def fee (r k w : Nat) := 219+123*k+r*(28+k*(28+29*w+32*k))

theorem run (front tail : List Code) (pc : Small b (front.length+14))
    (a : Reads H.main S n m) (tab : TripleTable H V M m r w K) (sm : Small b m) (sr : Small b (2*r))
    (fixed : Low32.Const H.env) (lenN : atReg H.env .terms n) (room : Small b (n+1)) :
    ∃B q,Run C I (front++refresh front.length++tail) (atPC σ H front.length)
      (.step (atPC σ B (front.length+15))) q ∧ q ≤ fee r (n+1) w ∧
      Virtual.StateOf B (V ∘ S) (M ∘ S) (n+1) r w K (fun _=>0) (fun _=>0) 1 ∧
      atReg B.env .labels (n+1) ∧ B.main .gram=H.main .gram ∧
      Reserved H.main B.main ∧ Reserved H.aux B.aux := by
  let Q := loop (front.length+2)
  have len : (front++beginCode).length=front.length+2 := by rw [List.length_append];rfl
  have mid : (front++beginCode++Q).length=front.length+8 := by rw [List.length_append,len];rfl
  have last : (front++beginCode++Q++endCode).length=front.length+11 := by rw [List.length_append,mid];rfl
  obtain ⟨A,t0,pre⟩ := beginAt (C:=C) (I:=I) (σ:=σ) (S:=S)
    front (Q++endCode++flagsAt++tail) (pc.down (by omega)) tab fixed lenN
  obtain ⟨D,q,t1,bq,p⟩ := walk (C:=C) (I:=I) (σ:=σ) (front++beginCode) (endCode++flagsAt++tail)
    (pc.down (by omega)) a pre sm room (n+1) (Nat.zero_add _)
  obtain ⟨B,t2,k,l,z,e,d⟩ := endAt (C:=C) (I:=I) (σ:=σ) (front++beginCode++Q) (flagsAt++tail)
    (pc.down (by omega)) p sm sr (fixed.space.down (by decide))
  have t3 := clearAt (C:=C) (I:=I) (σ:=σ) (H:=B) (front++beginCode++Q++endCode) tail
    (pc.down (by omega)) (fixed.space.down (by decide))
  rw [len] at t1
  rw [mid] at t2
  rw [last] at t3
  simp only [refresh,Q,List.append_assoc] at t0 t1 t2 t3 ⊢
  refine ⟨clear B,_,t0.append (t1.append (t2.append t3)),?_,clearStore k (fixed.space.down (by decide)),
    l,?_,reserved e 4,reserved d 4⟩
  · have := price r (n+1) w;unfold bill at this;unfold fee;omega
  change Virtual.flags B.main 4 .gram=_
  rw [←z];rfl

theorem cost (k r w A g : Nat) (pos : 1≤g) (lim : k≤A*g) (lo : 1≤w) (wide : w*w≤4*g)
    (blk : r≤w) : fee r k w ≤ (247+267*A+32*A*A)*(g*g*w) := by
  have gj : g≤g*g*w := le_trans (Nat.le_mul_of_pos_left _ pos) (Nat.le_mul_of_pos_right _ lo)
  have nn : k≤A*(g*g*w) := le_trans lim (Nat.mul_le_mul_left _ gj)
  have h := Repack.bound k r w A g pos lim lo wide blk
  unfold fee
  rw [show (247+267*A+32*A*A)*(g*g*w)=(238+210*A+32*A*A)*(g*g*w)+
    9*(g*g*w)+57*(A*(g*g*w)) by ring]
  omega

#print axioms run
end WordRAM.Native.Repack.Active
