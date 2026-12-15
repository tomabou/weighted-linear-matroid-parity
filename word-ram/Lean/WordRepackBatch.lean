import WordRepackEdit
namespace WordRAM.Native.Repack.Active.Batch
open Ordinary WordGram ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
open Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Low32.Ingest (plane Grid)
open WordRelative.Source (Good boot seed)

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


variable {s : Nat} {T : TensorBlocks.Table} {L : Nat→Int} {xs : List Nat} {X : ParityPrice.Lex P}


open Stitch (putAt)
open Linear (Rule RoomFor)
variable {es : List (Expr × Expr)} {ys : Terms Nat} {z x d : Int} {v : Coord→Int}


def Kept (old h : Mem b) :=
  ∀p, Small b p → p≠13 → ∀j k,get h .gram p j k=get old .gram p j k

abbrev StateRel := Store → (Nat→Int) → Nat → Prop

structure Plan (old : Mem b) (es : List (Expr × Expr)) (R : StateRel) (m n w K : Nat) : Prop where
  len : es.length=2
  bound : get old .gram 14 0 0=n
  size : Small b (m+n+1)
  room : RoomFor b 2 1 K w 1 1
  valid : ∀i<n,∀(V : Store) (M : Nat→Int), R V M i →
    ∀D: File b, Kept old D.main → Published D i (m+i) →
    ∃ys z v, Dynamic.Feed D es ys ∧ Rule V M (m+i) K 1 ys 1 1 z v ∧
      R (putAt V (m+i) v) (putAt M (m+i) z) (i+1)

structure At (old : Mem b) (D : File b) (R : StateRel) (m i r w K : Nat) : Prop where
  rows : ∃V M, TripleTable D V M (m+i) r w K ∧ R V M i
  reg : Published D i (m+i)
  dir : Directory D.main (fun j=>m+j) (List.range i) (m+i)
  frame : Kept old D.main

def test := Expr.add (.load .gram (lit 14) .zero .zero) (.mul (.reg .scale) (.reg .old))
def gate (p : Nat) : List Code := [.branch test (.reg .labels) (p+22)]
def again (p : Nat) : List Code :=
  [.compute false .old (.add (.reg .old) (.reg .labels)),.ordinary (.jump p)]
def block (es : List (Expr×Expr)) (p : Nat) := gate p++edit es 1 1++again p
theorem editLen (h : es.length=2) : (edit es 1 1).length=19 := by
  unfold edit Dynamic.text
  rw [List.length_append,List.length_append,Dynamic.len,h];rfl
theorem length (h : es.length=2) (p : Nat) : (block es p).length=22 := by
  unfold block; rw [List.length_append,List.length_append,editLen h];rfl

variable {R : StateRel}

theorem guard (front tail : List Code) (pc : Small b front.length)
    (g : Plan h es R m n w K) (p : At h D R m i r w K) (le : i≤n) :
    Tick C I (front++gate front.length++tail) (atPC σ D front.length)
      (.step (atPC σ D (if i=n then front.length+22 else front.length+1))) 41 := by
  let v : Int := n+ -1*((i+1:Nat):Int)
  have fixed := p.reg.fixed
  have val0 : Eval D.main D.env (.load .gram (lit 14) .zero .zero) n 32 := by
    rw [←g.bound,←p.frame 14 (fixed.space.down (by decide)) (by decide)]
    exact .load (fixed.literal _ (by decide)) zero_read zero_read
  have val : Eval D.main D.env test v 36 := .add val0
    (.mul (var_read fixed.neg) (var_read p.reg.src) (g.size.down (by omega))) (g.size.down (by omega))
  have t : Tick C I (front++gate front.length++tail) (atPC σ D front.length)
      (chosen (go σ front.length) D v 1 (front.length+22)) 41 := by
    unfold Tick Native.fetch atPC
    change Do C I (go σ front.length) D ((front++gate front.length++tail).getD (idx b front.length).val _) _ _
    have e := WordBootCell.embedded front (gate front.length) tail 0 (show 0<1 by decide)
    rw [Nat.add_zero] at e
    rw [idx_eq pc,e]
    exact .branch val (var_read fixed.one)
  have eq : chosen (go σ front.length) D v 1 (front.length+22)=
      .step (atPC σ D (if i=n then front.length+22 else front.length+1)) := by
    have truth : v<0 ↔ i=n := by unfold v;omega
    unfold chosen atPC next go
    rw [idx_eq pc]
    by_cases e : i=n <;>simp [truth,e]
  rw [eq] at t;exact t

theorem againAt (front tail : List Code) (pc : Small b (front.length+1)) (dest : Nat)
    (p : Published D i (m+(i+1))) (safe : Small b (i+1+1)) :
    let E := save D .old (i+1+1:Nat)
    Run C I (front++again dest++tail) (atPC σ D front.length)
      (.step (atPC σ E dest)) 6 ∧ Published E (i+1) (m+(i+1)) := by
  have inc : Eval D.main D.env (.add (.reg .old) (.reg .labels)) (i+1+1:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read p.src) (var_read p.fixed.one) (safe.down (by omega))
  have t0 := compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.old)
    (pc.down (show front.length+0≤front.length+1 by omega)) (WordBootCell.embedded front (again dest)
      tail 0 (show 0<2 by decide)) inc (nat_fits safe)
  have t1 := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=save D .old (i+1+1:Nat)) (dest:=dest)
    pc (WordBootCell.embedded front (again dest) tail 1 (show 1<2 by decide))
  exact ⟨.more t0 (.one t1),⟨ownEnv D .old (nat_fits safe),p.dst,p.blk,p.dig⟩,
    p.fixed.one,p.fixed.neg,p.fixed.space⟩

def rate (r w l : Nat) := 2187+Dynamic.fee r w l 2
theorem rateMono (le : i≤n) : rate r w i ≤ rate r w n := by
  unfold rate Dynamic.fee insertCost layerCost offFee
  have := Nat.mul_le_mul_right
    ((1+1+1+entryFee 2+1)+(1+1+1+entryFee 2+1)+3) le
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _) _

theorem step (front tail : List Code) (pc : Small b (front.length+21))
    (g : Plan h es R m n w K) (p : At h D R m i r w K) (lt : i<n) :
    ∃E q,Run C I (front++block es front.length++tail) (atPC σ D front.length)
      (.step (atPC σ E front.length)) q ∧ q≤rate r w (m+n) ∧ At h E R m (i+1) r w K := by
  have t0 := guard (C:=C) (I:=I) (σ:=σ) front (edit es 1 1++again front.length++tail)
    (pc.down (by omega)) g p (by omega)
  rw [ite_eq_right (Nat.ne_of_lt lt)] at t0
  have l1 : (front++gate front.length).length=front.length+1 := by rw [List.length_append];rfl
  have l2 : (front++gate front.length++edit es 1 1).length=front.length+20 := by
    rw [List.length_append,l1,editLen g.len]
  obtain ⟨V,M,tab,inv⟩:=p.rows
  obtain ⟨ys,z,v,fd,rule,new⟩:=g.valid _ lt V M inv D p.frame p.reg
  have len : ys.length=2:=fd.len.symm.trans g.len
  obtain ⟨A,q,t1,fee,tab',reg,dir,fm⟩:=mutate (C:=C) (I:=I) (σ:=σ)
    (front++gate front.length) (again front.length++tail) (pc.down (by rw [l1,g.len];omega))
    tab p.dir p.reg rule (by rw [len];exact g.room) (g.size.down (by omega)) (by omega) fd
  obtain ⟨t2,pos⟩ := againAt (C:=C) (I:=I) (σ:=σ) (i:=i) (m:=m)
    (front++gate front.length++edit es 1 1) tail (pc.down (by rw [l2])) front.length reg (g.size.down (by omega))
  rw [l1,g.len] at t1
  rw [l2] at t2
  simp only [block,List.append_assoc] at t0 t1 t2 ⊢
  refine ⟨save A .old (i+1+1:Nat),_,.more t0 (t1.append t2),?_,⟨_,_,⟨tab'.br,tab'.bw,tab'.aux,tab'.main,tab'.norm,tab'.size⟩,
    new⟩,pos,?_,?_⟩
  · apply Nat.le_trans _ (rateMono (i:=m+i) (by omega))
    rw [len] at fee;unfold rate;omega
  · have sub : List.range (i+1) ⊆ i::List.range i := by
      intro j mj;rw [List.mem_range] at mj;rw [List.mem_cons,List.mem_range];omega
    have read := dir.trim sub
    have e : putAt (fun j=>m+j) i (m+i)=fun j=>m+j := by funext j;simp only [putAt];split <;> grind
    rw [e] at read;exact read
  intro a sa ne j k
  exact (fm a sa ne j k).trans (p.frame _ sa ne _ _)

theorem finish (front tail : List Code) (pc : Small b (front.length+21))
    (g : Plan h es R m n w K) (p : At h D R m i r w K) (l : Nat) (eq : i+l=n) :
    ∃E q,Run C I (front++block es front.length++tail) (atPC σ D front.length)
      (.step (atPC σ E (front.length+22))) q ∧ q≤l*rate r w (m+n)+41 ∧ At h E R m n r w K := by
  induction l generalizing i D with
  | zero =>
    have t := guard (C:=C) (I:=I) (σ:=σ) front (edit es 1 1++again front.length++tail)
      (pc.down (by omega)) g p (by omega)
    rw [ite_eq_left (show i=n by omega)] at t
    simp only [block,List.append_assoc] at t ⊢
    exact ⟨_,_,.one t,by omega,by rw [←eq];exact p⟩
  | succ l ih =>
    obtain ⟨A,u,step,k,p'⟩ := step (C:=C) (I:=I) (σ:=σ) front tail pc g p (by omega)
    obtain ⟨B,v,more,k',last⟩ := ih p' (by omega)
    exact ⟨_,_,step.append more,by rw [Nat.succ_mul];omega,last⟩

#print axioms finish
end WordRAM.Native.Repack.Active.Batch
