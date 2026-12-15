import WordRepackStream
import WordGaugeConnect
/-! Generate both operand selectors from the actual compact chart's
previous-axis map and the old high-label directory on live axes. -/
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

def indirect := Expr.load .gram (lit 5) (.reg .old) .zero
def lookup := Expr.test (.reg .old) .zero (.load .gram (lit 13) indirect .zero)

structure Live (A : Harvest F P) (h : Mem b) (S : Nat→Nat) (m : Nat) : Prop where
  zero : 0<m
  row : ∀i∈A.front.desk.shelf.axes,get h .gram 13 (i+1) 0=S i
  bound : ∀i∈A.front.desk.shelf.axes,S i<m

def sources (A : Harvest F P) (u : Input F P) (S : Nat→Nat) : Nat→Nat
  | 0 => 0
  | i+1 => S (previous A u i)

structure Reads (h : Mem b) (S : Nat→Nat) (n m : Nat) : Prop where
  bounds : ∀i<n+1,S i<m
  exact : ∀i<n+1,∀ (g : Mem b) (ρ : Env b),
    g .gram=h .gram → Low32.Const ρ → atReg ρ .old i →
      ∃t,Eval g ρ lookup (S i) t ∧ t≤50

theorem readPrevious (fresh : A.Restart sc u routes) (dir : Live A h S m)
    (old : Low32.Ingest.previousAt A u h n) (size : n=span u+2*(reserve A.board).cs.length) :
    Reads h (sources A u S) n m := by
  have prior (i : Nat) (hi : i<n) := priorAxis fresh (i:=i) (by omega)
  constructor
  · intro i hi;cases i with
    | zero => exact dir.zero
    | succ i => exact dir.bound _ (prior _ (by omega))
  intro i hi g ρ keep fixed ix
  cases i with
  | zero => exact ⟨_,.yes (var_read ix) .zero,by decide⟩
  | succ i =>
    have x := old i (by omega)
    have y := dir.row _ (prior i (by omega))
    have point : Eval g ρ indirect (previous A u i+1:Nat) 14 := by
      have a : get g .gram 5 (i+1) 0=(previous A u i+1:Nat) := by unfold get;rw [keep];exact x
      rw [←a]
      exact .load (fixed.literal 5 (by decide)) (var_read ix) zero_read
    have a : get g .gram 13 (previous A u i+1) 0=S (previous A u i) := by unfold get;rw [keep];exact y
    rw [sources,←a]
    exact ⟨_,.no (var_read ix) (by omega)
      (.load (fixed.literal 13 (by decide)) point zero_read),by decide⟩

structure StateAt (S : Nat→Nat) (H D : File b) (V : Store) (M : Nat→Int)
    (i n m r w K : Nat) : Prop where
  old : TripleTable D V M m r w K
  main : Readout S D.main i m
  aux : Readout S D.aux i m
  src : Repack.Frame H.main D.main
  sec : Repack.Frame H.aux D.aux
  fixed : Low32.Const D.env
  seen : atReg D.env .seen 1
  number : atReg D.env .terms n
  index : atReg D.env .old i

def check := Expr.add (.reg .terms) (.mul (.reg .scale) (.reg .old))
def loop (p : Nat) : List Code :=
  [.branch check (.reg .labels) (p+6),.compute false .hit lookup,.execute false saveAt,
   .execute true saveAt,.compute false .old (.add (.reg .old) (.reg .labels)),.ordinary (.jump p)]

theorem guard (front tail : List Code) (pc : Small b (front.length+5))
    (p : StateAt S H D V M i n m r w K) (le : i≤n+1) (room : Small b (n+1)) :
    Tick C I (front++loop front.length++tail) (atPC σ D front.length)
      (.step (atPC σ D (if n<i then front.length+6 else front.length+1))) 10 := by
  let v : Int := n+ -1*(i:Int)
  have val : Eval D.main D.env check v 5 := .add (var_read p.number)
    (.mul (var_read p.fixed.neg) (var_read p.index) (room.down (by omega))) (room.down (by omega))
  have t : Tick C I (front++loop front.length++tail) (atPC σ D front.length)
      (chosen (go σ front.length) D v 1 (front.length+6)) 10 := by
    have q := pc.down (show front.length≤front.length+5 by omega)
    unfold Tick Native.fetch atPC
    change Do C I (go σ front.length) D ((front++loop front.length++tail).getD (idx b front.length).val _) _ _
    have e := WordBootCell.embedded front (loop front.length) tail 0 (show 0<6 by decide)
    rw [Nat.add_zero] at e
    rw [idx_eq q,e]
    exact .branch val (var_read p.fixed.one)
  have eq : chosen (go σ front.length) D v 1 (front.length+6)=
      .step (atPC σ D (if n<i then front.length+6 else front.length+1)) := by
    have truth : v<0 ↔ n<i := by unfold v;omega
    unfold chosen atPC next go
    rw [idx_eq (pc.down (show front.length≤front.length+5 by omega))]
    by_cases e : n<i <;>simp [truth,e]
  rw [eq] at t;exact t

theorem lap (front tail : List Code) (pc : Small b (front.length+5))
    (a : Reads H.main S n m) (p : StateAt S H D V M i n m r w K)
    (lt : i<n+1) (small : Small b m) (room : Small b (n+1)) :
    ∃E q,Run C I (front++loop front.length++tail) (atPC σ D front.length)
      (.step (atPC σ E front.length)) q ∧ q≤80 ∧ StateAt S H E V M (i+1) n m r w K := by
  let j := S i
  let A := save D .hit j
  let B := A.save false (put A.main .label 0 i 0 j)
  let G := B.save true (put B.aux .label 0 i 0 j)
  let E := save G .old (i+1:Nat)
  have ent (k : Nat) (hk : k<6) := WordBootCell.embedded front (loop front.length) tail k hk
  have ok (k : Nat) (hk : k<6) := pc.down (show front.length+k≤front.length+5 by omega)
  have t0 := guard (C:=C) (I:=I) (σ:=σ) front tail pc p (by omega) room
  rw [ite_eq_right (show ¬n<i by omega)] at t0
  obtain ⟨time,ev,bound⟩ := a.exact i lt D.main D.env p.src.keep p.fixed p.index
  have sj : Small b j := small.down (Nat.le_of_lt (a.bounds i lt))
  have t1 := compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.hit)
    (ok 1 (by decide)) (ent 1 (by decide)) ev (nat_fits sj)
  have si : Small b (i+1) := room.down (by omega)
  have addr : atReg A.env .old i := p.index
  have key : atReg A.env .hit j := ownEnv D .hit (nat_fits sj)
  have e (h : Mem b) : Exec h A.env saveAt (put h .label 0 i 0 j) 5 :=
    .store zero_read (var_read addr) zero_read (var_read key)
  have t2 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=A) (l:=false) (c:=saveAt)
    (ok 2 (by decide)) (ent 2 (by decide)) (e A.main)
  have t3 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=true) (c:=saveAt)
    (ok 3 (by decide)) (ent 3 (by decide)) (e B.aux)
  have inc : Eval G.main G.env (.add (.reg .old) (.reg .labels)) (i+1:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read addr) (var_read (show atReg A.env .labels 1 from p.fixed.one)) (si.down (by omega))
  have t4 := compAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=.old)
    (ok 4 (by decide)) (ent 4 (by decide)) inc (nat_fits si)
  have t5 := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=E) (dest:=front.length)
    pc (ent 5 (by decide))
  exact ⟨E,_,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.one t5))))),by omega,
    ⟨p.old.br,p.old.bw,⟨fun a b c d e f=>p.old.aux.digits a b c d e f,
      fun a b c d e f=>p.old.aux.matrix a b c d e f⟩,fun i h=>p.old.main i h,p.old.norm,p.old.size⟩,
    p.main.insert p.index.small small (a.bounds _ lt),p.aux.insert p.index.small small (a.bounds _ lt),
    p.src.insert i j,p.sec.insert i j,⟨p.fixed.one,p.fixed.neg,p.fixed.space⟩,p.seen,p.number,ownEnv G .old (nat_fits si)⟩

theorem walk (front tail : List Code) (pc : Small b (front.length+5))
    (a : Reads H.main S n m) (p : StateAt S H D V M i n m r w K)
    (small : Small b m) (room : Small b (n+1)) (left : Nat) (eq : i+left=n+1) :
    ∃E q,Run C I (front++loop front.length++tail) (atPC σ D front.length)
      (.step (atPC σ E (front.length+6))) q ∧ q≤80*left+10 ∧
      StateAt S H E V M (n+1) n m r w K := by
  induction left generalizing i D with
  | zero =>
    have t := guard (C:=C) (I:=I) (σ:=σ) front tail pc p (by omega) room
    rw [ite_eq_left (show n<i by omega)] at t
    exact ⟨D,10,.one t,by omega,by rw [←eq];exact p⟩
  | succ left ih =>
    obtain ⟨E,q,t,k,g⟩ := lap (C:=C) (I:=I) (σ:=σ) front tail pc a p (by omega) small room
    obtain ⟨J,z,v,le,d⟩ := ih g (by omega)
    exact ⟨J,_,t.append v,by rw [Nat.mul_succ];omega,d⟩

#print axioms walk
end WordRAM.Native.Repack.Active
