import WordBasisLaunch
/-! Entry, bound test and loopback for the boot Gram row sweep. -/
namespace WordRAM.Native.Birth
open Ordinary ParityCode WordGram
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save sameEnv ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
set_option maxHeartbeats 2000000
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f r w m i j n K s k p a : Nat}
  {H D B : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}
  {M : Nat→Int} {V : Store}

structure Track (H : File b) (n s i : Nat) : Prop where
  grand : atReg H.env .inner n
  shift : atReg H.env .outer s
  next : atReg H.env .hit (s+n+i : Nat)
  ix : atReg H.env .old (i+1 : Nat)
  blk : atReg H.env .blk 0
  dig : atReg H.env .dig 0

structure Live (H : File b) (n s i : Nat) : Prop extends Track H n s i where
  num : atReg H.env .terms n
  fixed : Low32.Const H.env

def start : List Code :=
  [.compute false .hit (.reg .labels),.compute false .inner (.reg .terms),.lit .old 1,
   .lit .blk 0,.lit .dig 0,.lit .labels 1]

theorem startAt (front tail : List Code) (pc : Small b (front.length+5))
    (tab : TripleTable H V M (s+n) r w K) (a : Basis.Plan H.env (s+n) r w)
    (sh : atReg H.env .outer s) (count : atReg H.env .terms n) (wide : Small b 66) :
    ∃D,Run C I (front++start++tail) (atPC σ H front.length) (.step (atPC σ D (front.length+6))) 10 ∧
      Live D n s 0 ∧ TripleTable D V M (s+n) r w K ∧ D.main=H.main := by
  let A := save H .hit (s+n : Nat)
  let B := save A .inner n
  let E := save B .old 1
  let U := save E .blk 0
  let W := save U .dig 0
  let D := save W .labels 1
  have ent (j : Nat) (hj : j<6) := WordBootCell.embedded front start tail j hj
  have ok (j : Nat) (hj : j<6) := pc.down (show front.length+j≤front.length+5 by omega)
  have t0 := compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.hit)
    (ok 0 (by decide)) (ent 0 (by decide)) (var_read a.labels) a.labels.fit
  have num : atReg A.env .terms n := (sameEnv H (by decide : Reg.terms ≠ .hit) _).trans count
  have t1 := compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.inner)
    (ok 1 (by decide)) (ent 1 (by decide)) (var_read num) num.fit
  have t2 := litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.old)
    (ok 2 (by decide)) (ent 2 (by decide)) a.one.fit
  have t3 := litAt (C:=C) (I:=I) (σ:=σ) (H:=E) (dst:=.blk)
    (ok 3 (by decide)) (ent 3 (by decide)) fits_zero
  have t4 := litAt (C:=C) (I:=I) (σ:=σ) (H:=U) (dst:=.dig)
    (ok 4 (by decide)) (ent 4 (by decide)) fits_zero
  have t5 := litAt (C:=C) (I:=I) (σ:=σ) (H:=W) (dst:=.labels)
    pc (ent 5 (by decide)) a.one.fit
  refine ⟨D,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.one t5))))),
    ⟨⟨?_,sh,?_,?_,?_,?_⟩,count,⟨?_,a.neg,wide⟩⟩,⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩,rfl⟩
  · exact decode num.fit
  · exact decode a.labels.fit
  · exact decode a.one.fit
  · exact decode fits_zero
  · exact decode fits_zero
  exact decode a.one.fit

def guard := Expr.add (.add (.reg .terms) (.reg .terms)) (.mul (.reg .scale) (.reg .old))

theorem branch (pc : Small b p) (entry : code.getD p (.ordinary .abort)=.branch guard (.reg .labels) j)
    (a : Live H n s i) (room : Small b (2*n+1)) (le : i≤2*n) :
    Tick C I code (atPC σ H p) (.step (atPC σ H (if i=2*n then j else p+1))) 12 := by
  let v : Int := n+n+ -1*((i+1:Nat):Int)
  have eval : Eval H.main H.env guard v 7 :=
    .add (.add (var_read a.num) (var_read a.num) (room.down (by omega)))
      (.mul (var_read a.fixed.neg) (var_read a.ix) (room.down (by omega))) (room.down (by omega))
  have t : Tick C I code (atPC σ H p) (chosen (go σ p) H v 1 j) 12 := by
    unfold Tick Native.fetch atPC
    change Do C I (go σ p) H (code.getD (idx b p).val _) _ _
    rw [idx_eq pc,entry]
    exact .branch eval (var_read a.fixed.one)
  have eq : chosen (go σ p) H v 1 j =
      .step (atPC σ H (if i=2*n then j else p+1)) := by
    have iff : v<0 ↔ i=2*n := by unfold v;omega
    unfold chosen atPC next go
    rw [idx_eq pc]
    by_cases q : i=2*n <;> simp [iff,q]
  rw [eq] at t
  exact t

def again (p : Nat) : List Code :=
  [.compute false .old (.add (.reg .old) (.reg .scale)),
   .compute false .hit (.add (.reg .hit) (.reg .scale)),
   .compute false .terms (.reg .inner),.lit .labels 1,.lit .scale (-1),.ordinary (.jump p)]

theorem returnAt (front tail : List Code) (p : Nat) (pc : Small b (front.length+5))
    (tab : TripleTable H V M m r w K) (a : Track H n s i)
    (one : atReg H.env .scale 1) (space : Small b 66)
    (room : Small b (s+n+i+1)) (next : Small b (i+1+1)) :
    ∃D,Run C I (front++again p++tail) (atPC σ H front.length) (.step (atPC σ D p)) 16 ∧
      Live D n s (i+1) ∧ TripleTable D V M m r w K ∧ D.main=H.main := by
  let A := save H .old (i+1+1 : Nat)
  let B := save A .hit (s+n+i+1 : Nat)
  let E := save B .terms n
  let U := save E .labels 1
  let D := save U .scale (-1)
  have ent (j : Nat) (hj : j<6) := WordBootCell.embedded front (again p) tail j hj
  have ok (j : Nat) (hj : j<6) := pc.down (show front.length+j≤front.length+5 by omega)
  have e0 : Eval H.main H.env (.add (.reg .old) (.reg .scale)) (i+1+1 : Nat) 3 := by
    rw [Int.natCast_add];exact .add (var_read a.ix) (var_read one) (next.down (by omega))
  have e1 : Eval A.main A.env (.add (.reg .hit) (.reg .scale)) (s+n+i+1 : Nat) 3 := by
    rw [Int.natCast_add];exact .add (var_read (show atReg A.env .hit (s+n+i:Nat) from a.next)) (var_read (show atReg A.env .scale 1 from one)) (room.down (by omega))
  have t0 := compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.old)
    (ok 0 (by decide)) (ent 0 (by decide)) e0 (nat_fits next)
  have t1 := compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.hit)
    (ok 1 (by decide)) (ent 1 (by decide)) e1 (nat_fits room)
  have t2 := compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.terms)
    (ok 2 (by decide)) (ent 2 (by decide)) (var_read a.grand) a.grand.fit
  have t3 := litAt (C:=C) (I:=I) (σ:=σ) (H:=E) (dst:=.labels)
    (ok 3 (by decide)) (ent 3 (by decide)) one.fit
  have neg : Fits b (-1) := one.fit
  have t4 := litAt (C:=C) (I:=I) (σ:=σ) (H:=U) (dst:=.scale)
    (ok 4 (by decide)) (ent 4 (by decide)) neg
  have t5 := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dest:=p) pc (ent 5 (by decide))
  refine ⟨D,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.one t5))))),
    ⟨⟨a.grand,a.shift,?_,?_,a.blk,a.dig⟩,?_,⟨?_,?_,space⟩⟩,
    ⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩,rfl⟩
  · exact decode (nat_fits room)
  · exact decode (nat_fits next)
  · exact decode a.grand.fit
  · exact decode one.fit
  exact decode neg

#print axioms returnAt
end WordRAM.Native.Birth
