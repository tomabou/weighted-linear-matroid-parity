import WordLinearFeed
import WordBasisLaunch
import WordLinearRow
namespace WordRAM.Native.Dynamic
open Ordinary ParityCode WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save sameEnv ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open Launch (executeAt)
open Linear (RoomFor Rule issue primFee raised)
open Stitch (putAt storeMain)
set_option maxHeartbeats 2000000
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f r w m i j n K s k p a : Nat}
  {H D B : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}
  {M : Nat→Int} {V : Store} {v : Coord→Int} {z x y : Int} {xs : Terms Nat}

def call (n : Nat) (x y : Int) : List Code :=
  [.compute false .labels (.reg .hit),.lit .terms n,.lit .scale x,
   .execute false storeMain,.lit .scale y,.execute true register]

structure Frame (H D : File b) (y : Int) : Prop where
  keep : D.main .gram=H.main .gram
  last : atReg D.env .scale y
  through : ∀q,q≠.labels → q≠.terms → q≠.scale → (D.env q).val=(H.env q).val

def fee (r w m n : Nat) := 8+primFee n+insertCost r w m n

theorem applyAt (front tail : List Code) (pc : Small b (front.length+5))
    (tab : TripleTable H V M m r w K) (rule : Rule V M m K a xs x y z v)
    (room : RoomFor b xs.length a K w x y) (dst : atReg H.env .hit m)
    (bl : atReg H.env .blk 0) (dg : atReg H.env .dig 0)
    (pm : Packed H.main m a xs) (pa : Packed H.aux m a xs) :
    ∃D, Run C I (front++call xs.length x y++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+6))) (fee r w m xs.length) ∧
      TripleTable D (putAt V m v) (putAt M m z) (m+1) r w K ∧ Frame H D y := by
  let A := save H .labels m
  let B := save A .terms xs.length
  let E := save B .scale x
  have ent (j : Nat) (hj : j<6) := WordBootCell.embedded front (call xs.length x y) tail j hj
  have ok (j : Nat) (hj : j<6) := pc.down (show front.length+j≤front.length+5 by omega)
  have t0 := compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.labels)
    (ok 0 (by decide)) (ent 0 (by decide)) (var_read dst) dst.fit
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.terms)
    (ok 1 (by decide)) (ent 1 (by decide)) (nat_fits room.terms)
  have t2 := litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.scale)
    (ok 2 (by decide)) (ent 2 (by decide)) room.scalar
  have env (q : Reg) (a : q≠.labels) (b : q≠.terms) (c : q≠.scale) :
      (E.env q).val=(H.env q).val := (sameEnv B c _).trans
    ((sameEnv A b _).trans (sameEnv H a _))
  have data : TripleTable E V M m r w K := ⟨(env .blocks (by decide) (by decide) (by decide)).trans tab.br,
    (env .width (by decide) (by decide) (by decide)).trans tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩
  have sm : atReg E.env .labels m := (sameEnv B (by decide : Reg.labels ≠ .scale) _).trans
    ((sameEnv A (by decide : Reg.labels ≠ .terms) _).trans (ownEnv H .labels dst.fit))
  have len : atReg E.env .terms xs.length := (sameEnv B (by decide : Reg.terms ≠ .scale) _).trans
    (ownEnv A .terms (nat_fits room.terms))
  obtain ⟨g,main,aux,table⟩ := issue data rule room sm (ownEnv B .scale room.scalar)
    ⟨len,data.br,data.bw⟩ ((env .blk (by decide) (by decide) (by decide)).trans bl)
    ((env .dig (by decide) (by decide) (by decide)).trans dg) pm pa
  let U := E.save false (put E.main .digit 0 m 0 z)
  let W := save U .scale y
  let D := W.save true g
  have t3 := executeAt (C:=C) (I:=I) (σ:=σ) (H:=E) (c:=storeMain) (l:=false)
    (ok 3 (by decide)) (ent 3 (by decide)) main
  have t4 := litAt (C:=C) (I:=I) (σ:=σ) (H:=U) (dst:=.scale)
    (ok 4 (by decide)) (ent 4 (by decide)) room.divisor
  have t5 := executeAt (C:=C) (I:=I) (σ:=σ) (H:=W) (c:=register) (l:=true)
    pc (ent 5 (by decide)) aux
  rw [show fee r w m xs.length=3+(1+(1+(primFee xs.length+1+
    (1+(insertCost r w m xs.length+1))))) by unfold fee;omega]
  exact ⟨D,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.one t5))))),table,
    ⟨rfl,ownEnv U .scale room.divisor,fun q a b c=>(sameEnv U c _).trans (env q a b c)⟩⟩


def text (es : List (Expr × Expr)) (x y : Int) :=
  generate es ++ call es.length x y

theorem update (front tail : List Code) {es : List (Expr × Expr)} (pc : Small b (front.length+4*es.length+6))
    (tab : TripleTable H V M m r w K) (rule : Rule V M m K a xs x y z v)
    (room : RoomFor b xs.length a K w x y) (dst : atReg H.env .hit m)
    (bl : atReg H.env .blk 0) (dg : atReg H.env .dig 0)
    (const : Low32.Const H.env) (lim : xs.length≤7) (feed : Feed H es xs) :
    ∃D q,Run C I (front++text es x y++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+(text es x y).length))) q ∧
      q≤2101+fee r w m xs.length ∧
      TripleTable D (putAt V m v) (putAt M m z) (m+1) r w K ∧
      D.main .gram=H.main .gram ∧ atReg D.env .scale y ∧
      ∀j,j≠.labels → j≠.terms → j≠.scale → j≠.ti → j≠.tj → (D.env j).val=(H.env j).val := by
  have sz := feed.len
  obtain ⟨A,q,t,bound,a,pm,pa⟩ := pack (C:=C) (I:=I) (σ:=σ) front (call es.length x y++tail)
    (pc.down (by omega)) const dst.small room.coef lim feed rule.legal
  obtain ⟨D,d,u,g⟩ := applyAt (C:=C) (I:=I) (σ:=σ) (front++generate es) tail
    (pc.down (by rw [List.length_append,len];omega)) (a.table tab) rule room
    ((a.env .hit (by decide) (by decide)).trans dst)
    ((a.env .blk (by decide) (by decide)).trans bl) ((a.env .dig (by decide) (by decide)).trans dg)
    pm pa
  rw [List.length_append,←sz] at d
  unfold text
  rw [List.length_append,←Nat.add_assoc]
  simp only [List.append_assoc] at t d ⊢
  refine ⟨D,_,t.append d,?_,u,g.keep.trans a.tape,g.last,
    fun j e f k l h=>(g.through j e f k).trans (a.env j l h)⟩
  rw [sz]
  omega
#print axioms update

end WordRAM.Native.Dynamic
