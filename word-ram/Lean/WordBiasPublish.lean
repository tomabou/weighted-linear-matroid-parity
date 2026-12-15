import WordBiasRule
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
variable {K n d : Nat} {X Y : ParityPrice.Lex P} {α β : Nat→Int}
    {z t : Int} {v : Coord→Int} {D : File b}

open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
variable {es : List (Expr × Expr)} {ys : Terms Nat} {i' a' : Nat}

def stamp (d : Nat) : Cmd := .store .gram (lit 13) (.reg .old) (lit d) (.reg .hit)
def post (d : Nat) : List Code :=
  [.lit .labels 1,.lit .scale (-1),.execute false (stamp d),
    .compute false .hit (.add (.reg .hit) (.reg .labels))]

structure ActiveAt (H : File b) (i m : Nat) : Prop where
  src : atReg H.env .old (i+1:Nat)
  dst : atReg H.env .hit m
  blk : atReg H.env .blk 0
  dig : atReg H.env .dig 0

structure Published (H : File b) (i m : Nat) : Prop extends ActiveAt H i m where
  fixed : Low32.Const H.env

theorem publish (front tail : List Code) (pc : Small b (front.length+3))
    (tab : TripleTable H V M (m+1) r w K) (index : d≤2)
    (a : ActiveAt H i m) (size : Small b 66) (room : Small b (m+1)) :
    ∃D,Run C I (front++post d++tail) (atPC σ H front.length) (.step (atPC σ D (front.length+4))) (39+2*d) ∧
      TripleTable D V M (m+1) r w K ∧ Published D i (m+1) ∧
      D.main .gram = (put H.main .gram 13 (i+1) d m) .gram := by
  let A := save H .labels 1
  let B := save A .scale (-1)
  let U := B.save false (put H.main .gram 13 (i+1) d m)
  let D := save U .hit (m+1:Nat)
  have ent (j : Nat) (hj : j<4) := WordBootCell.embedded front (post d) tail j hj
  have ok (j : Nat) (hj : j<4) := pc.down (show front.length+j≤front.length+3 by omega)
  have f1 : Fits b 1 := size.down (by decide)
  have f2 : Fits b (-1) := size.down (by decide)
  have t0 := litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels)
    (ok 0 (by decide)) (ent 0 (by decide)) f1
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale)
    (ok 1 (by decide)) (ent 1 (by decide)) f2
  have cin : Low32.Const B.env := ⟨decode f1,decode f2,size⟩
  have emit : Exec B.main B.env (stamp d) U.main (31+2*d) := by
    rw [show 31+2*d=27+1+(1+2*d)+1+1 by omega]
    have digit : Eval B.main B.env (lit d) d (1+2*d) := by
      simpa only [Int.natAbs_natCast] using cin.literal (h:=B.main) d (by omega)
    exact .store (cin.literal 13 (by decide)) (var_read (show atReg B.env .old (i+1:Nat) from a.src))
      digit (var_read (show atReg B.env .hit m from a.dst))
  have t2 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=false) (c:=stamp d)
    (ok 2 (by decide)) (ent 2 (by decide)) emit
  have inc : Eval U.main U.env (.add (.reg .hit) (.reg .labels)) (m+1:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read (show atReg B.env .hit m from a.dst)) (var_read cin.one) (room.down (by omega))
  have t3 := compAt (C:=C) (I:=I) (σ:=σ) (H:=U) (r:=.hit)
    pc (ent 3 (by decide)) inc (nat_fits room)
  rw [show 39+2*d=1+(1+(31+2*d+1+5)) by omega]
  refine ⟨D,.more t0 (.more t1 (.more t2 (.one t3))),
    ⟨tab.br,tab.bw,tab.aux,?_,tab.norm,tab.size⟩,
    ⟨⟨a.src,ownEnv U .hit (nat_fits room),a.blk,a.dig⟩,⟨cin.one,cin.neg,size⟩⟩,
    rfl⟩
  intro j hj;unfold get;rw [show D.main .digit=H.main .digit by funext u v w; change (put H.main .gram 13 (i+1) d m) .digit u v w=_;simp [put]];exact tab.main _ hj


def edit (d' : Nat) (es : List (Expr × Expr)) (z t : Int) := Dynamic.text es z t++post d'

theorem mutate {q' : Int} {d' : Nat} (front tail : List Code) (pc : Small b (front.length+4*es.length+10))
    (tab : TripleTable H V M m r w K) (index : d'≤2)
    (p : Published H i m) (rule : Rule V M m K a' ys z t q' v)
    (room : RoomFor b ys.length a' K w z t) (small : Small b (m+1)) (lim : ys.length≤7)
    (feed : Dynamic.Feed H es ys) :
    ∃D q,Run C I (front++edit d' es z t++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+4*es.length+11))) q ∧ q≤2144+Dynamic.fee r w m ys.length ∧
      TripleTable D (putAt V m v) (putAt M m q') (m+1) r w K ∧ Published D i (m+1) ∧
      D.main .gram=(put H.main .gram 13 (i+1) d' m) .gram := by
  obtain ⟨A,q,t0,le,tab',eq,_,env⟩ := Dynamic.update (C:=C) (I:=I) (σ:=σ) front (post d'++tail)
    (pc.down (by omega)) tab rule room p.dst p.blk p.dig p.fixed lim feed
  have pos : ActiveAt A i m :=
    ⟨(env .old (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.src,
    (env .hit (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.dst,
    (env .blk (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.blk,
    (env .dig (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.dig⟩
  have len : (Dynamic.text es z t).length=4*es.length+7 := by
    unfold Dynamic.text;rw [List.length_append,Dynamic.len]
    have : (Dynamic.call es.length z t).length=6 := rfl
    omega
  obtain ⟨D,t1,b,e,h⟩ := publish (C:=C) (I:=I) (σ:=σ) (front++Dynamic.text es z t) tail
    (pc.down (by rw [List.length_append,len];omega)) tab' index pos p.fixed.space small
  rw [List.length_append] at t1
  simp only [edit,List.append_assoc] at t0 t1 ⊢
  rw [show front.length+4*es.length+11=front.length+(Dynamic.text es z t).length+4 by omega]
  refine ⟨D,_,t0.append t1,by omega,b,e,?_⟩
  rw [h]
  funext s t j;simp [put,eq]

#print axioms mutate
end Bias
end WordRAM.Native
