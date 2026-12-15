import WordRollCommit
namespace WordRoll.Buckets
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordRelative (Tagged joined)
open WordRAM.Native (Enabled)
open WordRAM.Native.Low32.Salary.Carry (index face inside renewal shiftedP)
open WordOrbit.Packed (priorAxis)
open WordSize (mainAxis maxPrice)
variable {ls : List Nat} {f g : Nat→Int} {X Y : ParityPrice.Lex P} {L : Nat→Nat→Int} {W : Nat}

open WordGram WordRAM
open WordRAM.Native.Stitch (putAt)
open WordRAM.Native.Linear (Rule)
open WordRAM.Native.Consult.Roster (Slot)
open WordRAM.Native.Repack.Active (sources)
variable {V : Store} {M : Nat→Int} {m a b K : Nat} {dec : Coord→Option Nat}
  {A B : List Nat} {D : Nat→Nat} {v : Coord→Int} {z : Int}


open WordRAM.Native.Low32.Salary.Carry (ptr remaining Controls marker turnSign polarity mem mask)
open WordRAM.Native.Dynamic (Feed Same)
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
variable {J E : Native.File b} {h : Mem b}


open WordRAM.Native.Low32.Ingest (inc)
open WordRAM.Native.Low32.Salary.Carry (remaining Controls marker polarity mem)
variable {t l : Nat} {U : List Nat}
variable {S : WordTree.Masks} {ρ : Env b} {axis cnt : Expr} {p q : Nat}


open WordRAM.Native (Code TripleTable Run Tick)
open WordRAM.Native.Dynamic (Exact)
open WordRAM.Native.Linear (RoomFor)

open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {r width f₀ s N : Nat} {σ : Ordinary.State b f₀} {C : Ordinary.Codec F f₀} {I : Native.InputROM b f₀} {rev : Bool}
  {ys : Terms Nat} {es : List (Expr×Expr)} {G Y₀ : Native.File b}

def choice (rev : Bool) : Expr := if rev then parent else source
def lookup (rev : Bool) : List Code := [.compute false .seen (choice rev)]
def body (rev : Bool) (dest : Nat) := lookup rev++Native.Dynamic.text (operands rev) 1 1++loopBack rev dest

theorem bodyLen (rev : Bool) (dest : Nat) : (body rev dest).length=26:=by
  unfold body Native.Dynamic.text
  rw [List.length_append,List.length_append,List.length_append,Native.Dynamic.len];rfl

theorem visit (front tail : List Code) (pc : Small b (front.length+25)) (dest : Nat)
    (tab : TripleTable J V M m r width K)
    (reg : ReadyAt J m i n N) (list : Present J.main D N)
    (step : Walks rev i j) (sm : Small b (m+1)) (sj : Small b j)
    (see : Eval J.main J.env (choice rev) q t)
    (feed : Feed (save J .seen q) (operands rev) ys)
    (rule : Rule V M m K 1 ys 1 1 z v) (room : RoomFor b 3 1 K width 1 1) :
    ∃E a,Run C I (front++body rev dest++tail) (atPC σ J front.length) (.step (atPC σ E dest)) a ∧
      a≤2150+t+Native.Dynamic.fee r width m 3 ∧
      TripleTable E (putAt V m v) (putAt M m z) (m+1) r width K ∧ ReadyAt E (m+1) j n N ∧
      Present E.main (putAt D q m) N ∧ Preserves J.main E.main := by
  let A:=save J .seen q
  let B:=Native.Dynamic.text (operands rev) 1 1
  have s : TripleTable A V M m r width K:=⟨tab.br,tab.bw,tab.aux,tab.main,tab.norm,tab.size⟩
  have t0:=compAt (C:=C) (I:=I) (σ:=σ) (H:=J) (r:=.seen)
    (pc.down (show front.length+0≤front.length+25 by omega))
    (WordBootCell.embedded front (lookup rev) (B++loopBack rev dest++tail) 0 (show 0<1 by decide)) see see.fits
  have l1 : (front++lookup rev).length=front.length+1:=by rw [List.length_append];rfl
  have l2 : B.length=19:=by unfold B Native.Dynamic.text;rw [List.length_append,Native.Dynamic.len];rfl
  have l3 : (operands rev).length=3:=rfl
  have ly : ys.length=3:=feed.len.symm.trans l3
  obtain ⟨P,y,t1,fee,tab',eq,_,env⟩:=Native.Dynamic.update (C:=C) (I:=I) (σ:=σ)
    (front++lookup rev) (loopBack rev dest++tail) (pc.down (by rw [l1,l3];omega)) s rule
    (by rw [ly];exact room) reg.dst reg.blk reg.dig ⟨reg.const.one,reg.const.neg,reg.const.space⟩
    (by omega) feed
  have v0 : Core P m i n N :=
    ⟨(env .old (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.src,
    (env .hit (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.dst,
    (env .blk (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.blk,
    (env .dig (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.dig,
    (env .inner (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.count,
    (env .outer (by decide) (by decide) (by decide) (by decide) (by decide)).trans reg.top⟩
  have head : atReg P.env .seen q :=
    (env .seen (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ownEnv J .seen see.fits)
  have rows : Present P.main D N:=by intro l ml;unfold WordRAM.get;rw [eq];exact list l ml
  obtain ⟨E,t2,tb,rg,live,f⟩:=post (C:=C) (I:=I) (σ:=σ) (front++lookup rev++B) tail
    (pc.down (by rw [List.length_append,l1,l2])) dest tab' v0 head rows reg.const.space step sm sj
  rw [l1] at t1
  rw [List.length_append,l1] at t2
  simp only [body,B,List.append_assoc] at t0 t1 t2 ⊢
  refine ⟨E,_,.more t0 (t1.append t2),?_,tb,rg,live,?_⟩
  · rw [ly] at fee;omega
  intro a sa x y ne sy
  rw [f a sa x y ne sy];unfold WordRAM.get;rw [eq];rfl

#print axioms visit
end WordRoll.Buckets
