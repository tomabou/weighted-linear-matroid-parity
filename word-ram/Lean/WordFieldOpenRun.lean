import WordFieldOpening
import WordFieldBank
import WordFieldSession
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

open ForestLine.Executable
open WordField (Model live)
open WordField.Gate (blockCmd)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
variable {s z : Frontline F P} {d r i top pc' : Nat} {name : Nat→Nat}
  {es : List (Op F)} {post : Machine b f→Prop} {reads h : Nat}

def prep (a : Recipe .rect (2*k) (4*k+1)) (m : Nat) :=
  WordField.Gate.factor a.tab*(physical m*width m)+1

theorem prep_le (a : Recipe .rect (2*k) (4*k+1)) (hm : 0<m) :
    prep a m≤4*physical m*spray a m := by
  have hw:=FiveBound.width_pos hm
  have hn : 0<physical m:=Nat.mul_pos (by decide) hm
  have q : WordField.Gate.factor a.tab*width m+1≤4*spray a m := by
    have g : WordField.Gate.factor a.tab≤4*StencilShearLoop.factor a.tab:=by
      unfold WordField.Gate.factor StencilPivotBuild.price StencilShearLoop.factor;omega
    have p:=Nat.mul_le_mul_right (width m) g
    rw [Nat.mul_assoc] at p
    unfold spray;omega
  have e:=Nat.mul_le_mul_left (physical m) q
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 4,←Nat.mul_assoc 4,
    Nat.mul_left_comm (physical m) (WordField.Gate.factor a.tab)] at e
  unfold prep
  omega

abbrev opening (s z : Frontline F P) (name : Nat→Nat) (d r : Nat) :=
  WordField.Gate.rankOp s z name (.openAt d r)

theorem openRun (sc : Scalars P) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (site : Site q (blockCmd a.tab false false) pc pc')
    (v : s.desk.shelf.Sparse) (model : Model s name top S)
    (subset : ∀ i,live z i→live s i) (nz : s.desk.shelf.M d r≠0)
    (ready : WordField.Gate.Ready (physical u.n)
      (WordField.Gate.vacant z name) (WordField.Gate.occupied z name) X)
    (buf : Buffer a.tab S (physical u.n) (width u.n) D X)
    (small : top≤physical u.n)
    (hd : X.ix 22=name d) (hr : X.ix 23=name r)
    (pre : Start q u (pack x X pc) n) (smallPC : pc'≤n)
    (space : Small b (n+prep a u.n)) :
    ∃ Y t, t≤prep a u.n ∧
      Native.Run C (env C u weights) q (state C H (pack x X pc)) (.step (state C H (pack x Y pc'))) t ∧
      Start q u (pack x Y pc') (n+t) ∧
      Buffer a.tab S (physical u.n) (width u.n) D Y ∧ Frame a.tab (physical u.n) D X Y ∧
      Loaded Y (physical u.n) (width u.n) D (opening s z name d r) := by
  obtain ⟨front,back,rfl,rfl⟩:=site
  obtain ⟨Y,g,w,fm,ld⟩:=WordField.Gate.loadOpening v model subset nz ready buf (span u.n).2 small hd hr
  obtain ⟨t,le,h,p⟩:=run sc C H weights front back pc' g pre
    (space.down (Nat.add_le_add_left (Nat.le_succ _) _))
  refine ⟨Y,_,Nat.succ_le_succ le,p,?_,w,fm,ld⟩
  exact ⟨⟨Nat.le_trans smallPC (Nat.le_add_right _ _),
    fun i=>Nat.le_succ_of_le (h.moves.2 i)⟩,Nat.le_succ_of_le h.prog,
    Nat.le_succ_of_le h.rows,Nat.le_succ_of_le h.pairs,Nat.le_succ_of_le h.columns⟩

theorem openEdit (sc : Scalars P) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (site : Site q (blockCmd a.tab false false) pc pc')
    (rank : Site q (edit a (opening s z name d r)) pc' ret)
    (v : s.desk.shelf.Sparse) (model : Model s name top S)
    (subset : ∀ i,live z i→live s i) (nz : s.desk.shelf.M d r≠0)
    (ready : WordField.Gate.Ready (physical u.n)
      (WordField.Gate.vacant z name) (WordField.Gate.occupied z name) X)
    (buf : Buffer a.tab S (physical u.n) (width u.n) D X) (small : top≤physical u.n)
    (hd : X.ix 22=name d) (hr : X.ix 23=name r)
    (pre : Start q u (pack x X pc) n) (smallPC : pc'≤n)
    (out : tick (width u.n) S (opening s z name d r)=some (T,i))
    (space : Small b (n+prep a u.n+
      quoteEdit a (physical u.n) (width u.n) (opening s z name d r) i))
    (next : ∀ Y, Buffer a.tab T (physical u.n) (width u.n) D Y →
      Frame a.tab (physical u.n) D X Y →
      Session a C u weights q post T es j (state C H (pack x Y ret)) reads h) :
    ∃ p, p≤prep a u.n+h ∧ Session a C u weights q post S (opening s z name d r::es) (i+j)
      (state C H (pack x X pc)) reads p := by
  obtain ⟨Y,t,le,g,addr,bf,fm,ld⟩:=openRun sc C H weights site v model subset nz ready buf small
    hd hr pre smallPC (space.down (Nat.le_add_right _ _))
  exact ⟨t+h,Nat.add_le_add_right le h,.host g (.apply rank bf ld out addr
    (space.down (Nat.add_le_add_right (Nat.add_le_add_left le n) _))
    (fun Z bz e=>next Z bz (fm.trans e)))⟩

#print axioms prep_le
#print axioms openEdit
end WordRAM.FieldCPU
