import WordFieldSpec
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
namespace Gate
open RollCode (Tape)
open StencilRelink (Buffer Frame)
open WordRAM.FieldCPU (Loaded)
variable {x : Tape F} {N D high : Nat} {t : TensorBlocks.Table} {stage : Nat→Nat}
  {J : Spec} {q : Plan} {lost : List Nat}

structure Selected (J : Spec) (z : Frontline F P) (stage : Nat→Nat) (N : Nat) (x : Tape F) : Prop where
  ready : Ready N (mask z stage J.lhs (!J.rev)) (mask z stage J.rhs J.rev) x
  left : x.ix 28=J.tipSlot stage
  right : x.ix 29=J.budSlot stage

theorem load (v : s.desk.shelf.Sparse) (h : Model s name top S)
    (a : Agree s z name stage top high) (ok : Safe s z J)
    (ready : Selected J z stage N x) (buf : Buffer t S N b D x)
    (room : N≤64*b*b) (small : high≤N)
    (hd : x.ix 22=name J.row) (hr : x.ix 23=name J.col) :
    ∃ y, StencilCode.Runs (blockCmd t J.rev J.border) x y (factor t*(N*b)) ∧
      Buffer t S N b D y ∧ Frame t N D x y ∧ Loaded y N b D (J.op s z stage) := by
  have md : live s J.row:=List.mem_append_left _ (v.2 _ _ ok.pivot).1
  have mr : live s J.col:=List.mem_append_right _ (v.2 _ _ ok.pivot).2
  obtain ⟨y,e,o⟩:=form J.rev J.border ready.ready buf room
    (by rw [hd];exact Nat.lt_of_lt_of_le (h.lt _ md) (Nat.le_trans a.ge small))
    (by rw [hr];exact Nat.lt_of_lt_of_le (h.lt _ mr) (Nat.le_trans a.ge small))
    (by rw [hd,hr,←h.eq _ md _ mr];exact ok.pivot)
  rw [hd,hr,ready.left,ready.right] at o
  rw [←vectors v h a ok]
  exact ⟨y,e,o.buffer,o.frame,.change (.rank o.args)⟩

theorem execute (h : Model s name top S) (v : s.desk.shelf.Sparse)
    (a : Agree s z name stage top high) (c : Change s z q lost) (b : Nat) :
    ∃ T,Counted b S T ((spec q).op s z stage::detach F (lost.map name)) (1+2*lost.length) 0 ∧
      Model z stage high T := by
  apply jump h v a c.keeps (u₁:=(spec q).L s.desk.shelf.M) (v₁:=(spec q).R s.desk.shelf.M)
  intro i mi j mj;rw [unit];exact c.eq _ mi _ mj

theorem skip (h : Model s name top S) (v : s.desk.shelf.Sparse)
    (a : Agree s z name stage top high) (c : Change s z .idle lost) (b : Nat) :
    ∃ T,Counted b S T (detach F (lost.map name)) (2*lost.length) 0 ∧
      Model z stage high T := by
  obtain ⟨T,k,g⟩:=Evict.trace b S (lost.map name)
  obtain ⟨own,eq,_⟩:=g.effect h.own (transfer a c.keeps)
  have e:=remove g
  rw [List.length_map] at e
  refine ⟨T,e,a.toIndexed,?_,?_,own⟩
  · intro i mi j mj
    rw [eq,←read h v a mi mj, c.eq _ mi _ mj,←idle]
  intro i j out
  rw [eq]
  exact h.blank _ _ (out.imp (Nat.le_trans a.ge) (Nat.le_trans a.ge))

#print axioms execute
#print axioms skip
end Gate
end WordField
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
variable {s z : Frontline F P} {i top high pc' : Nat} {name stage : Nat→Nat}
  {es : List (Op F)} {post : Machine b f→Prop} {reads h : Nat} {J : WordField.Gate.Spec}
theorem formRun (sc : Scalars P) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (site : Site q (blockCmd a.tab J.rev J.border) pc pc')
    (v : s.desk.shelf.Sparse) (model : Model s name top S)
    (agree : WordField.Agree s z name stage top high) (ok : WordField.Gate.Safe s z J)
    (ready : WordField.Gate.Selected J z stage (physical u.n) X)
    (buf : Buffer a.tab S (physical u.n) (width u.n) D X)
    (small : high≤physical u.n)
    (hd : X.ix 22=name J.row) (hr : X.ix 23=name J.col)
    (pre : Start q u (pack x X pc) n) (smallPC : pc'≤n)
    (space : Small b (n+prep a u.n)) :
    ∃ Y t, t≤prep a u.n ∧
      Native.Run C (env C u weights) q (state C H (pack x X pc)) (.step (state C H (pack x Y pc'))) t ∧
      Start q u (pack x Y pc') (n+t) ∧
      Buffer a.tab S (physical u.n) (width u.n) D Y ∧ Frame a.tab (physical u.n) D X Y ∧
      Loaded Y (physical u.n) (width u.n) D (J.op s z stage) := by
  obtain ⟨front,back,rfl,rfl⟩:=site
  obtain ⟨Y,g,w,fm,ld⟩:=WordField.Gate.load v model agree ok ready buf (span u.n).2 small hd hr
  obtain ⟨t,le,h,p⟩:=run sc C H weights front back pc' g pre
    (space.down (Nat.add_le_add_left (Nat.le_succ _) _))
  refine ⟨Y,_,Nat.succ_le_succ le,p,?_,w,fm,ld⟩
  exact ⟨⟨Nat.le_trans smallPC (Nat.le_add_right _ _),
    fun i=>Nat.le_succ_of_le (h.moves.2 i)⟩,Nat.le_succ_of_le h.prog,
    Nat.le_succ_of_le h.rows,Nat.le_succ_of_le h.pairs,Nat.le_succ_of_le h.columns⟩

theorem formEdit (sc : Scalars P) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (site : Site q (blockCmd a.tab J.rev J.border) pc pc')
    (rank : Site q (edit a (J.op s z stage)) pc' ret)
    (v : s.desk.shelf.Sparse) (model : Model s name top S)
    (agree : WordField.Agree s z name stage top high) (ok : WordField.Gate.Safe s z J)
    (ready : WordField.Gate.Selected J z stage (physical u.n) X)
    (buf : Buffer a.tab S (physical u.n) (width u.n) D X) (small : high≤physical u.n)
    (hd : X.ix 22=name J.row) (hr : X.ix 23=name J.col)
    (pre : Start q u (pack x X pc) n) (smallPC : pc'≤n)
    (out : tick (width u.n) S (J.op s z stage)=some (T,i))
    (space : Small b (n+prep a u.n+
      quoteEdit a (physical u.n) (width u.n) (J.op s z stage) i))
    (next : ∀ Y, Buffer a.tab T (physical u.n) (width u.n) D Y →
      Frame a.tab (physical u.n) D X Y →
      Session a C u weights q post T es j (state C H (pack x Y ret)) reads h) :
    ∃ p, p≤prep a u.n+h ∧ Session a C u weights q post S (J.op s z stage::es) (i+j)
      (state C H (pack x X pc)) reads p := by
  obtain ⟨Y,t,le,g,addr,bf,fm,ld⟩:=formRun sc C H weights site v model agree ok ready buf small
    hd hr pre smallPC (space.down (Nat.le_add_right _ _))
  exact ⟨t+h,Nat.add_le_add_right le h,.host g (.apply rank bf ld out addr
    (space.down (Nat.add_le_add_right (Nat.add_le_add_left le n) _))
    (fun Z bz e=>next Z bz (fm.trans e)))⟩


#print axioms formEdit
end WordRAM.FieldCPU
