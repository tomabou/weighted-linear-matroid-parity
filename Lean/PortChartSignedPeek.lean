import PortLaneSceneDeadlineGap
import PortPriceBankCore

/-! The head peek touches three disjoint index registers. It can run
before each candidate test without advancing any cursor. -/
namespace PortChart.Cutoff
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex)
open PortDeadlineTree (Entry)
open PortDeadlineModel (HeapLayout)
open PortLaneScene (Config State budget)
open PortLaneSceneDeadline (Guard Saved)
open PortLaneScanRun (Answer)
open PortChart.PriceBank (read regs ptrs lex)
open FiveStore (Store)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {t : Table} {u : Input F P} {sc : Scalars P}
  {s : Store F} {N w D d L : Nat} {l : HeapLayout d}
  {o x y z : Ctrl F P} {a : Config t u s N w D l o}
  {p : Option (Lex P)}

abbrev Packet (P : Type) := Entry (Lex P) × (Nat×Nat)
variable {es : List (Packet P)} {e : Packet P}

def peek : List Atom := [.get 105 102,.mov 106 105,.inc 106,.lit 107 0]

def Ready (a : Config t u s N w D l o) (x : Ctrl F P) (L : Nat) :=
  PortScanArena.Protected t u a.low o x ∧
  (∀ j,128≤j → j<a.low → x.index j=o.index j) ∧
  x.index 87=a.scratch ∧ Saved L a.scratch o x

theorem looking {es : List (Packet P)} (pre : Guard a L es x) (hi : 128≤L) :
    let y:=after sc x peek
    Guard a L es y ∧ y.index 105=x.index (x.index 102) ∧
    y.index 106=x.index (x.index 102)+1 ∧ y.index 107=0 ∧ y.value=x.value := by
  let y := after sc x peek
  obtain ⟨b,space,old⟩:=pre
  have saved (i : Nat) (ok : i<105 ∨ 107<i) : y.index i=x.index i := by
    simp only [y,peek,after,act,setI,put]
    split <;> first | omega | skip
    split <;> first | omega | skip
    split <;> omega
  have base : PortScanArena.Protected t u a.low x y :=
    ⟨fun i ok _ _ => saved i (by have := a.width;omega),fun _ _ => rfl,fun _ _ _ => rfl,rfl⟩
  have headWide:=a.width
  obtain ⟨ok,lo⟩ := a.beforeBanks (StencilPort.header t+6) (.inr (by omega))
  have cache : 128≤x.index (StencilPort.header t+6) := by
    rw [b.spatial.idx _ (.inr (.inr (by omega))) ok (.inl lo)]
    exact a.cache
  have wide : PortLaneStencilWide.Outside 128 (PortLaneRAMRead.tape x) (PortLaneRAMRead.tape y) :=
    ⟨fun i h=>saved i (by omega),rfl⟩
  obtain ⟨alloc,rows,trees,slots,book,h,models,order,allot,start,fresh,room,deep⟩:=b.data
  have baseHi : 128≤a.base := Nat.le_trans a.top (Nat.le_trans h.borderLo h.arena)
  have nextBook := PortLaneBook.transport book
    (fun i m=>saved i (by have:=Nat.le_trans (Nat.le_max_left _ _) (a.heap i m);omega))
    (fun q => saved _ (by have := (PortLaneLayout.interval a.base q).1;omega))
    (fun i h=>saved i (by have:=a.clean i h;omega)) rfl
  have nextHdr := PortLaneHeaders.transport h (fun i lo=>saved i (by have:=a.top;omega))
  refine ⟨⟨⟨⟨alloc,rows,trees,slots,nextBook,nextHdr,models,order,
      (saved 60 (by decide)).trans allot,start,fresh,room,deep⟩,
    b.spatial.trans base,(fun i h lo=>(saved i (by omega)).trans (b.lowTape i h lo)),
    (PortLaneStencilWide.kept wide a.width b.live).live b.live,
    PortLaneStencilWide.indexed wide a.width b.live b.indexed cache,b.sender,
    (saved 87 (by decide)).trans b.floor,(saved 102 (by decide)).trans b.root,
    (saved 103 (by decide)).trans b.flag,(saved 104 (by decide)).trans b.stop⟩,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · change y.index 60+_≤_
    rw [saved 60 (by decide)];exact space
  intro i l u
  exact ⟨(saved i (by omega)).trans (old i l u).1,(old i l u).2⟩

theorem absent (pre : Guard a L [] x) : x.index (x.index 102)=0 := by
  obtain ⟨_,_,_,_,b,_,_,order,_⟩ := pre.1.data
  rw [pre.1.root]
  exact PortLaneBookSelect.exhausted b order

theorem ranked (pre : Guard a L (e::es) x) :
    x.index (x.index 102)≠0 ∧ PortDeadlineMerge.key x (x.index (x.index 102))=e.1.1 := by
  obtain ⟨_,rows,_,_,book,_,_,order,_⟩:=pre.1.data
  have top:=PortLaneOrder.head rows
  rw [order] at top
  change some e.1=rows.heads.best at top
  rw [←book.heap,l.state_best] at top
  rw [pre.1.root]
  unfold PortDeadlineMerge.cell at top
  split at top
  · contradiction
  exact ⟨by assumption,congrArg Prod.fst (Option.some.inj top.symm)⟩

theorem halted (pre : Guard a L es x) (hi : 128≤L) :
    Ready a (setI x 103 1) L := by
  have saved (i : Nat) (h : 103≠i) : (setI x 103 1).index i=x.index i := set_ne _ _ h.symm
  have base : PortScanArena.Protected t u a.low x (setI x 103 1) :=
    ⟨fun i ok _ _=>saved i (by have:=a.width;omega),fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩
  exact ⟨pre.1.spatial.trans base,fun i h k=>(saved i (by omega)).trans (pre.1.lowTape i h k),
    (saved 87 (by decide)).trans pre.1.floor,
    fun i l q=>⟨(saved i (by omega)).trans (pre.2.2 i l q).1,(pre.2.2 i l q).2⟩⟩

#print axioms looking
#print axioms absent
#print axioms ranked
#print axioms halted
end PortChart.Cutoff
