import PortZeroPack

/-! A paid single-rail execution over an arbitrary live desk and arbitrary
contiguous receiver stream in the required order. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

open StencilPort (header)
open StencilRelink (Buffer)
open PortScanArena (Arena Protected)
open PortBill (physical)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval)
variable {tab : Table} {s : Store F} {row : Bool} {R : Nat}
    {u : Input F P}

open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open ParityGuard (Role covered)
variable {p : Nat} {a : Desk F P}

open BoardCalendar (Sample)
open PortRecordBank (Trees top start labels tag)
open PortRecordStart (Banks)
open PeelArray (Block)
variable [Field F] [IntModule P] [LE P] [DecidableLE P]
    {sample : Sample F P} {trees : Trees}

open PortScanTariff (packet)
variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P}

variable {φ : Role}

structure Account (tab : Table) (u : Input F P) (R : Nat) (s : Store F)
    (a : Desk F P) (p : Nat) (x : Ctrl F P) : Prop where
  wide : 128≤header tab
  ok : Arena tab u R x
  data : Buffer tab s (physical u.n) (width u.n) (directory tab u.n) (tape x)
  room : physical u.n≤64*width u.n*width u.n
  labels : ∀ i∈a.shelf.axes, i<physical u.n
  enc : Encoding s a x p

omit [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] [IntModule P] [LE P] [DecidableLE P] in
theorem Account.next (h : Account tab u R s a p x) (g : Hold x y) :
    Account tab u R s a p y :=
  let k := g.protect (u:=u) (R:=R) h.wide
  ⟨h.wide,k.arena h.ok,k.buffer h.ok h.data,h.room,h.labels,h.enc.move g⟩

def rail (tab : Table) (row : Bool) (r : Nat) := block (set r row) ;;ₚ lane tab row

omit [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableLE P] in
theorem prepare (sc : Scalars P) (row : Bool) (rr : 49≤r) (x : Ctrl F P) :
    let y := after sc x (set r row)
    Hold x y ∧ y.index 39=x.index (r+1) ∧ y.index 40=x.index r ∧
    y.index 41=x.index (root row) := by
  have one : r≠39 := by omega
  have two : root row≠39 := by cases row <;> decide
  have three : root row≠40 := by cases row <;> decide
  refine ⟨⟨?_,fun _ _=>rfl,fun _ _=>rfl,rfl⟩,rfl,?_,?_⟩
  · intro i _ h
    have h1 : i≠39 := by omega
    have h2 : i≠40 := by omega
    have h3 : i≠41 := by omega
    simp only [set,after,act,setI,put,h1,h2,h3,↓reduceIte]
  · simp [set,after,act,setI,put,one]
  simp [set,after,act,setI,put,two,three]

omit [DecidableEq F] [IntModule P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] [Field F] [LE P] [DecidableLE P] in
theorem railCharge (tab : Table) (n : Nat) (t : Tree Nat Nat) (k : Nat)
    (h : depth t≤PortDeadlineBudget.height (physical n)) :
    3+(1+charge tab n t k) ≤ k*packet tab n+5 := by
  have le : salary tab n t+7≤packet tab n := by
    unfold salary packet PortScanTariff.readFee;omega
  have := Nat.mul_le_mul_left k le
  unfold charge;omega

theorem runRail (h : Account tab u R s a p x) (v : a.LiveState sc)
    (bank : Bank a p row t x) (receivers : ListAt a p row φ r x)
    (price : depth t≤PortDeadlineBudget.height (physical u.n)) :
    ∃ y, Runs sc u (rail tab row r) x y ((lanes a p row φ).length*packet tab u.n+5) ∧
      Hold x y ∧ answer y=first (offer a p) (lanes a p row φ) := by
  let w := after sc x (set r row)
  obtain ⟨g,endEq,eq,ptrEq⟩ := prepare sc row receivers.reg.1 x
  have h' := h.next g
  have current := bank.next g
  obtain ⟨n,b,live⟩ := current.resident
  have rootEq : w.index 41=w.index (root row) :=
    ptrEq.trans (g.slot (i:=root row) (by cases row <;> decide)
      (by cases row <;> decide)).symm
  rw [←rootEq] at live
  have bounds : ∀ i∈items t,raw w i<physical u.n := by
    intro i m
    obtain ⟨j,e,rfl⟩ := (bank.pool i).mp m
    rw [h'.enc.slot _ (v.live e.1)]
    exact h.labels _ (v.live e.1)
  have slots : Block w.index (w.index 40) (lanes a p row φ) := by
    rw [eq];exact receivers.slots.copy (fun _ l _=>g.above (Nat.le_trans receivers.lo l))
  have checked : ∀ j∈lanes a p row φ,100≤j ∧ raw w j<physical u.n ∧
      Law s w row t j (offer a p j) := by
    intro j m
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨place,position⟩ := audienceMem mem
    rw [h'.enc.slot _ place,offer,PortScanLift.name]
    exact ⟨h.enc.size _ place,h.labels _ place,faithful h'.enc v bank.pool place position⟩
  obtain ⟨y,a₁,e,m⟩ := stream (sc:=sc) h.wide h'.ok h'.data h.room live current.sorted bounds
    slots (by rw [eq];exact receivers.lo) (by rw [endEq,eq];exact receivers.stop) checked
  exact ⟨y,((straight sc u x (set r row)).seq a₁).mono (railCharge tab _ _ _ price),
    g.trans e.hold,m⟩

#print axioms runRail
end PortZero
