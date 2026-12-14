import PortEpochSelectScope
/-! The rail correctness arguments below retain the exact original commands,
data and price. Only the proof hypothesis on the aliased desk is weakened. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option linter.unusedSectionVars false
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


open PortEpoch.Later.Selection (Scope)
theorem faithfulW (h : Encoding s a x p) (v : Scope a) (pool : Senders a row p t)
    (m : j∈a.shelf.axes) (r : Side a (!row) j) :
    Law s x row t (ptr p j) (expected a p j) := by
  intro q e
  rcases e with ⟨rfl,miss⟩|⟨lo,mem,eq⟩
  · simp only [answerAt,pair,↓reduceIte]
    cases y : a.sender j with
    | none => simp [expected,y]
    | some i =>
      by_cases hit : a.test (i,j)=true
      · obtain ⟨mi,price⟩ := sent y
        have member := (pool (ptr p i)).mpr ⟨i,⟨mi,opposite h.orient v.sparse r hit⟩,rfl⟩
        exact False.elim (miss _ member (by rw [h.price _ (v.live mi),h.price _ m,price]))
      simp [expected,y,hit]
  obtain ⟨i,⟨plus,loc⟩,rfl⟩ := (pool _).mp mem
  have mi := v.live plus
  rw [h.price _ mi,h.price _ m] at eq
  have got := (covered v.injectivePrice [] a.shelf.axes (by simp)).2 i mi plus
  have found : a.sender j=some i := by unfold Desk.sender;rw [←eq];exact got
  have ne : ptr p i≠0 := by omega
  simp only [expected,found,answerAt,ne,↓reduceIte,allow,h.slot _ mi,h.slot _ m,
    h.tag _ mi,h.tag _ m,Nat.add_right_cancel_iff,watches h v.sparse (side h.orient mi loc) r]
  split <;> simp only [pair,ne,↓reduceIte]


theorem fromBankW (h : Banks x n R p sample.shot.task trees)
    (o : sample.s.desk.Oriented) (v : Scope sample.s.desk) (r : Bool) :
    Senders sample.s.desk r p (trees true r) := by
  intro q
  rw [(h.bank true r).perm.mem_iff,List.mem_map]
  constructor
  · rintro ⟨i,m,e⟩
    exact ⟨i,(positive o (sample.perm.subset (PortRecordBank.ofLabels m))).mp m,e⟩
  rintro ⟨i,m,e⟩
  exact ⟨i,(positive o (v.live m.1)).mpr m,e⟩


theorem runRailW (h : Account tab u R s a p x) (v : Scope a)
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
    exact ⟨h.enc.size _ place,h.labels _ place,faithfulW h'.enc v bank.pool place position⟩
  obtain ⟨y,a₁,e,m⟩ := stream (sc:=sc) h.wide h'.ok h'.data h.room live current.sorted bounds
    slots (by rw [eq];exact receivers.lo) (by rw [endEq,eq];exact receivers.stop) checked
  exact ⟨y,((straight sc u x (set r row)).seq a₁).mono (railCharge tab _ _ _ price),
    g.trans e.hold,m⟩


theorem railChecksW (h : Account tab u R s a p x) (v : Scope a)
    (bank : Bank a p row t x) (receivers : ListAt a p row φ r x)
    (price : depth t≤PortDeadlineBudget.height (physical u.n)) :
    Checks sc u x (rail tab row r) ((lanes a p row φ).length*packet tab u.n+5)
      (first (offer a p) (lanes a p row φ)) :=
  fun _ g=>runRailW (h.next g) v (bank.next g) (receivers.next g) price


theorem executeW (h : Account tab u R s a p x) (v : Scope a)
    (b : Market a p u.n trees x) (q : Queue a p x) :
    ∃ y, Runs sc u (immediate tab) x y (a.shelf.axes.length*packet tab u.n+29) ∧
      Hold x y ∧ answer y=(post a).map (PortScanLift.edge p) := by
  have d := railChecksW (sc:=sc) h v (b.plus false) q.ppR (b.price false)
  have e := railChecksW (sc:=sc) h v (b.plus true) q.ppC (b.price true)
  have f := railChecksW (sc:=sc) h v (b.plus false) q.piR (b.price false)
  have g := railChecksW (sc:=sc) h v (b.plus true) q.piC (b.price true)
  obtain ⟨y,c,k,z⟩ := d.thenTry (e.thenTry (f.thenTry g)) x (.id x)
  refine ⟨y,c.mono ?_,k,z.trans (priority a p)⟩
  have le := Nat.mul_le_mul_right (packet tab u.n) (total a p)
  simp only [Nat.add_mul] at le
  omega


#print axioms fromBankW
#print axioms executeW
end PortZero

