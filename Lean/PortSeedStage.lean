import PortSeedCursor

/-! The four banks, stable initial lane pairs, padding and reserved
allocation floor all precede the first search. The common allowance
is one global startup record, not one extra per sweep. -/
namespace PortSeedStage
open Lean.Grind ParityCode ParityRectRun
open PortChart hiding physical
open PortTracked
open PortController (step join)
open PortPivot (phase2)
open TensorBlocks (Table)
open RollKernel (Recipe)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortResidual (period)
open FiveBound (width)
open StencilRelink (Buffer)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg : Nat} {rest gap tail : Program}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {x y z : Ctrl F P} {t : Table} {u : Input F P}

open PortPrefix (Certified)
open PortResidual (monotone tariff)
open PortLaunch (initialLog)
open PortChart.PriceBank (program)
variable {sc : Scalars P} {C : Nat}


open PortScanRecovered (banks)
open PortScanTariff (unit packet)
open PortScanBoot (entry pre amount)

def threshold (t : Table) := 320+unit t

theorem paid (a : Recipe .rect (2*k) (4*k+1)) {n : Nat} (hn : 0<n)
    (hc : threshold a.tab≤c) (deg : Nat) :
    amount a n + 32*physical n*packet a.tab n ≤ period a c deg n := by
  have prepay := PortScanBoot.paid a hn (Nat.le_refl 320) deg
  have rate : PortAdaptive.factor (PortDispatchSteps.total a 320) deg n+unit a.tab ≤
      PortAdaptive.factor (PortDispatchSteps.total a c) deg n := by
    have grow : PortDispatchSteps.total a 320+unit a.tab≤PortDispatchSteps.total a c := by
      unfold PortDispatchSteps.total
      unfold threshold at hc
      omega
    have p := Nat.mul_le_mul_right ((n.log2+1)^deg) grow
    rw [Nat.add_mul] at p
    exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _)
      (Nat.le_mul_of_pos_right (unit a.tab) (Nat.pow_pos (Nat.succ_pos n.log2)))) p
  unfold period PortResidual.tariff at prepay ⊢
  rw [PortFuel.scale] at prepay ⊢
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ rate)
  rw [Nat.add_mul]
  apply Nat.add_le_add prepay
  have p := Nat.mul_le_mul_left (32*physical n) (PortScanTariff.bound a.tab hn)
  rw [Nat.mul_left_comm] at p
  refine Nat.le_trans p (Nat.mul_le_mul_left _ ?_)
  have natural : physical n≤(physical n)^2 := by
    rw [Nat.pow_two];exact Nat.le_mul_of_pos_right _ (by unfold physical;omega)
  have tight := Nat.mul_le_mul_right (width n)
    (show 32*physical n≤60*(physical n)^2 by omega)
  simp only [PortBill.cost,PortBill.ceiling,PortBill.rent,PhaseMachine.Bill.price]
  omega

def cmd (t : Table) (pad : Cmd) := banks t ;;ₚ (PortSeedPair.plant ;;ₚ (pad ;;ₚ PortSeedCursor.goto))

def before (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) := entry a.tab price ++ pre a price
def insert (pad : Cmd) (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  (cmd a.tab pad).emit (addr (before a price))
def middle (pad : Cmd) (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (rest : Program) :=
  PortScanBoot.middle a price (insert pad a price ++ rest)
def cursor (pad : Cmd) (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  addr (before a price)+(cmd a.tab pad).size

theorem pc (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :
    addr (before a price)=PortScanBoot.resume a price := by
  unfold before PortScanBoot.resume pre addr
  rw [List.length_append,Cmd.length,Nat.add_assoc]

theorem placed (pad : Cmd) (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd)
    (reject ret : Nat) (rest gap tail : Program) : ∃ suffix,
    body a price reject ret (middle pad a price rest) gap tail =
      before a price ++ insert pad a price ++ rest ++ suffix := by
  obtain ⟨suf,pos⟩ := PortRosterBootPC.placed a price reject ret
    (pre a price ++ (insert pad a price ++ rest)) gap tail
  refine ⟨suf,?_⟩
  rw [middle,PortScanBoot.middle,pos]
  simp only [before,PortScanBoot.entry,List.append_assoc]

theorem enter (pad : Cmd) (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (post : ∀ {u : Ctrl F P}, PortRosterBootPC.Ready a.tab price D u → Ctrl F P → PortRecordBank.Trees → Prop)
    (sub : ∀ {u v : Ctrl F P} {prior : PortRosterBootPC.Ready a.tab price D u} {trees : PortRecordBank.Trees},
      PortSeedPair.Seeded prior v trees →
      ∃ z, Runs D.sc D.u (pad ;;ₚ PortSeedCursor.goto) v z (539*D.N+5) ∧ post prior z trees)
    (hc : threshold a.tab≤c) (deg : Nat) (h : Start a.tab price D x) :
    ∃ (w y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D w)
      (trees : PortRecordBank.Trees) (i : Nat),
      Segment (step (body a price reject ret (middle pad a price rest) gap tail)
        D.sc D.u) x (jump y (cursor pad a price)) i ∧ i ≤ period a c deg D.u.n ∧
      post prior y trees := by
  obtain ⟨z,i,r,lim,b⟩ := PortScanBoot.enter a reject ret (insert pad a price ++ rest) gap tail ht h
  obtain ⟨w,v,prior,trees,r₁,v₁⟩ := PortScanRecovered.run b wide
  obtain ⟨v',r₂,_,v₂⟩ := PortSeedPair.run v₁ wide
  obtain ⟨y,r₃,q⟩ := sub v₂
  have p : Runs D.sc D.u (cmd a.tab pad) z y (32*D.N*packet a.tab D.u.n) := by
    have low := Nat.mul_le_mul_left D.N (show 68≤packet a.tab D.u.n by unfold packet;omega)
    have n : 64≤D.N := by have := D.positive;unfold Job.N;omega
    exact (r₁.seq (r₂.seq r₃)).mono (by rw [Nat.mul_assoc 16,Nat.mul_assoc 32];omega)
  obtain ⟨suf,pos⟩ := placed pad a price reject ret rest gap tail
  let s := before a price
  have eq : z.pc=addr s := b.pc.trans (pc a price).symm
  have len : (PortController.program s).length=addr s := by rw [progEq,List.length_append];rfl
  obtain ⟨j,l,f⟩ := p (PortController.program s) (rest++suf)
  rw [len,show jump z (addr s)=z from by rw [←eq];rfl] at f
  have seg : Segment (step (body a price reject ret (middle pad a price rest) gap tail)
      D.sc D.u) z (jump y (cursor pad a price)) j := by
    rw [step,pos,progEq]
    rw [progEq s] at f
    simp only [insert,s,List.append_assoc] at f ⊢
    exact f
  exact ⟨w,y,prior,trees,_,join r seg,
    Nat.le_trans (by rw [Nat.add_comm];exact Nat.add_le_add lim l) (paid a D.positive hc deg),q⟩


#print axioms paid
#print axioms enter
end PortSeedStage

