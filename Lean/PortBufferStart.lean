import PortBufferLedger
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The startup call on a materialized dense chart, including the empty
certified transcript. There are two disjoint funding options:
the one-time endpoint allowance, or the reserved part of a *final*
phase debit. In the latter case the ordinary edit/query debit remains
available in full; the same table reservation is never spent twice.
-/
namespace PortBufferStart
open Lean.Grind PortPrefix PortBill PortStencilPortal
open FiveStore (Mat initial)
open StencilRelink (Buffer)
open StencilStartup (Chart directory)
open RollCode (Tape pack)
open PhaseMachine (Bill)
open TensorBlocks (Table)
open ParityCode ParityRectRun

variable {F P : Type} {m n c deg R A : Nat} {M : Mat F} {t : Table}
  {x : Tape F} {v w : Book F P}

def blank (M : Mat F) : Book F P := ⟨M,{value := ()},0⟩

def record : PortLedger.Record := ⟨⟨[],[],[]⟩,⟨[],[],[]⟩,[],[],[],[]⟩

theorem valid (g : Nat) : PortLedger.Valid g record := by
  have a : PortLedger.Forest g ⟨[],[],[]⟩ :=
    ⟨Nat.zero_le _,.nil,List.nil_subset _,List.nil_subset _⟩
  have e (u : List Nat) : PortLedger.UniqueIn [] u := ⟨.nil,List.nil_subset _⟩
  exact ⟨a,a,Nat.zero_le _,e _,e _,e _,e _,e _,True.intro,e _,
    (by simp [record]),Nat.zero_le _,e _,List.nil_subset _⟩

def reserve (n : Nat) : Bill := ⟨(physical n)^2,0,0,0⟩

theorem pay (hn : 0<n) (hc : 513≤c) (deg R : Nat) :
    1+StencilStartup.fee n ≤ cost (reserve n) (PortFuel.prices n c deg R) := by
  rw [PortFuel.scale]
  have high : 513≤PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have pos : 0<(physical n)^2 := Nat.pow_pos (Nat.mul_pos (by decide : 0<64) hn)
  have width := Nat.le_mul_of_pos_right ((physical n)^2) (FiveBound.width_pos hn)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ high)
  simp only [cost,Bill.price,rent,reserve,Nat.zero_mul,Nat.add_zero]
  change 1 + 512 * (physical n)^2 ≤ _
  omega

theorem endpoints {i j b l : Nat} (hn : 0<n)
    (raw : i+j≤PortAdaptive.factor b deg n*n^2)
    (start : l≤1+StencilStartup.fee n) (space : b+2097153≤c) :
    i+l+j ≤ PortAdaptive.factor c deg n*n^2 := by
  have h := PortBufferLedger.bootPrice hn (Nat.le_refl 2097153) deg
  have cap := Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul_right ((n.log2+1)^deg) space)
  unfold PortAdaptive.factor at *
  rw [Nat.add_mul,Nat.add_mul] at cap
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

def idle (Q : Type) [Zero Q] : PortTrace.Search Q :=
  ⟨.idle,⟨⟨id,fun _ => true,fun _ => .plus,fun _ => 0⟩,[],[]⟩,none,id,[]⟩

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]

def schedule (m n : Nat) (M : Mat F) :
    PortTrace.Schedule (lines m n) (physical n) (blank (P:=P) M).log where
  record := record
  valid := valid _
  exchange := ⟨[],[]⟩
  exchangeOK := ⟨rfl,.nil,List.nil_subset _⟩
  edits := []
  editEq := rfl
  tickets := ⟨.nil,List.nil_subset _,.nil,List.nil_subset _⟩
  layout := True.intro
  searches := [idle _]
  eventEq := rfl
  indexed := by
    intro q h
    obtain rfl := List.mem_singleton.mp h
    refine ⟨?_,.nil _⟩
    intro p hp
    change p ∈ [_] at hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨⟨.nil,List.nil_subset _⟩,.nil⟩
  graftEq := rfl
  groups := []
  sweep := ⟨.nil,List.nil_subset _,by simp⟩
  query := ⟨[],List.Perm.refl _⟩
  out := []
  outEq := rfl
  outCalls := rfl
  outAxis := by simp
  outLink := True.intro
  inside := []
  inEq := rfl
  inCalls := rfl
  inAxis := by simp
  inLink := True.intro

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem certified (m n : Nat) (M : Mat F) : Certified m n (blank (P:=P) M) :=
  ⟨⟨schedule m n M⟩,initial M,rfl⟩

omit [DecidableEq P] in
theorem empty (n : Nat) (M : Mat F) : spent n (blank (P:=P) M) = ⟨0,0,0,0⟩ := by
  simp [spent,tab,blank,invoice,visits,FiveBill.touches,FiveStoreBudget.adds,
    FiveScanCost.total,FiveIndexCost.paths]

omit [DecidableEq P] in
theorem split (n : Nat) (ext : Extends v w) :
    diff (tab n w) (spent n v) = (diff (spent n w) (spent n v)).add (reserve n) := by
  have jobs : FiveBill.touches v.log.edits ≤ FiveBill.touches w.log.edits := sum_more _ ext.edits
  have out : FiveScanCost.total v.log.outer ≤ FiveScanCost.total w.log.outer := sum_more _ ext.outer
  have inn : FiveScanCost.total v.log.inner ≤ FiveScanCost.total w.log.inner := sum_more _ ext.inner
  have read := ext.reads.length_le
  have edit := ext.edits.length_le
  have count := Nat.mul_le_mul_left (physical n) (Nat.add_le_add ext.outer.length_le ext.inner.length_le)
  simp only [diff,spent,tab,invoice,visits,Bill.add,reserve,Nat.add_zero]
  congr 1
  omega

omit [DecidableEq P] in
theorem balance (n : Nat) (ext : Extends v w) (p : Bill) :
    cost (diff (tab n w) (spent n v)) p =
      cost (diff (spent n w) (spent n v)) p + cost (reserve n) p := by
  rw [split n ext,PortMicro.additive]

def body (t : Table) (ret : Nat) (front back : Program) :=
  wrap (StencilStartup.cmd t) ret front back

variable (ret : Nat) (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (front back : Program)

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem boot (chart : Chart t u.n A M x) :
    ∃ y j, Segment (PortController.step (body t ret front back) sc u)
      (pack ctrl x (PortStencilNext.addr front)) (pack ctrl y ret) j ∧
      j ≤ 1+StencilStartup.fee u.n ∧
      Certified u.m u.n (blank (P:=P) M) ∧
      Buffer t (initial M) (physical u.n) (FiveBound.width u.n) (directory t u.n) y ∧
      StencilInit.Output t u.n A M x y := by
  obtain ⟨y,g,b,q⟩ := StencilBufferIO.start chart
  obtain ⟨j,e,l⟩ := call ret sc u ctrl (PortController.program [] ++ front) back g
  exact ⟨y,j,by simpa only [body,PortController.step,wrap_eq,List.length_append,PortStencilNext.addr]
    using e,l,certified _ _ _,b,q⟩

theorem transition (chart : Chart t u.n A M x) (hc : 513≤c) (ext : Extends v w)
    {start : Ctrl F P} {i : Nat}
    (prior : Segment (PortController.step (body t ret front back) sc u)
      start (pack ctrl x (PortStencilNext.addr front)) i)
    (paid : i ≤ cost (diff (spent u.n w) (spent u.n v)) (PortFuel.prices u.n c deg R)) :
    ∃ y j, Segment (PortController.step (body t ret front back) sc u) start (pack ctrl y ret) j ∧
      j ≤ cost (diff (tab u.n w) (spent u.n v)) (PortFuel.prices u.n c deg R) ∧
      Certified u.m u.n (blank (P:=P) M) ∧
      Buffer t (initial M) (physical u.n) (FiveBound.width u.n) (directory t u.n) y ∧
      StencilInit.Output t u.n A M x y := by
  obtain ⟨y,j,g,l,h,b,q⟩ := boot ret sc u ctrl front back chart
  have hpay := pay chart.positive hc deg R
  exact ⟨y,_,PortController.join prior g,by rw [balance _ ext];omega,h,b,q⟩

#print axioms pay
#print axioms endpoints
#print axioms certified
#print axioms empty
#print axioms balance
#print axioms boot
#print axioms transition
end PortBufferStart
