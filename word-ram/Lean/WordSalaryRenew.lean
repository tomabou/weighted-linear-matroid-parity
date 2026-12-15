import WordSalaryCarry
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)


namespace RenewWrite
variable {L : Nat} {xs : Nat→Nat→Int} {e : Expr}

structure Stable (old h : Mem b) (m : Nat) : Prop where
  plane : ∀ p, Small b p → p≠0 → ∀ i k,get h .gram p i k=get old .gram p i k
  main : h .digit=old .digit
  high : ∀j,Small b j → m<j → ∀k, get h .gram 0 j k = get old .gram 0 j k

theorem Stable.refl : Stable old old m := ⟨fun _ _ _ _ _=>rfl,rfl,fun _ _ _ _=>rfl⟩

theorem Stable.store (p : Stable old h m) (i k : Nat) (v : Int) (le : i≤m) :
    Stable old (put h .gram 0 i k v) m := by
  constructor
  · intro z sz ne j l
    rw [←p.plane _ sz ne]
    simp [get,put,idx_eq sz,ne]
  · rw [←p.main];funext a c d;simp [put]
  intro j sj lt l
  rw [←p.high j sj lt]
  have ne : j≠i := by omega
  simp [get,put,idx_eq sj,ne]

structure Header (ρ : Env b) (n m : Nat) : Prop extends Const ρ where
  count : atReg ρ .ti (m+1)
  width : atReg ρ .inner (n+1)

structure Exact (e : Expr) (old : Mem b) (n m : Nat) (xs : Nat→Nat→Int) (L : Nat) : Prop where
  value : ∀ {h : Mem b} {ρ : Env b} {i k : Nat},Stable old h m → Const ρ →
    atReg ρ .old i → atReg ρ .dig k → i≤m → k≤n →
    ∃ q, Eval h ρ e (xs i k) q ∧ q≤L
  size : ∀ i≤m, Within (n+1) (xs i) 16

def cell (e : Expr) : Cmd := .store .gram .zero (.reg .old) (.reg .dig) e
def fill (e : Expr) : Cmd := .loop .dig (.reg .inner) (cell e)
def draw (e : Expr) : Cmd := .loop .old (.reg .ti) (fill e)

structure Wrote (old h : Mem b) (m n i k : Nat) (xs : Nat→Nat→Int) : Prop extends Stable old h m where
  past : ∀ j<i, ∀ l<n+1, get h .gram 0 j l=xs j l
  cur : ∀ l<k, get h .gram 0 i l=xs i l

theorem Wrote.step (p : Wrote old h m n i k xs) (a : Header ρ n m) (d : Exact e old n m xs L)
    (si : i≤m) (sk : k≤n) :
    ∃ h' q, Exec h (bind (bind ρ .old i) .dig k) (cell e) h' q ∧
      Wrote old h' m n i (k+1) xs ∧ q≤L+4 := by
  have vi := a.count.small.down (show i≤m+1 by omega)
  have vk := a.width.small.down (show k≤n+1 by omega)
  let ρ' := bind (bind ρ .old i) .dig k
  have ai : atReg ρ' .old i := one_saved (one_bound vi) (by decide)
  have ak : atReg ρ' .dig k := one_bound vk
  have c : Const ρ' := ⟨one_saved (one_saved a.one (by decide)) (by decide),
      one_saved (one_saved a.neg (by decide)) (by decide),a.space⟩
  obtain ⟨_,val,le⟩ := d.value p.toStable c ai ak si sk
  have fit := c.fits (z:=xs i k) (by have := d.size _ si k (by omega);omega)
  refine ⟨_,_,.store zero_read (var_read ai) (var_read ak) val,
    ⟨p.toStable.store _ _ _ si,?_,?_⟩,by omega⟩
  · intro j hj l hl
    rw [read_put _ _ _ small_zero (vi.down (Nat.le_of_lt hj)) (a.width.small.down (Nat.le_of_lt hl)) _ _ _ fit]
    rw [ite_eq_right (by omega)];exact p.past _ hj _ hl
  intro l hl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt|rfl
  · rw [read_put _ _ _ small_zero vi (vk.down (Nat.le_of_lt lt)) _ _ _ fit]
    rw [ite_eq_right (by omega)];exact p.cur _ lt
  exact written small_zero vi vk fit

theorem Wrote.row (p : Wrote old h m n i 0 xs) (a : Header ρ n m) (d : Exact e old n m xs L)
    (si : i≤m) (k : Nat) (sk : k≤n+1) :
    ∃ h' q, Steps h (bind ρ .old i) .dig (cell e) k h' q ∧
      Wrote old h' m n i k xs ∧ q≤1+(L+7)*k := by
  induction k with
  | zero => exact ⟨_,_,.start,p,by omega⟩
  | succ k ih =>
    obtain ⟨_,_,r,cur,le⟩ := ih (by omega)
    obtain ⟨_,_,more,done,limit⟩ := cur.step a d si (by omega)
    exact ⟨_,_,.step r (a.width.small.down (by omega)) more,done,by rw [Nat.mul_succ];omega⟩

theorem Exact.steps (a : Header ρ n m) (d : Exact e old n m xs L) (i : Nat) (si : i≤m+1) :
    ∃ h q, Steps old ρ .old (fill e) i h q ∧ Wrote old h m n i 0 xs ∧
      q≤1+(7+(L+7)*(n+1))*i := by
  induction i with
  | zero => exact ⟨_,_,.start,⟨Stable.refl,by simp,by simp⟩,by omega⟩
  | succ i ih =>
    obtain ⟨_,_,r,cur,le⟩ := ih (by omega)
    obtain ⟨_,_,more,done,limit⟩ := cur.row a d (by omega) _ (Nat.le_refl _)
    refine ⟨_,_,.step r (a.count.small.down (by omega))
      (.loop (var_read (one_saved a.width (by decide))) more),
      ⟨done.toStable,?_,by simp⟩,by rw [Nat.mul_succ];omega⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact done.past _ lt
    exact done.cur

theorem Exact.execute (a : Header ρ n m) (d : Exact e old n m xs L) :
    ∃ h q, Exec old ρ (draw e) h q ∧ Stable old h m ∧
      (∀i≤m, WordAt h n i (xs i)) ∧ q≤4+(7+(L+7)*(n+1))*(m+1) := by
  obtain ⟨_,_,r,write,le⟩ := d.steps a _ (Nat.le_refl _)
  exact ⟨_,_,.loop (var_read a.count) r,write.toStable,
    fun _ hi => ⟨a.count.small.down (Nat.le_succ_of_le hi),write.past _ (Nat.lt_succ_of_le hi),d.size _ hi⟩,
    by omega⟩

#print axioms Exact.execute
end RenewWrite

namespace Carry
open RenewWrite

open WordOrbit.Packed (previous back priorAxis maskBack onReal)
open Signed (Tiny tipTag)
open ParityBud (ends)
open Reopen.Gauge.Heritage
open Reopen.Gauge.Word (pad delta lowCode)
variable {H : Harvest F P} {routes : Nat→List Nat}
    {l d : Nat} {c : Cursor sc u}

def remaining (H : Harvest F P) (u : Input F P) := span u+2*(reserve H.board).cs.length
def recall : Expr := .add (.load .gram (lit 5) (.reg .old) .zero) (.reg .scale)
def aliasAt : Expr := .load .gram (lit 10) recall .zero
def residue : Expr := .load .gram .zero aliasAt (.reg .dig)
def marker : Expr := .load .gram (lit 6) (.reg .old) .zero
def turnSign : Expr := .load .gram (lit 6) (.reg .old) (.reg .labels)
def line : Expr := .add (.mul (lit 2) (.reg .dig)) (.reg .labels)
def factor : Expr := .load .gram (lit 6) line (lit 2)
def mask (j : Expr) : Expr := .load .gram (lit 4) (.add marker (.reg .scale)) j
def sign : Expr := .test (mask (.reg .old)) (.reg .scale) (.reg .labels)
def pay : Expr := .test factor .zero (.test (mask line) .zero (.mul sign factor))
def value : Expr := .test (.reg .old) .zero
    (.test marker (.mul turnSign residue) (.add residue pay))

def ptr (_H : Harvest F P) (u : Input F P) (i : Nat) :=
  if i<span u then 0 else index u i+1
def polarity (H : Harvest F P) (i : Nat) : Int := if turns H i then -1 else 1
def amount (H : Harvest F P) (u : Input F P) (l : Nat) : Int :=
  if l<grand u ∧ turns H (2*l) then 2*ForestLine.coeff H.board.B l else 0

structure Controls (h : Mem b) (H : Harvest F P) (u : Input F P) : Prop where
  mark : ∀i<remaining H u,get h .gram 6 (i+1) 0=ptr H u i
  turn : ∀i<span u,get h .gram 6 (i+1) 1=polarity H i
  shift : ∀l≤grand u,get h .gram 6 (2*l+1) 2=amount H u l

def mem (H : Harvest F P) (u : Input F P) (j i : Nat) :=
  (Compact.accounts (span u) (reserve H.board)).sets j i

structure Viewer (old : Mem b) (H : Harvest F P) (u : Input F P) (dir : Nat→Nat)
    : Prop extends Controls old H u where
  prev : Ingest.previousAt H u old (remaining H u)
  live : Cash.Dir old H.front.desk.shelf.axes dir
  high : ∀i∈H.front.desk.shelf.axes, remaining H u<dir i
  mask : ∀j<(reserve H.board).cs.length,∀i<remaining H u,
    get old .gram 4 j (i+1)=if mem H u j i then 1 else 0
  room : Small b (2*grand u+1)

variable (a₀ : H.Restart sc u routes) (c₀ : Const ρ)
  (p : Viewer old H u dir) (z : Stable old h (remaining H u))
  (j₀ : atReg ρ .old (i+1:Nat)) (col : atReg ρ .dig l)
  (row : i<remaining H u) (lim : l≤grand u)

include c₀ p z j₀ row in
theorem mark_read : Eval h ρ marker (ptr H u i) 16 := by
  rw [←p.mark _ row,←z.plane 6 (c₀.space.down (by decide)) (by decide)]
  exact .load (c₀.literal 6 (by decide)) (var_read j₀) zero_read

include c₀ p z j₀ in
theorem turn_read (small : i<span u) : Eval h ρ turnSign (polarity H i) 16 := by
  rw [←p.turn _ small,←z.plane 6 (c₀.space.down (by decide)) (by decide)]
  exact .load (c₀.literal 6 (by decide)) (var_read j₀) (var_read c₀.one)

include c₀ p z j₀ row a₀ col in
theorem price_read : Eval h ρ residue (before old dir H u i l) 42 := by
  have axis:=priorAxis a₀ row
  have prev : Eval h ρ (.load .gram (lit 5) (.reg .old) .zero) (previous H u i+1:Nat) 14 := by
    have q : get old .gram 5 (i+1) 0=(previous H u i+1:Nat) := p.prev i row
    rw [←q,←z.plane 5 (c₀.space.down (by decide)) (by decide)]
    exact .load (c₀.literal 5 (by decide)) (var_read j₀) zero_read
  have sm:=prev.fits;unfold Fits at sm
  have key : Eval h ρ recall (previous H u i) 16 := by
    have q:=Eval.add prev (var_read c₀.neg) (by unfold Fits;omega)
    rw [show ((previous H u i+1:Nat):Int)+ -1=previous H u i by omega] at q
    exact q
  have ptr : Eval h ρ aliasAt (dir (previous H u i)) 39 := by
    rw [←p.live _ axis,←z.plane 10 (c₀.space.down (by decide)) (by decide)]
    exact .load (c₀.literal 10 (by decide)) key zero_read
  unfold before
  rw [←z.high _ (Seed.fits_get (p.live _ axis)) (p.high _ axis)]
  exact .load zero_read ptr (var_read col)

def adjust (H : Harvest F P) (u : Input F P) (i l : Nat) :=
  if mem H u (index u i) (2*l) then
    (if inside H u i then (1:Int) else -1)*amount H u l
  else 0

theorem effect (a₀ : H.Restart sc u routes) (i l : Nat) :
    updated H u i α l =
      if i<span u then polarity H i*α l else α l+adjust H u i l := by
  unfold updated
  by_cases real:i<span u
  · simp only [ite_eq_left real,polarity]
    split <;>omega
  simp only [ite_eq_right real,adjust,amount,pad]
  by_cases hit : l<grand u
  · have lt : 2*l<span u:=by rw [←totalColumns _ a₀.present.even];omega
    have live : 2*l∈ends (graph u) := by
      rw [graph,PortController.fullLabels _ a₀.present.even];exact List.mem_range.mpr lt
    have q : 2*l∈H.cutReal (face H u i) ↔ turns H (2*l) ∧ mem H u (index u i) (2*l) := by
      unfold turns mem
      rw [maskBack a₀ (by omega),onReal a₀ lt,Harvest.cutReal,List.mem_filter,
          a₀.contact.realZone live,decide_eq_true_eq]
      rfl
    simp only [hit,true_and,ite_true,Harvest.shiftDigits,q]
    repeat' first|split|omega|contradiction
    all_goals grind only
  simp only [hit,false_and,ite_false]
  split <;>split <;>omega

theorem factor_bound (H : Harvest F P) (u : Input F P) (l : Nat) :
    -4≤amount H u l ∧ amount H u l≤4 := by
  unfold amount ForestLine.coeff ParityGrowth.sign
  repeat' first|split|omega

include c₀ p z col lim in
theorem line_read :
    Eval h ρ line (2*l+1:Nat) 9 ∧ Eval h ρ factor (amount H u l) 28 := by
  have mul := Eval.mul (h:=h) (c₀.literal 2 (by decide)) (var_read col)
    (p.room.down (show (2*(l:Int)).natAbs≤2*grand u+1 by omega))
  have ix := Eval.add mul (var_read c₀.one) (by have :=p.room;unfold Fits Small at *;omega)
  rw [show 2*(l:Int)+1=(2*l+1:Nat) by omega] at ix
  refine ⟨ix,?_⟩
  rw [←p.shift _ lim,←z.plane 6 (c₀.space.down (by decide)) (by decide)]
  exact .load (c₀.literal 6 (by decide)) ix (c₀.literal 2 (by decide))

include c₀ p z j₀ row in
theorem mask_read {k q : Nat} {e : Expr}
    (large : ¬i<span u) (ix : Eval h ρ e (k+1:Nat) q) (lt : k<remaining H u) :
    Eval h ρ (mask e) (if mem H u (index u i) k then 1 else 0) (28+q) := by
  have mj : index u i<(reserve H.board).cs.length := by unfold index;unfold remaining at row;omega
  have m := mark_read c₀ p z j₀ row
  rw [ptr,ite_eq_right large] at m
  have fit:=m.fits
  have key:=Eval.add m (var_read c₀.neg) (by unfold Fits at *;omega)
  rw [show ((index u i+1:Nat):Int)+ -1=index u i by omega] at key
  rw [←p.mask _ mj _ lt,←z.plane 4 (c₀.space.down (by decide)) (by decide)]
  rw [show 28+q=9+18+q+1 by omega]
  exact .load (c₀.literal 4 (by decide)) key ix

include c₀ p z j₀ row a₀ col lim in
theorem pay_read (large : ¬i<span u) :
    ∃ cost, Eval h ρ pay (adjust H u i l) cost ∧ cost≤127 := by
  obtain ⟨ix,f⟩:=line_read c₀ p z col lim
  by_cases free : amount H u l=0
  · rw [free] at f
    rw [adjust,free,Int.mul_zero,ite_self]
    exact ⟨_,.yes f .zero,by decide⟩
  have live : l<grand u := by unfold amount at free;split at free <;>grind only
  have lt : 2*l<remaining H u := by unfold remaining;rw [←totalColumns _ a₀.present.even];omega
  have test := mask_read c₀ p z j₀ row large ix lt
  have edge := mask_read c₀ p z j₀ row large (var_read j₀) row
  change Eval h ρ _ (if inside H u i then 1 else 0) 29 at edge
  have sg : Eval h ρ sign (if inside H u i then 1 else -1) 31 := by
    split
    next eq=> rw [ite_eq_left eq] at edge;exact .no edge (by decide) (var_read c₀.one)
    next eq=> rw [ite_eq_right eq] at edge;exact .yes edge (var_read c₀.neg)
  unfold adjust;split
  next yes=>
    rw [ite_eq_left yes] at test
    exact ⟨_,.no f free (.no test (by decide) (.mul sg f (c₀.fits (by
      have :=factor_bound H u l;split <;>omega)))),by decide⟩
  next no=>
    rw [ite_eq_right no] at test
    exact ⟨_,.no f free (.yes test .zero),by decide⟩

include c₀ p z j₀ row a₀ col lim in
theorem entry (sz : Within (grand u+1) (updated H u i (before old dir H u i)) 16) :
    ∃cost, Eval h ρ value (updated H u i (before old dir H u i) l) cost ∧ cost≤189 := by
  have mark:=mark_read c₀ p z j₀ row
  have pr:=price_read a₀ c₀ p z j₀ col row
  have fit:=c₀.fits (z:=updated H u i (before old dir H u i) l) (by
    have := sz _ (Nat.lt_succ_of_le lim);omega)
  rw [effect a₀] at fit ⊢
  split
  next real=>
    rw [ptr,ite_eq_left real] at mark
    rw [ite_eq_left real] at fit
    have sg:=turn_read c₀ p z j₀ real
    exact ⟨_,.no (var_read j₀) (by omega) (.yes mark (.mul sg pr fit)),by decide⟩
  next large=>
    rw [ptr,ite_eq_right large] at mark
    rw [ite_eq_right large] at fit
    obtain ⟨_,pay,lim⟩:=pay_read a₀ c₀ p z j₀ col row lim large
    exact ⟨_,.no (var_read j₀) (by omega) (.no mark (by omega) (.add pr pay fit)),by omega⟩

def rows (h : Mem b) (dir : Nat→Nat) (H : Harvest F P) (u : Input F P) : Nat→Nat→Int
  | 0 => fun _=>0
  | i+1 => updated H u i (before h dir H u i)

theorem exactAt (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (src : InputAt sc (grand u) x old dir r 0)
    (data : Viewer old x.harvest u dir) :
    Exact value old (grand u) (remaining x.harvest u) (rows old dir x.harvest u) 189 := by
  constructor
  · intro h ρ i l stable c idx col mi ml
    cases i with
    | zero=>exact ⟨_,.yes (var_read idx) .zero,by decide⟩
    | succ i=>exact entry a c data stable idx col mi ml (digits en a src mi).2
  intro i mi
  cases i with
  | zero=>intro k _;simp [rows]
  | succ i=>exact (digits en a src mi).2

#print axioms exactAt
end Carry
end Salary
end WordRAM.Native.Low32

