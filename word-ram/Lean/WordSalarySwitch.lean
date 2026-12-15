import WordSalaryTariff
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
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)


namespace Carry
open WordOrbit.Packed (previous back priorAxis maskBack onReal)
open Signed (Tiny tipTag)
open ParityBud (ends)
open Reopen.Gauge.Heritage
open Reopen.Gauge.Word (pad delta lowCode)
variable {H : Harvest F P} {routes : Nat→List Nat}
    {l d : Nat} {c : Cursor sc u}

open Source (contactAt)
open Ingest (Incoming Config aliases arranged assemble)
open WordOrbit.Packed (renew bound)
open RenewWrite
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p : Nat}
    {out : Mem b}


namespace Switch
open Ingest (Same bit inc lhs rhs)
variable {j : Nat} {e : Expr}

/-- Two live old-contact membership bits; no shift tape and no price input. -/
structure Flags (h : Mem b) (H : Harvest F P) (u : Input F P) : Prop where
  flip : ∀i<span u,get h .gram 11 i 0=bit (turns H i)
  basis : ∀i<span u,get h .gram 11 i 1=bit (decide (i∈H.board.B))

def flag (k : Nat) := Expr.load .gram (lit 11) (.reg .outer) (lit k)
def signOf (k : Nat) := Expr.test (flag k) (.reg .labels) (.reg .scale)
def amp : Expr := .mul (.mul (lit 4) (flag 0)) (signOf 1)
def column (k : Nat) (e : Expr) : Cmd :=
  .loop .outer (.reg .old) (.store .gram (lit 6) (inc .outer) (lit k) e)

theorem load (a : Config ρ n m t) (x : Nat→Int) (d : Nat) (sd : d≤2) (e : Expr)
    (fee : Nat) (value : ∀i<n, ∀g,Same old g 6 d 1 →
      Eval g (bind ρ .outer i) e (x i) fee ∧ Fits b (x i)) :
    ∃h,Exec old ρ (column d e) h (4+n*(13+3+(1+2*d)+fee+1+3)) ∧
      Same old h 6 d 1 ∧ (∀i<n,get h .gram 6 (i+1) d=x i) := by
  unfold column
  apply GaugeClass.loop a.spanReg (fun j g=>Same old g 6 d 1 ∧ ∀i<j,get g .gram 6 (i+1) d=x i)
    ⟨.id,fun _ h=>by omega⟩
  intro j mj g done
  have sc : Const (bind ρ .outer j) := ⟨a.one,a.neg,a.space⟩
  have sj : atReg (bind ρ .outer j) .outer j :=one_bound (a.spanReg.small.down (by omega))
  have fit :=a.spanReg.small.down (show j+1≤n by omega)
  obtain ⟨eval,bound⟩:=value j mj g done.1
  refine ⟨_,.store (sc.literal _ (by decide)) (Ingest.Const.incAt sc _ sj fit)
    (sc.literal d (by omega)) eval,?_,?_⟩
  · exact done.1.add (i:=0) (by decide) _
  intro i mi
  rw [read_put _ _ _ (a.space.down (by decide)) (fit.down (by omega)) (a.space.down (by omega)) _ _ _ bound]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mi) with lt|eq
  · rw [ite_eq_right (by omega)]
    exact done.2 _ lt
  rw [eq,ite_eq_left (by simp)]

theorem bitRead (a : Const ρ) (iReg : atReg ρ .outer i) (mk : k≤1) {v : Bool}
    (s : Same old h 6 d 1) (p : get old .gram 11 i k=bit v) :
    Eval h ρ (flag k) (bit v) (23+1+(1+2*k)+1) := by
  have e := Eval.load (a:=.gram) (a.literal (h:=h) 11 (by decide)) (var_read iReg)
    (a.literal k (by omega))
  rw [s.gr 11 (a.space.down (by decide)) i k (a.space.down (by omega)) (.inl (by decide)),p] at e
  exact e

theorem signed (a : Const ρ) (iReg : atReg ρ .outer i) (mk : k≤1) {v : Bool}
    (s : Same old h 6 d 1) (p : get old .gram 11 i k=bit v) :
    Eval h ρ (signOf k) (if v then -1 else 1) (23+1+(1+2*k)+1+1+1) := by
  have e:=bitRead a iReg mk s p
  cases v
  · exact .yes (q:=1) e (var_read a.one)
  exact .no (q:=1) (i:=1) e (by decide) (var_read a.neg)

def amplitude (H : Harvest F P) (i : Nat) :=
  4*bit (turns H i)*ParityGrowth.sign H.board.B i

theorem amplitudeAt (a : Const ρ) (iReg : atReg ρ .outer i) (mi : i<span u)
    (s : Same old h 6 d 1) (p : Flags old H u) :
    Eval h ρ amp (amplitude H i) 67 ∧ Fits b (amplitude H i) := by
  have e:=signed a iReg (show 1≤1 by decide) s (p.basis i mi)
  simp only [decide_eq_true_iff] at e
  have t:=bitRead a iReg (show 0≤1 by decide) s (p.flip i mi)
  have fit : Fits b (4*bit (turns H i)):=a.fits (by unfold bit;split <;>decide)
  have sz : Fits b (amplitude H i):=a.fits (by
    unfold amplitude bit ParityGrowth.sign
    repeat' first | split | decide)
  refine ⟨?_,sz⟩
  exact .mul (.mul (a.literal _ (by decide)) t fit) e sz

def place (dst : Expr) : Cmd := .store .gram (lit 6) dst .zero (inc .outer)
def fields : Cmd := .loop .outer (.reg .tj) (.both (place lhs) (place rhs))

theorem fieldsAt (a : Config ρ (span u) (reserve H.board).cs.length t)
    (prefixes : ∀i<span u,get old .gram 6 (i+1) 0=0) :
    ∃h,Exec old ρ fields h (4+(reserve H.board).cs.length*(25+27+3)) ∧
      Same old h 6 0 1 ∧ (∀i<remaining H u,get h .gram 6 (i+1) 0=ptr H u i) := by
  unfold fields remaining
  apply GaugeClass.loop a.cuts (fun j g=>Same old g 6 0 1 ∧
      ∀i<span u+2*j,get g .gram 6 (i+1) 0=ptr H u i)
    ⟨.id,by
      intro i mi
      have lt : i<span u:=by omega
      rw [prefixes i lt,ptr,ite_eq_left lt];rfl⟩
  intro j mj g done
  have sc : Const (bind ρ .outer j) := ⟨a.one,a.neg,a.space⟩
  have sj : atReg (bind ρ .outer j) .outer j :=one_bound (a.cuts.small.down (by omega))
  have fit :=a.cuts.small.down (show j+1≤(reserve H.board).cs.length by omega)
  have fit₁:=nat_fits fit
  let n := span u+2*j
  let y:=put g .gram 6 (n+1) 0 (j+1:Nat)
  have a₁ : Exec g (bind ρ .outer j) (place lhs) y 25 := .store (sc.literal _ (by decide))
    (show Eval g _ lhs (n+1:Nat) 7 from (Ingest.calcL₀ g a mj 0).1) zero_read
    (Ingest.Const.incAt sc _ sj fit)
  have a₂ : Exec y (bind ρ .outer j) (place rhs) (put y .gram 6 (n+2) 0 (j+1:Nat)) 27 :=
    .store (sc.literal _ (by decide)) (show Eval y _ rhs (n+2:Nat) 9 from (Ingest.calcR₀ y a mj 0).1)
      zero_read (Ingest.Const.incAt sc _ sj fit)
  have e : Same old y 6 0 1:=done.1.add (i:=0) (by decide) _
  refine ⟨_,.both a₁ a₂,e.add (i:=0) (by decide) _,?_⟩
  intro i mi
  have si : Small b (i+1):=a.room.down (by have:=a.full;omega)
  have six : Small b 6:=a.space.down (by decide)
  rw [read_put _ _ _ six si small_zero _ _ _ fit₁]
  have case1 : n+1=span u+2*j+1:=rfl
  by_cases eq : i=n+1
  · rw [ite_eq_left (by simp [eq]),ptr,ite_eq_right (by omega)]
    unfold index;omega
  rw [ite_eq_right (by omega)]
  unfold y
  rw [read_put _ _ _ six si small_zero _ _ _ fit₁]
  by_cases eq₀ : i=n
  · rw [ite_eq_left (by simp [eq₀]),ptr,ite_eq_right (by omega)]
    unfold index;omega
  rw [ite_eq_right (by omega)]
  exact done.2 _ (by omega)

def clear : Cmd := .store .gram (lit 6) (inc .old) (lit 2) .zero

def setup : Cmd :=
  .both (column 0 .zero) (.both fields (.both (column 1 (signOf 0)) (.both (column 2 amp) clear)))

def budget (n m : Nat) :=
  (4+n*22)+(4+m*55)+((4+n*51)+(4+n*92)+23)

#print axioms fieldsAt

theorem wide (a : Same old h 6 d 1) (sd : d≤2) : Same old h 6 0 3 :=
  ⟨fun _ sa _ _ sk ne=>a.gr _ sa _ _ sk (by omega),a.other⟩

theorem nextFlags (sc : Const ρ) (f : Flags old H u) (s : Same old h 6 d k) : Flags h H u := by
  have e :=s.gr 11 (sc.space.down (by decide))
  exact ⟨fun i mi=>(e i 0 small_zero (.inl (by decide))).trans (f.flip i mi),
    fun i mi=>(e i 1 (sc.space.down (by decide)) (.inl (by decide))).trans (f.basis i mi)⟩

theorem prepare (a : Config ρ (span u) (reserve H.board).cs.length t)
    (even : u.m%2=0) (f : Flags old H u) :
    ∃h,Exec old ρ setup h (budget (span u) (reserve H.board).cs.length) ∧
      Same old h 6 0 3 ∧ Controls h H u := by
  obtain ⟨g,e,sg,ok⟩:=load (old:=old) a (fun _=>0) 0 (by decide) .zero 1
    (fun _ _ _ _=>⟨.zero,fits_zero⟩)
  obtain ⟨g₁,e₁,s₁,m⟩:=fieldsAt a ok
  have s:=sg.after s₁
  have p:=nextFlags a.toConst f s
  obtain ⟨g₂,e₂,s₂,m₂⟩:=load (old:=g₁) a (polarity H) 1 (by decide) (signOf 0) 28 (by
    intro i mi y r
    have sc : Const (bind ρ .outer i) := ⟨a.one,a.neg,a.space⟩
    have si : atReg (bind ρ .outer i) .outer i :=one_bound (a.spanReg.small.down (by omega))
    exact ⟨signed sc si (by decide) r (p.flip i mi),sc.fits (by unfold polarity;split <;>decide)⟩)
  have p' :=nextFlags a.toConst p s₂
  obtain ⟨g₃,e₃,s₃,m₃⟩:=load (old:=g₂) a (amplitude H) 2 (by decide) amp 67 (by
    intro i mi y r
    have sc : Const (bind ρ .outer i) := ⟨a.one,a.neg,a.space⟩
    have si : atReg (bind ρ .outer i) .outer i :=one_bound (a.spanReg.small.down (by omega))
    exact amplitudeAt sc si mi r p')
  let y:=put g₃ .gram 6 (span u+1) 2 0
  have sz:=a.room.down (show span u+1≤t+1 by have:=a.full;omega)
  have e₄ : Exec g₃ ρ clear y 23 :=
    .store (a.toConst.literal _ (by decide)) (Ingest.Const.incAt a.toConst _ a.spanReg sz)
      (a.toConst.literal _ (by decide)) zero_read
  have keep : Same old y 6 0 3 := ((wide s (by decide)).after (wide s₂ (by decide))).after
    (wide (s₃.after (Same.id.add (i:=0) (by decide) _)) (by decide))
  have sh : Same g₂ y 6 2 1 :=s₃.add (i:=0) (by decide) _
  have six : Small b 6:=a.space.down (by decide)
  have two : Small b 2:=a.space.down (by decide)
  refine ⟨y,?_,keep,?_,?_,?_⟩
  · unfold budget
    rw [show ∀m n : Nat,(4+n*22)+(4+m*55)+(4+n*51+(4+n*92)+23)=
      4+n*22+(4+m*55+(4+n*51+(4+n*92+23))) from by intros;omega]
    exact .both e (.both e₁ (.both e₂ (.both e₃ e₄)))
  · intro i mi
    rw [sh.gr 6 six _ _ small_zero (by decide),s₂.gr 6 six _ _ small_zero (by decide),m i mi]
  · intro i mi
    rw [sh.gr 6 six _ _ (two.down (by decide)) (by decide),m₂ i mi]
  intro l le
  have eq:=totalColumns u even
  have sl : Small b (2*l+1):=sz.down (by omega)
  unfold y
  rw [read_put _ _ _ six sl two _ _ _ fits_zero]
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · rw [ite_eq_right (by omega),m₃ _ (by omega)]
    unfold amplitude amount ForestLine.coeff bit
    simp only [lt,true_and];split <;>grind
  rw [ite_eq_left (by simp [eq]),amount,ite_eq_right (by omega)]

#print axioms prepare

end Switch
end Carry
end Salary
end WordRAM.Native.Low32

