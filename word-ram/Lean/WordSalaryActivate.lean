import WordSalarySelect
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



namespace Select
open Codegen (Billable Plan Header)
open Cash (Given Dir)
open Flat (atAxis axis_mem)
variable {p q j d : Nat} {e : Expr} {f : Nat→Plan} {pred : Nat→Bool}

variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {xs : Inputs}
open Ordinary (next)
structure Setup (ρ : Env b) (n r m o : Nat) : Prop extends Const ρ where
  start : atReg ρ .outer r
  size : atReg ρ .terms m
  span : atReg ρ .inner (n+1)
  coin : atReg ρ .hit o
  room : Small b (r+2*m)

def doubled : Expr := .add (.reg .tj) (.reg .tj)
def step1 (σ : State b f₀) := Ordinary.next σ
def step2 (σ : State b f₀) := Ordinary.next (step1 σ)
def step3 (σ : State b f₀) := Ordinary.next (step2 σ)
def step4 (σ : State b f₀) := Ordinary.next (step3 σ)
def set (ρ : Env b) (m : Nat) := bind (bind ρ .tj m) .ti (2*m:Nat)

structure Layout (prog : List Code) (σ : State b f₀) (xs : Inputs) : Prop where
  prep : fetch prog σ=.execute false xs.collect
  count : fetch prog (step1 σ)=.compute false .tj box
  twice : fetch prog (step2 σ)=.compute false .ti doubled
  apply : fetch prog (step3 σ)=.execute false Cash.work

theorem launch (lay : Layout prog σ xs)
    (s : Setup file.env n r L.length o) (sp : Spec file.main file.env L xs f pred) :
    ∃g cost,Run C I prog ⟨σ,file⟩ (.step ⟨step3 σ,{file with main:=g,env:=set file.env (L.filter pred).length}⟩) cost ∧
      cost≤73+1583*L.length ∧ Stable file.main g ∧
      Given g (L.filter pred) f ∧ Header (set file.env (L.filter pred).length) n r (L.filter pred).length o := by
  let m:=(L.filter pred).length
  obtain ⟨g,fee,ex,le,k,d,cnt⟩:=compile s.toConst s.size sp
  let a:={file with main:=g}
  let b₀:={a with env:=bind a.env .tj m}
  have t₀ : Tick C I prog ⟨σ,file⟩ (.step ⟨step1 σ,a⟩) (fee+1) := by
    unfold Tick;rw [lay.prep];exact .execute ex
  have t₁ : Tick C I prog ⟨step1 σ,a⟩ (.step ⟨step2 σ,b₀⟩) 32 := by
    unfold Tick;rw [lay.count];exact .compute (cnt.read s.toConst) (nat_fits cnt.tiny)
  have room : Small b (r+2*m):=s.room.down (by
    have h : m≤L.length:=List.length_filter_le pred L
    omega)
  have fit : Small b (2*m):=room.down (by omega)
  have t : atReg b₀.env .tj m:=one_bound cnt.tiny
  have add : Eval g b₀.env doubled (2*m:Nat) 3 := by
    have p:=nat_fits fit
    rw [Nat.two_mul,Int.natCast_add] at p ⊢
    exact .add (var_read t) (var_read t) p
  have t₂ : Tick C I prog ⟨step2 σ,b₀⟩ (.step ⟨step3 σ,{file with main:=g,env:=set file.env m}⟩) 5 := by
    unfold Tick;rw [lay.twice];exact .compute add (nat_fits fit)
  refine ⟨_,_,.more t₀ (.more t₁ (.one t₂)),by omega,k,d,⟨⟨?_,?_,s.space⟩,?_,one_bound fit,?_⟩,
    one_saved t (by decide),?_,room⟩
  · exact one_saved (one_saved s.one (by decide)) (by decide)
  · exact one_saved (one_saved s.neg (by decide)) (by decide)
  · exact one_saved (one_saved s.start (by decide)) (by decide)
  · exact one_saved (one_saved s.span (by decide)) (by decide)
  exact one_saved (one_saved s.coin (by decide)) (by decide)

theorem Stable.keep (p : Stable old h) (v : Has sc old n i X) : Has sc h n i X := by
  obtain ⟨α,z,sh⟩:=v.present
  exact ⟨α,⟨z.addr,fun l ml=>(p.safe _ small_zero (by decide) i l).trans (z.read _ ml),z.bound⟩,sh⟩

theorem Stable.live (p : Stable old h) (a : Const ρ) (v : Cash.Live sc old n r x dir) :
    Cash.Live sc h n r x dir :=
  ⟨⟨fun i mi=>⟨(v.ready.1 i mi).1,p.keep (v.ready.1 i mi).2⟩,v.ready.2.1,p.keep v.ready.2.2⟩,
     fun i mi=>(p.safe 10 (a.space.down (by decide)) (by decide) i 0).trans (v.alias i mi)⟩

def tariff (n m k : Nat) := 74+1583*m+Cash.pay n k

theorem advance (lay : Layout prog σ edits)
    (step : Debit a D y E bill) (en : Enabled T sc u x) (room : Small b (PortBill.physical u.n))
    (s : Setup file.env n r (axes y).length o)
    (posted : Posting file.main x y send)
    (pre : Cash.Live sc file.main n r x dir)
    (coin : o<r ∧ Has sc file.main n o (now y))
    (agent : ∀i∈axes y,i∉axes x → send (parent y.line i)<r ∧
      Has sc file.main n (send (parent y.line i)) (Raw.offset x (parent y.line i))) :
    ∃h fee,Run C I prog ⟨σ,file⟩
      (.step ⟨step4 σ,{file with main:=h,env:=set file.env (changed x y).length}⟩) fee ∧
      Cash.Live sc h n (r+2*(changed x y).length) y (Salary.after x y dir r) ∧
      h .digit=file.main .digit ∧ fee≤tariff n (axes y).length (changed x y).length := by
  obtain ⟨g,_,run,le,k,d,hdr⟩:=launch (C:=C) (I:=I) lay s (Select.posted s.toConst s.size posted pre.alias)
  let call:={file with main:=g,env:=set file.env (changed x y).length}
  obtain ⟨h,_,v,st,lv,le'⟩:=Cash.advance (C:=C) (I:=I) (file:=call) step en room hdr d
    (k.live s.toConst pre) ⟨coin.1,k.keep coin.2⟩
    (fun i mi no=>⟨(agent i mi no).1,k.keep (agent i mi no).2⟩) lay.apply
  exact ⟨h,_,run.append v,lv,st.other.trans k.dig,by unfold tariff;omega⟩

#print axioms advance

theorem initial (lay : Layout prog σ starts)
    (ok : Ready sc u x) (s : Setup file.env n r (axes x).length o)
    (roster : Roster file.main x) (ready : ∀i∈axes x,get file.main .gram 11 i 3=slope x i)
    (pre : InputAt sc n x file.main (fun i=>i+1) r 0)
    (coin : o<r ∧ Has sc file.main n o (now x)) :
    ∃h fee,Run C I prog ⟨σ,file⟩
      (.step ⟨step4 σ,{file with main:=h,env:=set file.env (axes x).length}⟩) fee ∧
      Cash.Live sc h n (r+2*(axes x).length) x (pick (axes x) r) ∧
      h .digit=file.main .digit ∧ fee≤tariff n (axes x).length (axes x).length := by
  have slots (i : Nat) (mi : i∈axes x) : Small b (i+1):=s.room.down (by have:= (pre.base i mi).1;omega)
  have r₀:=launch (C:=C) (I:=I) lay s (start s.toConst s.size roster slots ready)
  rw [show (axes x).filter (fun _=>true)=axes x from List.filter_eq_self.mpr (fun _ _=>rfl)] at r₀
  obtain ⟨g,_,run,le,k,d,hdr⟩:=r₀
  let call:={file with main:=g,env:=set file.env (axes x).length}
  have input : InputAt sc n x g (fun i=>i+1) r 0 :=
    ⟨fun i mi=>⟨(pre.base i mi).1,k.keep (pre.base i mi).2⟩,pre.zero.1,k.keep pre.zero.2⟩
  obtain ⟨h,_,v,st,lv,le'⟩:=Cash.initial (C:=C) (I:=I) (file:=call) ok hdr d input
    ⟨coin.1,k.keep coin.2⟩ lay.apply
  exact ⟨h,_,run.append v,lv,st.other.trans k.dig,by unfold tariff;omega⟩

theorem settle (lay : Layout prog σ stops)
    (ok : Ready sc u x) (s : Setup file.env n r (axes x).length o)
    (roster : Roster file.main x) (ready : ∀i∈axes x,get file.main .gram 11 i 2=slope x i)
    (pre : Cash.Live sc file.main n r x dir)
    (coin : o<r ∧ Has sc file.main n o (now x)) :
    ∃h fee,Run C I prog ⟨σ,file⟩
      (.step ⟨step4 σ,{file with main:=h,env:=set file.env (axes x).length}⟩) fee ∧
      Dir h (axes x) (pick (axes x) r) ∧
      InputAt sc n x h (pick (axes x) r) (r+2*(axes x).length) 0 ∧
      h .digit=file.main .digit ∧ fee≤tariff n (axes x).length (axes x).length := by
  have r₀:=launch (C:=C) (I:=I) lay s (stop s.toConst s.size roster pre.alias ready)
  rw [show (axes x).filter (fun _=>true)=axes x from List.filter_eq_self.mpr (fun _ _=>rfl)] at r₀
  obtain ⟨g,_,run,le,k,d,hdr⟩:=r₀
  let call:={file with main:=g,env:=set file.env (axes x).length}
  obtain ⟨h,_,v,st,loc,raw,le'⟩:=Cash.settle (C:=C) (I:=I) (file:=call) ok hdr d (k.live s.toConst pre)
    ⟨coin.1,k.keep coin.2⟩ lay.apply
  exact ⟨h,_,run.append v,loc,raw,st.other.trans k.dig,by unfold tariff;omega⟩

#print axioms initial
#print axioms settle

end Select
end Salary
end WordRAM.Native.Low32

