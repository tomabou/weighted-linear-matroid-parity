import WordFieldRosterTune

namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 560000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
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

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)

variable {A : Desk F P} {e₂ : Expr}

def tag : Option Nat → Nat
  | none => 0
  | some j => j+1

structure SeenAt (h : Mem b) (N : Nat) (x : Sheet F P) : Prop where
  idx : Chrono.Index h N x.book
  live : ∀k∈x.book.cs,(x.book.link k).1<N ∧ (x.book.link k).2<N
  block : ∀k∈x.book.cs,get h .gram 8 0 (x.book.link k).1=
      (x.line.desk.s.g.block (x.book.link k).1+1:Nat)
  marks : ∀k∈x.book.cs,get h .gram 8 18 (x.line.desk.s.g.block (x.book.link k).1+1)=
      tag (x.line.mark (x.line.desk.s.g.block (x.book.link k).1))
  plus : ∀k∈x.book.cs,∀i,i=(x.book.link k).1 ∨ i=(x.book.link k).2→get h .gram 8 15 i=bit (decide (x.line.desk.s.g.role i=.plus))

def side (e : Expr) (d : Nat) := Expr.load .gram (lit 2) e (lit d)
def unshift (e : Expr) := Expr.add e (.reg .scale)
def tagAt (e : Expr) := Expr.load .gram (lit 8) (lit 18)
  (.load .gram (lit 8) (lit 0) (unshift (side e 0)))
def member (e : Expr) := Expr.load .gram (lit 7) e (side e 0)
def pairAt (e : Expr) (z : Bool) :=
  if z then iteE (member e) (side e 0) (side e 1) else iteE (member e) (side e 1) (side e 0)
def positive (e : Expr) (d : Nat) := Expr.load .gram (lit 8) (lit 15) (unshift (side e d))
def check (e : Expr) : Expr :=
  iteE (Tint.eq (tagAt e) (side e 0)) (positive e 0)
    (andE (Tint.eq (tagAt e) (side e 1)) (positive e 1))

theorem gram {α β γ : Expr} (i₁ : Reads h ρ α i) (i₂ : Reads h ρ β j) (i₃ : Reads h ρ γ k) :
    Reads h ρ (.load .gram α β γ) (get h .gram i j k):=by
  obtain ⟨_,a,l⟩:=i₁
  obtain ⟨_,b,m⟩:=i₂
  obtain ⟨_,c,n⟩:=i₃
  exact ⟨_,.load a b c,by rw [Tint.load];omega⟩

theorem literal (a : Const ρ) (t : Nat) (cap : t≤33) : Reads h ρ (lit t) t :=
  .raw (a.literal t (by omega)) (by revert t;decide)

theorem down (a : Const ρ) (d : Reads h ρ e (dir i)) (sm : Small b i) :
    Reads h ρ (unshift e) i := by
  have eq : (dir i:Int) + -1=i:=by unfold dir;omega
  have v:=d.added (.reg a.neg) (by rw [eq];exact nat_fits sm)
  rw [eq] at v;exact v

theorem pair (a : Const ρ) (src : SeenAt h N x) (key : Reads h ρ e k) (mk : k∈x.book.cs) :
    Reads h ρ (side e 0) (dir (x.book.link k).1) ∧
    Reads h ρ (side e 1) (dir (x.book.link k).2):=by
  rw [←src.idx.first k mk,←src.idx.last k mk]
  exact ⟨gram (literal a _ (by decide)) key (literal a _ (by decide)),
         gram (literal a _ (by decide)) key (literal a _ (by decide))⟩

theorem legs (a : Const ρ) (src : SeenAt h N x) (key : Reads h ρ e k) (mk : k∈x.book.cs) :
    Reads h ρ (pairAt e true) (dir (Reopen.tip x.book k)) ∧
    Reads h ρ (pairAt e false) (dir (Reopen.bud x.book k)):=by
  obtain ⟨l,r⟩:=pair a src key mk
  have f := gram (literal a 7 (by decide)) key l
  rw [src.idx.bits _ mk _ (src.live _ mk).1] at f
  constructor
  · exact f.ite (fun v=>by rw [Reopen.tip,ite_eq_left v];exact l)
      (fun v=>by rw [Reopen.tip,ite_eq_right (by simp [v])];exact r)
  exact f.ite (fun v=>by rw [Reopen.bud,ite_eq_left v];exact r)
    (fun v=>by rw [Reopen.bud,ite_eq_right (by simp [v])];exact l)

theorem holds (a : Const ρ) (src : SeenAt h N x) (n : Small b N)
    (key : Reads h ρ e k) (mk : k∈x.book.cs) :
    Reads h ρ (check e) (bit (falling x k)):=by
  obtain ⟨l,r⟩:=pair a src key mk
  obtain ⟨sl,sr⟩:=src.live k mk
  have lt:=down a l (n.down (Nat.le_of_lt sl))
  have rt:=down a r (n.down (Nat.le_of_lt sr))
  have old:=gram (literal a 8 (by decide)) (literal a 0 (by decide)) lt
  rw [src.block _ mk] at old
  have g:=gram (literal a 8 (by decide)) (literal a 18 (by decide)) old
  rw [src.marks _ mk] at g
  have small : Small b (tag (x.line.mark (x.line.desk.s.g.block (x.book.link k).1))):=by
    have q : Fits b (get h .gram 8 18 (x.line.desk.s.g.block (x.book.link k).1+1)):=Subtype.property _
    rw [src.marks _ mk] at q;exact q
  have left:=Reads.equal a g l small (n.down sl)
  have right:=Reads.equal a g r small (n.down sr)
  have pl:=gram (literal a 8 (by decide)) (literal a 15 (by decide)) lt
  have pr:=gram (literal a 8 (by decide)) (literal a 15 (by decide)) rt
  rw [src.plus _ mk _ (.inl rfl)] at pl;rw [src.plus _ mk _ (.inr rfl)] at pr
  refine left.ite (fun eq=>?_) (fun no=>?_)
  · have yes:=_root_.of_decide_eq_true eq
    unfold falling Books.falling
    cases d:x.line.mark (x.line.desk.s.g.block (x.book.link k).1) with
    | none=>simp [d,tag,dir] at yes
    | some j =>
      simp only [d,tag,dir,Nat.succ.injEq] at yes
      rw [yes];simpa [positive] using pl
  have done:=right.conj pr
  have dec:=_root_.of_decide_eq_false no
  unfold falling Books.falling
  cases d:x.line.mark (x.line.desk.s.g.block (x.book.link k).1) with
  | none=>simpa [positive,tagAt,d,tag,dir] using done
  | some j=>
    simp [d,tag,dir] at dec
    by_cases hit : j=(x.book.link k).2
    · subst j;simpa [positive,tagAt,d,tag,dir] using done
    simpa [positive,tagAt,d,tag,dir,dec,hit] using done

#print axioms holds
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
