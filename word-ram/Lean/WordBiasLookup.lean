import WordBiasAttached
import WordBiasAtom
import WordGaugeLive
import WordGaugeAwake
import WordGaugePaint
import WordFieldRosterCPU
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

open Low32 (Const)
open Low32.Ingest (dir bit)
open Low32.Chrono (Index tracks)
open Low32.Chrono.Tint (number)
open Low32.Chrono.Relay (Live)
open Low32.Salary.Roster.Journal (Placed)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

private theorem narrow {i:Nat} (a:Fits b (i:Int)) : Small b i:=a

def freshKey : Expr := .load .gram (lit 14) (lit 2) .zero
def firstEnd : Expr := .load .gram (lit 2) (.reg .ti) .zero
def lastEnd : Expr := .load .gram (lit 2) (.reg .ti) (.reg .labels)
def freshEnd : Expr := .test (.load .gram (lit 7) (.reg .ti) firstEnd) lastEnd firstEnd
def tipBlock : Expr := .load .gram (lit 8) .zero (.add (.reg .old) (.reg .scale))
def freshParent : Expr := .add (.load .gram (lit 8) (lit 4) tipBlock) (.reg .labels)

theorem fetchKey {xs:List Nat} (cn:Const ρ) (top:Placed h₀ post') (head:post'.book.cs=k::xs) :
    Eval h₀ ρ freshKey k 36 ∧ Small b k:=by
  have eq:get h₀ .gram 14 2 0=k:=by
    have p:=top.keys
    rw [head] at p
    exact p 0 (by simp)
  have v:Eval h₀ ρ freshKey (get h₀ .gram 14 2 0) 36:=
    .load (cn.literal 14 (by decide)) (cn.literal 2 (by decide)) zero_read
  rw [eq] at v
  exact ⟨v,narrow (by rw [←eq];exact Subtype.property _)⟩

theorem fetchEnd (cn:Const ρ) (key:atReg ρ .ti k)
    (ix:Index h₀ N post'.book) (mk:k∈post'.book.cs)
    (lf:(post'.book.link k).1<N) :
    Eval h₀ ρ freshEnd (dir (tip post'.book k)) 34 ∧ Small b (dir (tip post'.book k)) := by
  let w:=post'.book
  have left:Eval h₀ ρ firstEnd (dir (w.link k).1) 8:=by
    rw [←ix.first _ mk];exact .load (cn.literal 2 (by decide)) (var_read key) zero_read
  have right:Eval h₀ ρ lastEnd (dir (w.link k).2) 8:=by
    rw [←ix.last _ mk];exact .load (cn.literal 2 (by decide)) (var_read key) (var_read cn.one)
  have cond:Eval h₀ ρ (.load .gram (lit 7) (.reg .ti) firstEnd) (bit (w.sets k (w.link k).1)) 25:=by
    rw [←ix.bits _ mk _ lf]
    exact .load (cn.literal 7 (by decide)) (var_read key) left
  unfold tip
  split
  next e =>
    exact ⟨.no cond (by simp [bit,w,e]) left,narrow (by rw [←ix.first _ mk];exact Subtype.property _)⟩
  next e =>
    have c:bit (w.sets k (w.link k).1)=0:=by simp [bit,w,e]
    rw [c] at cond
    exact ⟨.yes cond right,narrow (by rw [←ix.last _ mk];exact Subtype.property _)⟩

theorem fetchParent (cn:Const ρ) (idx:atReg ρ .old (dir (tip post'.book k)))
    (mk:k∈post'.book.cs) (ok':Ready sc u post') (a₀:Attached a.line post'.line post'.book k)
    (map:tracks h₀ 0 N (number post'.line.desk)) (live:Live h₀ N post'.line.desk.s)
    (bound:tip post'.book k<N) (room:Small b (parent post'.line (tip post'.book k)+1)) :
    Eval h₀ ρ freshParent (dir (parent post'.line (tip post'.book k))) 51 := by
  let d:=tip post'.book k
  let D:=post'.line.desk
  have pr : Eval h₀ ρ (.add (.reg .old) (.reg .scale)) d 3 := by
    have e: ((dir d:Nat):Int)+ -1=d:=by unfold dir;omega
    have v:=Eval.add (h:=h₀) (var_read idx) (var_read cn.neg)
      (by rw [e];exact nat_fits (idx.small.down (by unfold dir;omega)))
    rwa [e] at v
  have b₀:Eval h₀ ρ tipBlock (D.s.g.block d+1:Nat) 22:=by
    have eq:=map d bound
    rw [number,ite_eq_left (tipIdle ok' mk).1] at eq
    rw [←eq]
    exact .load (cn.literal 8 (by decide)) zero_read pr
  obtain ⟨i,s,g⟩:=a₀.witness
  obtain ⟨r,ep⟩:=a₀.before
  have v:=live.valid _ s
  have rr:=live.room _ s
  rw [g] at rr v
  rw [ep] at v
  have e:get h₀ .gram 8 4 (D.s.g.block d+1)=parent post'.line d:= by
    rw [live.toTable.read rr,Low32.Salary.parent,Station.father]
    change ((Low32.Chrono.Relay.parent h₀ (post'.line.desk.s.g.block (tip post'.book k))):Int)=_
    rw [v,ep];rfl
  have val:Eval h₀ ρ (.load .gram (lit 8) (lit 4) tipBlock) (parent post'.line d) 49:=by
    rw [←e];exact .load (cn.literal 8 (by decide)) (cn.literal 4 (by decide)) b₀
  rw [dir,Int.natCast_add]
  exact .add val (var_read cn.one) (by simpa only [Int.natCast_add,Int.natCast_one] using nat_fits room)

#print axioms fetchParent
end Bias
end WordRAM.Native
