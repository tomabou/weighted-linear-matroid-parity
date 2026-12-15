import WordRosterTurn
import WordGaugeFlow
import WordSalaryRevive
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

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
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

def read0 (d : Nat) : Expr:=.load .gram (lit 5) .zero (lit d)
def clear (d : Nat) : Cmd:=.store .gram (lit 5) .zero (lit d) .zero
def emit (d : Nat) (x y : Expr) : Cmd:=
  .both (.store .gram (lit 5) (.add (read0 d) (.reg .labels)) (lit d) x)
    (.store .gram (lit 5) .zero (lit d) (.add (read0 d) y))

structure Tape (h : Mem b) (d : Nat) (xs : List Nat) : Prop where
  count : get h .gram 5 0 d=xs.length
  data : ∀j<xs.length,get h .gram 5 (j+1) d=atAxis xs j

theorem read (a : Const ρ) (md : d≤9) (p : Tape h d xs) :
    Eval h ρ (read0 d) xs.length (14+2*d):=by
  rw [←p.count,show 14+2*d=11+1+(1+2*d)+1 by omega]
  exact .load (a.literal 5 (by decide)) zero_read (a.literal d (by omega))

theorem reset (a : Const ρ) (md : d≤9) (h : Mem b) :
    ∃g,Exec h ρ (clear d) g (15+2*d) ∧ Same h g 5 d 1 ∧ Tape g d [] := by
  rw [show 15+2*d=11+1+(1+2*d)+1+1 by omega]
  exact ⟨_,.store (a.literal 5 (by decide)) zero_read (a.literal d (by omega)) zero_read,
    Same.id.add (i:=0) (by decide) _,written (a.space.down (by decide)) small_zero (a.space.down (by omega)) fits_zero,by simp⟩

theorem step {flag : Bool} (a : Const ρ) (md : d≤9) (p : Tape h d xs)
    (more : Small b (xs.length+1))
    (x : Billable h ρ a₀ i l) (siz : Small b i)
    (y : ∀g,Same h g 5 d 1→Billable g ρ a₁ flag.toNat k) :
    ∃g fee,Exec h ρ (emit d a₀ a₁) g fee ∧ fee≤l+k+130 ∧
      Same h g 5 d 1 ∧ Tape g d (xs++if flag then [i] else []) := by
  obtain ⟨t,rd,le⟩:=x
  have pos : Eval h ρ (.add (read0 d) (.reg .labels)) (xs.length+1:Nat) (14+2*d+1+1):=by
    rw [Int.natCast_add]
    exact .add (read a md p) (var_read (show atReg ρ .labels (1:Nat) from a.one))
      (by rw [←Int.natCast_add];exact nat_fits more)
  let g:=put h .gram 5 (xs.length+1) d i
  have first : Exec h ρ (.store .gram (lit 5) (.add (read0 d) (.reg .labels)) (lit d) a₀)
      g (11+(14+2*d+1+1)+(1+2*d)+t+1):=
    .store (a.literal _ (by decide)) pos (a.literal d (by omega)) rd
  have same : Same h g 5 d 1:=Same.id.add (i:=0) (by decide) _
  have five:=a.space.down (show 5≤66 by decide)
  have dst:=a.space.down (show d≤66 by omega)
  have hold (j : Nat) (lt : j≤xs.length) : get g .gram 5 j d=get h .gram 5 j d := by
    unfold g
    rw [read_put _ _ _ five (more.down (by omega)) dst _ _ _ (nat_fits siz),ite_eq_right (by omega)]
  have old : Tape g d xs:=⟨(hold 0 (by omega)).trans p.count,fun j l=>(hold _ l).trans (p.data _ l)⟩
  obtain ⟨t',r,lim⟩:=y g same
  let L:=xs++if flag then [i] else []
  have num : L.length=xs.length+flag.toNat:=by cases flag<;>simp [L]
  have sl : Small b L.length:=more.down (by rw [num];cases flag <;>simp)
  have add : Eval g ρ (.add (read0 d) a₁) L.length (14+2*d+t'+1):=by
    rw [num,Int.natCast_add]
    exact .add (read a md old) r (by rw [←Int.natCast_add,←num];exact nat_fits sl)
  refine ⟨_,_,.both first (.store (a.literal 5 (by decide)) zero_read (a.literal d (by omega)) add),
    by omega,same.add (i:=0) (by decide) _,written five small_zero dst (nat_fits sl),?_⟩
  intro j mj
  change j<L.length at mj
  rw [read_put _ _ _ five (sl.down mj) dst _ _ _ (nat_fits sl),ite_eq_right (by omega)]
  by_cases previous : j<xs.length
  · rw [old.data _ previous]
    unfold atAxis;rw [List.getElem?_append_left previous]
  have e : flag=true:=by apply Classical.byContradiction;intro no;rw [Bool.eq_false_iff.mpr no] at num;simp only [Bool.toNat_false] at num;omega
  have eq : j=xs.length:=by rw [e] at num;simp only [Bool.toNat_true] at num;omega
  rw [eq,e]
  simp only [ite_true,atAxis,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
    List.getElem?_cons_zero,Option.getD_some]
  exact written five more dst (nat_fits siz)


def Segment (old : Mem b) (ρ : Env b) (d : Nat) (xs : List Nat)
    (f : Nat→Nat) (pick : Nat→Bool) (a₀ a₁ : Expr) (p q : Nat) :=
  ∀j<xs.length, ∀g, Same old g 5 d 1 →
    Billable g (bind ρ .outer j) a₀ (f (atAxis xs j)) p ∧ Small b (f (atAxis xs j)) ∧
    Billable g (bind ρ .outer j) a₁ (pick (atAxis xs j)).toNat q

theorem walk (ok : Const ρ) (md : d≤9) (start : Tape h d ys)
    (room : Small b (ys.length+xs.length)) (s : Same old h 5 d 1)
    (spec : Segment old ρ d xs f pick a₀ a₁ p q)
    {a₂ : Expr} {cost : Nat} (count : Eval h ρ a₂ xs.length cost) :
    ∃g fee, Exec h ρ (.loop .outer a₂ (emit d a₀ a₁)) g fee ∧
      fee≤cost+3+(p+q+133)*xs.length ∧ Same old g 5 d 1 ∧
      Tape g d (ys++(xs.filter pick).map f) := by
  have go (j : Nat) (mj : j≤xs.length) :
      ∃g fee, Steps h ρ .outer (emit d a₀ a₁) j g fee ∧
        fee≤1+(p+q+133)*j ∧ Same old g 5 d 1 ∧
        Tape g d (ys++((xs.take j).filter pick).map f):=by
    induction j with
    | zero=>simp only [List.take_zero,List.filter_nil,List.map_nil,List.append_nil];exact ⟨_,_,.start,by omega,s,start⟩
    | succ j ih=>
      obtain ⟨g,k,ev,bill,z,tape⟩:=ih (by omega)
      have ready : Const (bind ρ .outer j):=⟨ok.one,ok.neg,ok.space⟩
      have lim : Small b ((ys++((xs.take j).filter pick).map f).length+1):= by
        apply room.down
        rw [List.length_append,List.length_map]
        have le:=List.length_filter_le pick (xs.take j)
        rw [List.length_take] at le
        omega
      obtain ⟨x,sm,_⟩:=spec j mj g z
      obtain ⟨G,t,r,le,s',y⟩:=step (flag:=pick (atAxis xs j)) ready md tape lim x sm
        (fun _ st=>(spec j mj _ (z.after st)).2.2)
      have move : xs.take (j+1)=xs.take j++[atAxis xs j]:=by
        rw [List.take_add_one,List.getElem?_eq_getElem (show j<xs.length from mj),Cash.axis_eq mj];rfl
      rw [move,List.filter_append,List.map_append,←List.append_assoc]
      refine ⟨_,_,.step ev (room.down (by omega)) r,by rw [Nat.mul_succ];omega,z.after s',?_⟩
      simpa only [List.filter_cons,List.filter_nil,apply_ite (List.map f),List.map_cons,List.map_nil] using y
  obtain ⟨g,fee,r,le,fm,t⟩:=go _ (Nat.le_refl _)
  rw [List.take_length] at t
  exact ⟨_,_,.loop count r,by omega,fm,t⟩

#print axioms walk


end Roster
end Salary
end WordRAM.Native.Low32

