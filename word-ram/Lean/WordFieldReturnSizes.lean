import WordFieldReturnPaint
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size

open WordOrbit.Address (initial)
open Decode (side table Data Pad)
open Flat (atAxis)
variable {flag:Bool} {o:Nat}

open Salary.Roster.Journal (Placed Shield)
open Reentry (Chart)
open Bias.Pay (Current)

open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordBootGate (save ownEnv)
open Reentry (Restarted ReadyFile)
open Centers (Control)
open Native (TripleTable)
variable {w₀ K pc:Nat} {V:Store} {M:Nat→Int}

structure Sizes (c:Cursor sc u) : Prop where
  split : T₀ c=2*(grand u+C₀ c)
  budget : Reentry.size c=5*(grand u+C₀ c)+2
  rank : (after c).line.desk.shelf.B.length=u.m
  width : (after c).line.desk.shelf.N.length+u.m=2*grand u
  rows : (after c).line.desk.shelf.rows.length=u.m+C₀ c
  cols : (after c).line.desk.shelf.rows.length+(after c).line.desk.shelf.cols.length=T₀ c
  dim : u.n+3*u.m=2*grand u
  bound : T₀ c≤6*grand u

theorem sizes (c:Cursor sc u):Sizes c:=by
  obtain ⟨ok,_,_,act⟩:=(WordRelative.Source.cycle c).2.2.2.2
  have st:PortChart.Exit.Station sc u (after c).line (after c).book:=ok.state.mounted.st
  have dim:=PortController.totalColumns u ok.state.even
  have rank:(after c).line.desk.shelf.B.length=u.m:=by simpa [Input.rows] using st.armed.ready.table.real.1
  have b:T₀ c≤6*grand u:=by rw [←total];exact (ok.state.bounded act).2
  have x:=total c
  simp only [axes,Shelf.axes,List.length_append] at x
  have split:T₀ c=2*(grand u+C₀ c):=by change span u+2*C₀ c=_;omega
  refine ⟨split,?_,rank,?_,?_,x,dim.symm,b⟩
  · change T₀ c+2+grand u+C₀ c+T₀ c=_
    omega
  · have part:=st.armed.ready.table.part.length_eq
    rw [ParityLayout.ends_len,RoundState.realCount _ ok.state.even,List.length_append] at part
    omega
  have row := congrArg List.length st.escrow.layout.1
  simp only [ParityLayout.dr,Books.ds,List.length_map,cs] at row
  rw [Shelf.rows,List.length_append,rank,row]

def diff (x y:Reg):Expr:=.add (.reg x) (.mul (.reg .scale) (.reg y))
def plus (x y:Reg):Expr:=.add (.reg x) (.reg y)

theorem difference {d:Nat} {s t:Reg} (cn:Const ρ) (x:atReg ρ s m) (y:atReg ρ t n)
    (eq:d+n=m):Eval h ρ (diff s t) d 5:=by
  have neg:=Eval.mul (h:=h) (var_read cn.neg) (var_read y)
    (by have:=y.fit;unfold Fits at *;omega)
  have z:=Eval.add (var_read x) neg (by have:=x.fit;unfold Fits at *;omega)
  rw [show (m:Int)+ -1*n=d by omega] at z
  exact z

theorem addAt {d:Nat} {s t:Reg} (x:atReg ρ s m) (y:atReg ρ t n)
    (eq:m+n=d) (room:Small b d):Eval h ρ (plus s t) d 3:=by
  rw [←eq,Int.natCast_add]
  exact .add (var_read x) (var_read y) (by rw [←Int.natCast_add,eq];exact nat_fits room)

def countE:=Expr.quot (.add (.reg .hit) (lit (-2))) (lit 5)
def rankE:=Expr.quot (.add (plus .blocks .blocks) (.mul (.reg .scale)
    (.quot (.reg .terms) (.reg .outer)))) (lit 3)

theorem pairCount (a:Const ρ) (src:atReg ρ .hit (Reentry.size c)):
    Eval h ρ countE (grand u+C₀ c:Nat) 19:=by
  have eq:=(sizes c).budget
  have d:=Eval.add (h:=h) (var_read src) (a.literal (-2) (by decide))
    (by have:=src.fit;unfold Fits at *;omega)
  exact .quot d (a.literal 5 (by decide)) (by decide) (by omega)
    (nat_fits (src.small.down (by omega)))

theorem rank (a:Const ρ) (cn:atReg ρ .terms (physical u.n))
    (lit64:atReg ρ .outer 64) (g:atReg ρ .blocks (grand u)) (dim:u.n+3*u.m=2*grand u)
    (sm:2*grand u≤physical u.n) :
    Eval h ρ rankE u.m 17:=by
  have n:Eval h ρ (.quot (.reg .terms) (.reg .outer)) u.n 3:=.quot
    (var_read cn) (var_read lit64) (by decide) (by unfold physical;omega)
    (nat_fits (cn.small.down (by unfold physical;omega)))
  have e:=Eval.add (h:=h) (var_read g) (var_read g)
    (by have:=cn.small;unfold Small at this;unfold Fits;omega)
  have d:=Eval.mul (var_read a.neg) n (by
    have:=cn.small;unfold Small physical at this;unfold Fits;omega)
  refine .quot (.add e d ?_) (a.literal _ (by decide)) (by decide) ?_ (nat_fits (cn.small.down ?_))
  all_goals first | omega | (have:=cn.small;unfold Small at this;unfold Fits;omega)

#print axioms rank
#print axioms sizes

end Tint.Return
end WordRAM.Native.Low32.Chrono

