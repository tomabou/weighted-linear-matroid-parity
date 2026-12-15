import WordRosterCopy
import WordFieldRosterCPU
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

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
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



open Carry.Switch.Residual (Dues)
variable {N : Nat}



open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}

open Carry.Switch.Residual (complete reviveMore)
variable {dir : Nat→Nat}
open WordGram
open Repack.Active (sources)
variable {M : Nat→Int} {V : Store} {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int}
  {dec : Coord→Option Nat} {R width K : Nat} {G A out : File b}

namespace Previous

def arm (q : Bool) := Expr.add (.load .gram (lit 2) (label 2 .outer) (if q then .reg .labels else .zero)) (.reg .scale)
def tip (w : Books P) (q : Bool) (j : Nat) := if q then (w.link j).2 else (w.link j).1

theorem peers (a : Const ρ) (v : Chrono.Index old N w) (src : From old 2 w.cs)
    (size : Small b w.cs.length) (q : Bool) :
    Segment old ρ 8 w.cs (tip w q) (fun _=>true) (arm q) (.reg .labels) 45 1 := by
  intro j mj g s
  have idx : atReg (bind ρ .outer j) .outer j:=one_bound (size.down (by omega))
  have ok : Const (bind ρ .outer j):=⟨a.one,a.neg,a.space⟩
  have addr:=lookup ok idx src (by decide) mj s
  let k:=atAxis w.cs j
  have key : k∈w.cs:=Flat.axis_mem mj
  have read : get g .gram 2 k q.toNat=Ingest.dir (tip w q k):=by
    rw [otherSlot s (a.space.down (by decide)) (by decide)]
    cases q
    · exact v.first k key
    exact v.last k key
  have room : Small b (Ingest.dir (tip w q k)):=by
    have fit : Fits b (get g .gram 2 k q.toNat):=(g _ _ _ _).property
    rw [read] at fit;exact fit
  have digit : Eval g (bind ρ .outer j) (if q then .reg .labels else .zero) q.toNat 1:=by
    cases q
    · exact zero_read
    exact var_read ok.one
  have hit:=Eval.load (a:=.gram) (ok.literal 2 (by decide)) addr digit
  rw [read] at hit
  have val : Eval g (bind ρ .outer j) (arm q) (tip w q k) 45:=by
    rw [show (tip w q k:Int)= (Ingest.dir (tip w q k):Int)+ -1 by unfold Ingest.dir;omega]
    exact .add hit (var_read ok.neg) (room.down (by unfold Ingest.dir;omega))
  exact ⟨⟨_,val,by decide⟩,room.down (Nat.le_succ _),_,var_read ok.one,by decide⟩

theorem realsAt (a : Const ρ) (src : From old l xs) (small : l≤1) (size : Small b xs.length) :
    Segment old ρ 8 xs id (fun _=>true) (label l .outer) (.reg .labels) 34 1 := by
  intro j mj g s
  have idx : atReg (bind ρ .outer j) .outer j:=one_bound (size.down (by omega))
  have ok : Const (bind ρ .outer j):=⟨a.one,a.neg,a.space⟩
  have eq:=src j mj
  have fit : Fits b (get old .gram 14 l j):=(old _ _ _ _).property
  rw [eq] at fit
  exact ⟨⟨_,lookup ok idx src (by omega) mj s,by omega⟩,fit,_,var_read ok.one,by decide⟩

def copy (r : Reg) (e : Expr) := Cmd.loop .outer (.reg r) (emit 8 e (.reg .labels))
def listOld := Cmd.both (clear 8) (.both (copy .ti (label 0 .outer)) (.both (copy .inner (arm false))
  (.both (copy .tj (label 1 .outer)) (copy .inner (arm true)))))

theorem paste {r : Reg} (a : Const ρ) (start : Tape h 8 ys)
    (room : Small b (ys.length+xs.length)) (s : Same old h 5 8 1)
    (spec : Segment old ρ 8 xs f (fun _=>true) e (.reg .labels) p 1)
    (count : atReg ρ r xs.length) :
    ∃g fee, Exec h ρ (copy r e) g fee ∧
      fee≤4+(p+1+133)*xs.length ∧ Same old g 5 8 1 ∧
      Tape g 8 (ys++xs.map f) := by
  obtain ⟨g,t,v,le,z,q⟩:=walk a (by decide) start room s spec (var_read count)
  rw [show xs.filter (fun _=>true)=xs from List.filter_eq_self.mpr (by simp)] at q
  exact ⟨_,_,v,le,z,q⟩

theorem all (a : Registers ρ x.harvest u) (r : Ready sc u x)
    (src : Journal.Placed old x) (v : Chrono.Index old N x.book) :
    ∃g fee,Exec old ρ listOld g fee ∧ fee≤47+168*span u+358*x.book.cs.length ∧
      Same old g 5 8 1 ∧ Tape g 8 (axes x) := by
  have net:=Compact.Indexed.station r.state.mounted.st r.state.even
  have len:=net.real.length_eq
  rw [List.length_append,List.length_range] at len
  have bound : Small b (2*span u+2*x.book.cs.length+1):=a.room
  obtain ⟨g₀,e₀,s₀,t₀⟩:=reset a.toConst (show 8≤9 by decide) old
  obtain ⟨g₁,p₁,e₁,l₁,s₁,t₁⟩:=paste a.toConst t₀ (bound.down (by simp;omega)) s₀
    (realsAt a.toConst src.left (by decide) a.rows.small) a.rows
  obtain ⟨g₂,p₂,e₂,l₂,s₂,t₂⟩:=paste a.toConst t₁ (bound.down (by simp;omega)) s₁
    (peers a.toConst v src.keys a.keys.small false) a.keys
  obtain ⟨g₃,p₃,e₃,l₃,s₃,t₃⟩:=paste a.toConst t₂ (bound.down (by simp;omega)) s₂
    (realsAt a.toConst src.right (by decide) a.cols.small) a.cols
  obtain ⟨g₄,p₄,e₄,l₄,s₄,t₄⟩:=paste a.toConst t₃ (bound.down (by simp;omega)) s₃
    (peers a.toConst v src.keys a.keys.small true) a.keys
  refine ⟨_,_,.both e₀ (.both e₁ (.both e₂ (.both e₃ e₄))),by omega,s₄,?_⟩
  change Tape g₄ 8 x.line.desk.shelf.axes
  rw [Shelf.axes,Shelf.rows,Shelf.cols,net.layout.1,net.layout.2]
  rw [show tip x.book false=(fun j=>(x.book.link j).1) from rfl,
    show tip x.book true=(fun j=>(x.book.link j).2) from rfl] at t₄
  simpa [dr,dc,Books.ds,List.append_assoc,Function.comp_def] using t₄

#print axioms all

end Previous

end Roster
end Salary
end WordRAM.Native.Low32

