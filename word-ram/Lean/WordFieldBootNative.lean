import WordFieldBoot
/-! A single executable suffix linked by two charged jumps. No prepared
matrix, masks, permutation, selector links, or stride directory argument. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}


namespace Gauss
open StencilCode
open PortChart (Job)
open StencilPort (header)
open StencilStartup (directory)
open RollCode (setI setF)
variable {D : Job F P} {T : TensorBlocks.Table} {X Y Z : Tape F} {A B N i j m ret : Nat}

open PortController (grand)
open ParityPriceDigits (count)
open PortPivot (trail lead)

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {prog : PortChart.Cmd}
open Native.Pane (Directory address)
open PortPivot (phase2)
open StencilRelink (Buffer)

variable {front back : List Code}

def bridge (T : TensorBlocks.Table) (i : Nat) := i+(loader T).size+1
def port (T : TensorBlocks.Table) (front : List Code) :=
  linkCore front T (bridge T front.length) []

theorem portLength (T : TensorBlocks.Table) (front : List Code) :
    (port T front).length=bridge T front.length := by
  simp only [port,linkCore,core,List.length_append,List.length_map,List.length_cons,
    List.length_nil,(loader T).length,bridge]

def program (T : TensorBlocks.Table) (front : List Code) (ret : Nat) (back : List Code) :=
  linkCore front T (bridge T front.length) (place (loaded T) (bridge T front.length) ret++back)

theorem anchored (T : TensorBlocks.Table) (front back : List Code) (ret : Nat) :
    program T front ret back=link (port T front) (loaded T) ret back := by
  rw [link,portLength]
  simp only [program,port,linkCore,List.append_assoc,List.cons_append,List.nil_append]

def charge (u : Input F P) := (1+2390*(u.m*(64*u.n)*(64*u.n)))+fee u.n+2

theorem charge_le (u : Input F P) (pos : 0<u.m) (le : u.m≤u.n) :
    charge u ≤2914*(u.m*(64*u.n)*(64*u.n)) := by
  have bound:=fee_bound u.n (by omega)
  have grow:=Nat.mul_le_mul_right (64*u.n)
    (show 64*u.n≤u.m*(64*u.n) by simpa using Nat.mul_le_mul_right (64*u.n) pos)
  have area : 64*u.n≤(64*u.n)*(64*u.n) := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_assoc 523] at bound
  unfold charge;omega

theorem second (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (a : Mapped D X) (r : D.reserve=RollRoute.reserve T)
    (l : D.header=header T) (source : PortWeighted.Started T prog D y)
    (site : Site q (loaded T) pc ret)
    (pre : Start q D.u (pack D.x X pc) n) (low : ret≤n)
    (hi : arena T D+16*D.N≤m) (cap : Small b m) (room : n+fee D.u.n≤m) :
    ∃ Y j, j≤fee D.u.n ∧ View b m T D y Y ∧
      Buffer T (panel D) D.N (FiveBound.width D.u.n) (arena T D) Y ∧
      Y.ix (header T+1)=high D ∧ arena T D+64*D.N≤high D ∧
      Start q D.u (pack D.x Y ret) m ∧
      Native.Run C (env C D.u weights) q (state C H (pack D.x X pc))
        (.step (state C H (pack D.x Y ret))) (j+1) := by
  obtain ⟨front,back,rfl,rfl⟩:=site
  obtain ⟨Y,e,v,t,h,g⟩:=startup a r l source hi cap
  obtain ⟨j,p,z,w⟩:=FieldCPU.run D.sc C H weights front back ret e pre (cap.down room)
  have le:n+j≤m:=by omega
  exact ⟨_,_,p,v,t,h,g,⟨⟨by change ret≤m;omega,fun i=>Nat.le_trans (z.moves.2 i) le⟩,
      Nat.le_trans z.prog le,Nat.le_trans z.rows le,Nat.le_trans z.pairs le,
      Nat.le_trans z.columns le⟩,w⟩

theorem execute (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (h : InputAt D X) (r : D.reserve=RollRoute.reserve T)
    (l : D.header=header T) (source : PortWeighted.Started T prog D y)
    (pre : Start (program T front ret back) D.u (pack D.x X front.length) n)
    (mid : bridge T front.length≤n) (low : ret≤n)
    (cap : Small b (n+charge D.u)) :
    ∃ Y j, j≤charge D.u ∧ View b (n+charge D.u) T D y Y ∧
      Buffer T (panel D) D.N (FiveBound.width D.u.n) (arena T D) Y ∧
      Y.ix (header T+1)=high D ∧ arena T D+64*D.N≤high D ∧
      Start (program T front ret back) D.u (pack D.x Y ret) (n+charge D.u) ∧
      Native.Run C (env C D.u weights) (program T front ret back)
        (state C H (pack D.x X front.length)) (.step (state C H (pack D.x Y ret))) j := by
  have costeq : charge D.u=cost D+fee D.u.n+2:=rfl
  obtain ⟨U,i,lt,w,pre',first⟩:=native h r l C H weights pre (cap.down (by omega)) mid
  have here : high D≤n+i := Nat.le_trans (Nat.le_of_eq w.dest.symm) (pre'.moves.2 39)
  have hi : arena T D+16*D.N≤n+charge D.u:=by
    have room : arena T D+64*D.N≤high D := (gap D l).2
    omega
  have site : Site (program T front ret back) (loaded T) (bridge T front.length) ret :=
    ⟨_,_,anchored _ _ _ _,(portLength _ _).symm⟩
  obtain ⟨Y,j,lt',v,t,a,g,p,e⟩:=second C H weights w r l source site pre' (by omega) hi cap (by omega)
  exact ⟨Y,_,by show i+1+(j+1)≤_;omega,v,t,a,g,p,first.append e⟩

#print axioms execute
#print axioms charge_le
end Gauss
end WordRAM.FieldCPU
