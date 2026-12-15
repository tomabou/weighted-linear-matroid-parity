import WordGaugeLatch
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

open Ordinary
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save ownEnv captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read)
open Pane (Directory key address)
open Probe (index)
namespace Scan
variable {f₀ D pc : Nat} {C : Codec F f₀} {I : InputROM b f₀}
  {σ τ υ : State b f₀} {H L : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {v : Frontline F P} {ct : Ctrl F P}

structure Lookup (D N : Nat) (g : Birth F P) (σ : State b f₀) : Prop where
  small : Small b (D+15*N)
  large : 27≤D+11*N
  reg : Small b 26
  atKey : ∀i<N,i∈g.desk.shelf.axes →
    ∃r, index σ (Pane.key D N i)=r ∧ 27≤r ∧ Small b r ∧
      index σ r=g.desk.s.g.block i ∧ Small b (g.desk.s.g.block i+1)

theorem directory (h : Directory b n D N X v name) (d : Consult.Display C ct X σ n)
    (eq : v.desk=g.desk) (high : ∀i∈g.desk.shelf.axes, X.ix (address D N (name i))<n) :
    Lookup D N g σ := by
  have low:=h.lo
  have hi:=h.hi
  refine ⟨h.cap.down (by omega),by omega,h.cap.down (by omega),?_⟩
  intro i mi li
  have m : i∈v.desk.shelf.axes:=by rw [eq];exact li
  let r:=address D N (name i)
  have a:=h.hdr i m
  have sr:=a.cap.down (show r≤r+2 by omega)
  have l : 27≤r:=a.base
  have sk:=h.cap.down (show Pane.key D N i≤n by unfold Pane.key;omega)
  have e:=a.block
  rw [eq] at e
  refine ⟨r,(d.fixed _ sk (by unfold StencilQuiet.Fixed Pane.key;omega)).trans (h.ptr _ m),l,sr,
    (d.fixed _ sr (by unfold StencilQuiet.Fixed;omega)).trans e,h.cap.down ?_⟩
  rw [←e]
  exact high i li

def Valid (σ : State b f₀) (N D i : Nat) :=
  labelAt σ (.reg 10)=N ∧ labelAt σ (.reg 11)=i ∧ labelAt σ (.reg 13)=Pane.key D N i

structure Keep (σ τ : State b f₀) : Prop where
  fixed : ∀q,Small b q→q≠11→q≠12→q≠13→index τ q=index σ q
  data : τ.data=σ.data
  out : τ.out=σ.out

theorem Keep.trans (v : Keep σ τ) (w : Keep τ υ) : Keep σ υ :=
  ⟨fun _ s h j t=>(w.fixed _ s h j t).trans (v.fixed _ s h j t),
    w.data.trans v.data,w.out.trans v.out⟩

theorem Lookup.keep (x : Lookup D N g σ) (v : Keep σ τ) : Lookup D N g τ := by
  have l:=x.large
  refine ⟨x.small,l,x.reg,?_⟩
  intro i m a
  obtain ⟨r,t,b,s,z,u⟩:=x.atKey i m a
  exact ⟨r,(v.fixed _ (x.small.down (by unfold Pane.key;omega)) (by unfold Pane.key;omega)
    (by unfold Pane.key;omega) (by unfold Pane.key;omega)).trans t,b,s,
    (v.fixed _ s (by omega) (by omega) (by omega)).trans z,u⟩

theorem ptr (σ : State b f₀) (q : Nat) : labelAt σ (.ptr q)=index σ (index σ q) := by
  have e : idx b (index σ q)=σ.ix (idx b q) := Fin.ext (idx_eq (σ.ix (idx b q)).isLt)
  unfold index at e ⊢
  rw [e];rfl

theorem loadBlock (h : Lookup D N g σ) (v : Valid σ N D i) (mi : i<N)
    (live : i∈g.desk.shelf.axes) :
    labelAt (load σ) (.ptr 12)=g.desk.s.g.block i ∧ Small b (g.desk.s.g.block i+1) := by
  obtain ⟨r,e,l,s,f,b⟩:=h.atKey i mi live
  have t : labelAt σ (.ptr 13)=r:=by rw [ptr,show index σ 13=_ from v.2.2,e]
  rw [ptr]
  have x : index (load σ) 12=r:=by unfold load;rw [t];exact write_read _ _ s
  have y : index (load σ) r=index σ r:=write_other _ _ (h.reg.down (by decide)) s (by omega)
  rw [x,y,f];exact ⟨rfl,b⟩

theorem advance (h : Lookup D N g σ) (v : Valid σ N D i) (mi : i<N) :
    Keep σ (bumpAll σ) ∧ Valid (bumpAll σ) N D (i+1) := by
  obtain ⟨cap,low,reg,_⟩:=h
  have p (q : Nat) (l : q≤26):=reg.down l
  have fixed (q : Nat) (sq : Small b q) (l : q≠12) :
      labelAt (load σ) (.reg q)=labelAt σ (.reg q):=write_other _ _ (p _ (by decide)) sq l
  have a : labelAt (load σ) (.reg 11)=i:=(fixed _ (p _ (by decide)) (by decide)).trans v.2.1
  have t : labelAt (bump (load σ) 11) (.reg 13)=Pane.key D N i:=by
    rw [bump_other _ (p _ (by decide)) (p _ (by decide)) (by decide),
      fixed _ (p _ (by decide)) (by decide),v.2.2]
  have old (q : Nat) (s : Small b q) (l : q≠11) (r : q≠12) (u : q≠13) :
      labelAt (bumpAll σ) (.reg q)=labelAt σ (.reg q):=by
    rw [bumpAll,bump_other _ (p _ (by decide)) s u,bump_other _ (p _ (by decide)) s l,fixed _ s r]
  refine ⟨⟨old,rfl,rfl⟩,(old 10 (p _ (by decide)) (by decide) (by decide) (by decide)).trans v.1,?_,?_⟩
  · rw [bumpAll,bump_other _ (p _ (by decide)) (p _ (by decide)) (by decide),
      bump_read _ _ (cap.down (by omega)),a]
  rw [bumpAll,bump_read _ _ (cap.down (by unfold Pane.key at t;omega)),t];unfold Pane.key;omega
#print axioms directory
#print axioms loadBlock
#print axioms advance
end Scan
end WordRAM.Native.Low32.Chrono
