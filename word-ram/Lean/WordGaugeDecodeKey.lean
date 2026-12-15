import WordGaugeDecoder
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
namespace Decode
variable {f₀ D pc : Nat} {C : Codec F f₀} {I : InputROM b f₀}
  {σ τ υ : State b f₀} {H L : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P} {ct : Ctrl F P}

open Scan (Keep Valid load ptr done loadAt exitAt)

def rowAt (σ : State b f₀) := bump (load σ) 12
def nameAt (σ : State b f₀) := bump (rowAt σ) 12
def bumpAll (σ : State b f₀) := bump (bump (nameAt σ) 11) 13

structure Lookup (D N : Nat) (s : Frontline F P) (name : Nat→Nat) (σ : State b f₀) : Prop where
  small : Small b (D+15*N)
  large : 27≤D+11*N
  reg : Small b 26
  inj : ∀i j,i∈s.desk.shelf.axes→j∈s.desk.shelf.axes→name i=name j→i=j
  atKey : ∀i<N,i∈s.desk.shelf.axes →
    ∃r, index σ (Pane.key D N i)=r ∧ 27≤r ∧ Small b (r+2) ∧
      index σ (r+2)=name i ∧ (index σ (r+1)=0 ↔ i∈s.desk.shelf.rows)

theorem directory (h : Directory b n D N X s name) (d : Consult.Display C ct X σ n)
    (model : WordField.Indexed s name t) :
    Lookup D N s name σ := by
  have low:=h.lo
  have hi:=h.hi
  refine ⟨h.cap.down (by omega),by omega,h.cap.down (by omega),model.inj,?_⟩
  intro i mi li
  let r:=address D N (name i)
  have a:=h.hdr i li
  have l : 27≤r:=a.base
  have sk:=h.cap.down (show Pane.key D N i≤n by unfold Pane.key;omega)
  refine ⟨r,(d.fixed _ sk (by unfold StencilQuiet.Fixed Pane.key;omega)).trans (h.ptr _ li),l,a.cap,
    (d.fixed _ a.cap (by unfold StencilQuiet.Fixed;omega)).trans a.label,?_⟩
  rw [d.fixed _ (a.cap.down (show r+1≤r+2 by omega)) (by unfold StencilQuiet.Fixed;omega)]
  exact a.row

theorem Lookup.keep (x : Lookup D N s name σ) (v : Keep σ τ) : Lookup D N s name τ := by
  have l:=x.large
  refine ⟨x.small,l,x.reg,x.inj,?_⟩
  intro i m a
  obtain ⟨r,t,b,s,z,u⟩:=x.atKey i m a
  exact ⟨r,(v.fixed _ (x.small.down (by unfold Pane.key;omega)) (by unfold Pane.key;omega)
    (by unfold Pane.key;omega) (by unfold Pane.key;omega)).trans t,b,s,
    (v.fixed _ s (by omega) (by omega) (by omega)).trans z,
    (v.fixed _ (s.down (show r+1≤r+2 by omega)) (by omega) (by omega) (by omega)) ▸ u⟩

theorem stable (h : Lookup D N s name σ) (q : Nat) (sq : Small b q) (ne : q≠12) :
    index (rowAt σ) q=index σ q ∧ index (nameAt σ) q=index σ q := by
  have a : index (load σ) q=index σ q:=write_other _ _ (h.reg.down (by decide)) sq ne
  have b : index (rowAt σ) q=index (load σ) q:=bump_other _ (h.reg.down (by decide)) sq ne
  exact ⟨b.trans a,(bump_other _ (h.reg.down (by decide)) sq ne).trans (b.trans a)⟩

theorem labels (h : Lookup D N s name σ) (v : Scan.Valid σ N D i) (mi : i<N)
    (live : i∈s.desk.shelf.axes) :
    labelAt (nameAt σ) (.ptr 12)=name i ∧
    (labelAt (rowAt σ) (.ptr 12)=0 ↔ i∈s.desk.shelf.rows) := by
  obtain ⟨r,e,l,sm,f,b⟩:=h.atKey i mi live
  have t : labelAt σ (.ptr 13)=r:=by rw [ptr,show index σ 13=_ from v.2.2,e]
  have x : labelAt (load σ) (.reg 12)=r:=by unfold load;rw [t];exact write_read _ _ (sm.down (by omega))
  have y : labelAt (rowAt σ) (.reg 12)=r+1:= (bump_read (load σ) 12 (sm.down (by omega))).trans (congrArg Nat.succ x)
  have z : index (nameAt σ) 12=r+2:=(bump_read (rowAt σ) 12 (sm.down (by omega))).trans (congrArg Nat.succ y)
  change index (rowAt σ) 12=_ at y
  rw [ptr,ptr,y,z,(stable h _ sm (by omega)).2,
    (stable h _ (sm.down (show r+1≤r+2 by omega)) (by omega)).1]
  exact ⟨f,b⟩

theorem advance (h : Lookup D N s name σ) (v : Scan.Valid σ N D i) (mi : i<N) :
    Keep σ (bumpAll σ) ∧ Scan.Valid (bumpAll σ) N D (i+1) := by
  have cap:=h.small
  have reg:=h.reg
  have p (q : Nat) (l : q≤26):=reg.down l
  have fixed (q : Nat) (sq : Small b q) (l : q≠12) :
      labelAt (nameAt σ) (.reg q)=labelAt σ (.reg q):=(stable h q sq l).2
  have a : labelAt (nameAt σ) (.reg 11)=i:=(fixed _ (p _ (by decide)) (by decide)).trans v.2.1
  have t : labelAt (bump (nameAt σ) 11) (.reg 13)=Pane.key D N i:=by
    rw [bump_other _ (p _ (by decide)) (p _ (by decide)) (by decide),
      fixed _ (p _ (by decide)) (by decide),v.2.2]
  have old (q : Nat) (s : Small b q) (l : q≠11) (r : q≠12) (u : q≠13) :
      labelAt (bumpAll σ) (.reg q)=labelAt σ (.reg q):=by
    rw [bumpAll,bump_other _ (p _ (by decide)) s u,bump_other _ (p _ (by decide)) s l,fixed _ s r]
  refine ⟨⟨old,rfl,rfl⟩,(old 10 (p _ (by decide)) (by decide) (by decide) (by decide)).trans v.1,?_,?_⟩
  · rw [bumpAll,bump_other _ (p _ (by decide)) (p _ (by decide)) (by decide),
      bump_read _ _ (cap.down (by omega)),a]
  rw [bumpAll,bump_read _ _ (cap.down (by unfold Pane.key at t;omega)),t];unfold Pane.key;omega

#print axioms labels
#print axioms advance
end Decode
end WordRAM.Native.Low32.Chrono
