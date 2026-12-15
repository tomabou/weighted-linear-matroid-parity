import WordAuditBindStart
import WordAuditBindRegain
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

structure Prepared (δ α:State b f) (h D N:Nat):Prop where
  saved:Saved (index δ) (index α)
  ticket:∀i,28≤i→i≤31→index α i=index δ i
  high:∀i,Small b i→40<i→index α i=index δ i
  zero:index α 2=0
  protect:∀i,Small b i→protectedAt h D N i→index α i=index δ i
  row:∀i,D+11*N≤i→i<D+16*N→index α i=index δ i
  data:α.data=δ.data
  out:α.out=δ.out

theorem incoming (L:Lines b pc (emit (start h) pc) prog)
    (pos:δ.pc.val=pc) (bound:Capped (index δ) n) (sm:Small b (n+tariff N))
    (wide:40<h) (low:h+5≤D) (dlo:3*N≤D) (base:index δ (h+5)+N=D) (num:index δ 1=N)
    (g:Given δ H D N r name) (co:Const H.env):
    ∃α q,Run C I prog ⟨δ,H⟩ (.step ⟨α,H⟩) q ∧ q≤tariff N ∧
      α.pc.val=pc+width (start h) ∧ Prepared δ α h D N ∧
      Deck.Base α H D N (Agenda.shift D N) r name:=by
  obtain ⟨s,path,v⟩:=plan (index δ) wide base num
  have cap:=g.extent
  obtain ⟨α,q,run,amt,beg,eq,dat,out⟩:=realize (C:=C) (I:=I) (H:=H) path L
    (cap.down (Nat.le_trans (startHeight wide) (by omega))) pos bound sm
  have row (i:Nat) (l:D+11*N≤i) (u:i<D+16*N):index α i=index δ i:=
    (eq _ (cap.down (by omega))).trans (v.frame _ (by unfold pinned;omega))
  have hi:=Agenda.separate D N (show 3*N≤D by omega)
  refine ⟨α,q,run,amt,beg,⟨?_,?_,?_,(eq _ (cap.down (by omega))).trans v.zero,?_,row,dat,out⟩,
    ⟨g.low,cap,g.bound,?_,?_⟩,cap.down (by omega),co,
    (eq _ (cap.down (by omega))).trans v.first,(eq _ (cap.down (by omega))).trans v.second,
    (eq _ (cap.down (by omega))).trans v.num,(eq _ (cap.down (by omega))).trans v.bias,
    (eq _ (cap.down (by omega))).trans v.spare⟩
  · intro i l
    have:=range l
    exact (eq _ (cap.down (by omega))).trans (v.saved i l)
  · intro i l u
    exact (eq _ (cap.down (by omega))).trans (v.frame _ (by unfold pinned;omega))
  · intro i si p
    exact (eq _ si).trans (v.frame _ (by unfold pinned;omega))
  · intro i si p
    exact (eq _ si).trans (v.frame _ (by unfold pinned;unfold protectedAt at p;omega))
  · intro i m
    have:=g.bound i m
    rw [row _ (by unfold address;omega) (by unfold address;omega),
      row _ (by unfold address;omega) (by unfold address;omega)]
    exact g.ready _ m
  intro i m miss
  rw [row _ (by unfold address;omega) (by unfold address;omega)]
  exact g.absent _ m miss

#print axioms incoming
end WordAudit.Clock.Bind
