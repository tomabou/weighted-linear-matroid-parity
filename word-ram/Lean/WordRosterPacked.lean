import WordRosterArchive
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

open Carry (remaining)
open Consult.Roster (Slot)

structure PackedRoll (G B : File b) (c : Cursor sc u) (D : Nat→Nat) (L : Nat→Nat→Int)
    (dec : Coord→Option Nat) (V : Store) (M : Nat→Int) (R w K : Nat) : Prop
    extends Archive B.main (contactAt c).x.harvest u where
  labels : atReg B.env .labels (remaining (contactAt c).x.harvest u+1:Nat)
  tab : TripleTable B (V ∘ sources (contactAt c).x.harvest u D) (M ∘ sources (contactAt c).x.harvest u D)
    (remaining (contactAt c).x.harvest u+1) R w K
  old : WordRoll.Prior sc (contactAt c).x.harvest u L (M ∘ sources (contactAt c).x.harvest u D)
    (V ∘ sources (contactAt c).x.harvest u D) dec (remaining (contactAt c).x.harvest u+1)
  pages : ∀p,Small b p→p≠14→∀i j,get B.main .gram p i j=get G.main .gram p i j
  controls : Carry.Controls B.main (contactAt c).x.harvest u
  mask : ∀j<(reserve (contactAt c).x.harvest.board).cs.length,∀i<remaining (contactAt c).x.harvest u,
      get B.main .gram 4 j (i+1)=if Carry.mem (contactAt c).x.harvest u j i then 1 else 0
  tip : ∀j<(reserve (contactAt c).x.harvest.board).cs.length,
    get B.main .gram 2 j 2=(Reopen.tip (WordRoll.accounts (contactAt c).x.harvest u) j+1:Nat)
  bank : Virtual.StateOf B (V ∘ sources (contactAt c).x.harvest u D) (M ∘ sources (contactAt c).x.harvest u D)
    (remaining (contactAt c).x.harvest u+1) R w K (fun _=>0) (fun _=>0) 1

theorem assemble (z : Done file G c dir) (Y : Mem b) (frame : Saved G.main Y)
    (stored : Archive Y (contactAt c).x.harvest u)
    (slots : ∀i∈axes (contactAt c).x,Slot sc M V dec m (D₀ i) ((contactAt c).x.book.p i) (L₀ i))
    (bank : Virtual.StateOf out (V ∘ sources (contactAt c).x.harvest u D₀)
      (M ∘ sources (contactAt c).x.harvest u D₀) (remaining (contactAt c).x.harvest u+1)
      R width K (fun _=>0) (fun _=>0) 1)
    (num : atReg out.env .labels (remaining (contactAt c).x.harvest u+1:Nat))
    (same : out.main .gram=Y .gram) :
    PackedRoll G out c D₀ L₀ dec V M R width K := by
  have a:=z.config.1
  have eq (p i j : Nat) : get out.main .gram p i j=get Y .gram p i j:=by unfold get;rw [same]
  have pages (p : Nat) (sp : Small b p) (ne : p≠14) (i j : Nat) :
      get out.main .gram p i j=get G.main .gram p i j:=(eq _ _ _).trans (frame.pages p sp ne _ _)
  refine ⟨⟨(eq _ _ _).trans stored.width,(eq _ _ _).trans stored.cuts,(eq _ _ _).trans stored.size⟩,
    num,bank.store,?_,pages,⟨?_,?_,?_⟩,?_,?_,bank⟩
  · intro i mi
    exact WordRoll.inherited (slots _ (WordOrbit.Packed.priorAxis (Source.cycle c).1.restart mi)) mi
  · intro i mi;exact (pages 6 (a.space.down (by decide)) (by decide) _ _).trans (z.view.mark _ mi)
  · intro i mi;exact (pages 6 (a.space.down (by decide)) (by decide) _ _).trans (z.view.turn _ mi)
  · intro i mi;exact (pages 6 (a.space.down (by decide)) (by decide) _ _).trans (z.view.shift _ mi)
  · intro j mj i mi;exact (pages 4 (a.space.down (by decide)) (by decide) _ _).trans (z.view.mask _ mj _ mi)
  intro j mj
  have jj : j<(Source.after c).book.cs.length:=by
    change j<((reserve (contactAt c).x.harvest.board).cs.map _).length
    rw [List.length_map];exact mj
  have t:=z.index.tipAt _ jj
  rw [Flat.key,(renew c).1,List.getElem?_eq_getElem (by simpa using jj),List.getElem_range] at t
  exact (pages 2 (a.space.down (by decide)) (by decide) _ _).trans t

#print axioms assemble

end Roster
end Salary
end WordRAM.Native.Low32

