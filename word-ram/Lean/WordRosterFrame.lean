import WordRosterZero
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

open Gather (desc)
open Consult.Roster (Slot)
variable {m₀ : Nat}

open WordRAM.FieldCPU.Gift (Accounted High spec)
open PortBill (physical)

structure Frame (old g : Mem b) : Prop where
  pages : ∀p,Small b p→p≠0→p≠10→∀i j,p≠5∨j≠8→Small b j→get g .gram p i j=get old .gram p i j
  primary : g .digit=old .digit

theorem combine {g w : Mem b} (s : Ingest.Same old h 5 8 1)
    (a : Write.Stable h g) (v : Write.Stable g w) (p : Cash.Held w h') :
    Frame old h' := by
  refine ⟨?_,p.other.trans (v.main.trans (a.main.trans (s.other _ (by decide))))⟩
  intro z sz ne nz i j k sj
  exact (p.data z sz nz i j).trans ((v.plane z sz ne i j).trans
    ((a.plane z sz ne i j).trans (s.gr _ sz i _ sj (by omega))))

theorem Frame.fresh (f : Frame old h) (sp : Small b 66)
    (p : Nat) (le : p≤66) (np : p≠0) (ns : p≠5) (nt : p≠10) (i j : Nat) :
    get h .gram p i j=get old .gram p i j :=by
  have k:=f.pages _ (sp.down le) np nt i _ (.inl ns) (idx b j).isLt
  have e : idx b (idx b j).val=idx b j:=Fin.ext (idx_eq (idx b j).isLt)
  simpa only [get,e] using k

theorem Frame.index (f : Frame old h) (sp : Small b 66)
    (v : Chrono.Index old N w) : Chrono.Index h N w := by
  have y:=f.fresh sp 2 (by decide) (by decide) (by decide) (by decide)
  have z:=f.fresh sp 7 (by decide) (by decide) (by decide) (by decide)
  exact ⟨fun _ mi=>(y _ _).trans (v.first _ mi),fun _ mi=>(y _ _).trans (v.last _ mi),
    fun _ mi _ lt=>(z _ _).trans (v.bits _ mi _ lt)⟩

theorem Frame.ledger (f : Frame old h) (sp : Small b 66)
    (a : Journal.Placed old x) : Journal.Placed h x :=by
  have y:=f.fresh sp 14 (by decide) (by decide) (by decide) (by decide)
  exact ⟨fun _ lt=>(y _ _).trans (a.left _ lt),fun _ lt=>(y _ _).trans (a.right _ lt),
    fun _ lt=>(y _ _).trans (a.keys _ lt),
    (f.pages 5 (sp.down (by decide)) (by decide) (by decide) 0 9 (by decide)
      (sp.down (by decide))).trans a.count⟩

theorem Frame.props (f : Frame file.main out.main)
    (a : Header out.env (grand u) (axes x).length u.m R width j) (aux : out.aux=file.aux)
    (src : Journal.Placed file.main x) (v : Chrono.Index file.main (physical u.n) x.book)
    (ptr : Cash.Dir out.main (axes x) (addr u x))
    (data : InputAt sc (grand u) x out.main (addr u x) (14*grand u+1) 0)
    (pre : High file sc x D₀ L₀ dec V M m₀ R)
    (tab : TripleTable file V M m₀ R width K) (pos : 0<grand u) :
    Accounted out u sc x (14*grand u+1) (addr u x) ∧
    High out sc x D₀ L₀ dec V M m₀ R ∧ TripleTable out V M m₀ R width K :=by
  have y:=f.fresh a.space 13 (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨a.rank,f.ledger a.space src,f.index a.space v,ptr,data,by unfold spec;omega,
    fun _ _=>by unfold addr;omega⟩,
    ⟨pre.small,pre.blocks,⟨pre.live.zero,fun _ mi=>(y _ _).trans (pre.live.row _ mi),pre.live.bound⟩,
      pre.slots⟩,
    a.br,a.bw,aux.symm ▸ tab.aux,?_,tab.norm,tab.size⟩
  intro i mi; have e:=tab.main _ mi;unfold get at e ⊢;rw [f.primary];exact e

#print axioms Frame.props

end Previous

end Roster
end Salary
end WordRAM.Native.Low32

