import WordGaugeBitmapShown
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
open WordRAM.Native.Consult (Display lowerDisplay)
open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Arena (Shown liftTape)
variable {ctrl:Ctrl F P} {X:RollCode.Tape F} {S:FiveStore.Store F} {Z:File b}
   {front back:List Code} {logical:Bool} {fuel top:Nat}
open WordRAM.FieldCPU

open WordRAM.FieldCPU.DonorScan (stateIndex)
open WordRAM.FieldCPU.Gift.Restore (raiseDir)

open StencilPivotCursor (key)

theorem ptrEq (T:TensorBlocks.Table) (u:Input F P):
    queueBase T u=StencilPivotCursor.key (directory T u.n) (physical u.n)+8+nodes u:=by
  unfold queueBase PortChart.flags PortChart.archive StencilPivotCursor.key directory physical;omega
theorem regEq (T:TensorBlocks.Table) (u:Input F P):
    register T u=StencilPivotCursor.key (directory T u.n) (physical u.n)+3:=by
  unfold register StencilPivotCursor.key directory physical;omega
theorem ptrLow (T:TensorBlocks.Table) (u:Input F P):register T u<queueBase T u:=by
  rw [ptrEq,regEq];omega

theorem Outside.headerAt (T:TensorBlocks.Table) (u:Input F P):Outside T u (header T+1):=by
  have lo:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have:=ptrLow T u;unfold Outside;unfold register at *;omega

theorem Outside.pin (space:limit T u≤X.ix (header T+1))
    (p:Arena.pinned T (physical u.n) (directory T u.n) X i):Outside T u i:=by
  have lo:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have x:header T≤directory T u.n:=by unfold directory;omega
  have y:register T u=directory T u.n+physical u.n*9+3:=regEq T u
  have:=ptrLow T u
  unfold Arena.pinned at p
  unfold Outside;unfold limit at space ⊢;omega

theorem marked (X:RollCode.Tape F) (p:Printed τ c name (queueBase T u))
    (cap:Small b (limit T u)):
    PortBitmap.Marked (physical u.n) (queueBase T u)
      ((src c).board.X.map name) ((src c).board.Y.map name) (liftTape X τ):=by
  have read' (i:Nat) (l:i≤limit T u):(liftTape X τ).ix i=read τ i:=ite_eq_left (cap.down l)
  constructor
  · intro i hi
    rw [read' _ (by unfold limit;omega),p.row _ hi]
    simp [bitAt,axes]
  intro i hi
  rw [read' _ (by unfold limit;omega),p.col _ hi]
  simp [bitAt,axes]

theorem reloadMarked {Y:File b} (pre:Start prog u (pack ctrl X p) n) (fit:Small b n)
    (buf:Buffer T S (physical u.n) t (directory T u.n) X)
    (extent:limit T u≤X.ix (header T+1)) (hi:d≤n)
    (run:Run codec I prog (atPC (lower b codec (pack ctrl X p)) B p)
      (.step (atPC τ Y d)) j)
    (keep:∀i,Small b i→Outside T u i→ read τ i=X.ix i)
    (dat:τ.data=(lower b codec (pack ctrl X p)).data)
    (out:τ.out=(lower b codec (pack ctrl X p)).out):
    let Z:=liftTape X τ
    Run codec I prog (state codec B (pack ctrl X p)) (.step (state codec Y (pack ctrl Z d))) j ∧
    Start prog u (pack ctrl Z d) (n+j) ∧
    Buffer T S (physical u.n) t (directory T u.n) Z ∧
    (∀i,Outside T u i→Z.ix i=X.ix i) ∧ Z.mem=X.mem:=by
  intro Z
  have shown:Arena.Shown codec ctrl T (physical u.n) (directory T u.n) X (go τ d) (n+j):=by
    refine ⟨fun i si p=>keep _ si (Outside.pin extent p),dat,out,?_⟩
    have lo:Arena.Low (atPC (lower b codec (pack ctrl X p)) B p).cpu n:=Arena.init pre
    have bnd:=Arena.bound lo pre.prog run
    intro i _
    exact bnd (idx b i)
  have up:Start prog u (pack ctrl X d) (n+j):=
    ⟨⟨Nat.le_trans hi (by omega),fun i=>Nat.le_trans (pre.moves.2 i) (by omega)⟩,
      Nat.le_trans pre.prog (by omega),Nat.le_trans pre.rows (by omega),Nat.le_trans pre.pairs (by omega),
      Nat.le_trans pre.columns (by omega)⟩
  obtain ⟨e,r,h⟩:=Arena.unpack shown (idx_eq (fit.down hi)) up buf
  have fin:state codec Y (pack ctrl Z d)=atPC τ Y d:=congrArg (fun x=>Machine.mk x Y) e
  rw [fin]
  refine ⟨run,r,h,?_,rfl⟩
  intro i cp
  by_cases si:Small b i
  · have z:Z.ix i=read τ i:=ite_eq_left si
    exact z.trans (keep _ si cp)
  exact ite_eq_right si
#print axioms reloadMarked

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
