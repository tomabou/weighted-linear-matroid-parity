import WordHighUnpack
namespace WordRAM.Native.Reentry
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A H B G : File b} {L : Nat→Nat→Int}


open Low32.Flat (Index axes)
open Low32 (Op)
open Low32.Flat.Balanced (Extend)
open Low32.Ingest (dir)
variable {x:Sheet F P} {h y z l:Mem b}

def Keeps (h y:Mem b) := ∀p:Nat,1≤p→p≤4→∀i j,get y .gram p i j=get h .gram p i j

theorem Keeps.normalize (small:Small b 66) (hi:Low32.Flat.Main.Protected h y)
    (fin:GaugeRelocated.FinalFrame y z) : Keeps h z:=by
  intro p l u i j
  have s:=small.down (show p≤66 by omega)
  have e:get z .gram p i j=get y .gram p i j:=by
    unfold get;rw [fin.keep _ _ _ _ (.inr (by rw [idx_eq s];omega))]
  exact e.trans (hi.page p s (by omega) (by omega) (by omega) (by omega) _ _)

theorem Keeps.trans (a:Keeps h y) (b:Keeps y z) : Keeps h z :=
  fun p l u i j=>(b p l u i j).trans (a p l u i j)

structure Chart (x:Sheet F P) (h:Mem b) (r:Nat) : Prop where
  ext : Extend h x.book (axes x) r
  idx : Index h x.book (axes x) dir r

theorem Chart.copy (a:Chart x h r) (sf:Keeps h y) : Chart x y r := by
  have eq (p:Nat) (l:1≤p) (u:p≤4):=sf p l u
  have e:=eq 1 (by decide) (by decide)
  have op {n i j:Nat} {z:Int} (a : Op h n i j z) : Op y n i j z :=
    ⟨a.base,(e _ _).trans a.left,(e _ _).trans a.right,(e _ _).trans a.op,a.pm⟩
  have e₂:=eq 2 (by decide) (by decide)
  have e₃:=eq 3 (by decide) (by decide)
  have e₄:=eq 4 (by decide) (by decide)
  refine ⟨⟨⟨fun _ m=>op (a.ext.links _ m),fun _ m=>op (a.ext.roll _ m),fun _ m=>op (a.ext.leaf _ m)⟩,
    fun _ m=>(e _ _).trans (a.ext.rev _ m),fun _ m=>op (a.ext.dbl _ m),?_⟩,
    ⟨a.idx.dim,fun _ m=>(e₂ _ _).trans (a.idx.lhs _ m),fun _ m=>(e₂ _ _).trans (a.idx.rhs _ m),
    fun _ m=>(e₂ _ _).trans (a.idx.tipAt _ m),fun _ m=>(e₃ _ _).trans (a.idx.ptr _ m),
    fun _ m _ n=>(e₄ _ _).trans (a.idx.mask _ m _ n)⟩⟩
  intro i hi;rw [e];exact op (a.ext.aim _ hi)

theorem chartAt (ext:Extend h x.book (axes x) r) (idx:Index h x.book (axes x) dir r)
    (small:Small b 66) (hi:Low32.Flat.Main.Protected h y) (fin:GaugeRelocated.FinalFrame y z)
    (kept:Keeps z B.main) (same:G.main .gram=B.main .gram) : Chart x G.main r := by
  have src:Chart x h r:=⟨ext,idx⟩
  refine src.copy (((Keeps.normalize small hi fin).trans kept).trans ?_)
  intro p _ _ i j
  unfold get;rw [same]

#print axioms chartAt
end WordRAM.Native.Reentry
