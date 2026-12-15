import WordGiftLook
import WordSpotExact
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}




open WordRAM.Native.Consult.Alias (AliasHeader readHeader fetchHeader)
open WordBootGate (captureAt ownEnv captured)
open WordBootAuxCPU (atPC)


namespace Live
variable {m₀ K price : Nat} {L₀ R₀ : Nat→Nat}


variable {ready : Nat→Nat→Nat→Prop}

theorem fenced (L : Spot.Placed b pc miss hit prog) :
    Spot.Placed b pc miss hit (Scratch.fence prog):=by
  refine ⟨L.room,L.exit,L.yes,?_⟩
  intro j lt
  rw [Scratch.line,L.code j lt]
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl


def allow (h:Enabled T sc inp s) (role:Role) (xs:List Cell) (owner:Cell→Nat)
    (dec:Coord→Option Nat) (R w:Nat) (M:Nat→Int) (V:Store) (L₀ R₀:Nat→Nat)
    (m j i l:Nat): Prop:=
  Spot.View h role j xs owner dec R w (Virtual.prices M L₀ R₀) (Virtual.vector V L₀ R₀) i l m

theorem lookup (h:Enabled T sc inp s) (site : Spot.Placed b pc miss hit prog)
    (C:Codec F f) (I:InputROM b f):
    Look C I prog s V M m₀ R w K L₀ R₀ m d (Spot.charge R w) pc hit miss base xs owner
      (allow h role xs owner dec R w M V L₀ R₀ m):=by
  intro σ H j addr view pos size mem z p hu hv
  obtain ⟨ρ,J,k,r,le,keep,_,a,e⟩:=Spot.returned view C I (fenced site) pos size mem z
    (K:=K) ⟨p.tags.table,p.max,p.room⟩ hu hv
  obtain ⟨run,clean⟩:=Scratch.replay r
  exact ⟨ρ,J,k,run,le,keep,clean,a,e⟩

variable {Y Z : Tape F} {l gatePc exit stage : Nat} {js : List Nat}
theorem probeSpot (h : Enabled T sc inp s)
    (weights : Ix b → Word b) (L : Sequence a b (gatePc+5) pc hit emptyPc ret exit prog)
    (beginLoop : Lines b gatePc save prog)
    (site : Spot.Placed b pc (emptyPc+5) hit prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (entries : ListOK (Item s X name b n m (allow h role xs owner dec R w M V L₀ R₀ m)) X n l (s.line.desk.domain role))
    (cur : X.ix 27=l) (pos : σ.pc.val=gatePc)
    (bank : Panel H V M m₀ R w K L₀ R₀ m)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X (hit+26)) n)
    (space : Small b (n+(s.line.desk.domain role).length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X) :
    ∃ τ J Z t z, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ (s.line.desk.domain role).length*rate a inp d (Spot.charge R w) + 8 ∧
      z ≤ n+(s.line.desk.domain role).length*bump a inp ∧
      Panel J V M m₀ R w K L₀ R₀ m ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Same X Z ∧ Z.ix 27=l+3*skips s (s.line.desk.domain role) ∧
      Start prog inp (pack x Z (hit+26)) z ∧
      Stops C x Z (s.line.desk.probe role) z ret exit τ ∧ J.main .gram=H.main .gram ∧ Roots J s name Z z (s.line.desk.probe role) :=by
  have result : Look C (env C inp weights) prog s V M m₀ R w K L₀ R₀ m d (Spot.charge R w)
      pc hit (emptyPc+5) base xs owner (allow h role xs owner dec R w M V L₀ R₀ m):=by
    exact lookup (dec:=dec) (role:=role) (m₀:=m₀) (d:=d) h site C _
  exact probe (ready:=allow h role xs owner dec R w M V L₀ R₀ m) h weights L beginLoop
    (fun v=>Spot.View.active v) result size mem headers model fit
    entries cur pos bank saved start space buf
#print axioms probeSpot
end Live
end WordRAM.Native.Consult.Track
