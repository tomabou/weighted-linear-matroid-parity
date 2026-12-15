import WordFieldDriver
import WordThreadLoop
/-! A whole logical domain of partner queries, including all field
tests, charged directly to the concrete host segment. Its internal
reads are *not* charged again via the per-slot probe tariff. -/
namespace WordRAM.Native.Consult
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}



variable {Y Z : Tape F} {l gatePc exit stage : Nat} {js : List Nat}

/- The roster cursor at 27 may move. Every other high word is frozen. -/

variable {es : List (FiveStore.Op F)} {bills reads host : Nat} {post : Machine b f→Prop}

theorem probeDriver (h : Enabled T sc inp s)
    (weights : Ix b → Word b) (L : Sequence a b (gatePc+5) pc hit emptyPc ret exit prog)
    (beginLoop : Lines b gatePc save prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, Header b n X s.line name (owner z) z.1 ∧ 28≤z.1)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (entries : ListOK (Listing h X role o xs owner dec R w M V name b n m) X n l (s.line.desk.domain role))
    (cur : X.ix 27=l) (pos : σ.pc.val=gatePc)
    (bank : Banks H m R w u A M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X (hit+19)) n)
    (space : Small b (n+(s.line.desk.domain role).length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (tail : ∀ (τ : State b f) (J : File b) (Z : Tape F) (z : Nat),
      z ≤ n+(s.line.desk.domain role).length*bump a inp →
      Banks J m R w u A M V →
      Buffer a.tab S (physical inp.n) (width inp.n) D Z → Same X Z →
      Z.ix 27=l+3*skips s (s.line.desk.domain role) →
      Start prog inp (pack x Z (hit+19)) z →
      Stops C x Z (s.line.desk.probe role) z ret exit τ →
      Driver a C inp weights prog post S es bills ⟨τ,J⟩ reads host) :
    Driver a C inp weights prog post S es bills ⟨σ,H⟩ reads
      ((s.line.desk.domain role).length*rate a inp d R w + 8+host) := by
  obtain ⟨τ,J,Z,t,z,go,lim,low,v,bf,same,key,st,exit⟩ :=
    probe h weights L beginLoop size mem headers model fit entries cur pos bank saved start space buf
  exact Driver.pad (Nat.le_refl _) (Nat.add_le_add_right lim host)
    (.host go (tail τ J Z z low v bf same key st exit))

#print axioms probeDriver
end WordRAM.Native.Consult
