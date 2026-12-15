import WordGaugeDirectory
import WordFieldMetadata
/-! The exact ordinary directory lies between protected regions, shares
the same names as FiveStore, and uses N+1 to mark every inactive name,
including gaps left by retirements and by logical label reuse. -/
namespace WordRAM.Native.Pane
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p : Nat} {s : Frontline F P} {name : Nat→Nat} {X Y : Tape F}
  {S : FiveStore.Store F}

open FieldCPU
open StencilPort (header)
open StencilRelink (Buffer)
variable {top width : Nat} {L : Layout F P b k} {σ : Machine b k}

theorem Directory.slot (d : Directory b n D N X s name) (m : i∈s.desk.shelf.axes) :
    X.ix (address D N (name i)+2)=name i := (d.hdr i m).label

theorem Directory.valid (d : Directory b n D N X s name) (l : z<N) :
    X.ix (address D N z+2)=z ↔ live s name z := by
  constructor
  · intro e
    by_cases v : live s name z
    · exact v
    have := d.absent z l v;omega
  rintro ⟨i,m,rfl⟩
  exact d.slot m

theorem Directory.gone (d : Directory b n D N X s name) (l : z<N) :
    N<X.ix (address D N z+2) ↔ ¬ live s name z := by
  constructor
  · intro e v;have := (d.valid l).mpr v;omega
  intro no;rw [d.absent z l no];omega

theorem install (legal : u.Legal) (r : Reach T sc u x)
    (model : WordField.Indexed x.line name top) (fit : top≤physical u.n)
    (cap : Small b n) (lo : 42≤D+11*physical u.n) (hi : D+16*physical u.n≤n)
    (space : D+16*physical u.n≤X.ix (header T+1))
    (buf : Buffer T S (physical u.n) width D X) :
    let Y := draw D (physical u.n) x.line name X
    Directory b n D (physical u.n) Y x.line name ∧ Buffer T S (physical u.n) width D Y := by
  obtain ⟨ok,_,_,_,_,act⟩:=r.authorized
  have len : (axes x).length≤6*grand u := (ok.state.bounded act).2
  have lim := (WordAudit.sizes legal).2.1
  obtain ⟨d,e⟩:=direct (X:=X) model fit (high legal r).2 (show (axes x).length≤physical u.n by omega) lo hi cap
  refine ⟨d,Arena.preserve buf (fun i m=>e i ?_) rfl⟩
  unfold Arena.pinned at m
  omega

theorem maintain (legal : u.Legal) (r : Reach T sc u x) (a : Ready sc u x) (q : a.step=some y)
    (active : Seen (L.packed u) u.n x σ name top S)
    (cap : Small b n) (lo : 42≤D+11*physical u.n) (hi : D+16*physical u.n≤n)
    (space : D+16*physical u.n≤X.ix (header T+1))
    (buf : Buffer T S (physical u.n) width D X) :
    let tag := advance x y name top
    let Y := draw D (physical u.n) y.line tag X
    Directory b n D (physical u.n) Y y.line tag ∧ Buffer T S (physical u.n) width D Y := by
  have fit := (active.fit legal r.authorized.2.1 q).1
  have d := active.model
  have f : WordOrbit.Address.Fits x name top := ⟨d.lt,fun i m j l=>d.inj i j m l⟩
  exact install legal (r.move q) (WordField.index (f.advanceTo y)) fit cap lo hi space buf

#print axioms install
#print axioms maintain
end WordRAM.Native.Pane
