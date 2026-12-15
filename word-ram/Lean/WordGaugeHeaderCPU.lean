import WordGaugePayload
import WordFieldSession
/-! Concrete finite-program lowering and exact space separation of the
directory writer. The linear input packet still needs its producer. -/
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

namespace Scatter
open FieldCPU
open RollCode (pack)
open StencilRelink (Buffer)
open StencilPort (header)
variable {f pc ret w top : Nat} {q : List Code} {C : Codec F f} {H : File b}
  {weights : Ix b→Word b} {ctrl : Ctrl F P}

structure Feed (D N : Nat) (s : Frontline F P) (name : Nat→Nat) (X : Tape F) : Prop where
  low : D+16*N≤X.ix 10
  high : X.ix 11=X.ix 10+2*(N+5*s.desk.shelf.axes.length)
  data : Ink X (X.ix 10) (payload s name D N)

theorem native (sc : Scalars P) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (site : Site q paint pc ret) (pre : Start q u (pack ctrl X pc) n)
    (buf : Buffer T S N w D X) (fit : top≤N)
    (model : WordField.Indexed s name top)
    (small : ∀i∈s.desk.shelf.axes,i<N) (len : s.desk.shelf.axes.length≤N)
    (lo : 42≤D+11*N) (hi : D+16*N≤n) (jump : ret≤n)
    (space : D+16*N≤X.ix (header T+1))
    (cap : Small b (n+42*N+1)) (feed : Feed D N s name X) :
    ∃ Y j, Run C ⟨image b C u,weights⟩ q (state C H (pack ctrl X pc))
      (.step (state C H (pack ctrl Y ret))) (j+1) ∧ j+1≤42*N+2 ∧
      Start q u (pack ctrl Y ret) (n+j) ∧ Buffer T S N w D Y ∧
      Directory b n D N Y s name ∧
      (∀i,reserved i → (i<D+11*N ∨ D+16*N≤i) → Y.ix i=X.ix i) := by
  obtain ⟨Y,ev,fields,keep,dir⟩:=emits model fit small len lo hi (cap.down (by omega))
    feed.low feed.data feed.high
  obtain ⟨front,back,rfl,rfl⟩ := site
  obtain ⟨j,le,post,run⟩:=FieldCPU.run sc C H weights front back ret ev pre (cap.down (by omega))
  refine ⟨Y,j,run,by omega,?_,Arena.preserve buf ?_ fields,dir,keep⟩
  · exact ⟨⟨Nat.le_trans jump (Nat.le_add_right _ _),post.moves.2⟩,
      post.prog,post.rows,post.pairs,post.columns⟩
  intro i pi
  have h : 30<header T := by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  unfold Arena.pinned at pi
  exact keep _ (by unfold reserved;omega) (by omega)

theorem seeded (sc : Scalars P) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (legal : u.Legal) (reach : Reach T sc u x)
    (site : Site q paint pc ret) (pre : Start q u (pack ctrl X pc) n)
    (buf : Buffer T S (physical u.n) w D X)
    (lo : 42≤D+11*physical u.n) (hi : D+16*physical u.n≤n) (jump : ret≤n)
    (space : D+16*physical u.n≤X.ix (header T+1))
    (cap : Small b (n+42*physical u.n+1)) (feed : Feed D (physical u.n) x.line (WordOrbit.Address.initial x) X) :
    ∃ Y j, Run C ⟨image b C u,weights⟩ q (state C H (pack ctrl X pc))
      (.step (state C H (pack ctrl Y ret))) (j+1) ∧ j+1≤42*physical u.n+2 ∧
      Start q u (pack ctrl Y ret) (n+j) ∧ Buffer T S (physical u.n) w D Y ∧
      Directory b n D (physical u.n) Y x.line (WordOrbit.Address.initial x) ∧
      (∀i,reserved i → (i<D+11*physical u.n ∨ D+16*physical u.n≤i) → Y.ix i=X.ix i) := by
  obtain ⟨a,_,_,_,_,v⟩:=reach.authorized
  have len : (axes x).length≤6*grand u := (a.state.bounded v).2
  have h := (WordAudit.sizes legal).2.1
  have short : (axes x).length≤physical u.n := by omega
  exact native sc C H weights site pre buf short (WordField.index (WordOrbit.Address.start x))
    (high legal reach).2 short lo hi jump space cap feed

#print axioms native
#print axioms seeded
end Scatter
end WordRAM.Native.Pane
