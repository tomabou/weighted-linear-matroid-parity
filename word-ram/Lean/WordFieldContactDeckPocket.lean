import WordFieldContactDeckCharge
import WordGaugeBitmapPocket
import WordFieldContactRegion

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Flag (CopyKeeps)
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit
open PortChart (tape queueBase)
open PortBill (physical)
open StencilPort (header)
open StencilStartup (directory)
open PortClip (Live)
open ParityPriceDigits (count)
open StencilPivotCursor (key)
set_option maxHeartbeats 900000
set_option maxRecDepth 9300
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {X Y : Ctrl F P} {b R w K : Nat} {H B : File b}
  {c : Cursor sc u} {t : TensorBlocks.Table} {S : FiveStore.Store F}
  {name : Nat→Nat} {L : Nat→Nat→Int}

theorem Pocket.afterDeck (legal : u.Legal) (pre : Pocket t c X H name L R w K)
    (live : Live t u S X) (high : HighAt t u X) (bank : CopyKeeps H B) (field : Y.field=X.field)
    (area : (region t u (src c)).A≤X.index (header t+1))
    (frame : ∀i,(i<30∨34<i)→i≠24→i≠25→
      (i<(region t u (src c)).B∨(region t u (src c)).E≤i) →
      (i<(region t u (src c)).R∨(region t u (src c)).R+physical u.n*((src c).board.old++(src c).board.new).length≤i) →
      Y.index i=X.index i) :
    Pocket t c Y B name L R w K ∧ Live t u S Y ∧ HighAt t u Y := by
  let z:=region t u (src c)
  let N:=physical u.n
  let D:=directory t u.n
  have h : 36<header t := by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have geom : z.B=D+109*N+16 ∧ z.R≥z.B ∧
      z.R+N*((src c).board.old++(src c).board.new).length≤z.A ∧ z.E≤z.A := by
    have eq : PortGauge.Reroll.control t u.n=D+41*N := by unfold D N PortGauge.Reroll.control PortGauge.Deck.key;omega
    unfold z region
    dsimp
    rw [eq,List.length_append]
    unfold N
    omega
  have pos (i:Nat) (above:36<i) (less:i<z.B) : Y.index i=X.index i := by
    have reach : i<z.R := Nat.lt_of_lt_of_le less geom.2.1
    exact frame i (.inr (by omega)) (by omega) (by omega) (.inl less) (.inl reach)
  have head : Y.index (header t+1)=X.index (header t+1) := by
    apply pos _ (by omega)
    have dz:header t≤D:=by unfold D directory;omega
    omega
  have loop : Y.index (StencilPivotCursor.key D N+3)=X.index (StencilPivotCursor.key D N+3) := by
    apply pos
    · unfold StencilPivotCursor.key D directory;omega
    unfold StencilPivotCursor.key
    omega
  have queueLo : header t≤queueBase t u := by unfold queueBase PortChart.flags PortChart.archive;omega
  have queueHi : queueBase t u+2*N≤z.B := by
    rw [geom.1]
    have hn := legal.2.1
    unfold queueBase PortChart.flags PortChart.archive N D directory physical ParityPriceDigits.count Input.n
    unfold Input.n at hn
    omega
  have endpt:∀i,queueBase t u≤i→i<queueBase t u+2*N→Y.index i=X.index i :=
    fun i a b=>pos i (by omega) (Nat.lt_of_lt_of_le b queueHi)
  have keptSeal (n : Nat) (b : n≤1) : Y.index (Seal.slot D N+n)=X.index (Seal.slot D N+n) := by
    apply pos
    · unfold Seal.slot D directory;omega
    unfold Seal.slot
    omega
  have ⟨hints,routes⟩:=bank.routed pre.hints pre.route
  refine ⟨⟨bank.full pre.charged,hints,routes,?_,bank.panels pre.panel,⟨?_,?_⟩,loop.trans pre.countAt,
      ⟨(keptSeal 0 (by decide)).trans pre.archive.1,(keptSeal 1 (by decide)).trans pre.archive.2⟩⟩,?_,?_⟩
  · exact fun i hi=>(bank.names _ _).trans (pre.current i hi)
  · intro i hi
    change Y.index (queueBase t u+i)≠0 ↔ _
    rw [endpt _ (by omega) (by omega)]
    exact pre.flags.rows i hi
  · intro i hi
    change Y.index (queueBase t u+N+i)≠0 ↔ _
    rw [endpt _ (by omega) (by omega)]
    exact pre.flags.cols i hi
  · apply Arena.preserve (Y:=tape Y) live _ field
    intro i pin
    change i<7 ∨ i=9 ∨ (header t≤i ∧ i<D+N*9) ∨ X.index (header t+1)≤i at pin
    have zd : header t≤D := by unfold D directory;omega
    have za : z.B≤z.A := geom.2.1.trans (Nat.le_trans (Nat.le_add_right _ _) geom.2.2.1)
    have hh : i<7∨i=9 → Y.index i=X.index i := by
      intro il
      have bc := geom.1
      have rr := geom.2.1
      have v : i<z.B := by omega
      exact frame _ (.inl (by omega)) (by omega) (by omega) (.inl v)
        (.inl (v.trans_le rr))
    rcases pin with a|b|⟨lo,hi⟩|after
    · exact hh (.inl a)
    · exact hh (.inr b)
    · have q:=geom.1
      exact pos _ (by omega) (by omega)
    have room : z.B≤i := za.trans (area.trans after)
    have hb : 36<i := by have q:=geom.1;omega
    exact frame _ (.inr (by omega)) (by omega) (by omega)
      (.inr (geom.2.2.2.trans (area.trans after))) (.inr (geom.2.2.1.trans (area.trans after)))
  unfold HighAt at *
  rwa [head]

#print axioms Pocket.afterDeck
end WordRAM.FieldCPU.ContactSeed.CardWords
