import PortPackQuote
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


variable {f f' : Nat→Bool} {path : Nat→Nat} {b : Alias}

open PortChart.Exit.Compact (ledger bud_eq tip_eq)
open PortChart.Exit.Reopen.Gauge.Device (rotate)

open PortDeadlineMerge (key)
open PortRefresh (twin twinRun)
open PortLaunch.Records (ptr)
set_option maxHeartbeats 2400000
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

structure Published (t : Table) (u : Input F P) (p : Region) (x y : Ctrl F P)
    (w : Books P) (a b : Alias) (g : ForestLine.Executable.Shelf F) : Prop
    extends Mappings y (physical u.n) p.T a g.axes where
  live : Live t u (FiveStore.initial (chart a g).M) y
  raw : Raw y p.X (chart a g).axes
  stamps : Stamped y (physical u.n) w a b p.B (p.X+physical u.n) p.R w.cs.reverse
  spare : ∀j,j<w.cs.length→y.index (p.B+7*j+1)=x.index (p.B+7*j+1)
  growth : x.index (header t+1)+physical u.n*physical u.n≤y.index (header t+1)
  keep : ∀i,Deck.key t u.n≤i→i<y.index (header t+1)→
    (i<p.U ∨ p.U+2*physical u.n≤i)→(i<p.T ∨ p.T+2*physical u.n≤i)→
    (i<p.B ∨ p.E≤i)→(i<p.X ∨ p.V≤i)→(i<p.R ∨ p.R+physical u.n*w.cs.length≤i)→y.index i=x.index i
  value : ∀i,(i<p.U ∨ p.U+2*physical u.n≤i)→
    (i<p.old ∨ p.old+2*physical u.n≤i)→y.value i=x.value i
  result : y.result=x.result
  ctrl : Words y (control t u.n) p
  old : y.index (control t u.n+15)=p.old

theorem Lined.ctrl (r : Lined t u p x y w a b g) (legal : u.Legal)
    (ord : Placement t u h.board p) (top : p.A≤x.index (header t+1))
    (given : Words x (control t u.n) p) (old : x.index (control t u.n+15)=p.old) :
    Words y (control t u.n) p ∧ y.index (control t u.n+15)=p.old := by
  have low : p.U+2*physical u.n≤control t u.n := by
    rw [ord.queue];exact (Reroll.orderBound legal t).2.1
  have hi:=ord.order
  have grow:=r.growth
  have bound : Deck.key t u.n≤control t u.n := by unfold Reroll.control;omega
  have e (i : Nat) (m : i≤15) : y.index (control t u.n+i)=x.index (control t u.n+i) :=
    r.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨⟨(e 0 (by decide)).trans given.start,
    (e 1 (by decide)).trans given.stop,
    (e 2 (by decide)).trans given.old,
    (e 3 (by decide)).trans given.mask,
    (e 4 (by decide)).trans given.rows,
    (e 5 (by decide)).trans given.cols,
    (e 6 (by decide)).trans given.boundary,
    (e 7 (by decide)).trans given.labels,
    (e 8 (by decide)).trans given.colLabels,
    (e 9 (by decide)).trans given.endLabels,
    (e 10 (by decide)).trans given.signed,
    (e 11 (by decide)).trans given.cache,
    (e 12 (by decide)).trans given.queue⟩,
    (e 15 (by decide)).trans old⟩

theorem publish (r : Lined t u p x y w a b g)
    (prices : Quotes y z p (physical u.n) a g.axes)
    (wide : 49≤p.T) (l₀ : p.T≤p.B) (l₁ : p.B≤p.X) (l₂ : p.X≤p.R)
    (sep : p.U+2*physical u.n≤p.old) (up : p.old+2*physical u.n≤p.B)
    (hdr : Words y (control t u.n) p) (d : y.index (control t u.n+15)=p.old) :
    Published t u p x z w a b g := by
  have lo:=Reroll.controlFloor t u.n
  have hd:=StencilPivotWindow.ceiling t
  have current := prices.keep (header t+1) (.inr (by omega))
  have attr (i : Nat) : z.index (control t u.n+i)=y.index (control t u.n+i) :=
    prices.keep _ (.inr (by omega))
  have live : Live t u (FiveStore.initial (chart a g).M) z := by
    have bot:=StencilPivotWindow.bounds r.live
    change header t+8≤Deck.key t u.n ∧ Deck.key t u.n≤y.index (header t+1) at bot
    refine StencilPivotWindow.keep r.live ?_ (fun i _=>congrFun prices.field i)
    intro i k
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<Deck.key t u.n ∨ y.index (header t+1)≤i at k
    exact prices.keep _ (by unfold exempt;omega)
  have floor:=Deck.floor t u.n
  refine ⟨⟨fun _ hi=>(prices.keep _ (.inr (by omega))).trans (r.direct _ hi),
    fun _ hi=>(prices.keep _ (.inr (by omega))).trans (r.back _ hi)⟩,
    live,rawMove r.raw (fun _ h _=>prices.keep _ (.inr (by omega))),?_,
    fun _ h=>(prices.keep _ (.inr (by omega))).trans (r.spare _ h),
    by rw [current];exact r.growth,?_,
    fun i hi pi=>(prices.value _ hi pi).trans (congrFun r.value i),prices.result.trans r.result,
    ⟨(attr 0).trans hdr.start,
    (attr 1).trans hdr.stop,
    (attr 2).trans hdr.old,
    (attr 3).trans hdr.mask,
    (attr 4).trans hdr.rows,
    (attr 5).trans hdr.cols,
    (attr 6).trans hdr.boundary,
    (attr 7).trans hdr.labels,
    (attr 8).trans hdr.colLabels,
    (attr 9).trans hdr.endLabels,
    (attr 10).trans hdr.signed,
    (attr 11).trans hdr.cache,
    (attr 12).trans hdr.queue⟩,
    (attr 15).trans d⟩
  · refine r.stamps.move (fun _ m _=>prices.keep _ (.inr (by omega)))
      (fun _ m _=>prices.keep _ (.inr (by omega))) (fun _ m _=>prices.keep _ (.inr (by omega))) ?_
    intro i hi _
    unfold Deck.value
    rw [prices.value _ (by omega) (by omega),prices.value _ (by omega) (by omega)]
  intro i h₀ h₁ s₁ s₂ s₃ s₄ s₅
  rw [current] at h₁
  exact (prices.keep _ (.inr (by omega))).trans (r.keep _ h₀ h₁ s₁ s₂ s₃ s₄ s₅)

#print axioms Lined.ctrl
#print axioms publish
end PortGauge.Trim.Pack
