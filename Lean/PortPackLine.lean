import PortPackBacked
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
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem lined (legal : u.Legal) (r : h.Restart sc u routes)
    (old : Closed t u q h p routes x s)
    (m : Prepared t u p x y (axis (span u) (reserve h.board)) (post h routes))
    (d : Cards y z p (physical u.n) (reserve h.board) (axis (span u) (reserve h.board))
      (cut (reserve h.board)) (post h routes).axes) :
    Lined t u p x z (reserve h.board) (axis (span u) (reserve h.board))
      (cut (reserve h.board)) (post h routes) := by
  have hd:=StencilPivotWindow.ceiling t
  have floor:=Deck.floor t u.n
  have e:=old.last.place
  have o:=e.order
  have low:=Reroll.orderBound legal t
  have upper : p.U+2*physical u.n≤control t u.n := by rw [e.queue];exact low.2.1
  have l:=e.queue
  have f:=e.fit
  have z₀:=e.endAt
  have top:=old.last.room
  have pre:=m.grown
  have bot:=StencilPivotWindow.bounds m.live
  change header t+8≤Deck.key t u.n ∧ Deck.key t u.n≤y.index (header t+1) at bot
  have safe (i : Nat) (k : i<7 ∨ i=9 ∨ header t≤i ∧ i<Deck.key t u.n ∨
      y.index (header t+1)≤i) : z.index i=y.index i :=
    d.keep _ (by unfold fence;omega) (by omega) (by omega) (by rw [cardLength];omega)
  have cursor:=safe (header t+1) (by omega)
  refine ⟨d.maps,StencilPivotWindow.keep m.live safe (fun i _=>congrFun d.field i),
    rawMove m.raw ?_,d.stamps,?_,by rw [cursor];exact pre,?_,d.value.trans m.value,d.result.trans m.result⟩
  · intro i a₀ a₁
    have len : (chart (axis (span u) (reserve h.board)) (post h routes)).axes.length=
      (post h routes).axes.length := by
      unfold ForestLine.Executable.Shelf.axes ForestLine.Executable.Shelf.rows ForestLine.Executable.Shelf.cols
      simp [chart]
    rw [len] at a₁
    have v : p.V=p.X+(post h routes).axes.length := by
      rw [e.limit,r.tour.toLayout.axes]
    exact d.keep _ (.inr (by omega)) (by omega) (by omega) (by omega)
  · intro i hi
    rw [d.spare _ hi]
    rw [cardLength] at hi
    exact m.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)
  intro i ll rr g₁ g₂ g₃ g₄ g₅
  rw [cursor] at rr
  exact (d.keep _ (.inr (by omega)) g₁ g₃ g₅).trans (m.keep _ ll rr g₁ g₂ g₄)

def line (t : Table) := materialize t ;;ₚ printCards t
def lineFee (t : Table) (n : Nat) := scale (physical n)+Reroll.cost t n+cardFee (physical n)

theorem lineRun (legal : u.Legal) (r : h.Restart sc u routes)
    (old : Closed t u q h p routes x s) (room : Backup.room (physical u.n) p (h.board.old++h.board.new).length) :
    ∃z,Runs sc u (line t) x z (lineFee t u.n) ∧
      Lined t u p x z (reserve h.board) (axis (span u) (reserve h.board))
        (cut (reserve h.board)) (post h routes) := by
  obtain ⟨y,l,m⟩:=startRun legal r old
  have hdr:=m.motion legal (h:=h) old.last.place old.last.room old.last.ctrl
  have read:=backed legal r old room m
  obtain ⟨_,_,_,dim,hn⟩:=Reroll.dimensions m.live
  have p₀ : 0<physical u.n := by unfold physical;omega
  have e:=old.last.place
  have o:=e.order
  have low:=Reroll.orderBound legal t
  have floor:=Deck.floor t u.n
  have upper : p.U+2*physical u.n≤control t u.n := by rw [e.queue];exact low.2.1
  have l₀:=e.queue
  have m₀:=e.mask
  have f:=old.few
  have z₀ : p.E=p.B+7*(reserve h.board).cs.length := by rw [cardLength,e.endAt]
  have site : Lanes (physical u.n) p.U p.M p.T p.B (p.X+physical u.n) p.R
      (reserve h.board).cs.length :=
    ⟨by omega,by omega,by omega,e.maps,by omega,by rw [cardLength];exact room⟩
  obtain ⟨z,g,k⟩:=printRun sc hdr dim p₀ z₀ (by omega) (by rw [cardLength];omega) site
    (fun _ mk=>useful r mk) r.tour.vault.unique m.toMappings old.scene.size read
  exact ⟨z,l.seq g,lined legal r old m k⟩

#print axioms lined
#print axioms lineRun
end PortGauge.Trim.Pack
