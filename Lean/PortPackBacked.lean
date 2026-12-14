import PortPackPrint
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

structure Lined (t : Table) (u : Input F P) (p : Region) (x y : Ctrl F P)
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
  value : y.value=x.value
  result : y.result=x.result

theorem cardLength (h : Harvest F P) :
    (reserve h.board).cs.length=(h.board.old++h.board.new).length := List.length_reverse


omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem carrySplit (r : Backup.mounted x N w J D R ks)
    (high : ∀i,J≤i→i<D+2*ks.length→(i<J+7*ks.length ∨ D≤i)→y.index i=x.index i)
    (mask : ∀i,R≤i→i<R+N*ks.length→y.index i=x.index i) (b₀ : J+7*ks.length≤D)
    (d₀ : D+2*ks.length≤R) (value : y.value=x.value) :
    Backup.mounted y N w J D R ks := by
  induction ks generalizing J D R with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at b₀ d₀ high mask
    rw [Nat.mul_succ] at mask
    have e:=r.1
    refine ⟨⟨(high _ (by omega) (by omega) (by omega)).trans e.name,(high _ (by omega) (by omega) (by omega)).trans e.top,
      (high _ (by omega) (by omega) (by omega)).trans e.other,(high _ (by omega) (by omega) (by omega)).trans e.side,?_,?_,
      (high _ (by omega) (by omega) (by omega)).trans e.ptr,fun i hi=>(mask _ (by omega) (by omega)).trans (e.mark _ hi)⟩,
      ih r.2 (fun _ a b c=>high _ (by omega) (by omega) (by omega)) (fun _ a b=>mask _ (by omega) (by omega)) (by omega) (by omega)⟩
    · unfold Backup.linkAt
      rw [high _ (by omega) (by omega) (by omega),high _ (by omega) (by omega) (by omega),high _ (by omega) (by omega) (by omega)]
      exact e.link
    simp only [Deck.value,value];exact e.fee

theorem backed (legal : u.Legal) (r : h.Restart sc u routes)
    (old : Closed t u q h p routes x s) (room : Backup.room (physical u.n) p (h.board.old++h.board.new).length)
    (m : Prepared t u p x y (axis (span u) (reserve h.board)) (post h routes)) :
    Backup.mounted y (physical u.n) (reserve h.board) p.B (p.X+physical u.n) p.R
      (reserve h.board).cs.reverse := by
  have e:=old.last.place
  have o:=e.order
  have low:=Reroll.orderBound legal t
  have u₁ : p.U+2*physical u.n≤control t u.n := by rw [e.queue];exact low.2.1
  have l:=e.queue
  have f:=e.fit
  have z:=e.endAt
  have v:=e.limit
  have top:=old.last.room
  have g₀:=m.grown
  have h₀:=old.scene.size
  have names : Indexed (span u) (post h routes) (reserve h.board) :=
    Indexed.station r.present.base r.present.even
  have small:=PortLedger.placed (xs:=(post h routes).axes) (ys:=List.range (physical u.n))
    ⟨names.disjoint,fun _ mi=>List.mem_range.mpr (h₀ _ mi)⟩
  rw [List.length_range,r.tour.toLayout.axes] at small
  unfold Backup.room at room
  have full:=Backup.readAll r.contact old.last old.linked
  refine carrySplit (J:=p.B) full ?_ ?_ ?_ ?_ m.value
  · intro i lo hi away
    rw [List.length_reverse,cardLength] at hi away
    exact m.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i lo hi
    rw [List.length_reverse,cardLength] at hi
    exact m.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [List.length_reverse,cardLength];omega
  rw [List.length_reverse,cardLength];exact room
#print axioms backed
end PortGauge.Trim.Pack
