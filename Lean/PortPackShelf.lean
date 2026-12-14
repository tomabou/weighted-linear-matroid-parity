import PortPackRank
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

open PortChart.Exit.Compact (height_eq)
open PortChart.Exit.Reopen (H)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]


open PortScanArena (Arena)
open Yard (Fenced vault)

theorem Numbered.dim (m : Numbered t u p x y h routes) : y.index 1=physical u.n :=
  m.live.live.factors.dim

theorem Numbered.inner (m : Numbered t u p x y h routes) : y.index 5=FiveBound.width u.n :=
  m.live.live.factors.inner

theorem Numbered.stable (m : Numbered t u p x y h routes) (legal : u.Legal)
    (f : Fenced t u R h.board p) (ar : Arena t u R x) :
    ∀i,control t u.n≤i→i<p.T→y.index i=x.index i := by
  have lo : p.U+2*physical u.n≤control t u.n := by
    rw [f.place.queue]; exact (Reroll.orderBound legal t).2.1
  have bound : Deck.key t u.n≤control t u.n := by unfold Reroll.control;omega
  have lay:=f.place.order
  have fit:=f.bound ar
  have grow:=m.growth
  intro i l r
  exact m.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Numbered.bands (m : Numbered t u p x y h routes) (legal : u.Legal)
    (f : Fenced t u R h.board p) (ar : Arena t u R x) :
    y.index (control t u.n+17)=x.index (control t u.n+17) ∧
    (∀i,vault u.n R≤i→i<vault u.n R+16*(physical u.n*physical u.n)→y.index i=x.index i) ∧
    (∀i,p.A≤i→i<p.A+physical u.n→y.index i=x.index i) := by
  have start:=f.low
  have finish:=f.spare
  have lo : p.U+2*physical u.n≤control t u.n := by
    rw [f.place.queue]; exact (Reroll.orderBound legal t).2.1
  have bound : Deck.key t u.n≤control t u.n := by unfold Reroll.control;omega
  obtain ⟨_,_,_,_,hn⟩:=Reroll.dimensions m.live
  have pos : 0<physical u.n:=Nat.mul_pos (by decide) hn
  have lay:=f.place.order
  have fixed:=f.fixed
  have lim:=f.upper
  have fit:=ar.safe
  have grow:=m.growth
  have low : R≤vault u.n R := Nat.le_add_right _ _
  refine ⟨m.stable legal f ar _ (by omega) (by omega),?_,?_⟩
  · intro i l r
    exact m.stable legal f ar _ (by omega) (by omega)
  intro i l r
  have endAt : p.R+physical u.n*(rawBook h).cs.length≤p.A := by
    rw [cardLength];exact f.place.fit
  exact m.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Numbered.finish (_m : Numbered t u p x y h routes)
    (f : Fenced t u R h.board p) : p.E=p.B+7*(book u h).cs.length := by
  change p.E=p.B+7*((rawBook h).cs.map (cut (rawBook h)).put).length
  rw [List.length_map,cardLength]
  exact f.place.endAt

theorem ownerBound (r : h.Restart sc u routes)
    (old : Closed t u q h p routes x s) (mk : k∈(book u h).cs) :
    grand u+k<physical u.n := by
  have names : Indexed (span u) (post h routes) (rawBook h) :=
    Indexed.station r.present.base r.present.even
  change k∈(rawBook h).cs.map (cut (rawBook h)).put at mk
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp mk
  have size:=names.limit old.scene.size
  unfold capacity at size
  have slot:=names.cutSmall.mpr mi
  have eq:=PortController.totalColumns u r.present.even
  omega

#print axioms Numbered.dim
#print axioms Numbered.inner
#print axioms Numbered.stable
#print axioms Numbered.bands
#print axioms Numbered.finish
#print axioms ownerBound
end PortGauge.Trim.Pack
