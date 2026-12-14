import PortSeatRecovery
/-! No extra route-address, ownership, or activity input is needed at Reopen. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)
open PortGauge.Trim.Yard (Fenced vault)
open PortGauge.Trim.Pack (Seal)
open PortGauge.Trim.Yard (vaultFee locate locateRun)
open FiveBound (width)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortChart.Exit.Compact (axis cut accounts routed chart Indexed)
open PortController (span)
open PortRefresh (Plan Prices)
open PortShadow (Signed)
open PortChart.Replay (many manyRun)
variable {G : Nat} {way : Bool}
open PortGauge.Trim.Pack (Numbered)
variable {s₀ : FiveStore.Store F} {d₀ : PortPivot.Bid}
structure Fed (t : Table) (u : Input F P) (R : Nat) (p : Region) (h : Harvest F P)
    (routes : Nat→List Nat) (x y : Ctrl F P) : Prop extends
    Shift x y (handle u.n R) (handle u.n R) p.B p.J where
  archive : stageArchive t u R h p routes y
  space : Space t u y
  arena : Arena t u R y
  inner : y.index 5=width u.n
  raw : Raw y p.X (compact u h routes).desk.shelf.axes
  prices : Prices t u y (compact u h routes).desk
  signed : Signed u.n R y (compact u h routes).desk (goods u h)

theorem recoveredArchive (r : h.Restart sc u routes) (legal : u.Legal)
    (prior : PortGauge.Trim.Closed t u d₀ h p₀ routes x s₀)
    (region : Fenced t u R h.board p₀) (ar : Arena t u R x)
    (m : Numbered t u p₀ x y h routes) (g : Near u.n R p₀)
    (l : x.index (control t u.n+17)=p₀.A) (log : Logged h p₀.A x)
    (v : Shift y z (handle u.n R) (handle u.n R) p₀.B p₀.J)
    (prev : History z (physical u.n) (strips p₀.T (physical u.n))
      (reserve h.board) routes p₀.B h.board.old) :
    Fed t u R p₀ h routes y z := by
  have sp:=m.space legal prior r.present.even
  have ar':=m.arena region ar
  have pos:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have lo:=g.low
  have clo:=controlFloor t u.n
  have chi:=region.low
  have mid:=region.place.middle
  have last:=region.place.last
  have q:=g.afterCards
  have c:=g.afterRaw
  have e:=g.afterMasks
  have count:=prior.few
  rw [List.length_append] at count
  have t₁ : 0<physical u.n:=by unfold physical;omega
  obtain ⟨a,b⟩:=g.hook pos
  have start : R≤handle u.n R:=by omega
  have first : R≤p₀.B:=by omega
  obtain ⟨s,w⟩:=v.space start first ar' sp
  have keep (i : Nat) (r : i<10∨43<i) (f : i<p₀.B∨p₀.J≤i∨(i-p₀.B)%7≠1) :
      z.index i=y.index i:=v.keep _ r (by omega) f
  have post (i : Nat) (r : p₀.J≤i) : z.index i=y.index i:=keep _ (by omega) (by omega)
  have saved:=m.bands legal region ar
  have maps:=g.aliasing
  have fixed:=region.fixed
  have zdata:=m.toMappings
  rw [r.tour.toLayout.axes] at zdata
  have aliases : Mappings z (physical u.n) p₀.T (axis (span u) (reserve h.board))
      (rack h.board).axes := by
    refine ⟨?_,?_⟩
    · intro i hi
      exact (keep _ (by omega) (by omega)).trans (zdata.direct i hi)
    intro i hi
    exact (keep _ (by omega) (by omega)).trans (zdata.back i hi)
  refine ⟨v,⟨region,(keep _ (by decide) (by omega)).trans m.dim,
    v.controls start first chi m.ctrl,(keep _ (by omega) (by omega)).trans (saved.1.trans l),
    log.keep (fun i l f=>(post _ (by omega)).trans (saved.2.2 _ l (by omega))),
    aliases,rawBound r prior,by rw [List.length_append];omega,?_,prev⟩,
    s,w,(keep _ (by decide) (by omega)).trans m.inner,rawMove m.raw (fun i l _=>post _ (by omega)),
    ?_,?_⟩
  · exact reread m.stamps (by omega) (by omega) (by omega)
      (fun _ l a=>keep _ (by omega) (by omega))
      (fun _ l=>post _ (by omega)) (fun _ l=>post _ (by omega)) v.val
  · intro i hi;rw [PortDeadlineMerge.key,v.val];exact m.prices i hi
  intro i hi
  have eq : PortShadow.base u.n R=p₀.old:=region.shadow.1.symm
  rw [eq,PortDeadlineMerge.key,v.val]
  exact m.signed i hi

theorem recoverArchiveRun (r : h.Restart sc u routes) (legal : u.Legal)
    (prior : PortGauge.Trim.Closed t u d₀ h p₀ routes x s₀)
    (region : Fenced t u R h.board p₀) (ar : Arena t u R x)
    (old : Hooks x u.n R h.ledger routes) (m : Numbered t u p₀ x y h routes)
    (l : x.index (control t u.n+17)=p₀.A) (log : Logged h p₀.A x)
    (wide : 128≤header t) :
    ∃z,Runs sc u (register t false) y z (registerFee u.n) ∧ Fed t u R p₀ h routes y z := by
  obtain ⟨z,a,v,p⟩:=receiveRun r legal prior region ar old m wide
  have s:=m.space legal prior r.present.even
  exact ⟨z,a,recoveredArchive r legal prior region ar m
    (yards region wide (Nat.lt_of_lt_of_le s.legal.1 s.legal.2)) l log v p⟩
#print axioms recoveredArchive
#print axioms recoverArchiveRun

end PortSeat
