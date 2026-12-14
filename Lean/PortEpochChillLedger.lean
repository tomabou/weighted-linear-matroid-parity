import PortEpochChillOrigin
import PortEpochSelectSecure
/-! Initialize an honest fresh issue clock on the retained forest,
preserving all live cut names and all occupied physical pairs. -/
namespace PortEpoch.Later.Chill
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf Frontline)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open PortScanArena (Arena)
open PortGauge.Trim.Yard (vault Fenced allocate)
open PortChart.Exit (Books Harvest Mirror reserve graph)
open PortChart.Exit.Compact (capacity Indexed accounts)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortController (grand span)
open PortSeat (Restocked compact goods packed)
open PortLedger (Record cuts)
open BoardCalendar (Sample Log)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V W : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}
  {num past : Nat→Nat} {w : Books P}
  {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {bid:PortPivot.Bid} {h:Harvest F P}
  {routes:Nat→List Nat} {storage:Nat→Nat→List Nat}
  {b:Shelf F} {sheet:Sheet F P}
open PortChart.Exit.Chronicle (Placement Cash Journal Reserve reset)
open PortBill (lines)
open PortBufferStart (blank)
open FiveRoundsLedger (Family)
open PortFreshPairs (queue demand)
variable {f:Family} {M:FiveStore.Mat F}


def slate (sc:Scalars P) (u:Input F P) (h:Harvest F P) (routes:Nat→List Nat)
    (storage:Nat→Nat→List Nat) : Sheet F P :=
  ⟨compact u h routes,goods u h,PortChart.Exit.Compact.routed (span u) h routes,
    PortChart.Exit.Compact.kept (span u) (PortChart.Exit.reserve h.board) (h.reload sc u storage)⟩

theorem turn (p : PortChart.Exit.Compact.Renewed sc u h routes storage) :
    PortChart.Exit.RoundState.Rotor.Ready sc u (slate sc u h routes storage) :=
  ⟨p.state,.inl p.ready.direct.paid⟩

theorem book (g:Awake t sc u (blank M) x) (legal:u.Legal) (busy:0<g.current.deficit)
    (a:Placement u g.X.book f label) (forest:PortLedger.Forest (grand u) f) :
    AwakeBooked g (reset (grand u) f) label [] (BoardCalendar.init g.X.line.desk) := by
  have p:PortChart.Exit.Chronicle.Active u g.X.line g.X.book (reset (grand u) f) label:=PortChart.Exit.Chronicle.launch a forest
  have rank:=g.ready.state.limit p busy
  exact ⟨⟨p,Cash.begin legal rank M _, Journal.begin M, (fun _ e=>nomatch e),rfl,
    Log.Reversible.initial _ _,Log.origin _,Log.Uniform.initial _⟩,
    Reserve.begin legal (g.ready.state.bounded p).1 p M⟩

theorem Dense.bound (p:Dense u b w) (a:Placement u w f label) :
    w.cs.length≤(cuts f).length := by
  have nd:w.cs.Nodup:=by rw [p.keys];exact List.nodup_range
  have sub : w.cs.map label ⊆cuts f:=fun i m=>(a.reach i).mpr (List.mem_map.mp m)
  have q:=PortLedger.placed ⟨PortChart.Exit.Chronicle.nd_map nd a.inj,sub⟩
  rw [List.length_map] at q
  exact q

theorem Dense.debit (p:Dense u a.shelf w) (a₀:Placement u w f label) :
    let E:=reset (grand u) f
    a.shelf.axes.length≤2*lines u.m u.n+2*(cuts E.start).length ∧
    Range u a w E (queue (physical u.n) (lines u.m u.n) a.shelf.axes) := by
  have counts:=p.bound a₀
  have card:=p.axes.length_eq
  rw [List.length_range] at card
  let D:=reset (grand u) f
  have names:(cuts D.start).length=(cuts f).length:=rfl
  have hi:w.cs.length≤emitted D:=Nat.le_trans counts (Nat.le_add_right _ _)
  refine ⟨?_,Range.original ?_ ?_⟩
  · change a.shelf.axes.length≤2*lines u.m u.n+2*(cuts D.start).length
    rw [←PortEpoch.dimension];omega
  · intro i m
    have h:=List.mem_range.mp (p.axes.mem_iff.mp m)
    change i<2*(grand u+emitted D);omega
  · intro i m
    have h:=List.mem_range.mp (show i∈List.range w.cs.length from p.keys ▸ m)
    exact Nat.lt_of_lt_of_le h hi

theorem zero (g:Awake t sc u V x) :
    PortClipVacant.Zero (eval (FiveStore.initial g.X.line.desk.shelf.M))
      (queue (physical u.n) (lines u.m u.n) g.X.line.desk.shelf.axes) := by
  have box:=g.ready.state.mounted.st.armed.ready.live.sparse.2
  rw [FiveStore.initial_exact]
  intro k m i p
  obtain ⟨_,a,b⟩:=PortFreshPairs.availability m
  have out:i∉g.X.line.desk.shelf.axes:=by rcases p with rfl|rfl<;> assumption
  exact ⟨fun j=>Classical.byContradiction (fun h=>out (List.mem_append.mpr (.inl (box i j h).1))),
    fun j=>Classical.byContradiction (fun h=>out (List.mem_append.mpr (.inr (box j i h).2)))⟩

#print axioms book
#print axioms Dense.debit
#print axioms zero
end PortEpoch.Later.Chill
