import PortChartGaugeTrimPin

/-! End-to-end pinning of the exact mask pointers, modes, links and charges during panel construction. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Form
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

open PortChart.Exit (Books)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
variable {w : Books P} {ks : List Nat}

open PortChart.Exit.Reopen.Gauge.Device (query opposite GeometryList)
open ForestLine.Executable (Shelf)
variable {g : Shelf F}

open Deck (Gap Saved key)
open PortChart.Exit.Reopen.Gauge.Device (Display)
open StencilClipSpec (agrees)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem assemblePins (sc : Scalars P)
    (r : Ranges t u g w xs ks x M A S D T C L J U E X)
    (mem : Trim.ptrs x (physical u.n) J R (xs++ks))
    (live : Live t u s x) (matrix : agrees g.M (eval s) g.rows g.cols)
    (size : ∀i∈g.axes,i<physical u.n)
    (tag : ∀k∈ks,tip w k<physical u.n)
    (signed : ∀i∈g.axes,Cache.raw x D i=w.p i) :
    ∃ y,Runs sc u (cmd t) x y (bill (physical u.n) g.axes.length ks.length) ∧
      Compiled t u x y T L U E ∧ Display t u g w M A S D y s U ks ∧
      Cache.Inputs y (physical u.n) S D J (xs++ks) ∧ Cache.Ledger y (physical u.n) S w J (xs++ks) ∧
      Booklet y (physical u.n) S E A w J (xs++ks) ∧ Trim.ptrs y (physical u.n) J R (xs++ks) := by
  obtain ⟨len,last,lo,sep,cap⟩ := r.sizes
  have b := r.split
  have h := r.last
  have d := r.low
  have f := r.high
  have o := r.endMark
  have floor := Deck.floor t u.n
  have room := r.gap.lo
  have wall := r.gap.top
  have arg : ScalarsAt x S E M T C L :=
    ⟨r.cache.regs.cache,last,r.cache.regs.zero,r.dst,r.row,r.col,r.limit⟩
  obtain ⟨m,p,v,saved⟩ := anchorRun sc t r.cache.regs.n r.suffix last
  obtain ⟨n,q,z,ps⟩ := axesRun sc u (r.data.keep v (by omega) (by omega)) size lo (by omega)
    ((v.low floor (by decide) (by decide)).trans r.row)
    ((v.low floor (by decide) (by decide)).trans r.src)
    ((v.low floor (by decide) (by decide)).trans r.dst)
    ((v.low floor (by decide) (by decide)).trans r.cache.regs.cache)
    ((v.low floor (by decide) (by decide)).trans (r.limit.trans len))
  rw [←len] at z
  have head := v.append z (by omega) (by omega)
  obtain ⟨pre,todo⟩ := (r.book.keep head (by omega) (by omega)).pair
  rw [←b] at todo
  have ptr := mem.move (y:=n) (fun _ l _=>head.high (by omega) (.inr (by omega)))
  obtain ⟨prePtr,postPtr⟩ := ptr.parts
  rw [←b] at postPtr
  obtain ⟨y,a,k,store,pins'⟩ := pins sc u todo tag postPtr (arg.move head floor)
    ((head.low floor (by decide) (by decide)).trans r.suffix) h (by omega)
  have done := head.append k (by omega) (by omega)
  have labels := earlier ps k lo (by omega)
  change Addresses M S y T (g.rows++g.cols) at labels
  obtain ⟨ru,cu⟩ := divide labels
  rw [←r.rows] at cu
  have strips : Strips y M (physical u.n) S T C L g := ⟨d,r.rows,r.cols,ru,cu⟩
  have ledger := store.ledger
  have post := store.book
  rw [b] at ledger pins' post
  have old := pre.keep k (by omega) (by omega)
  have earlier := prePtr.move (y:=y) (fun _ d e=>k.high (by omega) (.inl (by omega)))
  refine ⟨y,p.seq (q.seq a),⟨m,n,v,z,k⟩,
    ⟨done.gap r.gap (Nat.le_refl _),done.live live (Nat.le_refl _) (by omega),size,matrix,
      ?_,store.ready strips sep h cap,?_⟩,done.inputs r.cache floor,
    old.ledger ledger,old.merge post, mergePtrs earlier pins'⟩
  · intro i mi; rw [Cache.raw,Deck.value,done.val];exact signed _ mi
  rw [h];exact k.saved (z.saved saved (by omega)) (by omega)

#print axioms assemblePins
end Form
end PortGauge

