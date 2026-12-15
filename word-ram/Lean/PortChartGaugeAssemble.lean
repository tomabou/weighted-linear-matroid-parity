import PortChartGaugeDerive

/-! Compiling the active labels and cut records, including the two cursor writes at the recycled replay endpoints. All input and output side conditions refer to actual memory cells. -/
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

structure Ranges (t : Table) (u : Input F P) (g : Shelf F) (w : Books P) (old new : List Nat)
    (x : Ctrl F P) (M A S D T C L J U E X : Nat) : Prop where
  gap : Gap t u M A x
  cache : Cache.Inputs x (physical u.n) S D J (old++new)
  dst : x.index 22=M
  row : x.index 23=T
  col : x.index 24=C
  limit : x.index 25=L
  suffix : x.index 26=U
  src : x.index 10=X
  low : M+physical u.n≤T
  rows : C=T+4*g.rows.length
  cols : L=C+4*g.cols.length
  high : L≤J
  split : U=J+7*old.length
  last : U+7*new.length=E
  endMark : E≤X
  fit : X+g.axes.length≤A
  data : Raw x X g.axes
  book : Booklet x (physical u.n) S E A w J (old++new)

structure Compiled (t : Table) (u : Input F P) (x y : Ctrl F P) (T L U E : Nat) : Prop where
  patch : ∃ m v,Patch x m (key t u.n) (key t u.n+2) ∧ Patch m v T L ∧ Patch v y U E

theorem Compiled.keep (h : Compiled t u x y T L U E)
    (lo : key t u.n+2≤T) (sep : L≤U) (tl : T≤L) (ue : U≤E) :
    Patch x y (key t u.n) E := by
  obtain ⟨m,v,a,b,c⟩ := h.patch
  exact a.append (b.append c (by omega) (by omega)) (by omega) (by omega)

theorem Compiled.outside (h : Compiled t u x y T L U E)
    (i : Nat) (lo : key t u.n+2≤i) (a : i<T ∨ L≤i) (b : i<U ∨ E≤i) :
    y.index i=x.index i := by
  obtain ⟨m,v,p,q,r⟩ := h.patch
  have k := Deck.floor t u.n
  exact (r.high (by omega) b).trans ((q.high (by omega) a).trans (p.high (by omega) (by omega)))

def cmd (t : Table) := anchor t ;;ₚ axes ;;ₚ faces
def bill (N e c : Nat) := N*15+7+(e*(11*N+22)+3+(c*(7*N+25)+2))

theorem quadratic (pos : 0<N) (e : i≤N) (c : j≤N) : bill N i j≤92*N*N := by
  have a := Nat.mul_le_mul_right (11*N+22) e
  have b := Nat.mul_le_mul_right (7*N+25) c
  have l := Nat.le_mul_of_pos_right N pos
  unfold bill
  rw [Nat.mul_add N,←Nat.mul_assoc N,Nat.mul_comm N 11,Nat.mul_assoc,Nat.mul_comm N 22] at a
  rw [Nat.mul_add N,←Nat.mul_assoc N,Nat.mul_comm N 7,Nat.mul_assoc,Nat.mul_comm N 25] at b
  rw [Nat.mul_assoc]
  omega

theorem Ranges.sizes (r : Ranges t u g w xs ks x M A S D T C L J U E X) :
    L=T+4*g.axes.length ∧ x.index 18=E ∧ 49≤T ∧ L≤U ∧ E≤A := by
  have l := r.gap.low
  have h := r.low
  have m := r.rows
  have n := r.cols
  have b := r.high
  have c := r.split
  have q := r.last
  have o := r.endMark
  have i := r.fit
  have z := r.cache.regs.last
  rw [List.length_append] at z
  simp only [Shelf.axes,List.length_append] at i ⊢
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem assemble (sc : Scalars P)
    (r : Ranges t u g w xs ks x M A S D T C L J U E X)
    (live : Live t u s x) (matrix : agrees g.M (eval s) g.rows g.cols)
    (size : ∀i∈g.axes,i<physical u.n)
    (tag : ∀k∈ks,tip w k<physical u.n)
    (signed : ∀i∈g.axes,Cache.raw x D i=w.p i) :
    ∃ y,Runs sc u (cmd t) x y (bill (physical u.n) g.axes.length ks.length) ∧
      Compiled t u x y T L U E ∧ Display t u g w M A S D y s U ks ∧
      Cache.Inputs y (physical u.n) S D J (xs++ks) ∧ Cache.Ledger y (physical u.n) S w J (xs++ks) := by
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
  obtain ⟨y,a,k,store⟩ := facesRun sc u todo tag (arg.move head floor)
    ((head.low floor (by decide) (by decide)).trans r.suffix) h (by omega)
  have done := head.append k (by omega) (by omega)
  have labels := earlier ps k lo (by omega)
  change Addresses M S y T (g.rows++g.cols) at labels
  obtain ⟨ru,cu⟩ := divide labels
  rw [←r.rows] at cu
  have strips : Strips y M (physical u.n) S T C L g := ⟨d,r.rows,r.cols,ru,cu⟩
  have ledger := store.ledger
  rw [b] at ledger
  refine ⟨y,p.seq (q.seq a),⟨m,n,v,z,k⟩,
    ⟨done.gap r.gap (Nat.le_refl _),done.live live (Nat.le_refl _) (by omega),size,matrix,
      ?_,store.ready strips sep h cap,?_⟩,done.inputs r.cache floor,
    (pre.keep k (by omega) (by omega)).ledger ledger⟩
  · intro i mi; rw [Cache.raw,Deck.value,done.val];exact signed _ mi
  rw [h];exact k.saved (z.saved saved (by omega)) (by omega)

#print axioms assemble
#print axioms quadratic
end Form
end PortGauge

