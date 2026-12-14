import PortPackGuide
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

structure Cards (x y : Ctrl F P) (p : Region) (N : Nat) (w : Books P)
    (a b : Alias) (L : List Nat) : Prop extends Quiet x y where
  stamps : Stamped y N w a b p.B (p.X+N) p.R w.cs.reverse
  maps : Mappings y N p.T a L
  keep : ∀i,fence i→(i<p.U ∨ p.U+2*N≤i)→(i<p.B ∨ p.E≤i)→
    (i<p.R ∨ p.R+N*w.cs.length≤i)→y.index i=x.index i
  spare : ∀j,j<w.cs.length→y.index (p.B+7*j+1)=x.index (p.B+7*j+1)

def printCards (t : Table) := guide t ;;ₚ stencil
def cardFee (N : Nat) := 180*N*N

theorem cardCap (pos : 0<N) (few : n≤N) :
    guideFee N n+(n*(27*N+35)+1) ≤ cardFee N := by
  have k:=Nat.mul_le_mul_right (27*N+35) few
  have a:=Nat.le_mul_of_pos_right N pos
  have d (m : Nat) : N*(m*N)=m*(N*N) := by rw [←Nat.mul_assoc,Nat.mul_comm N m,Nat.mul_assoc]
  rw [Nat.mul_add N (27*N),d] at k
  rw [guideFee,cardFee,Nat.mul_add N (4*N),d,Nat.mul_assoc 180]
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem useful (r : h.Restart sc u routes) (mk : k∈(reserve h.board).cs) :
    Useful (reserve h.board) (post h routes).axes k := by
  let w:=reserve h.board
  let g:=post h routes
  have lay : g.Layout w.ds := r.tour.vault.layout
  have z:=List.mem_map_of_mem (f:=w.link) mk
  have left : (w.link k).1∈g.D := by rw [lay.1];exact List.mem_map_of_mem z
  have right : (w.link k).2∈g.E := by rw [lay.2];exact List.mem_map_of_mem z
  have x : (w.link k).1∈g.axes := List.mem_append_left _ (List.mem_append_right _ left)
  have y : (w.link k).2∈g.axes := List.mem_append_right _ (List.mem_append_right _ right)
  refine ⟨mk,?_,?_,r.tour.vault.scope _ mk⟩
  · unfold tip;split <;> first | exact x | exact y
  unfold bud;split <;> first | exact x | exact y

theorem printRun (sc : Scalars P) (hdr : Words x (control t u.n) p)
    (dim : x.index 1=physical u.n) (pos : 0<physical u.n)
    (endAt : p.E=p.B+7*w.cs.length) (mask : p.M=p.U+physical u.n)
    (few : w.cs.length≤physical u.n)
    (site : Lanes (physical u.n) p.U p.M p.T p.B (p.X+physical u.n) p.R w.cs.length)
    (active : ∀k∈w.cs,Useful w L k)
    (keys : w.cs.Nodup)
    (s : Mappings x (physical u.n) p.T a L) (bound : ∀i∈L,i<physical u.n)
    (source : Backup.mounted x (physical u.n) w p.B (p.X+physical u.n) p.R w.cs.reverse) :
    ∃y,Runs sc u (printCards t) x y (cardFee (physical u.n)) ∧
      Cards x y p (physical u.n) w a (cut w) L := by
  have lo:=site.low;have sep:=site.separate;have bot:=site.below
  have lt:=site.view;have pr:=site.keys;have area:=site.area
  obtain ⟨m,g,q₁⟩:=guideRun sc hdr dim lo (by omega) endAt s bound
  have pre : Backup.mounted m (physical u.n) w p.B (p.X+physical u.n) p.R w.cs.reverse :=
    carry source
      (fun _ low _=>q₁.keep _ (.inr (by omega)) (by omega))
      (fun _ low _=>q₁.keep _ (.inr (by omega)) (by omega))
      (by rw [List.length_reverse];exact pr)
      (by rw [List.length_reverse];exact area) q₁.value
  have rev : w.cs.reverse.length=w.cs.length := List.length_reverse
  obtain ⟨y,v,c,h₀⟩:=stencilRun sc u (ks:=w.cs.reverse) (b:=cut w)
    (by rw [rev];exact site) (by rw [rev];exact q₁.pointers)
    (by rw [rev];exact endAt) pre q₁.recorded (fun _ mk=>active _ (List.mem_reverse.mp mk))
    (by rw [rev];exact PortChart.Exit.Compact.ranks keys)
  rw [rev] at c v
  have keep (i : Nat) (f : fence i)
      (m : i<p.U ∨ p.U+2*physical u.n≤i) (j : i<p.B ∨ p.E≤i)
      (r : i<p.R ∨ p.R+physical u.n*w.cs.length≤i) : y.index i=x.index i :=
    (c.keep _ f (by omega) (by omega) r).trans
      (q₁.keep _ (by unfold exempt;unfold fence at f;omega) (by omega))
  refine ⟨y,(g.seq v).mono (cardCap pos few),⟨q₁.toQuiet.link c.toQuiet,h₀,
    ⟨fun _ hi=>(keep _ (.inr (by omega)) (by omega) (by omega) (by omega)).trans (s.direct _ hi),
     fun _ hi=>(keep _ (.inr (by omega)) (by omega) (by omega) (by omega)).trans (s.back _ hi)⟩,
      keep,?_⟩⟩
  exact fun j hj=>(c.pass j hj).trans (q₁.keep _ (.inr (by omega)) (by omega))

#print axioms useful
#print axioms printRun
end PortGauge.Trim.Pack
