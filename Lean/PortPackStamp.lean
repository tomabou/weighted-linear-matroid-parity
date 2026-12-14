import PortPackTint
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

structure Lanes (N U M T J D R n : Nat) : Prop where
  low : 49≤U
  separate : U+N≤M
  below : M+N≤T
  view : T+2*N≤J
  keys : J+7*n≤D
  area : D+2*n≤R

structure Keeper (x : Ctrl F P) (N U M T : Nat) (a : Alias) (L : List Nat) : Prop where
  routed : Routed x U M N a L
  action : ∀i,i<N→x.index (T+i)=forward N a L i
  bound : ∀i∈L,i<N

structure Useful (w : Books P) (L : List Nat) (k : Nat) : Prop where
  active : k∈w.cs
  top : tip w k∈L
  bud : bud w k∈L
  inside : ∀i,w.sets k i=true→i∈L

def fence (j : Nat) := j<11 ∨ 44<j

def stamp := inkRead ;;ₚ tint ;;ₚ mesh
def stencil := loop (.le 26 23) stamp

structure Once (x y : Ctrl F P) (N U M T J D E n R : Nat) (w : Books P)
    (a b : Alias) (k : Nat) : Prop extends Quiet x y where
  front : Row y N U M T (J+7) (D+2) E n
  card : Seal y N J D R w a b k
  same : ∀i,fence i→(i<M ∨ M+N≤i)→(i<J+4 ∨ J+7≤i)→(i<R ∨ R+N≤i)→y.index i=x.index i

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem stampRun (sc : Scalars P) (u : Input F P)
    (site : Lanes N U M T J D R (n+1))
    (row : Row x N U M T J D E (n+1))
    (source : Backup.Reader x N w J D R k)
    (all : Keeper x N U M T a L)
    (active : Useful w L k)
    (key : b.put k=n) :
    ∃y,Runs sc u stamp x y (27*N+33) ∧ Once x y N U M T J D E n R w a b k := by
  obtain ⟨lo,sep,bot,lft,rr,rm⟩:=site
  have ti:=all.bound _ active.top
  have bj:=all.bound _ active.bud
  obtain ⟨z,g,c⟩:=inkReadRun sc u row (by omega) (by omega)
    source.top source.other source.ptr ti bj
  have eq (i : Nat) (mi : i∈L) : x.index (T+i)=a.put i :=
    (all.action _ (all.bound i mi)).trans (if_pos mi)
  obtain ⟨m₁,g₁,b₁⟩:=tintRun sc u c (by omega) (by omega) (eq _ active.top) (eq _ active.bud)
  have map₀ : Routed m₁ U M N a L :=
    fun i hi=>(b₁.keep _ (.inr (by omega)) (by omega)).trans (all.routed _ hi)
  have data : ∀i,i<N→m₁.index (R+i)=(w.sets k i).toNat :=
    fun i hi=>(b₁.keep _ (.inr (by omega)) (by omega)).trans (source.mark _ hi)
  obtain ⟨y,g₂,b₂⟩:=meshRun sc u b₁.row.dim b₁.ptr b₁.row.zero b₁.row.table b₁.row.tmp
    lo sep (by omega) data map₀ all.bound active.inside
  have f:=b₁.toQuiet.link b₂.toQuiet
  have same (i : Nat) (p : fence i) (bnd : i<M ∨ M+N≤i) (away : i<J+4 ∨ J+7≤i)
      (out : i<R ∨ R+N≤i) : y.index i=x.index i := by
    unfold fence at p
    exact (b₂.keep _ (by omega) bnd out).trans (b₁.keep _ (by unfold exempt;omega) away)
  have bank (i : Nat) (low : J≤i) (hi : i<J+7) : y.index i=m₁.index i :=
    b₂.keep _ (by omega) (by omega) (by omega)
  have old (i : Nat) (low : J≤i) (hi : i<R) (d : i<J+4 ∨ J+7≤i) : y.index i=x.index i :=
    same _ (.inr (by omega)) (by omega) d (by omega)
  refine ⟨y,(g.seq (g₁.seq g₂)).mono (by omega),⟨f,
    b₁.row.move (fun _ l=>b₂.keep _ (by omega) (by omega) (by omega)),?_,same⟩⟩
  refine ⟨(old _ (by omega) (by omega) (by omega)).trans source.name,
    (old _ (by omega) (by omega) (by omega)).trans source.top,
    (old _ (by omega) (by omega) (by omega)).trans source.other,
    (old _ (by omega) (by omega) (by omega)).trans source.side,
    (old _ (by omega) (by omega) (by omega)).trans source.ptr,
    (bank _ (by omega) (by omega)).trans (b₁.key.trans key.symm),
    (bank _ (by omega) (by omega)).trans (b₁.tip.trans (tip_eq a b active.active).symm),
    (bank _ (by omega) (by omega)).trans (b₁.bud.trans (bud_eq a b active.active).symm),?_,?_⟩
  · simp only [Deck.value,f.value,ledger,b.decode]
    exact source.fee
  intro i hi
  simp only [ledger,b.decode]
  exact b₂.bits _ hi

#print axioms stampRun
end PortGauge.Trim.Pack
