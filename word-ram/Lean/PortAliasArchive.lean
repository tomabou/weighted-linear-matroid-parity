import PortAliasMatching
import BoardVolumeTarget
import BoardPageReal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Physical name compression transports actual BR4 pages.  Both
stored named pages and all concealed real pages are retained. -/
namespace PortChart.Exit.Compact
open Lean.Grind ParityCode ParityLayout ParityBud ForestLine.Executable
open PortController (fullLabels span)
open SinglePortStart
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F P : Type} {n i j k : Nat} {g : ForestLine.Executable.Shelf F} {w : Books P}

open Reopen
variable {a b : Alias} {x y l : Nat} {L K : List Nat}

open ParityPrice (Lex)
open PortController (grand totalColumns)
open ParityPivotDual (col)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

variable {u : Input F P} {sc : Scalars P} {s : Frontline F P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {origin : Lex P}
  {h₀ : Harvest F P} {e : Nat×Nat}


open Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open ForestLine (Touch)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]


variable {z : Frontline F P}

theorem Fixed.occupied (p : Fixed u a) (b : Alias) (h : Occupies u w L) :
    Occupies u (ledger a b w) (L.map a.put) := by
  intro i mi
  obtain ⟨i,m,rfl⟩:=List.mem_map.mp mi
  obtain ⟨j,mj,real,nest⟩:=h _ m
  refine ⟨a.put j,a.mem.mpr mj,by rw [p j real];exact real,?_⟩
  intro key₀ mk₀
  obtain ⟨k,mk,rfl⟩:=List.mem_map.mp mk₀
  rw [inCut,inCut]
  exact nest _ mk

theorem Fixed.entry (p : Fixed u a) (aligned : z.desk.shelf=chart a s.desk.shelf)
    (ok : Station sc u z (ledger a b w)) (mk : k∈w.cs)
    (entry : Slice.At u s w k i L) :
    Slice.At u z (ledger a b w) (b.put k) (a.put i) (L.map a.put) := by
  obtain ⟨v,occ,on⟩:=entry
  have inner : ∀j∈L.map a.put,(ledger a b w).sets (b.put k) j=true := by
    rw [a.list]
    simpa only [inCut] using on
  have live := b.mem.mpr mk
  have bud : (ledger a b w).stalk (b.put k)=a.put (w.stalk k) := bud_eq _ _ mk
  unfold Slice.At
  rw [bud,←List.map_cons]
  refine ⟨⟨a.mem.mpr v.here,?_,?_,?_,?_,?_,(wires _ _ _ aligned).holes v.only⟩,p.occupied _ occ,inner⟩
  · exact a.nodup.mpr v.nd
  · exact fun _ m=>ok.escrow.loc.scope _ live _ (inner _ m)
  · exact fun _ m=>ok.escrow.loc.block _ live _ _ (inner _ m) (inner _ (a.mem.mpr v.here))
  · intro e me
    rw [←List.map_cons,a.inverse,a.inverse,p.back (bothEnds me).1,p.back (bothEnds me).2]
    exact v.real _ me
  intro l₀ ml₀
  obtain ⟨l,ml,rfl⟩:=List.mem_map.mp ml₀
  rw [gate _ _ ml,←List.map_cons]
  constructor
  · rw [a.mem,a.mem];exact (v.saved l ml).1
  rw [a.list]
  simp only [inCut,a.mem]
  exact (v.saved l ml).2

theorem Fixed.realPages (p : Fixed u a) (aligned : z.desk.shelf=chart a s.desk.shelf)
    (old : Station sc u s w) (ok : Station sc u z (ledger a b w)) (bank : RealBank u s w) :
    RealBank u z (ledger a b w) := by
  intro key₀ mk₀ i mi on
  obtain ⟨k,mk,rfl⟩:=List.mem_map.mp mk₀
  simp only [ledger,b.decode,p.back mi] at on
  obtain ⟨L,here,x,occ,match₀⟩:=bank k mk i mi on
  have lift := p.entry (L:=L) (i:=i) aligned ok mk ⟨x.volume old mk here match₀,occ,x.inner⟩
  rw [p i mi] at lift
  exact Slice.tracked lift

theorem Fixed.library (p : Fixed u a) (b : Alias)
    (ok : Ready sc u (front u a b s.desk.shelf w origin routes)
      (ledger a b w) (paths a b routes))
    (lib : Library u s w routes storage) :
    Library u (front u a b s.desk.shelf w origin routes) (ledger a b w)
      (paths a b routes) (pages a b storage) := by
  constructor
  · intro key₀ mk₀ z₀ mi₀
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp mk₀
    rw [paths,b.decode] at mi₀
    obtain ⟨i,mi,rfl⟩:=List.mem_map.mp mi₀
    rw [pages,b.decode,a.decode]
    exact p.entry (s:=s) rfl ok.present.base mk (i:=i) (L:=storage k i) (lib.stored k mk i mi)
  intro i d ci mb ne k mk eq
  subst d
  exact stagedMember ok.force ok.present.even origin ci mb ne mk

def kept (n : Nat) (w : Books P) (storage : Nat→Nat→List Nat) :=
  pages (axis n w) (cut w) storage

theorem archived (r : h₀.Restart sc u routes)
    (old : Archive u (h₀.restarted u routes) (reserve h₀.board) (nextRoutes h₀ routes) storage) :
    Archive u (next u h₀ routes) (accounts (span u) (reserve h₀.board))
      (routed (span u) h₀ routes) (kept (span u) (reserve h₀.board) storage) := by
  have ok:=ready r
  have p:=(Indexed.station r.present.base r.present.even).fixedReal r.present.even
  exact ⟨p.library _ (origin:=h₀.front.desk.s.origin) (s:=h₀.restarted u routes)
    (routes:=nextRoutes h₀ routes) ok old.main,p.realPages rfl r.present.base ok.present.base old.real⟩

#print axioms archived
end PortChart.Exit.Compact
