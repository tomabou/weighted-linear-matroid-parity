import WordFieldGauss
/-! Sparse relocation of the original PC-263 contract: only five
dimension registers, three winning indices, and the original field
are read. The price component is ghost state; the physical price file
is arbitrary and survives unmodified. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}

namespace Gauss
open PortChart PortPivot PortController PortEvent
open StencilPort (header)
open TensorBlocks (Table)
variable {D : Job F P} {T : TensorBlocks.Table} {front back : List Code}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {X Y : Tape F} {ret : Nat}
open ParityPriceDigits (count)

structure InputAt (D : Job F P) (X : Tape F) : Prop where
  height : X.ix 0=D.u.m
  pairs : X.ix 1=D.u.g
  zero : X.ix 2=0
  countAt : X.ix 4=count D.u
  endAt : X.ix 6=D.E
  line : X.ix 30=D.d.line
  top : X.ix 31=D.d.top
  mate : X.ix 32=D.d.mate
  field : X.mem=D.x.field

def atStart (D : Job F P) (X : Tape F) :=
  PortChart.after D.sc (pack D.x X 263) [.lit 36 3]

theorem recordEq (h : InputAt D X) : record (atStart D X)=D.d :=
by
  change Bid.mk (X.ix 30) (X.ix 31) (X.ix 32)=D.d
  rw [h.line,h.top,h.mate]

theorem resume (h : InputAt D X) : Resume D.sc D.u (atStart D X) := by
  have d:=recordEq h
  obtain ⟨m,g,z,c,e⟩:=D.seed
  have s := D.start.start
  refine ⟨rfl,D.start.large,rfl,⟨rfl,?_,s.prices,?_⟩,?_,?_⟩
  · exact s.mem.keep (h.height.trans m.symm) (h.pairs.trans g.symm)
      (h.zero.trans z.symm) (h.countAt.trans c.symm) (h.endAt.trans e.symm)
      (fun _ _ => rfl) h.field rfl
  · have t : PortController.table D.u {atStart D X with pc:=87}=PortController.table D.u {D.x with pc:=87} := by
      simp only [PortController.table,show (atStart D X).field=D.x.field from h.field]
    rw [t];exact s.ready
  · rw [d];exact D.start.elapsed
  rw [d]
  have w:=D.start.first
  exact ⟨⟨w.optimal.offer,w.optimal.least⟩,w.progress,w.earliest,w.feasible,w.balances,w.fewer,w.two⟩

def renamed (h : InputAt D X) : Job F P :=
  ⟨D.sc,D.u,atStart D X,D.reserve,D.header,resume h,D.legal,D.even⟩

structure Mapped (D : Job F P) (Y : Tape F) : Prop where
  height : Y.ix 0=D.u.m
  countAt : Y.ix 4=count D.u
  endAt : Y.ix 6=D.E
  line : Y.ix 30=D.d.line
  top : Y.ix 31=D.d.top
  mate : Y.ix 32=D.d.mate
  size : Y.ix 37=D.N
  base : Y.ix 38=D.base
  dest : Y.ix 39=D.base+D.N*D.N
  logical : Y.ix 41=D.u.n
  last : Y.ix 43=PortController.span D.u
  lead : Y.ix 49=PortPivot.lead D.u D.d.line
  trail : Y.ix 50=PortPivot.trail D.u D.d.line
  zero : Y.mem D.E=0
  chart : ∀ i<D.N,∀ j<D.N,Y.mem (D.base+i*D.N+j)=(phase2 D.u D.d).M i j

theorem extract (h : InputAt D X) (g : Charted (renamed h) (phase2 (renamed h).u (renamed h).d).M y) :
    Mapped D ⟨y.index,y.field⟩ := by
  have p:=g.price.regs
  have eq : (renamed h).d=D.d:=recordEq h
  refine ⟨p.seed.1,p.seed.2.2.2.1,p.seed.2.2.2.2,(p.low 30 (by decide)).trans h.line,
    (p.low 31 (by decide)).trans h.top,(p.low 32 (by decide)).trans h.mate,
    p.n,p.base,p.limit,p.logical,p.span,?_,?_,g.zero,?_⟩
  · have b:=g.price.lead;rw [eq] at b;exact b
  · have b:=g.price.trail;rw [eq] at b;exact b
  have b:=g.data;rw [eq] at b;exact b

def cost (D : Job F P) := 1+2390*(D.u.m*D.N*D.N)

theorem resident (h : InputAt D X) (r : D.reserve=RollRoute.reserve T) (l : D.header=header T) :
    ∃ Y : Tape F, PortChart.Runs D.sc D.u (loader T) (pack D.x X 263)
      (pack D.x Y 263) (cost D) ∧ Mapped D Y := by
  obtain ⟨y,v,g⟩:=PortChart.physical (renamed h)
  refine ⟨_,?_,extract h g⟩
  rw [loader,←r,←l]
  have a:=PortChart.straight D.sc D.u (pack D.x X 263) [.lit 36 3]
  have b:=a.seq v
  intro front back
  have eq : jump y (front.length+(loader T).size) =
      jump (pack D.x ⟨y.index,y.field⟩ 263) (front.length+(loader T).size) := by
    have v : y.value=D.x.value:=g.price.values
    have z : y.result=D.x.result:=g.result
    simp only [jump,pack,v,z]
  rw [loader,←r,←l] at eq
  rw [←eq]
  exact b front back

theorem native (h : InputAt D X) (r : D.reserve=RollRoute.reserve T) (l : D.header=header T)
    (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (pre : Start (linkCore front T ret back) D.u (pack D.x X front.length) n)
    (space : Small b (n+cost D)) (low : ret≤n) :
    ∃ Y j, j≤cost D ∧ Mapped D Y ∧
      Start (linkCore front T ret back) D.u (pack D.x Y ret) (n+j) ∧
      Native.Run C ⟨image b C D.u,weights⟩ (linkCore front T ret back)
        (state C H (pack D.x X front.length))
        (.step (state C H (pack D.x Y ret))) (j+1) := by
  obtain ⟨Y,v,d⟩ := resident h r l
  obtain ⟨j,le,p,q⟩ := lowerCore C H weights D.sc front back ret v pre space
  exact ⟨Y,j,le,d,⟨⟨Nat.le_trans low (Nat.le_add_right _ _),p.moves.2⟩,
    p.prog,p.rows,p.pairs,p.columns⟩,q⟩

#print axioms resident
#print axioms native
end Gauss
end WordRAM.FieldCPU
