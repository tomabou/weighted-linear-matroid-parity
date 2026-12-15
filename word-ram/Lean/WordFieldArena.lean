import WordFieldExecutable
import WordThreadRead
/-! Every index-tape word in the host arena may change between two
field calls. Only the descriptor interval, the aligned links and genuine
field registers must survive. No stability assumption on the contents
of the host arena, not even across a sort. -/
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
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

namespace Arena
open StencilPort (header)
open StencilDirectory (desc Built layout)
open StencilIndexState (Labeled)
open StencilIndexLive (Kept keptAt)
open Native.Probe (index)

variable {t : TensorBlocks.Table} {σ : State b f}

def pinned (t : TensorBlocks.Table) (N D : Nat) (X : Tape F) (i : Nat) :=
  i<7 ∨ i=9 ∨ (header t≤i ∧ i<D+N*9) ∨ X.ix (header t+1)≤i

omit [Field F] [DecidableEq F] in
theorem directory {p : StencilDirectory.Layout} (d : Built p X)
    (low : header t≤p.D) (v : p.A≤p.V) (c : p.A≤p.C)
    (f : ∀ i, (header t≤i ∧ i<p.D+p.N*9) ∨ p.A≤i → Y.ix i=X.ix i) :
    Built p Y := by
  refine ⟨d.loD,d.loL,d.loR,d.loC,d.loU,d.loV,d.loA,d.loLeft,d.loRight,?_,?_,?_⟩
  · intro i hi
    have h := d.nodes i hi
    have lo : header t≤desc p i := by unfold desc;omega
    have endAt : desc p i+8<p.D+p.N*9 := by unfold desc;omega
    exact ⟨(f _ (by omega)).trans h.u,(f _ (by omega)).trans h.lc,
      (f _ (by omega)).trans h.base,(f _ (by omega)).trans h.lp,
      (f _ (by omega)).trans h.rc,(f _ (by omega)).trans h.v,
      (f _ (by omega)).trans h.rp,(f _ (by omega)).trans h.quotient,
      (f _ (by omega)).trans h.remainder,(f _ (by omega)).trans h.cache⟩
  · intro k hk;exact (f _ (by omega)).trans (d.base k hk)
  intro k hk;exact (f _ (by omega)).trans (d.vertical k hk)

theorem preserve (b : Buffer t S N w D X)
    (f : ∀ i, pinned t N D X i → Y.ix i=X.ix i) (mem : Y.mem=X.mem) :
    Buffer t S N w D Y := by
  have l := b.live
  have labels := b.directory.labels.1
  have apart := l.apart
  have d := b.ptr
  have hn := Nat.lt_of_lt_of_le l.positive l.narrow
  have h : Kept t N X Y :=
    ⟨fun _ g => f _ (by unfold keptAt at g;unfold pinned;omega),fun _ _ => congrFun mem _⟩
  have base := l.order.base
  have left := l.order.left
  have right := l.order.right
  have rank := l.order.factors
  have cache := (l.rightCoeff 0 hn).2.1
  have label : Labeled t N D Y :=
    ⟨by rw [f _ (by unfold pinned;omega)];exact labels,
      fun _ hi => (f _ (by unfold pinned;omega)).trans (b.directory.labels.2 _ hi)⟩
  have built : Built (layout t N w D Y) Y := by
    rw [h.layoutEq]
    exact directory (t:=t) b.directory.built (by simp only [layout];omega)
      (by simp only [layout];omega) (by simp only [layout];omega)
      (fun i h=>f i (.inr (.inr h)))
  exact ⟨h.live l,⟨h.eligible b.directory.eligible,label,built⟩,
    by rw [f _ (by unfold pinned;omega)];exact d,b.small⟩

def liftTape (X : Tape F) (σ : State b f) : Tape F :=
  {X with ix := fun i=> if i<2^b then index σ i else X.ix i}

structure Shown (C : Codec F f) (x : Ctrl F P) (t : TensorBlocks.Table)
    (N D : Nat) (X : Tape F) (σ : State b f) (n : Nat) : Prop where
  keep : ∀ i, Small b i → pinned t N D X i → index σ i=X.ix i
  data : σ.data=fun a=>C.enc (X.mem a.val)
  out : σ.out=x.result.map (row b)
  low : ∀ i, Small b i → index σ i≤n

theorem unpack (d : Shown C x t N D X σ n) (pos : σ.pc.val=pc)
    (start : Start q u (pack x X pc) n)
    (buf : Buffer t S N w D X) :
    let Y := liftTape X σ
    lower b C (pack x Y pc) = σ ∧ Start q u (pack x Y pc) n ∧ Buffer t S N w D Y := by
  let Y:=liftTape X σ
  have eq : (fun i : Ix b => idx b (Y.ix i.val)) = σ.ix := by
    funext i
    have v : Y.ix i.val=index σ i.val := ite_eq_left i.isLt
    have canon : idx b i.val=i := Fin.ext (idx_eq i.isLt)
    rw [v,index,canon]
    exact Fin.ext (idx_eq (σ.ix i).isLt)
  refine ⟨?_,⟨⟨start.moves.1,?_⟩,start.prog,start.rows,start.pairs,start.columns⟩,
    preserve buf ?_ rfl⟩
  · unfold lower pack;dsimp only
    have ym : Y.mem = X.mem := rfl
    rw [eq,ym,←d.data,←d.out,←pos]
    have pcOK : idx b σ.pc.val=σ.pc := Fin.ext (idx_eq σ.pc.isLt)
    rw [pcOK]
  · intro i;change Y.ix i≤n
    unfold Y liftTape;dsimp only;split
    · exact d.low _ (by assumption)
    exact start.moves.2 i
  intro i p
  unfold liftTape;dsimp only;split
  · exact d.keep _ (by assumption) p
  rfl

#print axioms preserve
#print axioms unpack
end Arena
end WordRAM.FieldCPU
