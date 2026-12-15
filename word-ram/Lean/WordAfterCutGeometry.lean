import WordAfterCutNative
import WordReleaseAxis
import WordReleaseArchive
namespace WordRAM.Native.Pane.AfterCut
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open WordRAM.Native.Low32
open WordOrbit.Address (axes advance atOld)
open WordAudit.Pairs (Realized)
open WordAudit.Schur (parent)
open WordAudit.Schur.Layer (shape slots)
open Sweeper (Pass)
open _root_.WordAudit.Schur.Layer (unused)
open RollCode (pack Tape)
open StencilPort (header)
open StencilRelink (Buffer)
open _root_.WordRAM.FieldCPU.Repair.Reseat (At)
set_option maxHeartbeats 1650000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {x y:Sheet F P} {δ:ParityPrice.Lex P}
  {k top N D b j r₀:Nat} {name:Nat→Nat} {tx:WordAudit.Tick F P}
  {ticket:Pocket F P} {X:RollCode.Tape F} {h:Mem b}
local notation "DR" => Prod.fst (x.book.link k)
local notation "DC" => Prod.snd (x.book.link k)
local notation "G₁" => x.line.desk.shelf
local notation "P₁" => parent x.pre.line x.book k
variable {n pc i w:Nat} {Y:Tape F} {hot:Bool}
local notation "chosen" => WordOrbit.Address.advance x y name top

theorem member {L R:List Nat} {a r:Nat} (u:(L++R).Nodup) (ha:a∈R):
    i∈L++((if hot then [r] else [])++R.filter (· != a)) ↔
    (hot=true ∧ i=r) ∨ (i∈L++R ∧ i≠a):=by
  have ne (m:i∈L):i≠a:=(List.nodup_append.mp u).2.2 i m a ha
  have e:i∈(if hot then [r] else []) ↔ hot=true ∧ i=r:=by cases hot<;>simp
  simp only [List.mem_append,e,List.mem_filter,bne_iff_ne]
  constructor
  · rintro (m|m|m)
    · exact .inr ⟨.inl m,ne m⟩
    · exact .inl m
    exact .inr ⟨.inr m.1,m.2⟩
  rintro (m|⟨m|m,n⟩)
  · exact .inr (.inl m)
  · exact .inl m
  exact .inr (.inr ⟨m,n⟩)

structure Geometry (x y:Sheet F P) (k:Nat) (name:Nat→Nat) (top:Nat) (hot:Bool):Prop where
  first:(x.book.link k).1∈axes x
  last:(x.book.link k).2∈axes x
  new:hot=true→ WordAudit.Schur.Layer.row x k∈axes y ∧ WordAudit.Schur.Layer.col x k∈axes y ∧
    advance x y name top (WordAudit.Schur.Layer.row x k)=top ∧ advance x y name top (WordAudit.Schur.Layer.col x k)=top+1 ∧
    WordAudit.Schur.Layer.row x k∈y.line.desk.shelf.rows ∧ WordAudit.Schur.Layer.col x k∉y.line.desk.shelf.rows
  prior:∀i∈axes y,(hot=true∧(i=WordAudit.Schur.Layer.row x k∨i=WordAudit.Schur.Layer.col x k)) ∨
    (i∈axes x ∧ i≠(x.book.link k).1 ∧ i≠(x.book.link k).2 ∧
      (i∈x.line.desk.shelf.rows ↔ i∈y.line.desk.shelf.rows))
  retained:∀i∈axes x,i≠(x.book.link k).1→i≠(x.book.link k).2→i∈axes y

theorem geometry (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state x.pre.log δ x.pre.stamp (x.pre.stamp+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line) (line:y.line=ticket.result.front)
    (ok:PortChart.Exit.RoundState.Rotor.Ready sc u x) (name:Nat→Nat) (top:Nat):
    Geometry x y k name top ticket.result.spent:=by
  let st:=ok.state.mounted.st
  obtain ⟨b,n,d,e⟩:=shape r event old trail line
  have mk:k∈x.book.cs:=r.sites.mem
  obtain ⟨rows,cols⟩:=RebuildRep.order (RebuildRetire.ext (s:=st.board) mk)
  have dr:DR∈(G₁).D:=by rw [st.escrow.layout.1];exact rows.mem_iff.mpr (List.mem_cons_self)
  have dc:DC∈(G₁).E:=by rw [st.escrow.layout.2];exact cols.mem_iff.mpr (List.mem_cons_self)
  have mr:DR∈(G₁).rows:=List.mem_append_right _ dr
  have mc:DC∈(G₁).cols:=List.mem_append_right _ dc
  have nd:((G₁).rows++(G₁).cols).Nodup:=st.armed.ready.live.sparse.1
  have sep:=(List.nodup_append.mp nd).2.2
  have rex (i:Nat):i∈y.line.desk.shelf.rows↔
      (ticket.result.spent=true ∧ i=WordAudit.Schur.Layer.row x k) ∨ (i∈(G₁).rows ∧ i≠DR):=by
    rw [Shelf.rows,b,d]; exact member nd.of_append_left dr
  have cex (i:Nat):i∈y.line.desk.shelf.cols↔
      (ticket.result.spent=true ∧ i=WordAudit.Schur.Layer.col x k) ∨ (i∈(G₁).cols ∧ i≠DC):=by
    rw [Shelf.cols,n,e]; exact member nd.of_append_right dc
  obtain ⟨t,l⟩:=unused trail
  have v:WordAudit.Schur.Layer.row x k∉axes x:=by unfold WordAudit.Schur.Layer.row;split <;>assumption
  have w:WordAudit.Schur.Layer.col x k∉axes x:=by unfold WordAudit.Schur.Layer.col;split <;>assumption
  have neq:WordAudit.Schur.Layer.col x k≠WordAudit.Schur.Layer.row x k:=by unfold WordAudit.Schur.Layer.row WordAudit.Schur.Layer.col;split<;>omega
  refine ⟨List.mem_append_left _ mr,List.mem_append_right _ mc,?_,?_,?_⟩
  · intro on
    obtain ⟨p,q⟩:=WordAudit.Schur.Layer.slots r event old trail line on name top
    have ra:=(rex _).mpr (.inl ⟨on,rfl⟩)
    have ca:=(cex _).mpr (.inl ⟨on,rfl⟩)
    refine ⟨List.mem_append_left _ ra,List.mem_append_right _ ca,p,q,ra,?_⟩
    intro h
    rcases (rex _).mp h with m|m
    · exact neq m.2
    exact w (List.mem_append_left _ m.1)
  · intro i h
    rcases List.mem_append.mp h with hr|hc
    · rcases (rex _).mp hr with ⟨on,eq⟩|⟨m,ne⟩
      · exact .inl ⟨on,.inl eq⟩
      exact .inr ⟨List.mem_append_left _ m,ne,sep _ m _ mc,iff_of_true m hr⟩
    rcases (cex _).mp hc with ⟨on,eq⟩|⟨m,ne⟩
    · exact .inl ⟨on,.inr eq⟩
    refine .inr ⟨List.mem_append_right _ m,Ne.symm (sep _ mr _ m),ne,iff_of_false
      (fun e=>sep _ e _ m rfl) ?_⟩
    intro h₀
    rcases (rex _).mp h₀ with ⟨_,eq⟩|⟨m',_⟩
    · exact v (List.mem_append_right _ (eq ▸ m))
    exact sep _ m' _ m rfl
  intro i h a c
  rcases List.mem_append.mp h with m|m
  · exact List.mem_append_left _ ((rex _).mpr (.inr ⟨m,a⟩))
  exact List.mem_append_right _ ((cex _).mpr (.inr ⟨m,c⟩))

#print axioms geometry
end WordRAM.Native.Pane.AfterCut
