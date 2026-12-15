import WordAfterCutGeometry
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
local notation "R₁" => WordAudit.Schur.Layer.row x k
local notation "C₁" => WordAudit.Schur.Layer.col x k
local notation "L₀" => decide (P₁∈x.pre.line.desk.shelf.rows)
local notation "T₀" => x.pre.stamp

theorem Geometry.scheme (g:Geometry x y k name top hot)
    (fit:WordOrbit.Address.Fits x name top) (dir:Directory b n D N X x.line name)
    (lo:26<D) (hi:top+2≤N) (size:∀i∈axes y,i<N) (len:(axes y).length≤N)
    (cursor:Y.ix 21=D+15*N) (finish:Y.ix 26=D+15*N+(axes y).length)
    (list:∀j i,(axes y)[j]?=some i→Y.ix (order D N j)=address D N (chosen i))
    (old:∀i,D+11*N≤i→i<D+15*N→Y.ix i=X.ix i):
    Scheme Y.ix D N top (name DR) (name DC) R₁ C₁ hot y.line chosen:=by
  have ha:=fit.lt _ g.first
  have hd:=fit.lt _ g.last
  refine ⟨lo,ha,hd,by omega,?_,?_,len,(fit.advanceTo y).inj,cursor,finish,list,g.new,?_,?_⟩
  · intro on
    obtain ⟨r,c,a,d,_⟩:=g.new on
    refine ⟨by omega,size _ r,size _ c,?_⟩
    intro e
    rw [e,d] at a;omega
  · intro i m
    refine ⟨size _ m,?_⟩
    rcases g.prior _ m with ⟨on,p⟩|⟨u,_⟩
    · obtain ⟨_,_,a,d,_⟩:=g.new on
      rcases p with rfl|rfl <;> omega
    rw [atOld _ _ _ u]
    exact Nat.lt_of_lt_of_le (fit.lt _ u) (by omega)
  · intro i m
    rcases g.prior _ m with p|⟨u,a,d,side⟩
    · exact .inl p
    have lt:=fit.lt _ u
    have s:=size _ m
    have hdr:=dir.hdr _ u
    rw [atOld _ _ _ u]
    refine .inr ⟨lt,fun e=>a (fit.inj _ u _ g.first e),fun e=>d (fit.inj _ u _ g.last e),?_,?_,?_⟩
    · rw [old _ (by unfold address;omega) (by unfold address;omega)]
      exact hdr.row.trans side
    · exact (old _ (by unfold address;omega) (by unfold address;omega)).trans hdr.label
    exact (old _ (by unfold key;omega) (by unfold key;omega)).trans (dir.ptr _ u)
  intro i m out
  by_cases u:live x.line name i
  · obtain ⟨p,v,rfl⟩:=u
    by_cases a:p=DR
    · exact .inl (congrArg name a)
    by_cases d:p=DC
    · exact .inr (.inl (congrArg name d))
    exact (out ⟨p,g.retained p v a d,atOld _ _ _ v⟩).elim
  exact .inr (.inr ((old _ (by unfold address;omega) (by unfold address;omega)).trans
    (dir.absent _ m u)))

theorem Geometry.cards (g:Geometry x y k name top hot)
    (fit:WordOrbit.Address.Fits x name top) (alias₀:WordAudit.Schur.Scratch.Alias h x.line name)
    (names:Names h top T₀ P₁ (!L₀))
    (blocks:∀i∈axes y,get h .gram 8 0 i=(y.line.desk.s.g.block i+1:Nat))
    (keys:∀i∈axes y,y.line.desk.s.g.block i<N) (hi:top≤N) (tip:T₀+1≤N):
    Cards h N top T₀ P₁ (!L₀) y.line chosen:=by
  refine ⟨names,?_,blocks,keys,hi,tip⟩
  intro i m
  rcases g.prior _ m with ⟨on,e⟩|⟨u,_⟩
  · obtain ⟨_,_,a,d,_⟩:=g.new on
    rcases e with rfl|rfl
    · refine .inr (.inl ⟨a,?_⟩)
      by_cases l:P₁∈x.pre.line.desk.shelf.rows <;> simp [WordAudit.Schur.Layer.row,l]
    refine .inr (.inr ⟨d,?_⟩)
    by_cases l:P₁∈x.pre.line.desk.shelf.rows <;> simp [WordAudit.Schur.Layer.col,l]
  rw [atOld _ _ _ u]
  exact .inl ⟨fit.lt _ u,alias₀.inv _ u⟩

#print axioms Geometry.scheme
#print axioms Geometry.cards
end WordRAM.Native.Pane.AfterCut
