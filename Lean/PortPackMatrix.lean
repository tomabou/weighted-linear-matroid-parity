import PortPackAlign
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


structure Movement (t : Table) (u : Input F P) (p : Region) (x y : Ctrl F P) : Prop where
  grown : x.index (header t+1)+physical u.n*physical u.n≤y.index (header t+1)
  keep : ∀k,Deck.key t u.n≤k→k<y.index (header t+1)→
    (k<p.U ∨ p.U+2*physical u.n≤k)→(k<p.T ∨ p.T+2*physical u.n≤k)→
    (k<p.X ∨ p.V≤k)→y.index k=x.index k
  value : y.value=x.value
  result : y.result=x.result

structure Mappings (x : Ctrl F P) (N T : Nat) (a : Alias) (L : List Nat) : Prop where
  direct : ∀i,i<N→x.index (T+i)=forward N a L i
  back : ∀i,i<N→x.index (T+N+i)=address N a L i

def materialize (t : Table) := load t ;;ₚ Reroll.cmd t
def scale (N : Nat) := 260*N*N
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

structure Prepared (t : Table) (u : Input F P) (p : Region) (x y : Ctrl F P) (a : Alias)
    (g : ForestLine.Executable.Shelf F) : Prop extends Movement t u p x y,
    Mappings y (physical u.n) p.T a g.axes where
  live : Live t u (FiveStore.initial (chart a g).M) y
  raw : Raw y p.X (chart a g).axes

theorem Strip.live {N : Nat} (h : Strip x y N U T X a rs cs)
    (prior : Live t u s x)
    (low : Deck.key t u.n≤U) (mid : U+2*N≤T)
    (hi : T+2*N≤X) (fit : X+(rs++cs).length≤x.index (header t+1)) :
    Live t u s y ∧ y.index (header t+1)=x.index (header t+1) := by
  have hd:=StencilPivotWindow.ceiling t
  have bot:=StencilPivotWindow.bounds prior
  change header t+8≤Deck.key t u.n ∧ Deck.key t u.n≤x.index (header t+1) at bot
  constructor
  · refine StencilPivotWindow.keep prior ?_ (fun i _=>congrFun h.field i)
    intro i k
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<Deck.key t u.n ∨ x.index (header t+1)≤i at k
    exact h.same _ (by unfold exempt;omega) (by omega) (by omega) (by omega)
  exact h.same _ (by unfold exempt;omega) (by omega) (by omega) (by omega)

theorem allowance (pos : 0<N) (small : (rs++cs).length≤N) :
    138*N+75+bill N rs.length+bill N cs.length≤scale N := by
  rw [List.length_append] at small
  have le:=Nat.mul_le_mul_right (12*N+22) small
  have h₀:=Nat.le_mul_of_pos_right N pos
  have e : N*(12*N)=12*N*N := by rw [←Nat.mul_assoc,Nat.mul_comm N 12]
  rw [Nat.add_mul,Nat.mul_add N (12*N),e] at le
  unfold bill scale
  rw [Nat.mul_assoc 260];rw [Nat.mul_assoc 12] at le;omega

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem mappedRun (sc : Scalars P)
    (words : Words x (control t u.n) p) (manifest : Manifest t u q x)
    (ev : u.m%2=0) (e : p.M=p.U+physical u.n)
    (s₁ : p.Y=p.X+g.rows.length) (s₂ : p.V=p.Y+g.cols.length)
    (lo : Deck.key t u.n≤p.U) (band : p.U+2*physical u.n≤p.T)
    (gap : p.T+2*physical u.n≤p.X) (fit : p.V≤x.index (header t+1))
    (names : Indexed (span u) g w)
    (live : Live t u s x)
    (dim : ∀i∈g.axes,i<physical u.n) (sp : g.Sparse)
    (agrees : StencilClipSpec.agrees g.M (eval s) g.rows g.cols)
    (data : Raw x p.X g.axes) :
    ∃y,Runs sc u (materialize t) x y (scale (physical u.n)+Reroll.cost t u.n) ∧
      Prepared t u p x y (axis (span u) w) g := by
  have floor:=Deck.floor t u.n
  obtain ⟨_,_,_,size,hn⟩:=Reroll.dimensions live
  have bound:=names.limit dim
  unfold capacity at bound
  obtain ⟨r,c⟩:=names.rails dim
  obtain ⟨z,pre,out⟩:=loadRun sc words manifest ev hn (by omega) size e s₁ s₂ (by omega) band gap
    data r c names.disjoint
  have exactV : p.X+g.axes.length=p.V := by
    change p.X+(g.rows++g.cols).length=p.V
    rw [List.length_append];omega
  obtain ⟨live',stable⟩:=out.live live lo band gap (Nat.le_trans (Nat.le_of_eq exactV) fit)
  obtain ⟨y,run,b⟩:=Reroll.run sc live' out.pointers
    (fun i _ j _=>PortChart.Exit.Compact.readMatrix _ dim sp agrees i j)
  have step:=b.grown
  rw [stable] at step
  have small := PortLedger.placed (xs:=g.axes) (ys:=List.range (physical u.n))
    ⟨names.disjoint,fun _ m=>List.mem_range.mpr (dim _ m)⟩
  rw [List.length_range] at small
  have pos : 0<physical u.n := by unfold physical;omega
  refine ⟨y,(pre.seq run).mono (Nat.add_le_add ?_ (Nat.le_refl _)),
    ⟨⟨step,?_,b.value.trans out.value,b.result.trans out.result⟩,
     ⟨?_,?_⟩,b.live,?_⟩⟩
  · exact allowance (rs:=g.rows) (cs:=g.cols) pos small
  · intro k a₀ a₁ e₁ e₂ e₃
    exact (b.keep _ a₀ a₁).trans (out.same _ (.inr (by omega)) e₁ e₂ (by change k<p.X ∨ p.X+g.axes.length≤k;omega))
  · intro i hi
    exact (b.keep _ (by omega) (by omega)).trans (out.direct _ hi)
  · intro i hi
    exact (b.keep _ (by omega) (by omega)).trans (out.back _ hi)
  rw [names.preserves.axes]
  apply rawMove out.raw
  intro k left right
  rw [List.length_map] at right
  change k<p.X+g.axes.length at right
  exact b.keep _ (by omega) (by omega)

#print axioms mappedRun
end PortGauge.Trim.Pack
