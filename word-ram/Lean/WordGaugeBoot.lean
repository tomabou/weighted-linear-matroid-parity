import WordGaugeBootCols
namespace WordRAM.Native.Pane.Boot
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span nonbasis)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
open PortPivot PortEvent SinglePortStart
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p m l h c a q r : Nat} {d : Bid} {X Y Z : Tape F}
  {S : FiveStore.Store F}

open StencilCode
open RollCode (setI)
variable {xs ys : Entries} {v e o w : Nat}

/-! Direct phase-2 directory traversal from the pivot registers and a
preinitialized identity slot map. No scatter-feed packet is read. -/
def fitsAt (N j : Nat) (xs : Entries) :=
  j+xs.length≤N ∧ ∀p∈xs,p.1<N
theorem bothBound (o : oriented X l t r) (lt : l<c) (le : c≤a)
    (az : a<z) (zm : z<m) (wide : 2*m≤N) :
    fitsAt N 0 (seq (rowList c m l a z t r) 0 ++ seq (colList c m l a z) 1) := by
  unfold oriented at o
  constructor
  · simp only [List.length_append,length_seq,rowList,colList,singles,doubles,List.length_map,
      List.length_range',List.length_cons,List.length_nil]
    omega
  intro p mp
  have sg {l h i v : Nat} (w : i∈singles l h v) (k : h≤m) (s : v≤1) : i<N:=by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp w
    have := List.mem_range'.mp hx
    omega
  have dg {l h i : Nat} (w : i∈doubles l h) (k : h≤m) (s : l≤h) : i<N:=by
    have := List.mem_range'.mp w;omega
  rcases List.mem_append.mp mp with p|p
  · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp p
    change x<N
    simp only [rowList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (((h|h)|h)|h)|h
    · omega
    · omega
    all_goals exact sg h (by omega) (by decide)
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp p
  change x<N
  simp only [colList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (((h|h)|h)|h)|h
  · omega
  · omega
  · exact dg h (by omega) (by omega)
  · exact dg h (by omega) (by omega)
  exact sg h (by omega) (by decide)

theorem fill_free {f : Nat→Nat} (b : fitsAt N j xs) (out : q<D+11*N ∨ D+16*N≤q) :
    fill D N f j xs q=f q := by
  induction xs generalizing f j with
  | nil=>rfl
  | cons z xs ih=>
    obtain ⟨i,v⟩:=z
    have h:=b.2 _ (List.mem_cons_self ..)
    have w:=b.1
    rw [List.length_cons] at w
    change i<N at h
    rw [fill,ih ⟨by omega,fun _ m=>b.2 _ (List.mem_cons_of_mem _ m)⟩]
    unfold putAt address Pane.order;grind

theorem setup (u : Input F P) (d : Bid) (X : Tape F)
    (rot : X.ix 22=(decide (trail u d.line=2*d.line)).toNat) :
    oriented X d.line (trail u d.line) (lead u d.line) := by
  rcases PortPivot.order u d.line with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨by simp [rot,b],b,a⟩
  exact Or.inr ⟨by simp [rot,b],b,a⟩

theorem run (D N : Nat) (X : Tape F) (u : Input F P) (d : Bid) (even : u.m%2=0)
    (o : Offer u d.line d.top d.mate) (wide : span u≤N) (x : Start D N X)
    (cnt : X.ix 17=count u) (all : X.ix 18=grand u) (line : X.ix 19=d.line)
    (mate : X.ix 20=count u+d.mate) (top : X.ix 21=count u+d.top)
    (rot : X.ix 22=(decide (trail u d.line=2*d.line)).toNat) :
    ∃Y,Runs cmd X Y (100+100*N) ∧ Y.mem=X.mem ∧
    (∀q,(q≤9 ∨ 17≤q ∧ q≤22 ∨ 27≤q ∧ q<D+11*N ∨ D+16*N≤q) → Y.ix q=X.ix q) ∧
    Wrote D N 0 (seq (phase2 u d).B 0 ++ seq (phase2 u d).N 1) X Y := by
  have eq:=PortEvent.bounds even
  have lo:=x.low
  have sz : 2*grand u≤N:=by unfold grand;unfold span at wide;omega
  have az : count u+d.mate<count u+d.top:=Nat.add_lt_add_left o.down _
  have zm : count u+d.top<grand u:=Nat.add_lt_add_left o.row _
  have st:=setup u d X rot
  obtain ⟨Y,rs,ws⟩:=both x st line cnt mate top all o.line (Nat.le_add_right ..) az zm sz
  rw [rowEq even o,colEq even o]
  refine ⟨Y,rs.mono (by omega),ws.mem,?_,ws⟩
  intro q h
  by_cases early : q≤9 ∨ 17≤q ∧ q≤22
  · exact ws.fixed _ early
  rw [ws.out q (by omega)]
  exact fill_free (bothBound st o.line (Nat.le_add_right ..) az zm sz) (by omega)

#print axioms run
end WordRAM.Native.Pane.Boot
