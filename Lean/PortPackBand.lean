import PortPackSweep
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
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


theorem Mapped.edge (h : Mapped x y U T N X a L)
    (bounds : ∀i∈L,i<N ∧ a.put i<N)
    (k : Nat) (d : keep k)
    (u : k<U ∨ U+N≤k) (t : k<T ∨ T+2*N≤k)
    (r : k<X ∨ X+L.length≤k) :
    y.index k=x.index k := by
  refine h.same _ d r ?_
  intro i mi
  have :=bounds _ mi
  unfold avoid;omega

theorem Mapped.low (h : Mapped x y U T N X a L) (p : Place N U T X)
    (k : Nat) (d : keep k) (small : k<49) :
    y.index k=x.index k := by
  have lo:=p.low;have upper:=p.apart;have mid:=p.band
  refine h.same _ d (.inl (by omega)) ?_
  intro i _
  unfold avoid;omega

theorem Mapped.direct (h : Mapped x y U T N X a L) (p : Place N U T X)
    (bounds : ∀i∈L,i<N ∧ a.put i<N) (j : Nat) (hj : j<N) :
    y.index (T+j)=if j∈L then a.put j else x.index (T+j) := by
  by_cases m : j∈L
  · exact (h.marked j m).direct.trans (if_pos m).symm
  rw [if_neg m]
  have lo:=p.low;have upper:=p.apart;have mid:=p.band
  refine h.same _ (high (by omega)) (.inl (by omega)) ?_
  intro i mi
  have :=bounds _ mi
  have ne : j≠i := fun e=>m (e.symm ▸ mi)
  unfold avoid;omega

theorem Mapped.back (h : Mapped x y U T N X a L) (p : Place N U T X)
    (bounds : ∀i∈L,i<N ∧ a.put i<N) (j : Nat) (hj : j<N) :
    y.index (T+N+j)=if a.get j∈L then a.get j else x.index (T+N+j) := by
  by_cases m : a.get j∈L
  · have e:=(h.marked _ m).back
    rw [a.encode] at e
    exact e.trans (if_pos m).symm
  rw [if_neg m]
  have lo:=p.low;have upper:=p.apart;have mid:=p.band
  refine h.same _ (high (by omega)) (.inl (by omega)) ?_
  intro i mi
  have :=bounds _ mi
  have ne : j≠a.put i := fun e=>m (by rw [e,a.decode];exact mi)
  unfold avoid;omega

theorem Mapped.target (h : Mapped x y U T N X a L) (p : Place N U T X)
    (bounds : ∀i∈L,i<N ∧ a.put i<N) (j : Nat) (hj : j<N)
    (zero : x.index (U+j)=N) :
    y.index (U+j)=address N a L j := by
  by_cases m : a.get j∈L
  · have e:=(h.marked _ m).mapped
    rw [a.encode] at e
    exact e.trans (if_pos m).symm
  rw [address,if_neg m]
  refine Eq.trans ?_ zero
  have lo:=p.low;have upper:=p.apart;have mid:=p.band
  refine h.same _ (high (by omega)) (.inl (by omega)) ?_
  intro i mi
  have :=bounds _ mi
  have ne : j≠a.put i := fun e=>m (by rw [e,a.decode];exact mi)
  unfold avoid;omega

def forward (N : Nat) (a : Alias) (L : List Nat) (i : Nat) := if i∈L then a.put i else N

structure Filled (x : Ctrl F P) (N U T : Nat) : Prop where
  first : ∀i,i<N→x.index (U+i)=N
  last : ∀i,i<N→x.index (U+N+i)=N
  direct : ∀i,i<N→x.index (T+i)=N
  back : ∀i,i<N→x.index (T+N+i)=N

structure DoubleMap (x : Ctrl F P) (N U T : Nat) (a : Alias) (rs cs : List Nat) : Prop where
  first : ∀i,i<N→x.index (U+i)=address N a rs i
  last : ∀i,i<N→x.index (U+N+i)=address N a cs i
  direct : ∀i,i<N→x.index (T+i)=forward N a (rs++cs) i
  back : ∀i,i<N→x.index (T+N+i)=address N a (rs++cs) i

theorem doubleMap {y' : Ctrl F P} (p : Place N (U+N) T X) (lo : 49≤U)
    (f : Filled x N U T)
    (left : Mapped x y U T N X a rs)
    (middle : ∀i,49≤i→y'.index i=y.index i)
    (right : Mapped y' z (U+N) T N (X+rs.length) a cs)
    (r : ∀i∈rs,i<N ∧ a.put i<N)
    (c : ∀i∈cs,i<N ∧ a.put i<N) :
    DoubleMap z N U T a rs cs := by
  have b:=p.band;have b₁:=p.apart
  have p₁ : Place N U T X := ⟨lo,by omega,by omega⟩
  have p₂ : Place N (U+N) T (X+rs.length) := ⟨by omega,by omega,by omega⟩
  constructor
  · intro i hi
    rw [right.edge c _ (high (by omega)) (by omega) (by omega) (by omega),middle _ (by omega),left.target p₁ r _ hi (f.first _ hi)]
  · intro i hi
    apply right.target p₂ c _ hi
    rw [middle _ (by omega),left.edge r _ (high (by omega)) (by omega) (by omega) (by omega),f.last _ hi]
  · intro i hi
    rw [right.direct p₂ c _ hi,middle _ (by omega),left.direct p₁ r _ hi,f.direct _ hi,forward]
    by_cases e : i∈cs <;> simp [e]
  intro i hi
  rw [right.back p₂ c _ hi,middle _ (by omega),left.back p₁ r _ hi,f.back _ hi,address]
  by_cases e : a.get i∈cs <;> simp [e]

#print axioms doubleMap
end PortGauge.Trim.Pack
