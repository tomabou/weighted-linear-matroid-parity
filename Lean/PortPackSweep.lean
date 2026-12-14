import PortPackScatter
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


structure Mapped (x y : Ctrl F P) (U T N X : Nat) (a : Alias) (L : List Nat) : Prop
    extends Quiet x y where
  same : ∀k,keep k→(k<X ∨ X+L.length≤k)→
    (∀i∈L,avoid U T N i (a.put i) k)→y.index k=x.index k
  raw : Raw y X (L.map a.put)
  marked : ∀i∈L,Mark y U T N i (a.put i)

theorem high (ge : 49≤i) : keep i := by unfold keep;omega

theorem Mapped.mem (h : Mapped x y U T N X a L) (p : Place N U T X)
    (bounds : ∀i∈L,i<N ∧ a.put i<N) (j : Nat) (above : X+L.length≤j) :
    y.index j=x.index j := by
  have lo:=p.low;have upper:=p.apart;have mid:=p.band
  refine h.same _ (high (by omega)) (.inr above) ?_
  intro i mi
  have m:=bounds _ mi;unfold avoid;omega

theorem Mapped.before (h : Mapped x y U T N (X+1) a L) (p : Place N U T X)
    (bounds : ∀i∈L,i<N ∧ a.put i<N) :
    y.index X=x.index X := by
  have lo:=p.low;have upper:=p.apart;have mid:=p.band
  refine h.same _ (high (by omega)) (.inl (by omega)) ?_
  intro i mi
  have m:=bounds _ mi;unfold avoid;omega

theorem Mapped.first (h : Mapped x y U T N (X+1) a L) (p : Place N U T X)
    (bounds : ∀i∈L,i<N ∧ a.put i<N)
    (idx : i<N ∧ a.put i<N) (gone : i∉L) (v : Mark x U T N i (a.put i)) :
    Mark y U T N i (a.put i) := by
  have lo:=p.low;have upper:=p.apart;have mid:=p.band
  have sep (j : Nat) (m : j∈L) : j≠i ∧ a.put j≠a.put i :=
    ⟨fun e=>gone (e ▸ m),fun e=>gone ((a.put_eq.mp e) ▸ m)⟩
  constructor
  · refine (h.same _ (high (by omega)) (.inl (by omega)) ?_).trans v.direct
    intro j m;have :=bounds _ m;have :=sep _ m;unfold avoid;omega
  · refine (h.same _ (high (by omega)) (.inl (by omega)) ?_).trans v.back
    intro j m;have :=bounds _ m;have :=sep _ m;unfold avoid;omega
  refine (h.same _ (high (by omega)) (.inl (by omega)) ?_).trans v.mapped
  intro j m;have :=bounds _ m;have :=sep _ m;unfold avoid;omega

def bill (N d : Nat) := d*(12*N+22)+1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem sweepRun (sc : Scalars P) (u : Input F P) (h : Pending x N n T U X (X+L.length) d)
    (p : Place N U T X) (r : Ribbon n N a d L) (nd : L.Nodup) (raw : Raw x X L) :
    ∃y,Runs sc u sweep x y (bill N L.length) ∧ Mapped x y U T N X a L := by
  induction L generalizing X d x with
  | nil =>
    have last : test x (.le 28 27) := by simp [test,h.last,h.current]
    rw [show bill N ([]:List Nat).length=1 by simp [bill]]
    exact ⟨x,Runs.stop sc u last stroke,⟨⟨rfl,rfl,rfl⟩,fun _ _ _ _=>rfl,trivial,by simp⟩⟩
  | cons i L ih =>
    have go : ¬test x (.le 28 27) := by simp [test,h.last,h.current]
    obtain ⟨z,run,seek₀⟩:=seekRun sc u h raw.1 r
    have bi:=r.bounds List.mem_cons_self
    have tail:=(shift r).2
    have bound : ∀j∈L,j<N ∧ a.put j<N := fun _ m=>tail.bounds m
    obtain ⟨m,q,e,f⟩:=scatterRun sc u h seek₀ p bi.1 bi.2
    obtain ⟨away,ds⟩:=List.nodup_cons.mp nd
    have lo:=p.low;have upper:=p.apart;have mid:=p.band
    have data : Raw m (X+1) L := by
      apply rawMove raw.2
      intro j l _
      exact e.same _ (high (by omega)) (by omega) (by unfold avoid;omega)
    rw [show X+(i::L).length=X+1+L.length by simp;omega] at f
    obtain ⟨y,p₀,g₀⟩:=ih f p.succ tail ds data
    refine ⟨y,(Runs.again go (run.seq q) p₀).mono ?_,
      ⟨e.toQuiet.link g₀.toQuiet,?_,⟨(g₀.before p bound).trans e.raw,g₀.raw⟩,?_⟩⟩
    · simp only [bill,List.length_cons,Nat.add_mul,Nat.one_mul];omega
    · intro k a₀ region outside
      rw [List.length_cons] at region
      exact (g₀.same k a₀ (by omega) (fun _ mi=>outside _ (List.mem_cons_of_mem _ mi))).trans
        (e.same _ a₀ (by omega) (outside _ List.mem_cons_self))
    intro j mj
    rcases List.mem_cons.mp mj with rfl|u₀
    · exact g₀.first p bound bi away e.mark
    exact g₀.marked _ u₀

#print axioms sweepRun
end PortGauge.Trim.Pack
