import PortPackPick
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


structure Place (N U T X : Nat) : Prop where
  low : 49≤U
  band : U+N≤T
  apart : T+2*N≤X

theorem Place.far (p : Place N U T X) : 49≤X := by
  have := p.low;have := p.band;have := p.apart;omega

theorem Place.succ (p : Place N U T X) : Place N U T (X+1) :=
  ⟨p.low,p.band,Nat.le.step p.apart⟩

theorem YardQuiet (f : Yard.Same x y) : Quiet x y := ⟨f.field,f.val,f.res⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem seekRun (sc : Scalars P) (u : Input F P) (h : Pending x N n T U X Y d)
    (raw : x.index X=i) (r : Ribbon n N a d (i::L)) :
    ∃y,Runs sc u seek x y (12*N+15) ∧ Located x y U T N X i (a.put i) (next n d i) := by
  obtain ⟨m₀,p₀,f₀⟩:=labelRun sc u h raw
  have e:=f₀.now.trans (shift r).1
  have bound:=r.bounds List.mem_cons_self
  obtain ⟨m₁,p₁,f₁⟩:=Yard.runUpRun sc u m₀ 17 24 12 1 (by decide) (by unfold Yard.guard;decide) (by decide) (by decide)
  obtain ⟨m₂,p₂,f₂⟩:=Yard.runUpRun sc u m₁ 18 25 13 1 (by decide) (by unfold Yard.guard;decide) (by decide) (by decide)
  obtain ⟨m₃,p₃,f₃⟩:=Yard.runUpRun sc u m₂ 19 23 13 1 (by decide) (by unfold Yard.guard;decide) (by decide) (by decide)
  have quiet:=f₀.toQuiet.link ((YardQuiet f₁.toSame).link ((YardQuiet f₂.toSame).link (YardQuiet f₃.toSame)))
  have mid := (f₁.kept 13 (by decide) (by decide)).trans e
  have last := (f₂.kept 13 (by decide) (by decide)).trans mid
  have same (k : Nat) (l : k≠11) (q : k≠17) (t : k≠18) (s : k≠19) :
      m₃.index k=m₀.index k := (f₃.kept _ l s).trans ((f₂.kept _ l t).trans (f₁.kept _ l q))
  refine ⟨m₃,(p₀.seq (p₁.seq (p₂.seq p₃))).mono ?_,⟨quiet,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [f₀.old,mid,last]
    omega
  · intro k good
    unfold keep at good
    rw [same k (by omega) (by omega) (by omega) (by omega),f₀.same _ (by omega) (by omega) (by omega)]
  · exact (same _ (by decide) (by decide) (by decide) (by decide)).trans f₀.old
  · exact (f₃.kept _ (by decide) (by decide)).trans last
  · rw [f₃.kept _ (by decide) (by decide),f₂.kept _ (by decide) (by decide),f₁.out,
      f₀.old,Nat.mul_one,f₀.same _ (by decide) (by decide) (by decide),h.direct]
  · rw [f₃.kept _ (by decide) (by decide),f₂.out,mid,Nat.mul_one,
      f₁.kept _ (by decide) (by decide),f₀.same _ (by decide) (by decide) (by decide),h.inverse]
  · rw [f₃.out,last,Nat.mul_one,f₂.kept _ (by decide) (by decide),
      f₁.kept _ (by decide) (by decide),f₀.same _ (by decide) (by decide) (by decide),h.target]
  · rw [same _ (by decide) (by decide) (by decide) (by decide),
      f₀.same _ (by decide) (by decide) (by decide),h.current]
  exact (same _ (by decide) (by decide) (by decide) (by decide)).trans f₀.fresh

#print axioms seekRun
end PortGauge.Trim.Pack
