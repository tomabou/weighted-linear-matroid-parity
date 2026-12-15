import WordFieldPulseLeaf
namespace WordRAM.FieldCPU.Pulse
open Lean.Grind ParityCode PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open ParityBud (ends)
open ForestLine.Executable
open PortController (grand)
set_option linter.unusedSimpArgs false
open ParityPriceRead (Enc)
open PortEpoch.Physical (keys armKeys)
open PortEpoch.Physical.Sparse (raw raw_iff selectedReal reals)
open PortChart.Exit.Reopen.Gauge (Docket)
open ParityShieldPort (depth)
open Reopen (H)
set_option maxRecDepth 6600
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {v : Harvest.Present sc u s w} {routes storage : Nat→List Nat}
  {i j b r k : Nat} {xs ys B : List Nat} {x : Sheet F P}

open PortEpoch.Physical.Sparse (lookup locate real off)
variable {storage : Nat→Nat→List Nat}

theorem slice (v : Harvest.Present sc u s w) (lib : Library u s w routes storage)
    (d : Docket w) (ci : s.desk.s.candidate i=true) (cb : s.desk.s.candidate b=true)
    (mb : s.mark (s.desk.s.g.block i)=some b) (ne : i≠b) :
    Enc sc (s.desk.s.g.h i+s.desk.s.g.h b)
      (cost u s.desk.shelf.B (real sc u s w i)) := by
  obtain ⟨m,hit⟩:=PortEpoch.Physical.Sparse.lookup v.base.escrow.toNetwork v.base.ports mb
  have key:=lib.member _ _ (.inl ci) mb ne _ m hit
  obtain ⟨vol,_,axis⟩:=lib.stored _ m _ key
  let k:=locate s w i
  let L:=indexWords s w storage i
  have a : PortChart.Exit.Slice u s w k L:=PortChart.Exit.Slice.ofVolume vol axis
  obtain ⟨_,mat,_⟩:=vol.only
  have p:=a.code v.base m d v.even v.free vol.here mat
  have r : (PortChart.Exit.Slice.reals u w k L).Perm (real sc u s w i) :=
    a.realPerm v.base m d v.even v.free vol.here mat
  have clear:=(v.base.escrow.marks _ _ mb).2.2
  have zero : depth w.sets w.q w.cs b=0 := by
    generalize w.cs=A at clear ⊢
    induction A with
    | nil => rfl
    | cons j A ih =>
      rw [depth,clear _ List.mem_cons_self,ih (fun _ he=>clear _ (List.mem_cons_of_mem _ he))]
      simp only [Bool.false_eq_true,↓reduceIte];grind only
  have eq : Reopen.Gauge.start w k = -H w b := by
    change -H w (w.stalk (locate s w i)) -
      (depth w.sets w.q w.cs (w.stalk (locate s w i))+
      depth w.sets w.q w.cs (w.stalk (locate s w i)))=_
    rw [←hit,zero];grind only
  have left : s.desk.s.g.h i=H w i := v.base.escrow.ledger.prices _ ci
  have right : s.desk.s.g.h b=H w b := v.base.escrow.ledger.prices _ cb
  have src : H w i - Reopen.Gauge.start w k=H w i+H w b := by rw [eq];grind only
  have same : digit s.desk.shelf.B (real sc u s w i) =
      digit s.desk.shelf.B (PortChart.Exit.Slice.reals u w k L) := by
    funext j;simp only [digit,unit,r.mem_iff]
  rw [left,right,←src,cost,same,←cost,normal]
  · exact p
  · intro j lt
    exact a.whole (PortLaunch.fullPair v.even lt)
  intro j lt yes
  exact a.nonsplit v.base m v.free (PortLaunch.fullPair v.even lt) yes

theorem step (v : Harvest.Present sc u s w) (lib : Library u s w routes storage)
    (d : Docket w) (si : s.desk.s.g.role i=.plus) (prev : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    Enc sc (s.desk.s.g.h i - s.desk.s.g.h r)
      (cost u s.desk.shelf.B (body sc u s w i)) := by
  let e:=s.desk.s.entry i
  let run:=v.base.armed.ready.live
  have enter:=run.book.entrance si prev
  have eq : s.desk.s.g.h r+s.desk.s.g.h e=0:=(run.book.parent _ _ si prev).2.2.2
  rw [show s.desk.s.g.h i-s.desk.s.g.h r=s.desk.s.g.h i+s.desk.s.g.h e by grind only]
  cases mb : s.mark (s.desk.s.g.block i) with
  | none=>exact bare v si prev mb
  | some b=>
    have nb:=off v mb
    have ci:=run.book.candidate si
    by_cases same : b=i
    · subst b
      have m:= (congrArg s.mark enter.2).trans mb
      have p:=slice (i:=e) v lib d enter.1 ci m (v.base.entryDistinct si prev)
      rw [AddCommMonoid.add_comm] at p
      simpa [body,selectedReal,mb,nb,PortEpoch.Physical.Sparse.direct,e] using p
    have turn:=v.base.gateOfOther si prev mb same
    have p:=slice v lib d ci (turn ▸ enter.1) mb (Ne.symm same)
    simpa [body,selectedReal,mb,nb,PortEpoch.Physical.Sparse.direct,e,turn,same] using p

#print axioms step
end WordRAM.FieldCPU.Pulse
