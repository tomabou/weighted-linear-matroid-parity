import WordFieldPulse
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


def body (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) (i : Nat) :=
  selectedReal sc u s w (true,i)++selectedReal sc u s w (false,i)

theorem unmarked (v : Harvest.Present sc u s w) (ci : s.desk.s.candidate i=true)
    (mb : s.mark (s.desk.s.g.block i)=none) :
    s.desk.s.g.h i=w.p i := by
  have a:=v.base.escrow.ledger.prices i ci
  have off : ∀j∈w.cs,w.sets j i=false:=fun _ m=>v.base.ports.unmarked v.base.escrow.toNetwork mb m
  have z : depth w.sets w.q w.cs i=0:=by
    generalize w.cs=ks at off ⊢
    induction ks with
    | nil=>rfl
    | cons k ks ih=>
      rw [depth,off _ List.mem_cons_self,ih (fun _ m=>off _ (List.mem_cons_of_mem _ m))]
      simp;grind only
  change s.desk.s.g.h i=w.p i-depth w.sets w.q w.cs i at a
  rw [a,z];grind only

theorem bare (v : Harvest.Present sc u s w)
    (si : s.desk.s.g.role i=.plus) (prev : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (mb : s.mark (s.desk.s.g.block i)=none) :
    Enc sc (s.desk.s.g.h i + s.desk.s.g.h (s.desk.s.entry i))
      (cost u s.desk.shelf.B (body sc u s w i)) := by
  let e:=s.desk.s.entry i
  let run:=v.base.armed.ready.live
  have enter:=run.book.entrance si prev
  have no : s.desk.s.g.role e ≠ .plus := (run.book.parent _ _ si prev).2.2.1
  have em : s.mark (s.desk.s.g.block e)=none:=(congrArg s.mark enter.2).trans mb
  obtain ⟨f,m,two⟩:=v.base.plain.tiny i (run.live si) mb
  obtain ⟨j,lt,rfl⟩:=pair u v.even m
  have a : i=2*j ∨ i=2*j+1 := (two _ (run.live si)).mp rfl
  have b : e=2*j ∨ e=2*j+1 := (two _ (run.bound _ enter.1)).mp enter.2
  have ne : e≠i:=by intro eq;exact no (eq.symm ▸ si)
  have same : i/2=j:=by omega
  have mate : e=ForestLine.mate i:=by unfold ForestLine.mate;omega
  have off : ParityDefect.single s.desk.shelf.B (ParityCode.pair j)=false:=by
    apply Bool.eq_false_iff.mpr
    exact fun bad=>no (v.speaking m bad e b)
  have plain : body sc u s w i=[e,i]:=by
    have ei:=PortEpoch.Physical.Sparse.leaf v (run.live si) mb
    have ee : raw u (s.desk.s.entry i)=true:=PortEpoch.Physical.Sparse.leaf v (run.bound _ enter.1) em
    simp [body,selectedReal,mb,PortEpoch.Physical.Sparse.direct,ei,ee,e]
  have normal' : digit s.desk.shelf.B [e,i]=ParityGrowth.digit j (ForestLine.coeff s.desk.shelf.B j):=by
    funext k
    have q : 2*k∈[e,i] ↔ k=j := by simp;omega
    have t : 2*k+1∈[e,i] ↔ k=j := by simp;omega
    simp only [digit,unit,q,t,ParityGrowth.digit]
    by_cases eq : k=j
    · subst k
      by_cases l:2*j∈s.desk.shelf.B <;> by_cases r:2*j+1∈s.desk.shelf.B <;>
        simp [ForestLine.coeff,ParityGrowth.sign,ParityDefect.single,ParityCode.pair,l,r] at off ⊢
    simp [eq]
  have price:=v.base.ordinaryFee (i:=i) v.even (by omega) (same.symm ▸ off)
  rw [same] at price
  rw [plain,cost,normal',unmarked v (run.book.candidate si) mb]
  change Enc sc (w.p i+s.desk.s.g.h e) _
  rw [unmarked v (i:=e) enter.1 em,mate]
  exact price

#print axioms bare
end WordRAM.FieldCPU.Pulse
