import BoardEscorts
import BoardPageShoulder
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open Reopen.Gauge.Stack (extend)
open ParityGuard ParitySenderTrack
namespace Escorts
variable {r b t : Nat} {c : Cutout} {z : Frontline F P}


open Archive
variable (a : Frame sc u s w) (f : Fork a.ready.family x y c)
  (st:s.desk.s.before c=some r) (fr:s.desk.shelf.Fresh (s.desk.tag c t b))
local notation "Y" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs

include a st fr
theorem bornAt (child:Child (Y) j (K)) :
    j∈w.cs ∧ ∃D∈c.keys s.desk.s.g.block,s.mark D=some (w.stalk j) := by
  let net:=a.net
  let v:=w.folder s.desk c t b
  let D:=s.desk.s.g.block (tip w j)
  obtain ⟨cs,mask,_⟩:=w.pushNew st fr
  have mj:j∈w.cs := (List.mem_cons.mp (cs ▸ child.key)).resolve_left child.ne
  have old (l:Nat) (m:l∈w.cs) : v.sets l=w.sets l := (w.pushOld st t b m).2.1
  have on:v.sets (K) (tip w j)=true := child.below _
    (by rw [old j mj];exact (net.tipData mj).2)
  rw [mask] at on
  have joined:D∈c.keys s.desk.s.g.block:=(_root_.of_decide_eq_true on).resolve_left
    (Shelf.freed fr (net.tipData mj).1).1 |>.2
  obtain ⟨d,mb⟩:=a.ports.cover _ mj
  rw [net.atKey mj (net.tipData mj).2] at mb
  obtain ⟨l,ml,ends,localize⟩:=a.ports.top _ _ mb
  have below:Below v.sets j l := by
    intro i hi
    rw [old j mj] at hi
    rw [old l ml]
    refine (localize _ (net.loc.scope _ mj _ hi)).mpr
      ⟨net.loc.block _ mj _ _ hi (net.tipData mj).2,?_⟩
    exact fun e=>Bool.false_ne_true (((net.marks _ _ mb).2.2 _ mj).symm.trans (e ▸ hi))
  have above:Below v.sets l (K) := by
    intro i hi
    rw [old l ml] at hi
    rw [mask]
    have mem:=net.loc.scope _ ml _ hi
    exact decide_eq_true (.inr ⟨mem,((localize _ mem).mp hi).1.symm ▸ joined⟩)
  have key : l∈(Y).cs := by rw [cs];exact List.mem_cons_of_mem _ ml
  have eq:=(child.direct _ key below above).resolve_right (Nat.ne_of_lt (Desk.spareGt ml))
  subst l
  refine ⟨mj,D,joined,?_⟩
  have off := (net.marks _ _ mb).2.2 _ mj
  have budEq : w.stalk j=d := by
    unfold Books.stalk
    rcases ends with e|e
    · rw [←e]
      rw [off,ite_eq_right Bool.false_ne_true]
    have ne:=(net.own j mj j mj).mpr rfl
    rw [e] at off
    have true₀ : w.sets j (w.link j).1=true := Classical.byContradiction
      (fun h=>ne ((Bool.eq_false_iff.mpr h).trans off.symm))
    rw [true₀,ite_eq_left rfl,e]
  rw [budEq]
  exact mb

include f
theorem bornRoute (child:Child (Y) j (K))
    (diff:w.stalk j≠s.desk.s.mouth c) :
    (Y).stalk j∈extend s.desk w c routes (K) := by
  obtain ⟨mj,D,active,mark⟩:=bornAt a st fr child
  obtain ⟨z,plus,eq⟩:=f.points active
  have pr : ∃l,s.desk.s.prev (s.desk.s.g.block z)=some l := by
    cases m : s.desk.s.prev (s.desk.s.g.block z) with
    | some l => exact ⟨l,rfl⟩
    | none =>
      rw [eq] at m
      have q : s.desk.s.before c=none := (f.chamber active m).2.2
      exact False.elim (Option.some_ne_none r (st.symm.trans q))
  obtain ⟨l,parent⟩:=pr
  obtain ⟨ax,key,_⟩:=a.net.marks _ _ mark
  have state:=a.active _ _ plus parent
  rw [eq,mark] at state
  have live:s.desk.s.candidate (w.stalk j)=true := by
    rcases state.2 with e|⟨e,_⟩
    · rw [←e];exact (a.ready.book.entrance plus parent).1
    rw [e];exact a.ready.book.candidate plus
  rw [(w.pushOld st t b mj).2.2,extend,ite_eq_left rfl,Stack.birth,List.mem_filter,decide_eq_true_eq]
  exact ⟨ax,live,key.symm ▸ active,.inr diff⟩

end Escorts


#print axioms Escorts.bornRoute
end PortChart.Exit
