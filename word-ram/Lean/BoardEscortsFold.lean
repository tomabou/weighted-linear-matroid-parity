import BoardEscortsBorn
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
open ParityLayout Slice
include a
theorem keyApart (mj:j∈w.cs) (ml:l∈w.cs) (eq:w.stalk j=w.stalk l) : j=l := by
  have nd:=(grouping s.desk.shelf.B s.desk.shelf.N
    s.desk.shelf.D s.desk.shelf.E).nodup_iff.mp a.table.sparse.1
  obtain ⟨rd,cd,ne⟩ := List.nodup_append.mp (List.nodup_append.mp nd).2.1
  have lay:=a.net.layout
  have endpoints (j:Nat) (mj:j∈w.cs) :
      (w.link j).1∈s.desk.shelf.D ∧ (w.link j).2∈s.desk.shelf.E := by
    rw [lay.1,lay.2]
    have m : w.link j∈w.ds := List.mem_map_of_mem mj
    exact ⟨List.mem_map_of_mem m,List.mem_map_of_mem m⟩
  have rm:=endpoints j mj
  have rn:=endpoints l ml
  rw [lay.1,dr,Books.ds,List.map_map] at rd
  rw [lay.2,dc,Books.ds,List.map_map] at cd
  unfold Books.stalk at eq
  split at eq <;> split at eq
  · exact Reopen.injection cd mj ml eq
  · exact False.elim (ne _ rn.1 _ rm.2 eq.symm)
  · exact False.elim (ne _ rm.1 _ rn.2 eq)
  exact Reopen.injection rd mj ml eq

include st fr
theorem former (mk:k∈w.cs) (d:Child (Y) i k) : Child w i k := by
  obtain ⟨cs,mask,_⟩:=w.pushNew st fr
  have key:=d.key
  rw [cs] at key
  have read (l:Nat) (m:l∈w.cs):(Y).sets l=w.sets l:=(w.pushOld st t b m).2.1
  have m : i∈w.cs := by
    rcases List.mem_cons.mp key with eq|m
    · subst i
      have freshOn:(Y).sets (K) t=true:=by rw [mask];exact decide_eq_true (.inl rfl)
      have inOld:=d.below _ freshOn
      rw [read k mk] at inOld
      exact False.elim (fr.1 (a.net.loc.scope _ mk _ inOld))
    exact m
  have shift (i j:Nat) (mi:i∈w.cs) (mj:j∈w.cs) :
      Below (Y).sets i j ↔ Below w.sets i j := by
    unfold Below
    simp only [read _ mi,read _ mj]
  refine ⟨m,d.ne,(shift i k m mk).mp d.below,?_⟩
  intro l ml il lk
  exact d.direct l (by rw [cs];exact List.mem_cons_of_mem _ ml)
    ((shift i l m ml).mpr il) ((shift l k ml mk).mpr lk)

include f
theorem folded (old:Escorts w routes) :
    Escorts (Y) (extend s.desk w c routes) := by
  intro k mk i l d e ne
  rw [(w.pushNew st fr).1] at mk
  rcases List.mem_cons.mp mk with rfl|mk
  · by_cases block:w.stalk i=s.desk.s.mouth c
    · exact .inr (bornRoute a f st fr e (fun same=>ne
        (keyApart a (bornAt a st fr d).1 (bornAt a st fr e).1 (block.trans same.symm))))
    exact .inl (bornRoute a f st fr d block)
  have l₀:=former a st fr mk d
  have r₀:=former a st fr mk e
  rw [(w.pushOld st t b l₀.key).2.2,(w.pushOld st t b r₀.key).2.2,Stack.retained mk]
  exact old k mk i l l₀ r₀ ne

end Escorts


#print axioms Escorts.folded
end PortChart.Exit
