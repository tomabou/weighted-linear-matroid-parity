import PortEpochCard
/-! Record scan on the real slots in reverse chronological card order. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

def note (w : Books P) (L : List Nat) (k : Nat) :=
  if L.any (w.sets k) then [(w.link k).1,(w.link k).2] else []
def bundle (w : Books P) (L ks : List Nat) := ks.flatMap (note w L)
def pickLink := fork (.le 19 10) skip (sendPair 12 13)
def inspect := mount ;;ₚ detect ;;ₚ pickLink
def jump4 : List Atom := [.inc 35,.inc 35,.inc 35,.inc 35]
def advance := inspect ;;ₚ block jump4
def catalog := loop (.le 46 35) advance

theorem inspectRun (sc : Scalars P) (u : Input F P) (d : Table x N p L)
    (c : Card x N p w k (x.index 35)) (lo : 128≤x.index 23) :
    ∃ y, Runs sc u inspect x y (11*N+18) ∧ Print x y (note w L k) 11 35 := by
  obtain ⟨v,r,q,i,j,z,l,b,t⟩:=mountRun sc u d c
  have low:=d.low
  obtain ⟨a,s,f,g⟩:=detectRun (n:=N) sc u ((q.same 10 (by decide)).trans d.zero) (by omega)
    b (by rw [q.same _ (by decide),d.endAt,l])
  rw [z,t] at g
  have e : Print x a [] 11 35:=
    (q.local (by decide)).weaken (Nat.le_refl _) (by decide) |>.join
      ((f.local (by decide)).weaken (by decide) (by decide)) lo
  have zero : a.index 10=0:=(f.same 10 (by decide)).trans ((q.same 10 (by decide)).trans d.zero)
  by_cases hit : L.any (w.sets k)=true
  · have h : ¬test a (.le 19 10):=by
      rw [test,zero];have :=g.mpr (.inr hit);omega
    obtain ⟨y,p',m,_⟩:=sendRun sc u 12 13 (e.step lo) (by decide) (by decide) (by decide)
    rw [f.same 12 (by decide),f.same 13 (by decide),i,j] at m
    rw [note,ite_eq_left hit]
    exact ⟨_,(r.seq (s.seq (Runs.no h p' _))).mono (by omega),e.join m.plain lo⟩
  have h : test a (.le 19 10):=by rw [test,zero];grind only
  rw [note,ite_eq_right hit]
  exact ⟨_,(r.seq (s.seq (Runs.yes h (Runs.skip _ _ _) _))).mono (by omega),e⟩

theorem advanceRun (sc : Scalars P) (u : Input F P) (d : Table x N p L)
    (c : Card x N p w k (x.index 35)) (lo : 128≤x.index 23) :
    ∃ y, Runs sc u advance x y (11*N+22) ∧ Print x y (note w L k) 11 36 ∧
      y.index 35=x.index 35+4 := by
  obtain ⟨a,s,f⟩:=inspectRun sc u d c lo
  have p:=localsOnly sc a jump4 (A:=11) (B:=36) (by decide)
  refine ⟨_,(s.seq (straight sc u a jump4)).mono ?_,?_,?_⟩
  · change 11*N+18+4≤_;omega
  · simpa only [List.append_nil] using (f.weaken (by decide) (by decide)).join p lo
  exact congrArg (·+4) (f.keepLow lo 35 (by decide) (by decide))

def Cards (x : Ctrl F P) (N W : Nat) (w : Books P) (ks : List Nat) :=
  ∀ i (e : i<ks.length), Card x N W w ks[i] (x.index 35+4*i)

theorem catalogRun (sc : Scalars P) (u : Input F P) (d : Table x N p L)
    (c : Cards x N p w ks) (lo : 128≤x.index 23)
    (room : x.index 23+(bundle w L ks).length≤p)
    (stop : x.index 46=x.index 35+4*ks.length) :
    ∃ y, Runs sc u catalog x y (ks.length*(11*N+24)+1) ∧ Print x y (bundle w L ks) 11 36 := by
  induction ks generalizing x with
  | nil =>
    have e : test x (.le 46 35):=by rw [test,stop,List.length_nil];omega
    exact ⟨_,(Runs.stop sc u e _).mono (by simp),Print.refl _ _ _⟩
  | cons k ks ih =>
    rw [bundle,List.flatMap_cons,List.length_append] at room
    rw [List.length_cons] at stop
    have e : ¬test x (.le 46 35):=by rw [test,stop];omega
    have first : Card x N p w k (x.index 35):=c 0 (by simp)
    obtain ⟨z,r,f,h⟩:=advanceRun sc u d first lo
    have sz:=f.endAt
    have l:=d.low
    have g : Cards z N p w ks := by
      intro i hi
      have s:=c (i+1) (by rw [List.length_cons];omega)
      rw [List.getElem_cons_succ,show x.index 35+4*(i+1)=z.index 35+4*i by omega] at s
      exact s.copy (fun j a=>f.table _ (by omega) (by omega) (.inr (by omega)))
    obtain ⟨y,t,v⟩:=ih (d.copy f lo (by omega)) g (f.step lo) (by unfold bundle;omega)
      (by rw [f.low lo _ (by decide) (by decide) (by decide) (by decide)];omega)
    refine ⟨_,(Runs.again e r t).mono ?_,f.join v lo⟩
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

#print axioms catalogRun

end PortEpoch.Physical.Reader

