import PortEpochCursor
import PortOwnerView
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A logical predecessor step reads its two pointers through the actual
physical owner. The alias never becomes a sender label. -/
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


open PortOwnerView (View)
variable {d₀ : Desk F P} {ms ds : Nat→Option Nat}

theorem boundVia (w : View a d₀ ms ds) (h : Panel u d₀ x N T p) :
    ∀ i∈a.shelf.axes,i<N := by rw [←w.shelf]; exact h.bound

theorem markedVia (sc : Scalars P) (w : View a d₀ ms ds) (h : Panel u d₀ x N T p)
    (lo : 128≤x.index 23) (sender : x.index 21=i) (gate : x.index 24=a.s.entry i)
    (si : i∈a.shelf.axes) (se : a.s.entry i∈a.shelf.axes) :
    ∃ y, Runs sc u marked x y (46*N+16) ∧ Print x y (labels sc (grand u) (amount a i)) 11 35 ∧
      y.index 26=x.index 26 := by
  have g : d₀.s.entry i=a.s.entry i := w.gate i si
  have eq : amount d₀ i=amount a i := by simp only [amount,g,w.height]
  rw [←eq]
  exact markedRun sc h lo sender (gate.trans g.symm) (by rw [w.shelf];exact si)
    (by rw [w.shelf,g];exact se)

theorem regularVia (v : a.LiveState sc) (view : View a d₀ ms ds) (h : Panel u d₀ x N T p)
    (lo : 128≤x.index 23) (sender : x.index 21=i) (gate : x.index 24=a.s.entry i)
    (si : a.s.g.role i=.plus) (prev : a.s.prev (a.s.g.block i)=some r) :
    ∃ y, Runs sc u regular x y (46*N+20) ∧ Print x y (visit sc u a i) 11 35 ∧
      y.index 26=x.index 26 := by
  have m := markedVia sc view h lo sender gate (v.live si) (v.bound _ (v.book.entrance si prev).1)
  have l : test x (.le 44 21) ↔ 2*grand u≤i:=by
    rw [test,h.twice,sender]
  have r : test x (.le 44 24) ↔ 2*grand u≤a.s.entry i:=by
    rw [test,h.twice,gate]
  simp only [visit,prev,reduceCtorEq,↓reduceIte,Bool.and_eq_true,raw_iff h.even]
  by_cases no : 2*grand u≤i
  · rw [if_neg (by omega)]
    obtain ⟨z,w,d,b⟩:=m
    exact ⟨_,(Runs.yes (l.mpr no) w _).mono (by omega),d,b⟩
  have first : ¬test x (.le 44 21):=fun e=>no (l.mp e)
  by_cases no' : 2*grand u≤a.s.entry i
  · rw [if_neg (by omega)]
    obtain ⟨z,w,d,b⟩:=m
    exact ⟨_,(Runs.no first (Runs.yes (r.mpr no') w _) _).mono (by omega),d,b⟩
  rw [if_pos (by omega)]
  have next : ¬test x (.le 44 24):=fun e=>no' (r.mp e)
  obtain ⟨z,w,d,_⟩:=sendRun sc u 24 21 lo (by decide) (by decide) (by decide)
  rw [sender,gate] at d
  exact ⟨_,(Runs.no first (Runs.no next w _) _).mono (by omega),d.plain,
    d.low lo 26 (by decide) (by decide) (by decide) (by decide)⟩

theorem emitVia (v : a.LiveState sc) (view : View a d₀ ms ds) (h : Panel u d₀ x N T p)
    (lo : 128≤x.index 23) (sender : x.index 21=i) (gate : x.index 24=a.s.entry i)
    (si : a.s.g.role i=.plus) (prev : x.index 26=pointer T (a.s.prev (a.s.g.block i))) :
    ∃ y, Runs sc u emit x y (46*N+22) ∧ Print x y (visit sc u a i) 11 35 ∧
      y.index 26=x.index 26 := by
  cases eq : a.s.prev (a.s.g.block i) with
  | none =>
    have e : test x (.le 26 10):=by rw [test,prev,eq,pointer,h.zero];omega
    obtain ⟨y,w,d,_⟩:=pushRun sc u 21 lo
    rw [sender] at d
    simp only [visit,eq,↓reduceIte]
    exact ⟨_,(Runs.yes e w _).mono (by omega),d.plain,
      d.low lo 26 (by decide) (by decide) (by decide) (by decide)⟩
  | some j =>
    have b:=h.low;have f:=h.space
    have e : ¬test x (.le 26 10):=by rw [test,prev,eq,pointer,slot,h.zero];omega
    obtain ⟨y,w,d,r⟩:=regularVia v view h lo sender gate si eq
    exact ⟨_,(Runs.no e w _).mono (by omega),d,r⟩

theorem passVia (v : a.LiveState sc) (view : View a d₀ ms ds) (h : Panel u d₀ x N T p)
    (pos : x.index 20=slot T i) (si : a.s.g.role i=.plus) (lo : p≤x.index 23)
    (room : x.index 23+(visit sc u a i).length≤p+N) :
    ∃ y, Runs sc u pass x y (46*N+32) ∧ Print x y (visit sc u a i) 11 35 ∧
    y.index 20=pointer T (a.s.prev (a.s.g.block i)) := by
  have l:=Nat.le_trans h.low lo
  obtain ⟨z,s,e,c,k,b⟩:=loadRun sc h pos (boundVia view h _ (v.live si)) l
  have g : d₀.s.entry i=a.s.entry i := view.gate i (v.live si)
  rw [g] at k
  rw [view.prev i (v.live si)] at b
  have top:=h.space
  obtain ⟨w,r,d,prev⟩:=emitVia v view (h.copy e lo (by rw [e.endAt];simp;omega)) (e.step l) c k si b
  have f:=localsOnly sc w [.mov 20 26] (A:=11) (B:=35) (by decide)
  have o : Print x w (visit sc u a i) 11 35 :=e.join d l
  refine ⟨_,(s.seq (r.seq (straight sc u _ [.mov 20 26]))).mono ?_,?_,prev.trans b⟩
  · change 9+(46*N+22+1)≤_;omega
  · simpa only [List.append_nil] using o.join f l


#print axioms passVia
end PortEpoch.Physical.Reader
