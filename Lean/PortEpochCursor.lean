import PortEpochSend

/-! Follow an actual slot pointer, resolve its owner, read the owner's
predecessor slot and gate, and emit the associated live labels. -/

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

def unpack : List Atom := [.mov 21 20,.inc 21,.get 25 20]
def follow : List Atom := [.inc 25,.get 26 25,.get 21 21]
def gate : List Atom := [.dec 21,.inc 25,.get 24 25]
def load := block unpack ;;ₚ block follow ;;ₚ block gate

theorem Print.high (s : Print x y [] 11 35) (k : Nat) (hi : 128≤k) :
    y.index k=x.index k := s.table k (by omega) (by omega)
      (by have t:=s.endAt; simp only [List.length_nil,Nat.add_zero] at t;omega)

theorem loadRun (sc : Scalars P) (h : Panel u a x N T p)
    (pos : x.index 20=slot T i) (hi : i<N) (lo : 128≤x.index 23) :
    ∃ y, Runs sc u load x y 9 ∧ Print x y [] 11 35 ∧ y.index 21=i ∧
      y.index 24=a.s.entry i ∧ y.index 26=pointer T (a.s.prev (a.s.g.block i)) := by
  let v:=after sc x unpack
  let w:=after sc v follow
  let y:=after sc w gate
  let b:=owner T N (a.s.g.block i)
  have d:=h.dir.slots.bounded _ hi
  have m:=h.low;have z:=h.space
  have sa : 128≤slot T i:=by unfold slot;omega
  have sb : 128≤b:=by unfold b owner;omega
  have f : Print x v [] 11 35:=localsOnly sc x unpack (by decide)
  have g : Print v w [] 11 35:=localsOnly sc v follow (by decide)
  have k : Print w y [] 11 35:=localsOnly sc w gate (by decide)
  have s : v.index 21=slot T i+1:=congrArg (·+1) pos
  have u' : v.index 25=b := by
    change (setI (setI x 21 (x.index 20)) 21 (x.index 20+1)).index (x.index 20)=_
    rw [pos,set_ne _ _ (by omega),set_ne _ _ (by omega)]
    exact h.dir.slots.addr _ hi
  have ws : w.index 21=i+1 := by
    change (setI (setI v 25 (v.index 25+1)) 26 _).index (v.index 21)=_
    rw [s,set_ne _ _ (by omega),set_ne _ _ (by omega),f.high _ (by omega),h.dir.slots.name i hi]
  have wi : w.index 25=b+1:=congrArg (·+1) u'
  have wt : w.index 26=pointer T (a.s.prev (a.s.g.block i)) := by
    change (setI v 25 (v.index 25+1)).index (v.index 25+1)=_
    rw [u',set_ne _ _ (by omega),f.high _ (by omega)]
    exact h.dir.links.prev _ d
  refine ⟨y,(straight sc u x unpack).seq ((straight sc u v follow).seq (straight sc u w gate)),
    (f.join g lo).join k lo,?_,?_,wt⟩
  · change w.index 21-1=i;rw [ws];omega
  · change (setI (setI w 21 (w.index 21-1)) 25 (w.index 25+1)).index (w.index 25+1)=_
    rw [wi,set_ne _ _ (by omega),set_ne _ _ (by omega),g.high _ (by omega),f.high _ (by omega)]
    exact h.dir.links.gate _ d

def pass := load ;;ₚ emit ;;ₚ block [.mov 20 26]

theorem passRun (v : a.LiveState sc) (h : Panel u a x N T p)
    (pos : x.index 20=slot T i) (si : a.s.g.role i=.plus) (lo : p≤x.index 23)
    (room : x.index 23+(visit sc u a i).length≤p+N) :
    ∃ y, Runs sc u pass x y (46*N+32) ∧ Print x y (visit sc u a i) 11 35 ∧
    y.index 20=pointer T (a.s.prev (a.s.g.block i)) := by
  have l:=Nat.le_trans h.low lo
  obtain ⟨z,s,e,c,k,b⟩:=loadRun sc h pos (h.bound _ (v.live si)) l
  have top:=h.space
  obtain ⟨w,r,d,prev⟩:=emitRun v (h.copy e lo (by rw [e.endAt];simp;omega)) (e.step l) c k si b
  have f:=localsOnly sc w [.mov 20 26] (A:=11) (B:=35) (by decide)
  have o : Print x w (visit sc u a i) 11 35 :=e.join d l
  refine ⟨_,(s.seq (r.seq (straight sc u _ [.mov 20 26]))).mono ?_,?_,prev.trans b⟩
  · change 9+(46*N+22+1)≤_;omega
  · simpa only [List.append_nil] using o.join f l

#print axioms passRun

end PortEpoch.Physical.Reader

