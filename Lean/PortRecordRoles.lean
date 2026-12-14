import PortRecordXor

/-! The actual two-at-a-time role decoder scans a bounded prefix of the
persistent roster. Its postcondition is immediately consumable by the
class extractor; no role information is supplied in the entry state. -/
namespace PortRecordStart
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster)
open TensorBlocks (Table)

variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {i n B T : Nat}
  {r : Roster} {t : Table}

def seat : List Atom := [.mov 12 37,.mov 14 36,.lit 15 0,.lit 16 1]
def decode := block seat ;;ₚ loop (.le 35 15) classify

structure ReadAt (x y : Ctrl F P) (B T i : Nat) (r : Roster) : Prop
    extends Offset y B T i where
  frame : PortClass.Frame x y B (B+2*i)
  done : ∀ j,j<2*i → y.index (B+j)=classAt r j

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

omit [DecidableEq F] [DecidableLE P] in
theorem seated (sc : Scalars P) (r : Roster) (a : x.index 36=B) (b : x.index 37=T) :
    ReadAt x (after sc x seat) B T 0 r := by
  refine ⟨⟨b,a,rfl,rfl⟩,⟨?_,rfl,rfl,rfl⟩,fun _ l => by omega⟩
  intro j low _
  simp [seat,after,act,setI,ParityMachine.put,show j≠12 by omega,show j≠14 by omega,
    show j≠15 by omega,show j≠16 by omega]

theorem advance (sc : Scalars P) (u : Input F P) (h : ReadAt x y B T i r)
    (lt : i<n) (endAt : x.index 35=2*n) (lo : 103≤B) (hi : B+2*n≤T)
    (sides : ∀ j,j<2*n → x.index (T+j)=(r j).code) :
    ¬test y (.le 35 15) ∧ ∃ z, Runs sc u classify y z 17 ∧ ReadAt x z B T (i+1) r := by
  have live (j : Nat) (l : j<2*n) : y.index (T+j)=(r j).code :=
    (h.frame.keep _ (by omega) (by omega)).trans (sides j l)
  obtain ⟨z,c,e,q,a,b⟩ := classifyRun sc u h.toOffset (by omega) lo
    (live (2*i) (by omega)) (live (2*i+1) (by omega))
  refine ⟨by rw [test,h.cursor,h.frame.keep 35 (by decide) (by omega),endAt];omega,z,c,
    q,?_,?_⟩
  · rw [Nat.mul_succ,←Nat.add_assoc B]
    exact h.frame.join e (by omega) (by omega)
  intro j m
  rcases Nat.lt_or_ge j (2*i) with l|l
  · exact (e.keep _ (by omega) (by omega)).trans (h.done j l)
  rcases (by omega : j=2*i ∨ j=2*i+1) with rfl|rfl
  · exact a
  exact b

theorem decodeRun (sc : Scalars P) (u : Input F P)
    (a : x.index 36=B) (b : x.index 37=T) (d : x.index 35=2*n)
    (lo : 103≤B) (hi : B+2*n≤T)
    (sides : ∀ j,j<2*n → x.index (T+j)=(r j).code) :
    ∃ y, Runs sc u decode x y (19*n+5) ∧ ReadAt x y B T n r := by
  obtain ⟨y,g,h⟩ := iterate (sc:=sc) (u:=u) (n:=n) (d:=.le 35 15) (body:=classify)
    (k:=17) (fun i y=>ReadAt x y B T i r) (seated sc r a b)
    (fun _ l _ s => advance sc u s l d lo hi sides)
    (fun _ s => by rw [test,s.cursor,s.frame.keep 35 (by decide) (by omega),d];omega)
  exact ⟨y,((straight sc u x seat).seq g).mono (by change 4+_≤_;omega),h⟩

theorem paint (sc : Scalars P) (q : Quota t u x y) (safe : 103≤queueBase t u)
    (sides : ∀ j,j<4*u.n → x.index (extent t u+j)=(r j).code) :
    ∃ z, Runs sc u decode y z (38*u.n+5) ∧
      PortClass.Frame y z (roles t u) (roles t u+4*u.n) ∧
      PortClass.Start z (4*u.n) (roles t u) (extent t u) (output t u) r (classAt r) := by
  have eq : 4*u.n=2*(2*u.n) := by omega
  have lo : 103≤roles t u := by unfold roles;omega
  have hi : roles t u+2*(2*u.n)≤extent t u := by unfold roles extent positions;omega
  have live (j : Nat) (a : j<2*(2*u.n)) : y.index (extent t u+j)=(r j).code :=
    (q.keep _ (by omega)).trans (sides j (by omega))
  obtain ⟨z,c,a⟩ := decodeRun sc u q.dest q.side (q.size.trans eq) lo hi live
  have frame := a.frame
  rw [←eq] at frame
  refine ⟨z,c.mono (by omega),frame,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact (frame.keep _ (by decide) (by omega)).trans q.size
  · exact (frame.keep _ (by decide) (by omega)).trans q.dest
  · exact (frame.keep _ (by decide) (by omega)).trans q.side
  · exact fun i l => a.done i (by omega)
  · exact fun i l => (frame.keep _ (by omega) (by omega)).trans (live i (by omega))
  · unfold output roles at *
    exact ⟨by omega,lo,by omega,.inr (by omega)⟩
  exact (frame.keep _ (by decide) (by omega)).trans q.out

#print axioms seated
#print axioms advance
#print axioms decodeRun
#print axioms paint

end PortRecordStart
