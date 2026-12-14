import PortClassPulse
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One physical step of the role classifier. Both source reads precede
the only possible output write; no role assumption is imposed on holes. -/
namespace PortClass
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster Slot)
open PeelArray (Block)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P}
    {M B Q T i j k A p q l d : Nat} {r : Roster} {g : Nat→Nat}
    {plus row : Bool} {L : List Nat}

def fetch : List Atom := [.get 19 12,.get 20 13]
def advance : List Atom := [.inc 12,.inc 13,.inc 15]
def body := block fetch ;;ₚ pick ;;ₚ block advance

structure Cursor (x : Ctrl F P) (B T i p : Nat) (plus row : Bool) : Prop where
  rp : x.index 12=B+i
  sp : x.index 13=T+i
  target : x.index 14=p
  label : x.index 15=i
  role : x.index 16=PortClass.role plus
  lane : x.index 17=PortClass.lane row
  extra : x.index 18=PortClass.lane row+2

def take (i : Nat) (r : Roster) (g : Nat→Nat) (plus row : Bool) :=
  if accept plus row r g i then [i] else []

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}


omit [DecidableEq F] [DecidableLE P] in
theorem read (sc : Scalars P) (h : Cursor x B T i p plus row)
    (low : 103≤T) (a : x.index (B+i)=g i) (b : x.index (T+i)=(r i).code) :
    let w := after sc x fetch
    accept plus row r g i=true ↔ Allow w := by
  have hi : T+i≠19 := by omega
  rw [choose]
  simp [Allow,fetch,after,act,setI,put,h.rp,h.sp,hi,h.role,h.lane,h.extra,a,b]

theorem oneStep (sc : Scalars P) (u : Input F P) (h : Cursor x B T i p plus row)
    (low : 103≤T) (lo : 103≤p)
    (a : x.index (B+i)=g i) (b : x.index (T+i)=(r i).code) :
    let L := take i r g plus row
    ∃ y, Runs sc u body x y 16 ∧ Frame x y p (p+L.length) ∧
      Cursor y B T (i+1) (p+L.length) plus row ∧ Block y.index p L := by
  intro L
  let w := after sc x fetch
  have rd : Runs sc u (block fetch) x w 2 := straight sc u x _
  have start : w.index 14=p := h.target
  have atI : w.index 15=i := h.label
  obtain ⟨z,act',q⟩ := decideRun sc u (show 103≤w.index 14 by omega) atI (read sc h low a b)
  have rel (k : Nat) (e : k≠14) (lt : k≠p) (f : k≠19) (l : k≠20) : z.index k=x.index k := by
    rw [q.fixed k e (by intro;rw [start];exact lt)]
    simp [w,fetch,after,act,setI,put,f,l]
  let y := after sc z advance
  have mv : Runs sc u (block advance) z y 3 := straight sc u z _
  have later (k : Nat) (l : k≠12) (m : k≠13) (n : k≠15) : y.index k=z.index k := by
    simp [y,advance,after,act,setI,put,l,m,n]
  have ix (k : Nat) (out : k<10 ∨ 21<k)
      (off : k<p ∨ p+L.length≤k) : y.index k=x.index k := by
    rw [later _ (by omega) (by omega) (by omega),q.fixed _ (by omega) ?_]
    · simp [w,fetch,after,act,setI,put,show k≠19 by omega,show k≠20 by omega]
    intro yes
    have l : L.length=1 := by simp [L,take,yes]
    omega
  have c (k : Nat) (l : k<19) (e : k≠14) : z.index k=x.index k :=
    rel k e (by omega) (by omega) (by omega)
  have l : L.length=(accept plus row r g i).toNat := by
    unfold L take
    cases accept plus row r g i <;> rfl
  refine ⟨y,rd.seq (act'.seq mv),⟨ix,q.field,q.val,q.res⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · change z.index 12+1=_
    rw [c _ (by decide) (by decide),h.rp,Nat.add_assoc]
  · change z.index 13+1=_
    rw [c _ (by decide) (by decide),h.sp,Nat.add_assoc]
  · rw [later _ (by decide) (by decide) (by decide),q.target,start,l]
  · change z.index 15+1=_
    rw [c _ (by decide) (by decide),h.label]
  · exact (c 16 (by decide) (by decide)).trans h.role
  · exact (c 17 (by decide) (by decide)).trans h.lane
  · exact (c 18 (by decide) (by decide)).trans h.extra
  unfold L take
  split
  next yes =>
    refine ⟨?_,trivial⟩
    rw [later _ (by omega) (by omega) (by omega),←start,q.data yes]
  exact trivial

#print axioms oneStep
end PortClass
