import PortClassStep
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Four-way extraction uses four linear scans and a single contiguous
output cursor. A pass preserves earlier slices, all role and slot words
and every caller cell outside its own output interval. -/
namespace PortClass
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster Slot)
open PeelArray (Block)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P}
    {M B Q T i j k A p q l d : Nat} {r : Roster} {g : Nat→Nat}
    {plus row : Bool} {L : List Nat}

def init (row : Bool) : List Atom :=
  [.mov 12 36,.mov 13 37,.lit 15 0,.lit 17 (lane row),.lit 18 (lane row+2)]
def pass (row : Bool) := block (init row) ;;ₚ loop (.le 35 15) body

structure State (x y : Ctrl F P) (M B T Q A : Nat) (r : Roster) (g : Nat→Nat)
    (plus row : Bool) (i : Nat) : Prop where
  frame : Frame x y A (A+(group i r g plus row).length)
  pos : Cursor y B T i (A+(group i r g plus row).length) plus row
  image : Image y M B T r g
  data : Block y.index A (group i r g plus row)

theorem Image.copy (h : Image x M B T r g) (lay : Layout M B T Q)
    (keep : ∀ i, 35≤i → i<Q ∨ Q+4*M≤i → y.index i=x.index i) :
    Image y M B T r g := by
  obtain ⟨a,b,c,d⟩ := lay
  exact ⟨(keep _ (by decide) (by omega)).trans h.width,
    (keep _ (by decide) (by omega)).trans h.rolePtr,(keep _ (by decide) (by omega)).trans h.sidePtr,
    fun i m=>(keep _ (by omega) (by omega)).trans (h.roles i m),
    fun i m=>(keep _ (by omega) (by omega)).trans (h.sides i m)⟩

theorem Frame.image (f : Frame x y p q) (lay : Layout M B T Q) (l : Q≤p) (h : q≤Q+4*M)
    (old : Image x M B T r g) : Image y M B T r g :=
  old.copy lay (fun i a b=>f.keep i (by omega) (by omega))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}


omit [DecidableEq F] [DecidableLE P] in
theorem begin (sc : Scalars P) (row : Bool) (h : Image x M B T r g)
    (lay : Layout M B T Q) (l : Q≤A) (hi : A+M≤Q+4*M)
    (dest : x.index 14=A) (k : x.index 16=role plus) :
    State x (after sc x (init row)) M B T Q A r g plus row 0 := by
  let y := after sc x (init row)
  have frame : Frame x y A A := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i a _
    simp [y,init,after,act,setI,put,show i≠12 by omega,show i≠13 by omega,
      show i≠15 by omega,show i≠17 by omega,show i≠18 by omega]
  exact ⟨frame,⟨h.rolePtr,h.sidePtr,dest,rfl,k,rfl,rfl⟩,
    frame.image lay l (by omega) h,trivial⟩

theorem extend (sc : Scalars P) (u : Input F P)
    (st : State x y M B T Q A r g plus row i)
    (lay : Layout M B T Q) (l : Q≤A) (hi : A+M≤Q+4*M) (lt : i<M) :
    ¬test y (.le 35 15) ∧ ∃ z, Runs sc u body y z 16 ∧
      State x z M B T Q A r g plus row (i+1) := by
  have lo := lay.lo
  have endT := lay.sides
  let L := group i r g plus row
  let K := take i r g plus row
  have eq : group (i+1) r g plus row=L++K := succ i r g plus row
  have len := bound (i+1) r g plus row
  rw [eq,List.length_append] at len
  obtain ⟨z,m,a,b,q⟩ := oneStep sc u st.pos (by omega) (by omega)
    (st.image.roles i lt) (st.image.sides i lt)
  have edge : Frame x z A (A+L.length+K.length) :=
    st.frame.join a (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have prior : Block z.index A L :=
    st.data.copy (fun i a' b'=>a.keep _ (by omega) (.inl b'))
  refine ⟨by rw [test,st.image.width,st.pos.label];omega,z,m,?_,?_,?_,?_⟩
  · rw [eq,List.length_append,←Nat.add_assoc];exact edge
  · rw [eq,List.length_append,←Nat.add_assoc];exact b
  · exact a.image lay (by omega) (by change A+L.length+K.length≤_;omega) st.image
  rw [eq]
  exact prior.join q

structure Partition (x y : Ctrl F P) (M B T A : Nat) (r : Roster) (g : Nat→Nat)
    (plus row : Bool) : Prop where
  frame : Frame x y A (A+(group M r g plus row).length)
  image : Image y M B T r g
  data : Block y.index A (group M r g plus row)
  target : y.index 14=A+(group M r g plus row).length
  tag : y.index 16=role plus

theorem passRun (sc : Scalars P) (u : Input F P) (row : Bool)
    (h : Image x M B T r g) (lay : Layout M B T Q)
    (l : Q≤A) (hi : A+M≤Q+4*M) (dest : x.index 14=A) (k : x.index 16=role plus) :
    ∃ y, Runs sc u (pass row) x y (18*M+6) ∧ Partition x y M B T A r g plus row := by
  obtain ⟨y,f,g⟩ := iterate (sc:=sc) (u:=u) (n:=M) (d:=.le 35 15) (body:=body) (k:=16)
    (fun i y=>State x y M B T Q A r g plus row i)
    (begin sc row h lay l hi dest k)
    (fun i e y st=>extend sc u st lay l hi e)
    (by intro y st;rw [test,st.pos.label,st.image.width];exact Nat.le_refl _)
  have initRun : Runs sc u (block (init row)) x (after sc x (init row)) 5 := straight sc u x _
  exact ⟨y,(initRun.seq f).mono (by omega),g.frame,g.image,g.data,g.pos.target,g.pos.role⟩

#print axioms passRun
end PortClass
