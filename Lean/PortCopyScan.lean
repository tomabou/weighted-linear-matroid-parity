import PortCopyDecode
/-! A literal card-driven WHILE loop inserts every copy into the live
material roster, without altering the buffer or the armed replay deck. -/
namespace PortCopyRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched)
open PortTwin (Card cards)
open PortRoster (Roster Shows Encoded Layout bounds regions)
open PortRoster.Roles (Wide Notice Args Growth)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open TensorBlocks (Table)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {r : Roster} {R C : List Nat}


open PortRoster.Roles (charge invoke)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


def replay (r : Roster) : List (Gate Nat) → Roster
  | [] => r
  | p::ps => replay ((notice p).apply r) ps

def one (t : Table) := decode ;;ₚ PortRoster.Roles.cmd t
def scan (t : Table) := loop (.le 41 25) (one t)
def mark (t : Table) := block [.get 25 41] ;;ₚ scan t
def fee (N n : Nat) := n*(charge N+19)+2

structure In (t : Table) (u : Input F P) (r : Roster) (J : Nat) (ps : List (Gate Nat))
    (x : Ctrl F P) : Prop where
  layout : Layout t u x
  bits : Encoded t u r x
  deck : stream (physical u.n) x J ps
  start : extent t u+physical u.n≤J
  last : x.index 41=J+7*ps.length
  pos : x.index 25=J

theorem oneRun (sc : Scalars P) (h : In t u r J (p::ps) x) :
    ∃ y, Runs sc u (one t) x y (17+charge (physical u.n)) ∧ Wide t u x y ∧
      In t u ((notice p).apply r) (J+7) ps y := by
  have := bounds t u
  have lo:=h.start
  have hi:=h.last
  rw [List.length_cons] at hi
  obtain ⟨z,l,g,b,endAt⟩ := decodeRun sc u h.deck.1 h.pos (by omega)
  obtain ⟨y,k,s,data⟩ := invoke sc ((Wide.scratch g t u).layout h.layout)
    (scratch h.bits g) b ⟨h.deck.1.row,h.deck.1.col⟩
  have w:=(Wide.scratch g t u).trans (Wide.ofSafe s)
  have eq:=w.keep 41 (by decide) (.inl (by omega))
  refine ⟨y,l.seq k,w,w.layout h.layout,data,stream.keep h.deck.2 w (by omega),by omega,by omega,?_⟩
  exact (s.frame.arg (by decide) (by decide)).trans endAt

theorem scanRun (sc : Scalars P) (h : In t u r J ps x) :
    ∃ y,Runs sc u (scan t) x y (ps.length*(charge (physical u.n)+19)+1) ∧
      Wide t u x y ∧ Encoded t u (replay r ps) y ∧ y.index 25=y.index 41 := by
  induction ps generalizing x J r with
  | nil =>
    have eq : x.index 25=x.index 41 := h.pos.trans h.last.symm
    have e : test x (.le 41 25) := Nat.le_of_eq eq.symm
    exact ⟨x,(Runs.stop sc u e (one t)).mono (by simp),Wide.refl t u x,h.bits,eq⟩
  | cons p ps ih =>
    have e : ¬test x (.le 41 25) := by rw [test,h.pos,h.last,List.length_cons];omega
    obtain ⟨z,m,f,g⟩:=oneRun sc h
    obtain ⟨y,n,l,c,d⟩:=ih g
    exact ⟨y,(Runs.again e m n).mono (by rw [List.length_cons,Nat.succ_mul ps.length];omega),
      f.trans l,c,d⟩

theorem markRun (sc : Scalars P) (layout : Layout t u x) (bits : Encoded t u r x)
    (deck : stream (physical u.n) x J ps) (start : extent t u+physical u.n≤J)
    (last : x.index 41=J+7*ps.length) (sentinel : x.index (J+7*ps.length)=J) :
    ∃ y,Runs sc u (mark t) x y (fee (physical u.n) ps.length) ∧ Wide t u x y ∧
      Encoded t u (replay r ps) y := by
  let a:=setI x 25 (x.index (x.index 41))
  have g : Untouched x a 10 25:=⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have f:=Wide.scratch g t u
  have b : In t u r J ps a := ⟨f.layout layout,scratch bits g,deck.keep f start,start,last,by
    change x.index (x.index 41)=J;rw [last,sentinel]⟩
  obtain ⟨y,s,w,h,_⟩:=scanRun sc b
  have h₀ : Runs sc u (block [.get 25 41]) x a 1:=straight sc u x _
  exact ⟨y,(h₀.seq s).mono (by unfold fee;omega),f.trans w,h⟩

theorem price (hn : 0<n) (hd : 0<j) : fee (physical n) j≤1500*(j*physical n) := by
  have p:=Nat.le_mul_of_pos_left (physical n) hd
  have q:=Nat.mul_le_mul_left j (show charge (physical n)+19≤1498*physical n by
    unfold charge PortRoster.fee physical;omega)
  unfold fee
  rw [Nat.mul_left_comm j 1498] at q
  have many : 64≤physical n:=by unfold physical;omega
  omega

#print axioms markRun
#print axioms price
end PortCopyRoster
