import WordFieldBootWinner
/-! The form used by the physical first-event selector: a relocatable
tail and a single explicit startup tariff, including both jumps. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}


namespace Gauss
open StencilCode
open PortChart (Job)
open StencilPort (header)
open StencilStartup (directory)
open RollCode (setI setF)
variable {D : Job F P} {T : TensorBlocks.Table} {X Y Z : Tape F} {A B N i j m ret : Nat}

open PortController (grand)
open ParityPriceDigits (count)
open PortPivot (trail lead)

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {prog : PortChart.Cmd}
open Native.Pane (Directory address)
open PortPivot (phase2)
open StencilRelink (Buffer)

variable {front back : List Code}

open WordRelative.Source (boot seed Good)
open RollKernel (Recipe)
open PortBill (physical)
variable {L : Layout F P b f} {s : Machine b f} {t tax p : Nat}
  {a : Recipe .rect (2*k) (4*k+1)}

def suffix (T : TensorBlocks.Table) (pc ret : Nat) (back : List Code) :=
  core T pc ++ .ordinary (.jump (bridge T pc))::(place (loaded T) (bridge T pc) ret++back)

theorem tail (T : TensorBlocks.Table) (front back : List Code) (ret : Nat) :
    front++suffix T front.length ret back=program T front ret back := by
  simp only [program,linkCore,suffix,List.append_assoc]

def budget (u : Input F P) := 2915*(u.m*physical u.n*physical u.n)
def prior (u : Input F P) := 1743*u.m*u.n+32*u.g+16*(u.m/2)+36

theorem tariff (legal : u.Legal) : prior u+charge u ≤budget u := by
  have pos := legal.1
  have le:=legal.2.1
  have lt:= Nat.lt_of_lt_of_le pos le
  have grow : u.m*u.n≤u.m*u.n*u.n:=Nat.le_mul_of_pos_right _ lt
  have rows : u.m≤u.m*u.n:=Nat.le_mul_of_pos_right _ lt
  have cols : u.n≤u.m*u.n:=Nat.le_mul_of_pos_left _ pos
  have g:u.g≤u.n:=by unfold Input.n;omega
  have eq : u.m*(64*u.n)*(64*u.n)=4096*(u.m*u.n*u.n):=by
    rw [show (4096:Nat)=64*64 by rfl];ac_rfl
  apply Nat.le_trans (Nat.add_le_add_left (charge_le u pos le) (prior u))
  unfold prior budget physical
  rw [eq,Nat.mul_assoc 1743];omega

def ceiling (T : TensorBlocks.Table) (front back : List Code) (ret : Nat) (n : Nat) :=
  max n (max (static (erase (program T front ret back))) (max (bridge T front.length) ret))

theorem accommodates (d : Bounded z n) (size : u.n≤n) :
    RoomFor T front back ret u z (ceiling T front back ret n) := by
  unfold RoomFor ceiling
  exact ⟨⟨Nat.le_trans d.1 (Nat.le_max_left _ _), fun i=> Nat.le_trans (d.2 i) (Nat.le_max_left _ _)⟩,
    by omega,by omega,by omega,by omega⟩

theorem handoff (_big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (h : Result T u z b n (seed ok).x.line Y)
    (mark : L.mark (seed ok).x s id (PortController.span u) (Base u z))
    (empty : L.pending (seed ok).x s=0)
    (chargeHost : p+L.host (seed ok).x s≤t) :
    (L.packed u).view u.n (seed ok).x s ∧
      p + (L.credit a u.n (seed ok).x s + clockBank a u tax (seed ok).x)
        ≤ t + clockBoundary a u tax := by
  have g:=(seed ok).ok
  obtain ⟨E,tr⟩ := (seed ok).metric
  have seen : Seen L u.n (seed ok).x s id (PortController.span u) (Base u z) :=
    ⟨mark,h.2.2.2,empty,FiveBound.width_pos (Nat.lt_of_lt_of_le legal.1 legal.2.1)⟩
  have size:=PortController.totalColumns u even
  have room:WordOrbit.Address.Room u E (PortController.span u):=by
    unfold WordOrbit.Address.Room;omega
  refine ⟨⟨_,_,_,seen.pack tr room⟩,?_⟩
  have bank:=clockCovered (a:=a) (tax:=tax) g tr
  rw [Layout.credit,empty,Nat.zero_mul]
  omega

#print axioms tariff
#print axioms handoff
end Gauss
end WordRAM.FieldCPU
