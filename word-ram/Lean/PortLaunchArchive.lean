import PortLaunchDistinct

/-! A decoder using the **physical signed bank**, not the old
winning-line or pivot registers. Ordinary and launch pairs have
different high-index conventions; both are decoded by the same
inequality test. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice ParityGrowth SinglePortStart
  PortController PortPivot PortEvent PortChart
open ParityPriceDigits (count)
variable {F P : Type} {u : Input F P} {i j r : Nat}

def read (u : Input F P) (y : Ctrl F P) (i : Nat) : Lex P :=
  ⟨y.value (16+64*u.n+2*i),y.value (16+64*u.n+2*i+1)⟩

variable [IntModule P] [LE P]
def mass (u : Input F P) (y : Ctrl F P) (j : Nat) :=
  (read u y (2*j)).aux + (read u y (2*j+1)).aux

def occupied [DecidableEq P] (u : Input F P) (sc : Scalars P) (y : Ctrl F P) (j : Nat) :=
  decide (mass u y j ≠ tag sc j)

variable [DecidableLE P] [Field F] [DecidableEq F] {D : Job F P} {y : Ctrl F P}

theorem readExact (s : Signed D y) (h : i < span D.u) :
    read D.u y i = (current D).h i := (s i (Nat.lt_of_lt_of_le h D.dim)).trans (ite_eq_left h)

theorem massExact (s : Signed D y) (h : j < grand D.u) :
    mass D.u y j = ((current D).h (2*j)).aux + ((current D).h (2*j+1)).aux := by
  have e := totalColumns D.u D.even
  rw [mass,readExact s (by omega),readExact s (by omega)]

theorem paired (D : Job F P) (h : j < grand D.u) :
    (atPrice D.u D.x (stamp D) (2*j)).aux +
      (atPrice D.u D.x (stamp D) (2*j+1)).aux = tag D.sc j := by
  have hit : pair j ∈ ordinary D.u ++ units D.u := by
    by_cases k : j < count D.u
    · exact List.mem_append_left _ ((ParityPriceDigits.listed D.u).symm ▸
        List.mem_map.mpr ⟨j,List.mem_range.mpr k,rfl⟩ :
          pair j ∈ ParityCollision.lines D.u)
    exact List.mem_append_right _ (memberLaunch D.u D.even k h)
  have eq := congrArg Lex.aux (conserved D.even D.stamped (stamp D) _ hit)
  change _ = tag D.sc (2*j/2) at eq
  rw [show 2*j/2=j by omega] at eq
  exact eq

theorem high (D : Job F P) (h : j < grand D.u) (m : count D.u ≤ j) :
    2*j+1 ∉ B D ∧
    (2*j ∈ B D ↔ j-count D.u ≠ D.d.mate ∧ j-count D.u ≠ D.d.top) := by
  unfold grand at h
  have e := launch_member D.even D.offer (i:=j-count D.u) (by omega)
  have q := launchIndex D.u D.even (j-count D.u)
  have t := launchIndex D.u D.even D.d.top
  have b := launchIndex D.u D.even D.d.mate
  rw [show root D.u (j-count D.u)=2*j by omega] at e
  exact ⟨e.2,e.1.trans (by omega)⟩

theorem absent (s : Signed D y) (h : j < grand D.u) (out : 2*j ∉ B D) :
    mass D.u y j = tag D.sc j := by
  have no : 2*j+1 ∉ B D := by
    by_cases small : j<count D.u
    · obtain ⟨a,b⟩ := ordinary_member D.even D.offer small
      exact fun z => out (a.mpr (b.mp z))
    exact (high D h (Nat.le_of_not_gt small)).1
  rw [massExact s h]
  change (resumeH D.u D.sc D.x D.d _).aux + (resumeH D.u D.sc D.x D.d _).aux = _
  unfold B at no out
  rw [resumeH,ite_eq_right out,resumeH,ite_eq_right no]
  exact paired D h

theorem ordinarySum (s : Signed D y) (m : j < count D.u) (inB : 2*j ∈ B D) :
    mass D.u y j = -tag D.sc j := by
  have h : j < grand D.u := Nat.lt_of_lt_of_le m (Nat.le_add_right ..)
  have mem := (ordinary_member D.even D.offer m).2.mpr ((ordinary_member D.even D.offer m).1.mp inB)
  rw [massExact s h]
  change (resumeH D.u D.sc D.x D.d _).aux + (resumeH D.u D.sc D.x D.d _).aux = _
  unfold B at inB
  rw [resumeH,ite_eq_left inB,resumeH,ite_eq_left mem]
  change -(atPrice D.u D.x (stamp D) (2*j)).aux +
    -(atPrice D.u D.x (stamp D) (2*j+1)).aux = _
  rw [←paired D h]
  grind

theorem launchSum (s : Signed D y) (h : j < grand D.u) (m : count D.u ≤ j)
    (inB : 2*j ∈ B D) :
    mass D.u y j = -(stamp D).aux + -(stamp D).aux := by
  have no := (high D h m).1
  rw [massExact s h]
  change (resumeH D.u D.sc D.x D.d _).aux + (resumeH D.u D.sc D.x D.d _).aux = _
  unfold B at inB no
  rw [resumeH,ite_eq_left inB,resumeH,ite_eq_right no]
  change -(atPrice D.u D.x (stamp D) (2*j)).aux +
    (atPrice D.u D.x (stamp D) (2*j+1)).aux = _
  have a : atPrice D.u D.x (stamp D) (2*j) = pairPrice D.x j + stamp D := by
    rw [atPrice]
    simp only [show 2*j/2=j by omega,ite_eq_right (Nat.not_lt.mpr m),
      ite_eq_left (show 2*j%2=0 by omega)]
  have b : atPrice D.u D.x (stamp D) (2*j+1) = pairPrice D.x j - stamp D := by
    rw [atPrice]
    simp only [show (2*j+1)/2=j by omega,ite_eq_right (Nat.not_lt.mpr m),
      ite_eq_right (show ¬(2*j+1)%2=0 by omega)]
  rw [a,b]
  change -((pairPrice D.x j).aux + (stamp D).aux) + ((pairPrice D.x j).aux - (stamp D).aux) = _
  grind

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem decode [DecidableEq P] (s : Signed D y) (h : j < grand D.u) :
    occupied D.u D.sc y j = true ↔ 2*j ∈ B D := by
  rw [occupied,decide_eq_true_eq]
  refine ⟨fun e => Classical.byContradiction (fun n => e (absent s h n)),?_⟩
  intro inB
  by_cases m : j < count D.u
  · rw [ordinarySum s m inB]
    have pos := ParityPriceDigits.monotone D.sc 0 (32^j) (by
      exact Int.pow_pos (by decide))
    rw [IntModule.zero_zsmul] at pos
    unfold tag
    grind
  rw [launchSum s h (Nat.le_of_not_gt m) inB]
  exact distinct D h (Nat.le_of_not_gt m)

#print axioms readExact
#print axioms massExact
#print axioms paired
#print axioms high
#print axioms absent
#print axioms ordinarySum
#print axioms launchSum
#print axioms decode

end PortLaunch
