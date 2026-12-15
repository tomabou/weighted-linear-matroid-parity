import RebuildSelect
import RebuildHistory
/-! The computed event forces a real change to the local task. Either
the current parent can be retired (its price vanishes), or a previously
slack positive/positive inter-unit entry becomes tight, so this layer
cannot be the next closed layer. -/
namespace RebuildEvent
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildLimbs RebuildVirtual RebuildSlack RebuildForced
  RebuildPartition RebuildSelect RebuildHistory

variable {w : World} {H i j : Nat} {ks : List Nat}

theorem exactSplit (diff : ¬ sameChild w ks i j) :
    pop (RebuildSlack.splitAt w i j) ks = pop (belongs w i) ks + pop (belongs w j) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have tail : ¬ sameChild w ks i j := by
      rintro ⟨k,h,m,n⟩
      exact diff ⟨k,List.mem_cons_of_mem _ h,m,n⟩
    have off : w.S k i = true → w.S k j = true → False :=
      fun m n => diff ⟨k,List.mem_cons_self,m,n⟩
    rw [pop,pop,pop,ih tail]
    cases x : w.S k i <;> cases y : w.S k j <;>
      simp [RebuildSlack.splitAt,belongs,x,y] at off ⊢ <;> omega

theorem positiveCounts (l : Layer w H ks) (hi : i ∈ w.panel) (p : positive w H ks i) :
    w.S H i = true ∧ pop (isBud w i) ks = 0 ∧
    pop (belongs w i) ks + (isTip w H i).toNat = 1 := by
  have eq := l.partition i hi
  unfold positive at p
  cases h : w.S H i
  · rw [h,Bool.toNat_false] at eq
    omega
  rw [h,Bool.toNat_true] at eq
  exact ⟨rfl,by omega,by omega⟩

theorem criticalRate (l : Layer w H ks) (hi : i ∈ w.panel) (hj : j ∈ w.panel)
    (crit : critical w H ks i j) : loss w H ks i j = 2 ∧ gain w H ks i j = 0 := by
  obtain ⟨x,bx,tx⟩ := positiveCounts l hi crit.1
  obtain ⟨y,by',ty⟩ := positiveCounts l hj crit.2.1
  rw [loss,gain,exactSplit crit.2.2,bx,by']
  have z : RebuildSlack.splitAt w i j H = false := by simp [RebuildSlack.splitAt,x,y]
  rw [z,Bool.toNat_false]
  omega

variable {F P : Type} [Field F] [IntModule P]
variable {s : State F P} {σ a : Nat → Int}

omit [Field F] in
theorem nowTight (l : Layer s.w H ks) (hi : i ∈ s.w.panel) (hj : j ∈ s.w.panel)
    (crit : critical s.w H ks i j) {δ : P} (meet : δ+δ = slack s.w s.cs s.p i j) :
    let b := paid s H ks δ
    sep b.w.S b.p.q b.cs i j = b.p.a i + b.p.a j := by
  have e := change s.p δ i j l s.nd s.keys
  obtain ⟨two,z⟩ := criticalRate l hi hj crit
  rw [two,z,copies,copies,copies,copies] at e
  unfold slack at e meet
  change sep s.w.S (move s.w H ks δ s.p).q s.cs i j =
    (move s.w H ks δ s.p).a i + (move s.w H ks δ s.p).a j
  grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def Event (s : State F P) (H : Nat) (ks : List Nat) (e : Option Entry) :=
  match e with
  | none => s.p.q H = 0
  | some (i,j) => 0 < s.p.q H ∧ s.M i j ≠ 0 ∧ critical s.w H ks i j ∧
    sep s.w.S s.p.q s.cs i j = s.p.a i + s.p.a j

theorem cannotRepeat (valid : Feasible s.w s.cs s.M s.p) (f : Full s H)
    (e : Entry) (fire : Event s H ks (some e)) :
    ¬ ∃ a σ, Closed s H ks a σ := by
  rintro ⟨a,σ,c⟩
  obtain ⟨pos,nz,crit,tight⟩ := fire
  have h := (layerAndStrict valid pos c f).2 _ _ nz crit
  unfold slack at h
  grind

variable [DecidableLE P] [DecidableEq F]

theorem tick (sc : Scalars P) (valid : Feasible s.w s.cs s.M s.p) (pos : 0 < s.p.q H)
    (c : Closed s H ks a σ) (f : Full s H) :
    let δ := delta sc s H ks
    let b := advance sc s H ks
    0 < δ ∧ Edit s (.charge H ks δ) b ∧ Feasible b.w b.cs b.M b.p ∧
      (∀ i ∈ ends s.w.G, b.p.a i = s.p.a i) ∧ Full b H ∧
      Event b H ks (winner sc s H ks) ∧
      (∀ J, Pending s.w H J → Full s J → Full b J) ∧
      (∀ e, winner sc s H ks = some e → ¬∃ a' σ', Closed b H ks a' σ') := by
  dsimp only
  obtain ⟨positive,safe,hit⟩ := RebuildSelect.safe sc valid pos c f
  let b := advance sc s H ks
  have fv : Feasible b.w b.cs b.M b.p := RebuildPrices.next valid safe
  have keep : ∀ J, Pending s.w H J → Full s J → Full b J := by
    intro J pending m i hi inside
    obtain ⟨X,Y,wit⟩ := m _ hi inside
    exact ⟨X,Y,moveLive wit safe.layer pending _⟩
  have full' := keep H (.inl (fun _ t => t)) f
  have parent : b.p.q H = s.p.q H - delta sc s H ks := by
    change (move s.w H ks (delta sc s H ks) s.p).q H = _
    rw [newCut _ safe.layer,ite_eq_left rfl]
  have event : Event b H ks (winner sc s H ks) := by
    cases dec : winner sc s H ks with
    | none =>
      change b.p.q H = 0
      rw [parent,delta,dec,time]; grind
    | some e =>
      obtain ⟨nz,crit,strict,meet⟩ := hit _ dec
      obtain ⟨hi,hj⟩ := valid.support _ _ nz
      refine ⟨?_,nz,crit,nowTight safe.layer hi hj crit meet⟩
      change 0 < b.p.q H
      rw [parent]; grind
  refine ⟨positive,.charge safe.layer _,fv,fun _ hi => realUnchanged _ safe.layer _ hi,
    full',event,keep,?_⟩
  intro e he
  rw [he] at event
  exact cannotRepeat fv full' e event

#print axioms exactSplit
#print axioms positiveCounts
#print axioms criticalRate
#print axioms nowTight
#print axioms cannotRepeat
#print axioms tick

end RebuildEvent
