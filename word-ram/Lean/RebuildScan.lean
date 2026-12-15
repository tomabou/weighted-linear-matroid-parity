import RebuildChildren
import RebuildEvent
/-! Exact reference readout of the local boundary. The branch tested
by a scan is computed on current prices, signs and matrix entries.
There is no caller-supplied closed predicate or hand-picked event. -/
namespace RebuildScan
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildLimbs RebuildVirtual RebuildSlack RebuildForced
  RebuildPartition RebuildSelect RebuildHistory RebuildEvent RebuildChildren

variable {P F : Type} [IntModule P] [LE P] [Field F] [DecidableEq F] [DecidableEq P]

inductive Action (F P : Type) where
  | drop (k : Nat)
  | encounter (i j : Nat)
  | pay (δ : P) (e : Option Entry) (b : State F P)

def pool (w : World) : List Entry :=
  w.panel.flatMap fun i => w.panel.map (fun j => (i,j))

def offending (s : State F P) (H : Nat) (a σ : Nat → Int) (e : Entry) :=
  let ks := children s.w H
  let i := e.1
  let j := e.2
  decide (s.M i j ≠ 0) && s.w.S H i && s.w.S H j &&
    decide (sep s.w.S s.p.q s.cs i j = s.p.a i + s.p.a j) &&
    !(ks.any (fun k => s.w.S k i && s.w.S k j)) &&
    decide (0 < role s.w H ks a σ i + role s.w H ks a σ j)

def hit (s : State F P) (H : Nat) (a σ : Nat → Int) :=
  (pool s.w).find? (offending s H a σ)

def negative (s : State F P) (H : Nat) (σ : Nat → Int) :=
  (children s.w H).find? (fun k => decide (s.p.q k = 0 ∧ σ k < 0))

def Conflict (s : State F P) (H : Nat) (a σ : Nat → Int) (i j : Nat) :=
  let ks := children s.w H
  s.M i j ≠ 0 ∧ s.w.S H i = true ∧ s.w.S H j = true ∧
    sep s.w.S s.p.q s.cs i j = s.p.a i + s.p.a j ∧ ¬sameChild s.w ks i j ∧
    0 < role s.w H ks a σ i + role s.w H ks a σ j

variable {s : State F P} {H i j k : Nat} {a σ : Nat → Int}

omit [LE P] in
theorem offense :
    offending s H a σ (i,j) = true ↔ Conflict s H a σ i j := by
  simp only [offending,Conflict,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    List.any_eq_false,sameChild]
  constructor
  · rintro ⟨⟨⟨⟨⟨nz,x⟩,y⟩,eq⟩,off⟩,pos⟩
    exact ⟨nz,x,y,eq,fun ⟨k,h,t⟩ => off k h t,pos⟩
  rintro ⟨nz,x,y,eq,off,pos⟩
  exact ⟨⟨⟨⟨⟨nz,x⟩,y⟩,eq⟩,fun k h t => off ⟨k,h,t⟩⟩,pos⟩

omit [LE P] in
theorem conflict (h : hit s H a σ = some (i,j)) : Conflict s H a σ i j :=
  offense.mp (List.find?_some h)

theorem closed (valid : Feasible s.w s.cs s.M s.p)
    (lam : Laminar s.w.S s.w.keys) (live : InhabitedKeys s.w) (hh : H ∈ s.w.keys)
    (b : Bare s.w (children s.w H) a)
    (quiet : negative s H σ = none) (none : hit s H a σ = Option.none) :
    Closed s H (children s.w H) a σ := by
  refine ⟨limbs lam hh live,b,?_,?_⟩
  · intro k hk z
    have h := List.find?_eq_none.mp quiet _ hk
    simp [z] at h
    omega
  intro i j nz x y eq off
  obtain ⟨hi,hj⟩ := valid.support _ _ nz
  have m : (i,j) ∈ pool s.w :=
    List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
  have h := List.find?_eq_none.mp none _ m
  have n : ¬ 0 < role s.w H (children s.w H) a σ i + role s.w H (children s.w H) a σ j :=
    fun p => h (offense.mpr ⟨nz,x,y,eq,off,p⟩)
  omega

variable [DecidableLE P]

def scan (sc : Scalars P) (s : State F P) (H : Nat) (a σ : Nat → Int) : Action F P :=
  let ks := children s.w H
  match negative s H σ with
  | some k => .drop k
  | none => match hit s H a σ with
    | some e => .encounter e.1 e.2
    | none => .pay (delta sc s H ks) (winner sc s H ks) (advance sc s H ks)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def Sound (s : State F P) (H : Nat) (a σ : Nat → Int) : Action F P → Prop
  | .drop k => k ∈ children s.w H ∧ s.p.q k = 0 ∧ σ k < 0
  | .encounter i j => Conflict s H a σ i j
  | .pay δ e b =>
    let ks := children s.w H
    0 < δ ∧ Edit s (.charge H ks δ) b ∧ Feasible b.w b.cs b.M b.p ∧
      (∀ i ∈ ends s.w.G, b.p.a i = s.p.a i) ∧ Full b H ∧
      Event b H ks e ∧ (∀ J, Pending s.w H J → Full s J → Full b J) ∧
      (∀ entry, e = some entry → ¬∃ a' σ', Closed b H ks a' σ')

theorem sound (sc : Scalars P) (valid : Feasible s.w s.cs s.M s.p)
    (lam : Laminar s.w.S s.w.keys) (live : InhabitedKeys s.w) (hh : H ∈ s.w.keys)
    (pos : 0 < s.p.q H) (f : Full s H)
    (b : Bare s.w (children s.w H) a) (σ : Nat → Int) :
    Sound s H a σ (scan sc s H a σ) := by
  unfold scan
  cases n : negative s H σ with
  | some k =>
    have h := List.find?_some n
    exact ⟨List.mem_of_find?_eq_some n,of_decide_eq_true h⟩
  | none =>
    cases e : hit s H a σ with
    | some p => exact conflict e
    | none => exact tick sc valid pos (closed valid lam live hh b n e) f

#print axioms offense
#print axioms conflict
#print axioms closed
#print axioms sound

end RebuildScan
