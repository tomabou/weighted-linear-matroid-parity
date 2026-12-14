import RebuildGateBirth
import RebuildStart
/-! A local instruction computes its output chart, costs and names.
Evidence supplied per instruction is about old geometric/entrance data
and the ordering of operations, not about output feasibility, BT2,
partitions, event sizes, or preservation of waiting minors. -/
namespace RebuildMachine
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildLimbs RebuildChildren RebuildBorderShape
  RebuildGraft RebuildGraftDual RebuildRetire RebuildGateGeometry RebuildGateMove
  RebuildBirth RebuildDropDual RebuildBirthDual RebuildGateBirth RebuildHistory
  RebuildVirtual RebuildPartition RebuildSelect RebuildScan RebuildEvent

variable {F P : Type} [Field F] [IntModule P] [LE P]

structure Healthy (s : State F P) : Prop where
  valid : Feasible s.w s.cs s.M s.p
  coherent : Coherent s.w s.cs
  occupied : InhabitedKeys s.w
  guards : Guards s
  simple : NoLoop s.M

structure Active (s : State F P) (rs : List Nat) : Prop extends Healthy s where
  pending : ∀ H ∈ rs, H ∈ s.w.keys ∧ Full s H

variable {s : State F P} {rs : List Nat} {k i j : Nat}

theorem laminar (h : Healthy s) : Laminar s.w.S s.w.keys :=
  fun _ m _ n => h.coherent.lam _ (s.keys m) _ (s.keys n)

variable [LT P] [DecidableEq F] [DecidableEq P]

inductive Cmd (s : State F P) (rs : List Nat) where
  | graft (k r : Nat) (active : k ∈ s.w.keys)
      (outside : s.w.S k r = false)
      (edge : Touch s.M r (bud s.w k))
      (tie : sep s.w.S s.p.q s.cs r (bud s.w k) = s.p.a r + s.p.a (bud s.w k))
  | birth (k r g : Nat) (seed : Seed s k)
      (real : ∃ i ∈ ends s.w.G, s.w.S k i = true)
      (outside : s.w.S k r = false) (inside : s.w.S k g = true)
      (pivot : if s.w.S k (R s k) then s.M r g ≠ 0 else s.M g r ≠ 0)
      (tie : sep s.w.S s.p.q s.cs r g = s.p.a r + s.p.a g)
  | retire (k : Nat) (active : k ∈ s.w.keys) (zero : s.p.q k = 0)
  | pay (H : Nat) (a σ : Nat → Int) (current : H ∈ rs)
      (pos : 0 < s.p.q H) (bare : Bare s.w (children s.w H) a)
      (free : negative s H σ = none) (done : hit s H a σ = none)

def Cmd.remaining : Cmd s rs → List Nat
  | .retire k _ _ => rs.erase k
  | _ => rs

omit [LE P] in
theorem subset (c : Cmd s rs) : c.remaining ⊆ rs := by
  cases c with
  | retire => exact fun _ h => List.mem_of_mem_erase h
  | _ => exact fun _ h => h

variable [DecidableLE P]

def Cmd.perform (sc : Scalars P) : Cmd s rs → State F P
  | .graft k r _ _ _ _ => RebuildGraft.graft s k r
  | .birth _ r g seed _ _ _ _ _ => born seed r g
  | .retire k hk _ => retired s k hk
  | .pay H _ _ _ _ _ _ _ => advance sc s H (children s.w H)

def Cmd.op (sc : Scalars P) : Cmd s rs → Op P
  | .graft k r _ _ _ _ => .graft k r
  | .birth k _ _ _ _ _ _ _ _ => .add k
  | .retire k _ _ => .drop k
  | .pay H _ _ _ _ _ _ _ => .charge H (children s.w H) (delta sc s H (children s.w H))

def Cmd.Order (sc : Scalars P) (c : Cmd s rs) :=
  ∀ J ∈ c.remaining, protects s.w.S J (c.op sc)

variable [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem execute (sc : Scalars P) (h : Active s rs) (c : Cmd s rs) :
    Healthy (c.perform sc) ∧ Edit s (c.op sc) (c.perform sc) := by
  have l := laminar h.toHealthy
  cases c with
  | graft k r hk out edge tie =>
    obtain ⟨secure,simple⟩ := graftGuards l hk h.guards h.simple out edge
    exact ⟨⟨graftValid h.valid h.coherent hk out tie,h.coherent,h.occupied,secure,simple⟩,
      .graft r hk⟩
  | birth k r g seed real out ing _ tie =>
    obtain ⟨secure,simple⟩ := birthGuards seed h.valid.support h.coherent h.guards h.simple out ing
    exact ⟨⟨bornValid seed h.valid out ing tie,RebuildBirth.coherent seed r g h.coherent,
      RebuildBirth.nonempty seed r g h.occupied real,secure,simple⟩,
      .add (RebuildBirth.border seed r g)⟩
  | retire k hk zero =>
    have gate := guarded hk h.guards
    obtain ⟨secure,simple⟩ := dropGuards l hk h.guards h.simple
    obtain ⟨v,coh⟩ := retiredValid hk h.valid h.coherent gate zero
    exact ⟨⟨v,coh,RebuildRetire.nonempty hk h.occupied,secure,simple⟩,
      .drop (RebuildRetire.border hk h.valid h.coherent gate zero)⟩
  | pay H a σ current pos bare free done =>
    obtain ⟨m,f⟩ := h.pending H current
    have q := closed h.valid l h.occupied m bare free done
    obtain ⟨_,edit,v,_⟩ := tick sc h.valid pos q f
    exact ⟨⟨v,h.coherent,h.occupied,h.guards,h.simple⟩,edit⟩

theorem advanceOne (sc : Scalars P) (h : Active s rs) (c : Cmd s rs) (order : c.Order sc) :
    Active (c.perform sc) c.remaining ∧ Edit s (c.op sc) (c.perform sc) := by
  obtain ⟨healthy,edit⟩ := execute sc h c
  refine ⟨⟨healthy,?_⟩,edit⟩
  intro H hm
  obtain ⟨m,f⟩ := h.pending _ (subset c hm)
  have keep (v) (e : Waiting s H v) := step edit (order H hm) e
  obtain ⟨i,hi,inH⟩ := h.occupied H m
  obtain ⟨_,_,l⟩ := keep i (f _ hi inH)
  refine ⟨l.1.foot.parent,?_⟩
  intro j hj inside
  rw [(fixed edit).1] at inside
  rw [(fixed edit).2] at hj
  exact keep j (f _ hj inside)

theorem scanSound (sc : Scalars P) (h : Active s rs)
    (H : Nat) (m : H ∈ rs) (pos : 0 < s.p.q H)
    {a : Nat → Int} (b : Bare s.w (children s.w H) a) (σ : Nat → Int) :
    Sound s H a σ (scan sc s H a σ) :=
  sound sc h.valid (laminar h.toHealthy) h.occupied (h.pending H m).1
    pos (h.pending H m).2 b σ

#print axioms laminar
#print axioms subset
#print axioms execute
#print axioms advanceOne
#print axioms scanSound

end RebuildMachine
