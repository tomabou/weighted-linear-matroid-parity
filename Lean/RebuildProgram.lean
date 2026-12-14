import RebuildMachine
import RebuildFamily
/-! A program contains geometric/entrance commands, not intermediate
states. Any legal-order program preserves all pending witnesses and
BT2, including through an arbitrary number of computed local payments. -/
namespace RebuildProgram
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildChildren RebuildHistory RebuildFamily
  RebuildVirtual RebuildPartition RebuildSelect RebuildScan RebuildEvent RebuildMachine

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  [DecidableEq F] [DecidableEq P] [DecidableLE P]
  {s : State F P} {rs : List Nat} {sc : Scalars P}

inductive Program (sc : Scalars P) : State F P → List Nat → Type where
  | done (s : State F P) (rs : List Nat) : Program sc s rs
  | cons {s : State F P} {rs : List Nat} (c : Cmd s rs) (order : c.Order sc)
      (next : Program sc (c.perform sc) c.remaining) : Program sc s rs

def Program.finish : {s : State F P} → {rs : List Nat} → Program sc s rs → State F P
  | _,_,.done t _ => t
  | _,_,.cons _ _ rest => rest.finish

def Program.queue : {s : State F P} → {rs : List Nat} → Program sc s rs → List Nat
  | _,_,.done _ rs => rs
  | _,_,.cons _ _ rest => rest.queue

def Program.log : {s : State F P} → {rs : List Nat} → Program sc s rs → List (Op P)
  | _,_,.done _ _ => []
  | _,_,.cons c _ rest => c.op sc :: rest.log

theorem still (p : Program sc s rs) : p.queue ⊆ rs := by
  induction p with
  | done => exact fun _ m => m
  | cons c _ _ ih => exact fun _ m => subset c (ih m)

variable [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem checked (h : Active s rs) (p : Program sc s rs) :
    Active p.finish p.queue ∧ Run s p.log p.finish ∧
      ∀ H ∈ p.queue, ∀ e ∈ p.log, protects s.w.S H e := by
  induction p with
  | done => exact ⟨h,.nil _,by simp [Program.log]⟩
  | cons c order tail ih =>
    obtain ⟨a,e⟩ := advanceOne sc h c order
    obtain ⟨b,r,g⟩ := ih a
    refine ⟨b,.cons e r,?_⟩
    intro H m t ht
    rcases List.mem_cons.mp ht with rfl|u
    · exact order H (still tail m)
    rw [←(fixed e).1]
    exact g _ m _ u

theorem resumes (h : Active s rs) (p : Program sc s rs)
    (H : Nat) (hm : H ∈ p.queue) (pos : 0 < p.finish.p.q H)
    {a : Nat → Int} (bare : Bare p.finish.w (children p.finish.w H) a) (σ : Nat → Int) :
    Sound p.finish H a σ (scan sc p.finish H a σ) :=
  scanSound sc (checked h p).1 _ hm pos bare σ

theorem localWitnesses (h : Active s rs) (p : Program sc s rs)
    (initial : ∀ H ∈ rs, Known s H) (H : Nat) (hm : H ∈ p.queue)
    (v : Nat) (hv : v ∈ ends p.finish.w.G) (inside : p.finish.w.S H v = true) :
    ∃ X Y, Live p.finish H v X Y ∧
      RebuildMove.cost p.finish.w (localKeys p.finish.w p.finish.cs H) (X++Y) p.finish.p = 0 := by
  obtain ⟨b,r,_⟩ := checked h p
  obtain ⟨m,f⟩ := b.pending H hm
  obtain ⟨X,Y,l⟩ := f v hv inside
  have lam : Comparable p.finish H :=
    fun j hj => b.coherent.lam j hj H (p.finish.keys m)
  have active := known r (initial _ (still p hm))
  exact ⟨X,Y,l,(gapLocal l.1.foot p.finish.p.a lam active).trans l.1.gap⟩

#print axioms still
#print axioms checked
#print axioms resumes
#print axioms localWitnesses

end RebuildProgram
