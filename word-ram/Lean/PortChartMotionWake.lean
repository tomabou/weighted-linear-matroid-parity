import PortChartMotionRoot

/-! Dormant units can be entered through any listed port. For an uncontracted pair the two live endpoints are exactly its stem and unique port. For a contracted unit the claimed opposite roles are needed only at exposed sites. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable (Roster)
variable {pool : Nat → Roster} {e : Nat × Nat}

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Network.realAxes (h : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u))) (m : e∈graph u) :
    e.1∈a.shelf.axes ∧ e.2∈a.shelf.axes ∧ e.1≠e.2 := by
  obtain ⟨x,y⟩ := bothEnds m
  refine ⟨Desk.realAxis (g.part.mem_iff.mp x),Desk.realAxis (g.part.mem_iff.mp y),?_⟩
  have q := (List.nodup_append.mp (g.distinct h.layout)).1
  obtain ⟨p,s⟩ := e
  obtain ⟨before,after,eq⟩ := List.append_of_mem m
  rw [eq,ends_append,ends] at q
  exact fun e=>(List.nodup_cons.mp (List.nodup_append.mp q).2.1).1
    (List.mem_cons.mpr (.inl e))

omit [Field F] [DecidableEq F] [DecidableLE P] in
theorem awakeRole {p : Roster} {x y : Nat} (rest : a.Resting sc p (a.s.g.block j))
    (e : a.s.g.block x=a.s.g.block j) (f : a.s.g.block y=a.s.g.block j)
    (left : x=p.stem) (right : y∈p.ports) (i : Nat) :
    (a.s.wake p i j).g.role y=reverseRole ((a.s.wake p i j).g.role x) := by
  subst x
  have diff : y≠p.stem := fun h=>rest.apart (h ▸ right)
  simp only [Book.wake,ite_eq_left e,ite_eq_left f]
  by_cases h : j=p.stem <;>
    simp only [Roster.send,h,rest.apart,right,diff,↓reduceIte,reverseRole]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem reverseTwice (r : Role) : reverseRole (reverseRole r)=r := by cases r <;> rfl

omit [Field F] [DecidableEq F] [DecidableLE P] in
theorem Ports.woke (z : Ports a mark w) (h : Network u a mark w)
    (r : a.Sleeping sc mark pool) (m : j∈a.shelf.axes) (idle : a.s.g.role j=.idle) (i : Nat) :
    Ports (a.wake (pool j) i j) mark w := by
  refine ⟨z.cover,z.top,?_⟩
  intro k d key l ml kl ne seen
  change a.s.g.block l=k at kl
  have kd := (h.marks _ _ key).2.1
  by_cases eq : k=a.s.g.block j
  · have rest := r j m idle
    have pk := rest.2.2
    rw [←eq,key] at pk
    have stem : d=(pool j).stem := pk.2
    have on := Desk.Discovery.inside (x:=i) (p:=pool j) (kl.trans eq)
    have site := on.2.1.mp (seen.resolve_right on.2.2)
    exact awakeRole rest.1 (kd.trans eq) (kl.trans eq) stem
      (site.resolve_left (fun e=>ne (e.trans stem.symm))) i
  have off := Desk.Discovery.off (x:=i) (p:=pool j) (fun e=>eq (kl.symm.trans e))
  have out := Desk.Discovery.off (x:=i) (p:=pool j) (fun e=>eq (kd.symm.trans e))
  change (a.s.wake (pool j) i j).candidate l=true ∨
    (a.s.wake (pool j) i j).g.role l=.idle at seen
  rw [off.1,off.2.1] at seen
  exact off.1.trans ((z.sweep k d key l ml kl ne seen).trans (congrArg _ out.1.symm))

omit [Field F] [DecidableEq F] [DecidableLE P] in
theorem Forward.woke (z : Forward a mark) (h : Network u a mark w) (r : a.Sleeping sc mark pool) (q : a.Quiet pool)
    (m : j∈a.shelf.axes) (idle : a.s.g.role j=.idle) (i : Nat) :
    Forward (a.wake (pool j) i j) mark := by
  intro k d key
  have yes := z _ _ key
  by_cases eq : a.s.g.block d=a.s.g.block j
  · have outside : k=a.s.g.block j := by
      exact (h.marks _ _ key).2.1.symm.trans eq
    have pk := (r j m idle).2.2
    rw [←outside,key] at pk
    have stem : d=(pool j).stem := pk.2
    exact False.elim (by have := q j m idle d (.inl stem);grind)
  exact (Desk.Discovery.off eq).1.trans yes

namespace Plain
variable (z : Plain u a mark) (h : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (r : a.Sleeping sc mark pool) (m : j∈a.shelf.axes) (idle : a.s.g.role j=.idle)

include z h g r m idle in
omit [DecidableLE P] in
theorem wakePair (he : e∈graph u) (on : a.s.g.block e.1=a.s.g.block j)
    (bare : mark (a.s.g.block e.1)=none) (i : Nat) :
    (a.s.wake (pool j) i j).g.role e.1=reverseRole ((a.s.wake (pool j) i j).g.role e.2) := by
  have rest := (r j m idle).1
  obtain ⟨x,mx⟩ := rest.active
  have notStem : x≠(pool j).stem := fun eq=>rest.apart (eq ▸ mx)
  have sx := rest.live _ (.inr mx)
  have ss := rest.live _ (.inl rfl)
  obtain ⟨pair,_,two⟩ := z.tiny j m (on ▸ bare)
  obtain ⟨a₁,a₂,ne⟩ := h.realAxes g he
  have atRight := (h.whole e he).symm.trans on
  have aa := (two _ a₁).mp on
  have bb := (two _ a₂).mp atRight
  have cc := (two _ sx.1).mp sx.2
  have dd := (two _ ss.1).mp ss.2
  have swap : (e.1=x ∧ e.2=(pool j).stem) ∨ (e.2=x ∧ e.1=(pool j).stem) := by grind
  rcases swap with ⟨h₁,h₂⟩|⟨h₂,h₁⟩
  · exact awakeRole rest atRight on h₂ (h₁.symm ▸ mx) i
  rw [awakeRole rest on atRight h₁ (h₂.symm ▸ mx) i,reverseTwice]

include z h g r m idle in
omit [DecidableLE P] in
theorem woke (v : a.LiveState sc) (i : Nat) : Plain u (a.wake (pool j) i j) mark := by
  refine ⟨?_,z.tiny,?_⟩
  · intro x plus pred
    change (a.s.wake (pool j) i j).prev (a.s.g.block x)=none at pred
    by_cases eq : a.s.g.block x=a.s.g.block j
    · simp [Book.wake,eq] at pred
    have off := Desk.Discovery.off (x:=i) (p:=pool j) eq
    exact z.root x (off.1.symm.trans plus) (off.2.2.1.symm.trans pred)
  intro e he key
  change mark (a.s.g.block e.1)=none at key
  by_cases on : a.s.g.block e.1=a.s.g.block j
  · left
    refine ⟨?_,z.wakePair h g r m idle he on key i,
      .inl (by simp [Desk.wake,Book.wake,on])⟩
    exact ((z.align e he key).resolve_right (fun bad=>v.idle _ m idle _ bad.2.1 on)).1
  have off := Desk.Discovery.off (p:=pool j) (x:=i) on
  have off' := Desk.Discovery.off (p:=pool j) (x:=i)
    (fun e'=>on ((h.whole e he).trans e'))
  unfold Tandem
  simp only [Desk.wake,show (a.s.wake (pool j) i j).g.block=a.s.g.block from rfl,
    show (a.s.wake (pool j) i j).g.pos=a.s.g.pos from rfl,off.1,off'.1,off.2.2.1]
  exact z.align e he key

#print axioms woke
end Plain
#print axioms Ports.woke
#print axioms Forward.woke
end Exit
end PortChart
