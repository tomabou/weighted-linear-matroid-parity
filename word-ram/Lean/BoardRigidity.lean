import BoardSources
/-!
A four-contact corner entirely inside the opening contradicts BR4,
because both existing matched edges cross out of their own active
positive masks. This includes the last old matched tip edge.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityShieldPort (depth)
variable {F P : Type} [Field F] [IntModule P] {s z : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u v w x y : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

structure Rigid (q : Tiles) (G : ParityBR.Graph Nat) (b : RebuildLive.State F (Lex P)) : Prop where
  unique : ParityBR.Unique G (ParityBR.stays q.cells (· = q.g))
  full : ∀ i j, Touch b.M i j → b.p.a i + b.p.a j = sep b.w.S b.p.q b.cs i j → G.edge i j
  pos : ∀ c, G.pos c → ∃ l ∈ b.cs, b.p.q l ≠ 0 ∧ c = (fun x => b.w.S l x = true)

def Thin (q : Tiles) (i j : Nat) := i = q.t ∨ j = q.t ∨ q.key i ≠ q.key j

namespace Break
variable (a : Break s b k r g m sc δ) (lay : Inside q G b k g) (rig : Rigid q G b)
local notation "N" => (retired b k m)
local notation "A" => (s.desk.bump δ)
include a lay

theorem light (mi : i ∈ q.cells) (mj : j ∈ q.cells) (thin : Thin q i j)
    (u : Nat) (m : u ∈ b.cs) (l : b.w.S u i = true) (r : b.w.S u j = true) : b.p.q u = 0 := by
  rcases thin with it|jt|different
  · rw [it,lay.stop] at l;exact a.topTip _ m l
  · rw [jt,lay.stop] at r;exact a.topTip _ m r
  exact (lay.split _ m i mi j mj l r).resolve_left different

theorem meetPrice (mi : i ∈ q.cells) (mj : j ∈ q.cells) (thin : Thin q i j) :
    b.p.a i + b.p.a j = sep b.w.S b.p.q b.cs i j ↔
    (A).s.g.h i + (A).s.g.h j = 0 := by
  rw [a.map (lay.reach _ mi).1,a.map (lay.reach _ mj).1,
    separateZero (w:=b.w) (a.light lay mi mj thin)]
  unfold BoardHeight.h ParityProgressWitness.height
  grind only

theorem sameContact (guards : RebuildGateGeometry.GateRule b.w b.M k)
    (mi : i ∈ q.cells) (it : i ≠ q.t) (mj : j ∈ q.cells) (jt : j ≠ q.t)
    (nz : Touch (N).M i j) : Touch b.M i j := by
  obtain ⟨li,ii⟩ := lay.reach _ mi
  obtain ⟨lj,ij⟩ := lay.reach _ mj
  rw [lay.stop] at it jt
  rw [Touch,a.unchanged guards li ii it lj ij jt,a.unchanged guards lj ij jt li ii it] at nz
  exact nz

theorem tipZero : (A).s.g.h (q.mate q.t) + (A).s.g.h q.t = 0 := by
  have t : ParityBR.stays q.cells (· = q.g) q.t := ⟨lay.layout.tip,lay.layout.apart.symm⟩
  have e := (lay.tie _ _ (lay.layout.matching.edge q.t t)).2
  rw [AddCommMonoid.add_comm]
  exact (a.meetPrice lay lay.layout.tip (lay.layout.matching.maps _ t).1 (.inl rfl)).mp e

include rig
theorem clearPair (mi : i ∈ q.cells) (mj : j ∈ q.cells) (thin : Thin q i j) : Clear G i j := by
  intro c pos l r
  obtain ⟨u,mu,nz,rfl⟩ := rig.pos c pos
  exact nz (a.light lay mi mj thin u mu l r)

theorem both (mi : i ∈ q.cells) (mj : j ∈ q.cells) (thin : Thin q i j)
    (nz : Touch b.M i j) (tight : (A).s.g.h i + (A).s.g.h j = 0) :
    G.edge i j ∧ G.edge j i := by
  have e := (a.meetPrice lay mi mj thin).mpr tight
  exact ⟨rig.full _ _ nz e,rig.full _ _ nz.symm (by
    rw [AddCommMonoid.add_comm,ParityTight.sep_symm];exact e)⟩

theorem noInternal (guards : RebuildGateGeometry.GateRule b.w b.M k)
    (left : q.Join G u i) (right : q.Join G v j)
    (opp : i ≠ v) (far : q.key u ≠ q.key v) (apart : q.key i ≠ q.key j)
    (fee : (A).s.g.h u + (A).s.g.h v = 0) (cost : (A).s.g.h i + (A).s.g.h j = 0)
    (hit : Touch (N).M u v) (gate : Touch (N).M i j) : False := by
  obtain ⟨mu,mi,ug,_,ut,it,ui,_,ui',_⟩ := left
  obtain ⟨mv,mj,vg,_,vt,jt,vj,_,vj',_⟩ := right
  obtain ⟨l,r⟩ := a.both lay rig mu mv (.inr (.inr far))
    (a.sameContact lay guards mu ut mv vt hit) fee
  obtain ⟨t,b⟩ := a.both lay rig mi mj (.inr (.inr apart))
    (a.sameContact lay guards mi it mj jt gate) cost
  exact noSquare rig.unique lay.layout.matching ⟨mu,ug⟩ ⟨mv,vg⟩ ui vj
    (fun eq => far (congrArg q.key eq)) opp (a.clearPair lay rig mu mi (.inr (.inr ui')))
    (a.clearPair lay rig mv mj (.inr (.inr vj'))) l r t b

theorem noLast (guards : RebuildGateGeometry.GateRule b.w b.M k)
    (left : q.Join G u i) (pos : p = q.mate q.t)
    (opp : i ≠ p) (far : q.key u ≠ q.key p)
    (fee : (A).s.g.h u + (A).s.g.h p = 0) (cost : (A).s.g.h i = (A).s.g.h p)
    (hit : Touch (N).M u p) (gate : Touch b.M (tip b.w k) i) : False := by
  subst p
  obtain ⟨mu,mi,ug,_,ut,it,ui,_,ui',_⟩ := left
  have mt : ParityBR.stays q.cells (· = q.g) q.t := ⟨lay.layout.tip,lay.layout.apart.symm⟩
  have mp := lay.layout.matching.maps _ mt
  have pt := (lay.layout.matching.non _ mt).symm
  obtain ⟨l,r⟩ := a.both lay rig mu mp.1 (.inr (.inr far))
    (a.sameContact lay guards mu ut mp.1 pt hit) fee
  rw [←lay.stop] at gate
  obtain ⟨t,b⟩ := a.both lay rig mi mt.1 (.inr (.inl rfl)) gate.symm
    (by rw [cost]; exact a.tipZero lay)
  exact noSquare rig.unique lay.layout.matching ⟨mu,ug⟩ mp ui (lay.layout.matching.inv _ mt)
    (fun eq => far (congrArg q.key eq)) opp (a.clearPair lay rig mu mi (.inr (.inr ui')))
    (a.clearPair lay rig mp.1 mt.1 (.inr (.inl rfl))) l r t b

#print axioms noInternal
#print axioms noLast
end Break
end BoardCalendar
