import ForestPanel
import ForestTraceRaw

/-!
A validated witness for a computed second-collision ticket. All data
used by the scanner, parent walks, and projected route calculations are
tied to the executable arrays. Choice is used only here to select a
proof-bearing representation and a ranking certificate, not the sender
paths, the first collision, the pivot, the price steps or the next hit.
-/
namespace ForestLine.Executive
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
  ParitySenderTrack ParitySenderPair
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {e : Ticket F P} {i j : Nat}

structure Packet (u : Input F P) (sc : Scalars P) where
  raw : Ticket F P
  even : u.m%2=0
  cert : Certified u sc raw
  q : Post cert.pending.2.2.2
  read : Readout (select u raw.z) q
  physical : q.Physical
  col : q.Collision (select u raw.z) raw.b
  D : Nat → Nat
  ranked : q.Ranked (select u raw.z) raw.b.state D

namespace Packet

noncomputable def build (even : u.m%2=0) (cert : Certified u sc e) : Packet u sc :=
  let out := cert.post.choose_spec
  let rr := out.2.2.chronicle.ranked cert.pending even
  ⟨e,even,cert,_,out.1,out.2.1,out.2.2,rr.choose,rr.choose_spec⟩

variable (k : Packet u sc)
noncomputable def p : Panel F (Lex P) :=
  Post.panel k.cert.pending.1 k.read k.col.chronicle k.ranked

theorem valid : Valid u k.p :=
  Post.validPanel k.cert.pending.1 k.read k.col.chronicle k.ranked k.col.positive

theorem landed : Landed u k.raw k.p :=
  Post.landedPanel k.cert.pending.1 k.read k.col.chronicle k.ranked

theorem scanned :
    meet k.p = some (k.raw.b.i,k.raw.b.j) ∨ meet k.p = some (k.raw.b.j,k.raw.b.i) :=
  k.cert.scanned k.landed k.valid

theorem found : meet k.p ≠ none := by
  intro h
  rcases k.scanned with a|a <;> rw [h] at a <;> contradiction

theorem active : ¬ (meet k.p = none ∧ discover k.p = none) :=
  fun e => k.found e.1

theorem rootRead (si : i ∈ k.raw.b.state.R) :
    root k.p.units i = (select u k.raw.z).rootAt u k.raw.t k.raw.b.state i :=
  rootExact (Post.indexed k.read k.col.chronicle k.ranked) rfl si

theorem pathRead (si : i ∈ k.raw.b.state.R) (sj : j ∈ k.raw.b.state.R) :
    path k.p.atlas i j = (select u k.raw.z).routeAt u k.raw.t k.raw.b.state i j :=
  routeExact (Post.indexed k.read k.col.chronicle k.ranked) rfl
    (Post.atlas k.cert.pending.1 k.read k.col.chronicle k.ranked) (fun _ => rfl) (fun _ => rfl)
    si sj

theorem edgeRead (f : meet k.p = some (i,j)) :
    let c := select u k.raw.z
    (i = k.raw.b.i ∧ j = k.raw.b.j ∨ i = k.raw.b.j ∧ j = k.raw.b.i) ∧
    root k.p.units i = c.rootAt u k.raw.t k.raw.b.state i ∧
    root k.p.units j = c.rootAt u k.raw.t k.raw.b.state j ∧
    path k.p.atlas i j = c.routeAt u k.raw.t k.raw.b.state i j := by
  obtain ⟨a,b⟩ := (ParitySenderScan.found k.p.atlas k.p.dual (dis k.valid) f).1.2
  have ai := (k.landed.send _).mp a
  have bj := (k.landed.send _).mp b
  refine ⟨?_,k.rootRead ai,k.rootRead bj,k.pathRead ai bj⟩
  exact k.scanned.imp (fun e => Prod.mk.inj (Option.some.inj (f.symm.trans e)))
    (fun e => Prod.mk.inj (Option.some.inj (f.symm.trans e)))
#print axioms valid
#print axioms landed
#print axioms scanned
#print axioms found
#print axioms active
#print axioms rootRead
#print axioms pathRead
#print axioms edgeRead

end Packet

theorem serialized (even : u.m%2=0) (cert : Certified u sc e) :
    ∃ k : Packet u sc, k.raw = e ∧ Valid u k.p ∧ Landed u e k.p ∧
      (meet k.p = some (e.b.i,e.b.j) ∨ meet k.p = some (e.b.j,e.b.i)) :=
  let k := Packet.build even cert
  ⟨k,rfl,k.valid,k.landed,k.scanned⟩

theorem secondPanel {t : ParityInit.Table Nat F} {z : Result P}
    (run : ParityEncounter.run u sc = .merge t z) :
    ∃ k : Packet u sc, k.raw.t = t ∧ k.raw.z = z ∧
      second u sc t z = some k.raw.b ∧ Valid u k.p ∧ Landed u k.raw k.p ∧
      (meet k.p = some (k.raw.b.i,k.raw.b.j) ∨ meet k.p = some (k.raw.b.j,k.raw.b.i)) := by
  have h := ParityEncounter.progress u sc
  rw [run] at h
  obtain ⟨_,e,cert⟩ := pendingCollision u sc h.1 (mergeEven run) h.2
  let k := Packet.build (mergeEven run) cert
  exact ⟨k,rfl,rfl,e,k.valid,k.landed,k.scanned⟩

#print axioms serialized
#print axioms secondPanel

end ForestLine.Executive
