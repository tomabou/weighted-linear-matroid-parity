import ForestFirstBoard
import ExtraLocal
import ParityResume

/-!
An external state is no longer a caller-selected type. After any
augmentation it is the proposal just prepared, with its ordered
gate arrays and certified dual ledger. The only entry not of that
form is the initial contracted packet, common to the adjacent and
non-adjacent cases.
-/
namespace ForestLine.Executive
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBridge ParityPad
  ParityDefect ParityCollision ParityLoop ParityInvariant ParityExplore
  ParitySenderTrack ParitySenderPair ParityBud ParityDial ParityHunt
  ForestLine.Executable ExtraEngine
variable {F P T : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Field F] [DecidableEq F] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {J : T → Prop}

structure Device (F P T : Type) [IntModule P] [LE P] [DecidableLE P] [Field F] where
  start : Proposal F (Lex P) → T
  view : T → Panel F (Lex P)
  combine : T → Nat → Nat → T
  expose : T → Nat → Nat → T
  schedule : T → Settings (Lex P)
  refresh : T → Lex P → (Nat → Nat → F) → T
  propose : T → Nat → Nat → Proposal F (Lex P)
  fold : Ticket F P → T

namespace Device
variable (d : Device F P T)

def engine : Engine F (Lex P) (Proposal F (Lex P)) T :=
  ⟨Proposal.B',d.start,d.view,d.combine,d.expose,d.schedule,d.refresh,d.propose⟩

noncomputable def addon (u : Input F P) (sc : Scalars P) :
    Addon F (Lex P) (Proposal F (Lex P)) T (Packet u sc) where
  view := Packet.p
  combine k _ _ := d.fold k.raw
  expose k _ _ := d.fold k.raw
  augment k _ _ := k.raw.board u

def FoldRule (u : Input F P) (sc : Scalars P) (J : T → Prop) :=
  ∀ k : Packet u sc, k.raw.together u = true →
    let t := d.fold k.raw
    J t ∧ (d.view t).B = k.p.B ∧
      ParityFrontierRound.Fold (ends (lines u)) k.p (d.view t)

theorem addonReady (step : d.FoldRule u sc J) :
    ExtraLocal.EdgesVia u sc (drop P) d.engine (d.addon u sc)
      (Proposal.Admitted u sc) J (fun k => k.valid) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k i j f same
    have ord := Prod.mk.inj (Option.some.inj (k.ordered.symm.trans f))
    obtain ⟨rfl,rfl⟩ := ord
    exact step k (k.rootsAgree.mpr same)
  · exact fun k miss => False.elim (k.found miss)
  intro k b _ i j f diff
  have ord := Prod.mk.inj (Option.some.inj (k.ordered.symm.trans f))
  obtain ⟨rfl,rfl⟩ := ord
  change ∃ z : Collision u k.p.B (k.raw.swapped u) (Lex P),
    ParityNavigate.Linked k.p _ _ z ∧ Trace u sc (drop P) z ∧
      (ParityInvariantCarry.Follow u sc (drop P) z → 0 < defect (k.raw.swapped u) (lines u) →
        Proposal.Admitted u sc (k.raw.board u))
  rw [Ticket.swapped,←k.basisRead k.ordered]
  exact ⟨k.exchange k.ordered diff,k.linked k.ordered diff,k.archive k.ordered diff,
    fun _ _ => Proposal.admitBoard (k.exactProposal k.ordered diff) b
      (k.archive k.ordered diff)⟩

abbrev Ext (u : Input F P) (sc : Scalars P) := Proposal F (Lex P) ⊕ Packet u sc

open Classical in
noncomputable def entry (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (z : Result P) : Ext u sc :=
  match second u sc t z with
  | some b =>
    if h : u.m%2=0 ∧ Certified u sc ⟨t,z,b⟩ then .inr (Packet.build h.1 h.2)
    else .inl (firstBoard u t z)
  | none => .inl (firstBoard u t z)

theorem enters {t : ParityInit.Table Nat F} {z : Result P}
    (pend : ParityEncounter.Pending u sc t z) (even : u.m%2 = 0)
    (common : ParityRaw.common u z) :
    ∃ k : Packet u sc, entry u sc t z = .inr k ∧
      k.raw.t = t ∧ k.raw.z = z ∧ second u sc t z = some k.raw.b := by
  obtain ⟨b,run,cert⟩ := pendingCollision u sc pend even common
  refine ⟨Packet.build even cert,?_,rfl,rfl,run⟩
  rw [entry,run]
  exact dite_eq_left ⟨even,cert⟩

noncomputable def driver (u : Input F P) (sc : Scalars P) :
    ParityResume.Driver F P (Ext u sc) (T ⊕ Packet u sc) where
  engine := lift d.engine (d.addon u sc)
  resume t z _ := entry u sc t z
  merge := entry u sc
  rebuild t z := .inl (firstBoard u t z)

theorem entered {t : ParityInit.Table Nat F} {z : Result P}
    (pend : ParityEncounter.Pending u sc t z) (even : u.m%2 = 0)
    (common : ParityRaw.common u z) :
    (d.driver u sc).engine.read (entry u sc t z) = t.B ∧
      more (Proposal.Admitted u sc) (entry u sc t z) := by
  obtain ⟨k,h,e,_⟩ := enters pend even common
  rw [h]
  exact ⟨congrArg ParityInit.Table.B e,True.intro⟩

noncomputable def continuation (localProof : ParityNavigate.Local u sc (drop P) d.engine
    (Proposal.Admitted u sc) J) (step : d.FoldRule u sc J) :
    ParityResume.Continuation u sc (d.driver u sc) (more (Proposal.Admitted u sc))
      (more J) where
  search := ExtraLocal.extendVia localProof (fun k => k.valid) Packet.active (d.addonReady step)
  resume := by
    intro t z h m _ _ _
    exact d.entered h localProof.even (ParityGrowthFork.doubleEdge u sc h.1 h.2.2.2 m).1
  merge := by
    intro t z h same _ _ _ _ _ _ _ _ _
    exact d.entered h localProof.even same
  rebuild := by
    intro t z h diff _ _ _ _ _
    exact ⟨rfl,firstAdmission h diff⟩

theorem correct (localProof : ParityNavigate.Local u sc (drop P) d.engine
    (Proposal.Admitted u sc) J) (step : d.FoldRule u sc J) :
    Solves u (ParityResume.solve u sc (d.driver u sc)) :=
  ParityResume.correct (d.continuation localProof step)

#print axioms addonReady
#print axioms enters
#print axioms entered
#print axioms correct

end Device
end ForestLine.Executive
