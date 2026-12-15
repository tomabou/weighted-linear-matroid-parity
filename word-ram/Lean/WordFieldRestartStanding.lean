import WordFieldRestartSpared

namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Ordinary Native ParityCode PortChart.Exit ForestLine.Executable
open PortChart.Exit.RoundState.Rotor
open WordRelative.Source (after)
open WordOrbit.Address (axes)
open PortBill (physical)
open Low32.Chrono
open Low32.Chrono.Tint
open WordRAM.FieldCPU.ContactSeed.Returning (Fresh)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open WordRAM.Native.Bias.Account.Rise (baseOf beginAt)
open WordRAM.Native.Bias.Pay.Cycle (Rooted donor)
open WordRAM.Native.Consult.Track.Flow (Flags)
open WordRAM.Native.Consult.Track.Flow.Grow (Standing)
open WordRAM.FieldCPU.Gift.Restore (highRows highWidth)
set_option maxHeartbeats 900000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {b K : Nat} {H : File b} {Y : Mem b}

theorem signedReady (en : Enabled T sc u (after c))
    (f : Fresh sc u c H (highRows u) (highWidth u) K)
    (hist : History H.main (after c).book (physical u.n))
    (fr : SignedFrame H.main Y) (dim : Small b (physical u.n+1))
    (live : Relay.Live Y (physical u.n) (after c).line.desk.s)
    (wire : Tint.Entry.Wired Y (after c).line.desk.s) :
    let G : File b := {H with main:=Y}
    ∃ V M, Rooted T sc u (after c) V M (beginAt c) G ∧
      Standing G sc u (after c) V M (beginAt c) (Reentry.origin c) ∧
      Consult.Cross.Light G sc u (after c) V M (beginAt c) (highRows u) (highWidth u) K
        (donor Y (Reentry.origin c)) (fun _=>0) ∧
      Flags Y (physical u.n) (after c).line.desk ∧ Marker.Stored Y (after c).line ∧
      History Y (after c).book (physical u.n) ∧ Record.Data Y (physical u.n) (after c) := by
  intro G
  let cap:=f.openAt.constants.space
  let N:=physical u.n
  have plane (i : Nat) (hi : i≤66) (p : i≠8) (q : i≠13) :
      ∀j k,get Y .gram i j k=get H.main .gram i j k :=
    fr.plane (cap.down hi) p (by rw [idx_eq (cap.down hi)];exact q)
  have tag (j : Nat) (hj : j≤66) (nf : j≠4) (ng : j≠19) :
      ∀i,get Y .gram 8 j i=get H.main .gram 8 j i := fun i=>
    fr.gram 8 j i (cap.down (by decide)) (cap.down hj) (.inr nf) (.inr ng)
      (.inl (by rw [idx_eq (cap.down (by decide : 8≤66))];decide))
  have a13 (j k : Nat) (sp : Small b j) (hk : k≤2) :
      get Y .gram 13 j k=get H.main .gram 13 j k :=
    fr.gram 13 j k (cap.down (by decide)) sp (.inl (by decide)) (.inl (by decide))
      (.inr (.inr (.inl (by rw [idx_eq (cap.down (by omega))];omega))))
  obtain ⟨V,M,buf,bank,table,ledger,fixed,focus⟩:=f.paid
  have tt : TripleTable G V M (beginAt c) (highRows u) (highWidth u) K := by
    refine ⟨table.br,table.bw,table.aux,?_,table.norm,table.size⟩
    intro i hi
    change get Y .digit 0 i 0=M i
    unfold get
    rw [fr.digit .digit (by decide)]
    exact table.main _ hi
  have root := (Rooted.seed en bank (by unfold baseOf Reentry.size WordRoll.Buckets.shiftEnd WordRoll.Buckets.shiftStart;omega)
    fixed f.archive).carry (fr.archive (H:=H) (G:=G) cap)
  have log : Bias.Account.Ledger G sc u (after c) V M (Consult.Track.Flow.Grow.digits u) (beginAt c) [] :=
    ledger.frame en.reached.authorized.1 (Nat.le_refl _) (fun _ _=>⟨rfl,rfl⟩)
      (fun i mi k hk=>a13 (i+1) k (dim.down (by have q:=(WordOrbit.Packed.high en.legal en.reached).2 i mi;omega)) hk)
  have stand := root.standing en log focus ((a13 0 1 small_zero (by decide)).trans f.ptr)
  have p := f.metadata.seeded
  have mask := f.metadata.mask
  have ord : Low32.Salary.Roster.Journal.Placed Y (after c) :=
    ⟨fun _ mi=>(plane 14 (by decide) (by decide) (by decide) _ _).trans (p.left _ mi),
     fun _ mi=>(plane 14 (by decide) (by decide) (by decide) _ _).trans (p.right _ mi),
     fun _ mi=>(plane 14 (by decide) (by decide) (by decide) _ _).trans (p.keys _ mi),
     (plane 5 (by decide) (by decide) (by decide) _ _).trans p.count⟩
  have m : Index Y N (after c).book :=
    ⟨fun _ mi=>(plane 2 (by decide) (by decide) (by decide) _ _).trans (mask.first _ mi),
     fun _ mi=>(plane 2 (by decide) (by decide) (by decide) _ _).trans (mask.last _ mi),
     fun _ mi _ mj=>(plane 7 (by decide) (by decide) (by decide) _ _).trans (mask.bits _ mi _ mj)⟩
  have paint : Model Y N (after c).line.desk := by
    obtain ⟨v,all,e⟩:=f.metadata.model
    refine ⟨v,?_,e⟩
    intro i hi
    obtain ⟨p,q,r⟩:=all i hi
    exact ⟨(tag 15 (by decide) (by decide) (by decide) _).trans p,
      (tag 17 (by decide) (by decide) (by decide) _).trans q,
      (tag 16 (by decide) (by decide) (by decide) _).trans r⟩
  refine ⟨V,M,root,stand,Consult.Cross.Light.ofLedger tt stand ord m,
    ⟨fr.track cap f.metadata.pins,live,wire,paint⟩,?_,fr.history cap hist,?_⟩
  · exact fun i hi=>(tag 18 (by decide) (by decide) (by decide) _).trans (f.metadata.stored i hi)
  exact fun k hk i hi=>(plane 15 (by decide) (by decide) (by decide) _ _).trans (f.metadata.record k hk i hi)

#print axioms signedReady
end WordRAM.FieldCPU.Restart
