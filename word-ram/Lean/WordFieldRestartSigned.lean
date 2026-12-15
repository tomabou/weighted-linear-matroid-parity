import WordFieldRestartParents
import WordFieldRestartCounter
import WordFieldRestartRooted

namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Ordinary Native ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.RoundState.Rotor
open WordRelative.Source (after Reach)
open WordOrbit.Address (axes)
open PortBill (physical)
open Low32.Chrono
open Low32.Chrono.Tint
open WordRAM.FieldCPU.ContactSeed.Returning (Fresh)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Consult.Track.Flow.Fuse.Counter (compactCode compact Numbers)
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

def signed : List Code := [.execute false parentReset,.execute false compactCode]

structure SignedFrame {b : Nat} (old cur : Mem b) : Prop where
  digit : ∀q,q≠.gram→cur q=old q
  gram : ∀i j k,Small b i→Small b j→
    (i≠8 ∨ j≠4) → (i≠8 ∨ j≠19) →
    ((idx b i).val≠13 ∨ (idx b j).val≠0 ∨ (idx b k).val<6 ∨ 8<(idx b k).val) →
    get cur .gram i j k=get old .gram i j k

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {b f R w K : Nat} {H : File b} {C : Codec F f} {I : InputROM b f} {σ : State b f}

theorem signedAt (front back : List Code) (legal : u.Legal) (re : Reach T sc u (after c))
    (fresh : Fresh sc u c H R w K) (table : Relay.Table H.main)
    (terms : atReg H.env .terms (physical u.n))
    (r : atReg H.env .ti (after c).line.desk.shelf.rows.length)
    (a : atReg H.env .tj (axes (after c)).length)
    (cap : Small b (front.length+1)) :
    ∃Y k, Run C I (front++signed++back) (atPC σ H front.length)
      (.step (atPC σ {H with main:=Y} (front.length+2))) k ∧ k≤259+132*physical u.n ∧
      Relay.Live Y (physical u.n) (after c).line.desk.s ∧ Tint.Entry.Wired Y (after c).line.desk.s ∧
      Numbers Y (after c) (axes (after c)).length ∧ SignedFrame H.main Y := by
  have h₀ := WordBootCell.embedded front signed back 0 (show 0<2 by decide)
  have h₁ := WordBootCell.embedded front signed back 1 (show 1<2 by decide)
  let cfg:=fresh.openAt.constants
  obtain ⟨Y,k,run,fee,live,wire,Z,l,g⟩:=parents (C:=C) (I:=I) (σ:=σ) legal re fresh table terms
    (cap.down (by omega)) h₀
  have unchanged := g.gr 5 (cfg.space.down (by decide)) 0 small_zero (.inl (by decide)) 9
  have count : get Y .gram 5 0 9=((after c).book.cs.length:Nat) :=
    unchanged.trans ((l.gr 5 (cfg.space.down (by decide)) 0 small_zero (.inl (by decide)) 9).trans
      fresh.metadata.seeded.count)
  obtain ⟨q,step,pay,num,frame⟩:=compact (C:=C) (I:=I) (σ:=σ) (H:={H with main:=Y})
    re.authorized.1 cfg r a count cap h₁
  have keep (i : Nat) (hi : i≤66) : ∀j,get (Consult.Track.Flow.Fuse.Counter.startAt Y (after c)) .gram 8 i j=get Y .gram 8 i j := by
    intro j
    apply frame.same
    left
    rw [idx_eq (cfg.space.down (by decide : 8≤66))]
    decide
  have live' : Relay.Live (Consult.Track.Flow.Fuse.Counter.startAt Y (after c))
      (physical u.n) (after c).line.desk.s := by
    refine ⟨fun i hi=>by rw [keep 4 (by decide)];exact live.toTable _ hi,?_,live.room⟩
    intro i mi;unfold Relay.parent Relay.key;rw [keep 4 (by decide)];exact live.valid i mi
  have wire' : Tint.Entry.Wired (Consult.Track.Flow.Fuse.Counter.startAt Y (after c)) (after c).line.desk.s := by
    intro i hi;unfold Tint.Entry.view;rw [keep 19 (by decide)];exact wire i hi
  have go := run.append step
  refine ⟨_,k+q,by simpa only [Nat.add_assoc,Nat.add_zero,show (1:Nat)+1=2 from rfl] using go,by omega,live',wire',num,?_⟩
  exact ⟨fun _ h=>(frame.other _ h).trans ((g.other _ h).trans (l.other _ h)),
    fun i j t si sj f₀ f₁ f₂=>(frame.same _ _ _ f₂).trans
      ((g.gr i si j sj f₁ t).trans (l.gr i si j sj f₀ t))⟩

#print axioms signedAt
end WordRAM.FieldCPU.Restart
