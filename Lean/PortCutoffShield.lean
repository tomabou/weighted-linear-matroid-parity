import PortArchiveRun
import PortChartSignedSurvey
import PortChartSignedFireSpec
/-! A common frame for uncapped and capped scans of any signed desk. -/
namespace PortChart.Cutoff
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortStrips (Parked Preserved Shadow)
open PortChart.Exit.Sweeper (Realized)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortChart.Exit.RoundState.Rotor (Sheet)
open ParityPrice (Lex)
variable {num past : Nat→Nat} {ms : Nat→Option Nat} {cap : Option (Lex P)}
  {X : Sheet F P} {i n : Nat}
structure Shield (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  store : Protected t u R x y
  low : ∀i,R≤i→i<R+312*PortBill.physical u.n→y.index i=x.index i
  shadow : Shadow u.n R x y
  parked : Parked u.n R x y

theorem Shield.trans (h : Shield t u R x y) (g : Shield t u R y z) : Shield t u R x z :=
  ⟨h.store.trans g.store,fun i l h₁=>(g.low i l h₁).trans (h.low i l h₁),
    fun i l h₁=>(g.shadow i l h₁).trans (h.shadow i l h₁),h.parked.trans g.parked⟩

theorem Shield.ofLink (l : Link t u R x y) (pre : 128≤R)
    (prices : Shadow u.n R x y) (hold : Parked u.n R x y) : Shield t u R x y :=
  ⟨l.store,fun i a b=>l.low _ (by omega) (by unfold PortRefresh.cold;omega),prices,hold⟩

theorem Shield.board (g : Shield t u R x y) : Preserved u.n R x y :=
  fun _ l h=>g.low _ (by unfold PortStrips.base at l;omega) (by unfold PortStrips.output at h;omega)

theorem Shield.plan (g : Shield t u R x y) (wide : 128≤header t)
    (p : Plan t u R x r a) : Plan t u R y r a := by
  have geo:=p.geo wide
  have m:=g.store.mask p.arena
  have dim:=(g.store.strong p.arena.above).2.1.trans p.space.dim
  have dir:=p.dir.copy (y:=y) (fun _ l h=>g.low _ (by unfold mark at l;omega)
    (by unfold PortArm.limit mark at h;omega))
  refine ⟨g.store.arena p.arena,m.space p.space dim,
    (g.store.idx 1 (by omega) (by omega) (by omega)).trans p.size,dir,m.encoded p.encoded,
    p.sides,p.clear,p.bound,p.words.copy ?_ p.bound,?_⟩
  · intro j l h
    unfold PortRole.bank at l h
    exact g.low _ (by omega) (by omega)
  intro j e
  have lim:=p.bound _ e
  rw [←p.prices _ e]
  unfold PortDeadlineMerge.key ptr
  rw [g.store.val _ (by omega) (by omega),g.store.val _ (by omega) (by omega)]

theorem Shield.ready (g : Shield t u R x y) (wide : 128≤header t)
    (p : PortGauge.Trim.Yard.Files.Repair.Ready t u R x s r w a ms num past) : PortGauge.Trim.Yard.Files.Repair.Ready t u R y s r w a ms num past := by
  apply p.parked g.parked (g.plan wide p.plan) (g.store.buffer p.plan.arena p.live)
  intro i l
  exact (g.low _ (by unfold PortArm.Donor.bank mark;omega)
    (by unfold PortArm.Donor.bank mark;omega)).trans (p.tags _ l)

theorem Shield.signed (g : Shield t u R x y) (p : Plan t u R x r a)
    (prior : PortShadow.Signed u.n R x a w) : PortShadow.Signed u.n R y a w := by
  intro i m
  have bound:=p.bound i m
  have h:=prior _ m
  unfold PortDeadlineMerge.key PortLaunch.Records.ptr PortShadow.base at h ⊢
  rw [g.shadow _ (by omega) (by omega),g.shadow _ (by omega) (by omega)]
  exact h

theorem Shield.saved (g : Shield t u R x y) (ar : Arena t u R x)
    (old : PortFreshBank.Stored t u x xs) : PortFreshBank.Stored t u y xs := by
  have := PortScanArena.below t u
  have := PortFreshBank.before t u
  have := PortScanArena.order t u
  have := ar.above
  apply old.keep
  intro i lo hi
  exact g.store.idx _ (by omega) (by omega) (.inl (by omega))

theorem Shield.banks (g : Shield t u R x y) (ar : Arena t u R x)
    (old : PortBatchArchive.Banks t u d S x) : PortBatchArchive.Banks t u d S y := by
  have m:=g.store.mask ar
  exact ⟨m.tracks old.tracked,m.manifest old.manifest,Nat.le_trans old.room m.alloc⟩

theorem Shield.kept (g : Shield t u R x y) (large : 128≤R)
    (h : Preloaded x cap) : Preloaded y cap := by
  intro m e
  rw [←h m e]
  change (⟨y.value 16,y.value 17⟩ : Lex P)=⟨x.value 16,x.value 17⟩
  rw [g.store.val _ (by omega) (by omega),g.store.val _ (by omega) (by omega)]

#print axioms Shield.trans
#print axioms Shield.ofLink
#print axioms Shield.board
#print axioms Shield.plan
#print axioms Shield.ready
#print axioms Shield.signed
#print axioms Shield.saved
#print axioms Shield.banks
#print axioms Shield.kept

end PortChart.Cutoff
