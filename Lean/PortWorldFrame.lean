import PortWorldPin
import PortRefreshEpoch
import PortWorldActualDeadline

/-! The same frame preserves (a) all state needed by the independent
store, (b) every endpoint and owner/role link below the cold banks.
The strict scan obtains both facts in one physical execution. -/
namespace PortWorld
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


structure Link (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  store : Protected t u R x y
  low : ∀ i,128≤i → i<PortRefresh.cold u.n R → y.index i=x.index i

theorem Link.make (wide : 128≤header t)
    (keep : ∀ i,i<10 ∨ 128≤i → y.index i=x.index i)
    (val : y.value=x.value) (field : y.field=x.field) (res : y.result=x.result) :
    Link t u R x y :=
  ⟨⟨fun i hi _ _=>keep i (by omega),fun _ _=>congrFun field _,fun _ _ _=>congrFun val _,res⟩,
    fun _ l _=>keep _ (.inr l)⟩

theorem Same.link (g : Same x y) (wide : 128≤header t) :
    Link t u R x y := Link.make wide (fun i l=>g.keep i (by omega)) g.val g.field g.res

theorem Link.trans (g : Link t u R x y) (a : Link t u R y z) : Link t u R x z :=
  ⟨g.store.trans a.store,fun i p q=>(a.low i p q).trans (g.low i p q)⟩

theorem Link.circuit (g : Link t u R x y) (wide : 128≤header t)
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  have := PortRole.space h.arena wide
  apply h.keep g.store
  intro i lo hi
  unfold mark at *
  exact g.low _ (by omega) (by unfold PortRefresh.cold;omega)

theorem Link.plan (g : Link t u R x y) (wide : 128≤header t)
    (h : Plan t u R x r a) : Plan t u R y r a := by
  have geo := h.geo wide
  apply h.relocated
  · intro i hi
    rcases hi with rfl|⟨l,k⟩
    · exact g.store.idx _ (.inl (by decide)) (.inl (by omega)) (.inl (by omega))
    exact g.low _ (by omega) (by unfold PortRefresh.cold;omega)
  intro i m
  have := h.bound _ m
  rw [←h.prices _ m]
  unfold PortDeadlineMerge.key
  rw [g.store.val _ (by unfold ptr;omega) (by unfold ptr;omega),
    g.store.val _ (by unfold ptr;omega) (by unfold ptr;omega)]

theorem paintRun (wide : 128≤header t) :
    ∃ y,Runs sc u PortLanePrefixSeal.program x y 28 ∧ PortCold.Sealed y ∧ Link t u R x y := by
  obtain ⟨y,j,s,e,k,b,h⟩ := PortLanePrefixSeal.run (sc:=sc) (u:=u) (x:=x)
  exact ⟨y,j,s,Link.make wide (fun i q=>e i (by omega)) b k h⟩

theorem paintKept (p : Plan t u R x r a) (wide : 128≤header t)
    (m : PortRefresh.Frame t u R x y) (s : PortRefresh.SeedFrame u.n R y z)
    (h : PortCold.Sealed x) : PortCold.Sealed z := by
  have := p.geo wide
  intro i l k
  rw [s.keep i (by unfold PortRefresh.protectedReg;omega) (.inl (by unfold PortRefresh.cold;omega)),
    m.keep _ (by omega) (.inl (by omega)) (.inl (by unfold PortRefresh.queue;omega))]
  exact h i l k

#print axioms Link.circuit
#print axioms Link.plan
#print axioms paintRun
#print axioms paintKept
end PortWorld
