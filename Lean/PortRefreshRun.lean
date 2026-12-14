import PortRefreshRevert
/-! Uniform physical refresh of all four sorted banks from raw current
owner and role words; lexicographic values stay resident. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}

def redraw (t : Table) := gather t ;;ₚ PortRecordBank.batch ;;ₚ reset

structure Frame (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ (38<i ∧ i<58) ∨ 100≤i → i<queueBase t u ∨ positions t u≤i →
    i<queue (physical u.n) R ∨ R+512*physical u.n≤i → y.index i=x.index i
  field : y.field=x.field
  vals : ∀ i,i<heap (physical u.n) R ∨ R+512*physical u.n≤i → y.value i=x.value i
  res : y.result=x.result

theorem Plan.run (h : Plan t u R x r a) (wide : 128≤header t) (cap : Option (Lex P)) (sc : Scalars P) :
    ∃ y, ∃ trees : Trees, Runs sc u (redraw t) x y (300*physical u.n*packet t u.n) ∧
      Frame t u R x y ∧ Filled t u R y a cap trees := by
  have geo := h.geo wide
  have hn := h.space.legal
  obtain ⟨b,g,l⟩ := h.gather wide cap sc
  have hi := l.alloc
  have endEq : b.index 97+24*physical (8*u.n)=R+512*physical u.n := by
    rw [hi];unfold heap physical;omega
  have upper (i) (m : b.index 97≤i) : fence (physical u.n) R i :=
    ⟨by unfold heap at hi;omega,.inr (by omega)⟩
  have tags (i) (m : i∈(task u.n a cap).xs) :
      fence (physical u.n) R (PortRecordScale.ptr b i) := by
    have small := h.bound i (h.same.subset m)
    unfold PortRecordScale.ptr
    rw [l.addr]
    exact ⟨by omega,.inl (by omega)⟩
  obtain ⟨z,trees,c,m,floor,all⟩ := PortFence.fenced (sc:=sc) (u:=u) t (task u.n a cap)
    upper tags l.src.pr l.src.pc l.src.ir l.src.ic
    (by rw [l.addr];exact l.payload.block) (by rw [l.addr];exact l.payload.height)
  have issued := l.src.issued m.toFixed
  have payload : Payload b (queueBase t u) (b.index 97) (task u.n a cap) := by
    refine ⟨fun i mi=>?_,l.payload.read⟩
    obtain ⟨u,v⟩ := l.payload.small _ mi
    exact ⟨u,by unfold heap at hi;omega⟩
  have words := payload.next m.toFixed
  have dim := (m.keep 35 (.inl (by decide))).trans l.size
  have pp := (m.keep 23 (.inl (by decide))).trans l.addr
  have first := (m.keep 27 (.inl (by decide))).trans l.first
  have last := Nat.le_trans (Nat.le_of_eq (m.keep 30 (.inl (by decide)))) l.last
  rw [l.addr,hi] at all
  rw [hi] at issued floor words
  have built : Banks z (8*u.n) (heap (physical u.n) R) (queueBase t u) (task u.n a cap) trees :=
    ⟨pp,floor,issued,words,fun i j=>(all i j).1⟩
  have finished := finish built dim first last (fun i j=>(all i j).2)
  refine ⟨_,trees,(g.seq (c.seq (straight sc u z [.mov 1 35]))).mono (tariff t (by omega)),
    ⟨?_,m.field.trans l.field,?_,m.result.trans l.res⟩,finished⟩
  · intro i low outside high
    by_cases he : i=1
    · subst i
      exact dim.trans h.size.symm
    refine (set_ne _ _ he).trans (Eq.trans ?_ (l.keep i (by omega) outside ?_))
    · rcases high with small|large
      · refine m.keep _ ?_
        unfold queue at small
        unfold heap at hi
        omega
      exact m.high _ (by omega)
    unfold heap at hi ⊢
    omega
  intro i l₀
  refine Eq.trans ?_ (congrFun l.val i)
  rcases l₀ with low|high
  · exact m.vals _ (by omega)
  exact m.values _ (by omega)

#print axioms Plan.run

end PortRefresh
