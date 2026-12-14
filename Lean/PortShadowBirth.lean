import PortShadowDense

/-! Initiate a persistent price bank for a fresh, unfolded search. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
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
open PortRefresh (Plan Prices)
open PortDeadlineMerge (key)
variable {δ : Lex P}

def birth (t : Table) := ((openShadow t ;;ₚ PortRoster.prep t) ;;ₚ
    block [.mov 12 10,.mov 13 23]) ;;ₚ dense

theorem Only.frame {D N : Nat} (h : Only x y D N) : Frame x y D N :=
  ⟨h.ix,fun i _=>h.val i,h.field,h.res⟩

theorem birthRun (sc : Scalars P) (p : Plan t u R x r a) (wide : 128≤header t)
    (align : ∀i∈a.shelf.axes,a.s.g.h i=w.p i) :
    ∃ y,Runs sc u (birth t) x y (521*physical u.n+109) ∧
      Only x y (base u.n R) (physical u.n) ∧ Plan t u R y r a ∧ Signed u.n R y a w := by
  obtain ⟨v,j,h,_,pay⟩ := openShadowRun sc p
  have ord := PortScanArena.order t u
  have low := PortScanArena.below t u
  have bank := PortRole.space p.arena wide
  have layout : Layout t u v := by
    refine ⟨(h.same _ (by omega)).trans p.space.dim,(h.same _ (by omega)).trans p.space.pairs,
      p.space.small,?_⟩
    rw [h.same _ (by omega)];exact p.space.room
  obtain ⟨b,k,m,q⟩ := PortRoster.prepRun sc layout
  let z := after sc b [.mov 12 10,.mov 13 23]
  have init : Runs sc u (block [.mov 12 10,.mov 13 23]) b z 2 := straight sc u b _
  have fix : Untouched x z 10 36 := by
    refine ⟨?_,m.field.trans h.field,m.val.trans h.val,m.res.trans h.res⟩
    intro i l
    exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((m.same _ (by omega)).trans (h.same _ l)))
  have src : z.index 12=queueBase t u := q.left
  have dst : z.index 13=base u.n R := (m.same _ (by decide)).trans pay
  obtain ⟨y,e,f⟩ := denseRun sc u ((fix.same 1 (by decide)).trans p.size) src dst
    (by unfold base;omega)
  have done := f.prepend fix
  refine ⟨y,(((j.seq k).seq init).seq e).mono (by unfold physical;omega),
    done.toOnly,done.toOnly.frame.low p wide,?_⟩
  intro i im
  rw [done.read _ (p.bound _ im),p.prices _ im,align _ im]

theorem start (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (words : Words u.n R x f.desk) (prices : Prices t u x f.desk) (wide : 128≤header t)
    (align : ∀i∈f.desk.shelf.axes,f.desk.s.g.h i=w.p i) :
    ∃y,Runs sc u (birth t) x y (521*physical u.n+109) ∧
      Only x y (base u.n R) (physical u.n) ∧ Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ ∧
      Plan t u R y r f.desk ∧ Signed u.n R y f.desk w := by
  obtain ⟨y,k,g,m,sg⟩ := birthRun sc (PortRefresh.initial h words prices) wide align
  exact ⟨y,k,g,PortRefresh.keepPrices h wide (fun i hi=>g.ix i (by omega)) g.field g.res,m,sg⟩

#print axioms Only.frame
#print axioms birthRun
#print axioms start

end PortShadow
