import PortStripsScreen
import PortOrderContact
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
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


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)


theorem Scanned.testHit (m : Scanned t u R x r a) (choice : post a=some (i,j)) :
    ¬test x (.le 92 1) ∧
      PortZero.answer x=some (ptr (queueBase t u) i,ptr (queueBase t u) j) := by
  have e := m.answer
  rw [choice] at e
  have win : PortZero.answer x=some (ptr (queueBase t u) i,ptr (queueBase t u) j) := e
  refine ⟨?_,win⟩
  have l92 : x.index 92=ptr (queueBase t u) i := by
    unfold PortZero.answer PortZero.pair at win
    split at win
    · contradiction
    exact congrArg Prod.fst (Option.some.inj win)
  change ¬x.index 92≤x.index 1
  rw [l92,m.panel.size]
  unfold ptr queueBase flags PortChart.archive physical
  omega

theorem Scanned.testMiss (m : Scanned t u R x r a) (choice : post a=none) :
    test x (.le 92 1) := by
  have win := m.answer
  rw [choice] at win
  unfold PortZero.answer PortZero.pair at win
  split at win
  · change x.index 92≤x.index 1;omega
  contradiction

structure StableRead (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ i=106 ∨ i=107 ∨ 128≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

def recover (t : Table) :=
  (PortRole.recover t ;;ₚ block [.mov 97 36]) ;;ₚ hop 97 1 24

theorem recoverRun (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) :
    ∃ y,Runs sc u (recover t) x y (147*physical u.n+40) ∧
      StableRead x y ∧ y.index 97=R+24*physical u.n := by
  obtain ⟨b,g,q,h,_⟩ := PortRole.recoverRun sc sp
  let c := setI b 97 (b.index 36)
  let y := jumped c 97 24 (c.index 1)
  have d : c.index 1=physical u.n := (q.same 1 (by decide)).trans dim
  refine ⟨y,((g.seq (straight sc u b [.mov 97 36])).seq
    (hopRun sc u c 97 1 24 (by decide) (by decide) (by decide))).mono ?_,
    ⟨?_,q.val,q.field,q.res⟩,?_⟩
  · rw [d];simp only [PortScanMeta.fee,List.length_cons,List.length_nil];omega
  · intro i b
    unfold y jumped c
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]
    exact q.same i (by omega)
  change b.index 36+c.index 1*24=_
  rw [h,ar.first,d,Nat.mul_comm _ 24]

def color (t : Table) := (capture ;;ₚ recover t) ;;ₚ PortOrder.look

theorem Scanned.colorRun (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (m : Scanned t u R x r f.desk) (wide : 128≤header t)
    (choice : post f.desk=some (i,j)) :
    ∃ y,Runs sc u (color t) x y (410*physical u.n+53) ∧
      Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ ∧
      Surface t u R y r f.desk ∧ Branch f.desk i j (y.index 36) ∧
      y.index 37=1 ∧ pair y=(i,j) ∧ y.index 97=R+24*physical u.n ∧ y.value=x.value := by
  obtain ⟨left,right,kind⟩ := contact h.phase.base.armed.ready.live choice
  have geo := m.panel.geo wide
  obtain ⟨b,k,held,eq,res⟩ := h.captured wide geo.1 (m.testHit choice).2 (m.ids _ left) (m.ids _ right)
  obtain ⟨c,l,fr,arr⟩ := recoverRun sc res.prepared.loaded.space res.arena res.prepared.resident.buffer.live.factors.dim
  have p : pair c=(i,j) := by
    rw [PortClockShift.pair,fr.keep 106 (by decide),fr.keep 107 (by decide)];exact eq
  have e : c.index 107=j := congrArg Prod.snd p
  obtain ⟨y,n,g,a36,a37⟩ := PortOrder.lookRun sc u
    ((fr.keep 1 (by decide)).trans res.prepared.resident.buffer.live.factors.dim)
    arr geo.2.2.2 (by rw [e];exact m.panel.bound _ right)
  have sama (z : Nat) (hz : z<10 ∨ 128≤z) : y.index z=x.index z :=
    (g.keep z (by omega) (by omega) (by omega)).trans
      ((fr.keep z (by omega)).trans (held.keep z (by omega)))
  have val := g.val.trans (fr.val.trans held.val)
  have alive : Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ :=
    h.keep ⟨fun i hi _ _=>sama i (by omega),
      fun _ _=>congrFun (g.field.trans (fr.field.trans held.field)) _,
      fun _ _ _=>congrFun val _,g.res.trans (fr.res.trans held.res)⟩
      (fun i low _=>sama _ (by unfold mark at low;omega))
  have sense : Words u.n R y f.desk := by
    intro i l
    exact (sama _ (by unfold bank;omega)).trans (m.panel.words _ l)
  have price : Prices t u y f.desk := by
    intro i h
    rw [key,val]
    exact m.panel.prices i h
  refine ⟨y,((k.seq l).seq n).mono (by omega),alive,
    ⟨PortRefresh.initial alive sense price,
      m.board.copy (fun i lo _=>sama _ (by unfold base at lo;omega)),m.dir⟩,
    ?_,a37,g.pairEq.trans p,(g.keep 97 (by decide) (by decide) (by decide)).trans arr,val⟩
  rw [a36,e,fr.keep _ (by unfold bank;omega),held.keep _ (by unfold bank;omega),
    m.panel.words j right]
  exact kind

#print axioms Scanned.colorRun
end PortStrips
