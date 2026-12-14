import PortSeedPair
import PortSeedTwice
import PortSeedArrange
import PortSeedPad
import PortRefreshBanks

/-! Reinterpret the fixed tournament size parameter on the same RAM.
No active raw label is assigned an ordinal. -/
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
open PortClip (Encounter Offered)
variable {ys : List Nat}
open PortSignedCap (Pack Placement BankSafe Advanced beforeContact contactTime)
open PortChart.Exit (Network Ports)
open RollKernel (Recipe)
open PortNativePC (beginAt)
open PortTracked (body)
open PortController (step)
open ParityGuard (Closed)
variable {slots : Nat→Nat} {e : Nat×Nat} {δ : Lex P} {K : Nat}
open PortRecordScale (Source)
open PortRecordArena (Zone)
open PortRecordStart (senders)
open PortBill (lines)
abbrev zone (t : Table) (u : Input F P) (R : Nat) :=
  PortSeedPair.area (8*u.n) (heap (physical u.n) R) (queueBase t u)

abbrev Wide (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P)
    (a : Desk F P) (cap : Option (Lex P)) :=
  PortSeedPair.Plan x (8*u.n) (heap (physical u.n) R) (queueBase t u)
    (mouths u.n a cap true) (mouths u.n a cap false)

def widen := block [.mov 35 1,.lit 38 0] ;;ₚ inflate

def controls (i : Nat) := (i<58∧i≠1∧i≠11∧i≠35∧i≠38) ∨ 97≤i

structure WideFrame (n R : Nat) (x y : Ctrl F P) : Prop extends
    PortSeedPair.Frame x y (cold n R) (clones n R) controls where
  save : y.index 35=physical n
  scale : y.index 1=64*(8*n)

theorem widenRun (sc : Scalars P) (u : Input F P) (R : Nat) (dim : x.index 1=physical u.n) :
    ∃ y,Runs sc u widen x y (11*physical u.n+6) ∧ WideFrame u.n R x y := by
  let b : List Atom := [.mov 35 1,.lit 38 0]
  let z := after sc x b
  obtain ⟨y,c,k,m,f,s₀,t₀⟩ := inflateRun sc u z dim rfl
  refine ⟨y,((straight sc u x b).seq c).mono (by change 2+_≤_;omega),⟨?_,s₀,f,t₀⟩,
    (m _ (by decide) (by decide) (by decide)).trans dim,k⟩
  intro i hi _
  unfold controls at hi
  rw [m _ (by omega) (by omega) (by omega)]
  simp [z,b,after,act,setI,put,show i≠35 by omega,show i≠38 by omega]

theorem Plan.wide (h : Plan t u R x r a) (g : Filled t u R x a cap trees)
    (wide : 128≤header t) (bound : a.shelf.axes.length≤4*(8*u.n))
    (f : WideFrame u.n R x y) : Wide t u R y a cap := by
  have geo := h.geo wide
  have lo := g.send.low
  have mid := g.send.mid
  have eq := g.send.link
  have stop := g.send.stop
  have hi := g.send.high
  have raw := g.high
  have hn := h.space.legal
  have sep : heap (physical u.n) R≤cold u.n R := by unfold heap cold;omega
  have low : 101≤heap (physical u.n) R := by unfold heap;omega
  have keep (i) (e : i=23 ∨ (27≤i ∧ i≤30) ∨ i=97 ∨ (100≤i ∧ i<heap (physical u.n) R)) :
      y.index i=x.index i := f.keep _ (by unfold controls;omega) (by omega)
  have advance := keep 97 (by omega)
  have query := (keep 23 (by omega)).trans g.pointer
  have pos : 0<8*u.n := by omega
  have start : 100≤y.index 23 := by omega
  have room : y.index 23+64*(8*u.n)≤y.index 97 := by unfold heap at raw; omega
  have a₁ := keep 27 (by omega)
  have a₂ := keep 28 (by omega)
  have a₃ := keep 29 (by omega)
  have a₄ := keep 30 (by omega)
  obtain ⟨fr,sr⟩ := h.mouths cap true
  obtain ⟨fc,sc₀⟩ := h.mouths cap false
  refine ⟨⟨pos,f.scale,start,room,by decide,by decide,by omega,by omega,
    ?_,?_,fr,sr⟩,⟨pos,f.scale,start,room,by decide,by decide,by omega,by omega,
    ?_,?_,fc,sc₀⟩,advance.trans raw,query,low,Nat.le_trans (h.boundLanes g) bound⟩
  · rw [a₁,a₂];exact mid
  · rw [a₁];exact g.send.rows.copy (fun _ _ _=>keep _ (by unfold PortRefresh.mouths at *;omega))
  · rw [a₃,a₄];exact stop
  · rw [a₃];exact g.send.cols.copy (fun _ _ _=>keep _ (by unfold PortRefresh.mouths at *;omega))

#print axioms widenRun
#print axioms Plan.wide

end PortRefresh
