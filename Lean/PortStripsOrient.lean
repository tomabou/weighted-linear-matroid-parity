import PortStripsPin
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 490000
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

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}

def locA : List Word := [.mov 38 36,.plus 38 1 32,.mov 41 36,.plus 41 1 280,.plus 41 40 1]
def locB : List Word := [.mov 42 10,.plus 42 40 2,.mov 43 12,.plus 43 40 1]

structure Located (t : Table) (u : Input F P) (R i : Nat) (v : Ctrl F P) : Prop where
  basePtr : v.index 38=base u.n R
  tag : v.index 41=bank u.n R+i
  raw : v.index 40=i
  left : v.index 10=queueBase t u
  sides : v.index 12=extent t u
  one : v.index 16=1

theorem firstLoc (sc : Scalars P)
    (dim : x.index 1=physical u.n) (q : x.index 10=queueBase t u) (l : x.index 12=extent t u)
    (k : x.index 16=1) (root : x.index 36=R) (raw : x.index 40=i) (bound : i<physical u.n) :
    ∃ z,Runs sc u (commands locA) x z (322*physical u.n+8) ∧ Quiet x z ∧ Located t u R i z := by
  let z := endAt x locA
  have m : Quiet x z := by
    simp only [z,locA,endAt,Word.eval,jumped]
    repeat' apply Quiet.set (ok:=by decide)
    exact Quiet.self _
  refine ⟨z,(commandsRun sc u x locA rfl).mono ?_,m,?_,?_,raw,q,l,k⟩
  · change 1+(x.index 1*35+2+(1+(x.index 1*283+2+(x.index 40*4+2+0))))≤_
    rw [dim,raw];omega
  · change x.index 36+x.index 1*32=_
    rw [root,dim,Nat.mul_comm _ 32];rfl
  change x.index 36+x.index 1*280+x.index 40*1=_
  rw [root,dim,Nat.mul_comm _ 280,raw,Nat.mul_one];rfl

theorem secondLoc (sc : Scalars P) (g : Located t u R i x) (bound : i<physical u.n) :
    ∃ z,Runs sc u (commands locB) x z (9*physical u.n+6) ∧ Quiet x z ∧
      Triple t u R i z ∧ z.index 16=1 ∧ z.index 43=extent t u+i := by
  let z := endAt x locB
  have m : Quiet x z := by
    simp only [z,locB,endAt,Word.eval,jumped]
    repeat' apply Quiet.set (ok:=by decide)
    exact Quiet.self _
  refine ⟨z,(commandsRun sc u x locB rfl).mono ?_,m,⟨g.basePtr,g.raw,g.tag,?_⟩,g.one,?_⟩
  · change 1+(x.index 40*5+2+(1+(x.index 40*4+2+0)))≤_
    rw [g.raw];omega
  · change x.index 10+x.index 40*2=_
    rw [g.left,g.raw,Nat.mul_comm _ 2];rfl
  change x.index 12+x.index 40*1=_
  rw [g.sides,g.raw,Nat.mul_one]

def orient (t : Table) := ((pin t ;;ₚ commands locA) ;;ₚ commands locB) ;;ₚ block [.get 43 43]

theorem orientRun (sc : Scalars P) (plan : Plan t u R x r a) (wide : 128≤header t)
    (held : x.index (scratch u.n R)=i) (bound : i<physical u.n) :
    ∃ y, Runs sc u (orient t) x y (554*physical u.n+81) ∧ Quiet x y ∧
      Triple t u R i y ∧ y.index 16=1 ∧ y.index 43=(r i).code := by
  obtain ⟨v,h,f,dim,q,l,k,root,raw⟩ := pinRun sc plan wide held
  obtain ⟨w,l₁,f₁,a₁⟩ := firstLoc sc dim q l k root raw bound
  obtain ⟨z,l₂,f₂,a₂,one,adr⟩ := secondLoc sc a₁ bound
  let y := setI z 43 (z.index (z.index 43))
  have m := (f.trans f₁).trans f₂
  refine ⟨y,(((h.seq l₁).seq l₂).seq (straight sc u z [.get 43 43])).mono (by simp only [List.length_singleton];omega),
    m.set _ (i:=43) (by decide),⟨a₂.baseAt,a₂.fst,a₂.snd,a₂.last⟩,one,?_⟩
  have geo := plan.geo wide
  change z.index (z.index 43)=_
  rw [adr,m.keep _ (by omega),plan.encoded _ bound]

#print axioms orientRun
end PortStrips
