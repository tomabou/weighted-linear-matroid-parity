import PortEpochClean
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (View)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved rearm rearmFee)
open PortSeat (Hooks Locator)
open PortShadow (Only Signed base)
open PortChart.Exit.Reopen (bud)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)

namespace Clean
open PortRoster (Finger Encoded Shows)
open PortGauge.Reroll (Maps Rebuilt chart)
open PortFreshBank (top)
variable {U₁ U₂ : List Nat}


open PortGauge.Deck (key span)
open PortFreshBank (Space)
open PortGauge.Reroll (dimensions)

open PortGauge.Trim.Yard (under endBox fence)
open PortGauge.Trim.Yard.Files (mirror)
open PortSeat (Locked depot table handle)
variable {ms : Nat→Option Nat} {s₂ : FiveStore.Store F}

theorem Moved.safe (c : Moved t u x y) (p : Plan t u R x rr a)
    (i : Nat) (l : extent t u≤i) (h : i<roof u.n R) : y.index i=x.index i := by
  have n:=Nat.lt_of_lt_of_le p.space.legal.1 p.space.legal.2
  have r:=under p.arena n
  have e:=c.high
  have v:=zone p
  have g:=v.roster
  have m:=v.room
  unfold endBox at r
  exact c.same i (by omega) (by omega) (.inr (by unfold extent at l;omega))

theorem Moved.short (c : Moved t u x y) (p : Plan t u R x rr a)
    (i : Nat) (l : extent t u≤i) (h : i<R+560*physical u.n) : y.index i=x.index i :=
  c.safe p i l (Nat.lt_of_lt_of_le h (fence R (Nat.lt_of_lt_of_le p.space.legal.1 p.space.legal.2)).1)

theorem Moved.band (c : Moved t u x y) (p : Plan t u R x rr a) (i : Nat)
    (l : vault u.n R≤i) (h : i<vault u.n R+16*(physical u.n*physical u.n)) :
    y.index i=x.index i := by
  have g:=(zone p).pool
  have r:=(zone p).start
  exact c.safe p i (by unfold vault at l;omega)
    (Nat.lt_of_lt_of_le h (PortGauge.Trim.Yard.gap R (Nat.lt_of_lt_of_le p.space.legal.1 p.space.legal.2)))

theorem Moved.plan (c : Moved t u x y) (p : Plan t u R x rr a)
    (live : PortClip.Live t u s₂ y) : Plan t u R y rr a := by
  have g:=(zone p).pool
  have r:=(zone p).start
  have v:=(zone p).room
  have n := Nat.lt_of_lt_of_le p.space.legal.1 p.space.legal.2
  have h : 64≤physical u.n := by unfold physical;omega
  have k:=(zone p).roster
  have s:=p.space
  have high:=c.high
  have safe:=s.high
  have table (i : Nat) (hi : i<6) : y.index (archive t u.n+i)=x.index (archive t u.n+i) :=
    c.same _ (by omega) (by omega) (by omega)
  refine ⟨⟨p.arena.above,Nat.le_trans p.arena.safe high,
    (c.short p _ (by omega) (by omega)).trans p.arena.first,
    (c.short p _ (by omega) (by omega)).trans p.arena.last⟩,
    ⟨⟨live.live.dim,(table 1 (by decide)).trans s.pairs,s.small,Nat.le_trans s.room high⟩,
    (table 5 (by decide)).trans s.rank,Nat.le_trans s.high high,s.even,s.legal⟩,live.live.factors.dim,
    p.dir.copy ?_,?_,p.sides,p.clear,p.bound,?_,?_⟩
  · intro i lo up; unfold PortArm.limit at up;unfold mark at lo up
    exact c.short p _ (by omega) (by omega)
  · intro i b
    change i<physical u.n at b
    exact (c.short p _ (by omega) (by omega)).trans (p.encoded i b)
  · intro i b
    have a₀:=p.bound _ b
    rw [c.short p _ (by unfold PortRole.bank;omega) (by unfold PortRole.bank;omega)]
    exact p.words _ b
  intro i m;unfold PortDeadlineMerge.key; rw [c.value];exact p.prices _ m

theorem Moved.authority (c : Moved t u x y) (p : Plan t u R x rr a)
    (b : Authority x u.n R (vault u.n R) w a ms f past) :
    Authority y u.n R (vault u.n R) w a ms f past := by
  have g:=(zone p).pool
  have r:=(zone p).start
  have l:=Nat.mul_le_mul_left (physical u.n) b.space.nonzero
  rw [Nat.mul_comm (physical u.n) 64] at l
  refine ⟨⟨b.distinct,b.short,b.inside,b.unique,?_,?_⟩,b.space,b.dir.copy ?_,b.link,b.keys.move ?_⟩
  · intro k m
    obtain ⟨lo,q,g₀,h⟩:=b.interval m
    refine (b.data k m).move (fun i l u=>c.band p i (by omega) (by omega))
      (fun i l u=>c.band p i (by omega) (by omega)) ?_
    unfold PortGauge.Deck.value
    rw [c.value]
  · intro k m
    have q:=b.address k m
    have len:=b.short
    rw [List.length_reverse] at m
    exact ⟨(c.band p _ (by unfold links;omega) (by unfold links;omega)).trans q.price,
      (c.band p _ (by unfold links;omega) (by unfold links;omega)).trans q.left,
      (c.band p _ (by unfold links;omega) (by unfold links;omega)).trans q.right⟩
  · intro i lo up; unfold PortArm.limit at up;unfold mark at lo up
    exact c.short p _ (by omega) (by omega)
  intro i lo up;unfold mirror at lo
  exact c.band p _ (by omega) (by omega)

theorem Moved.ready (c : Moved t u x y) (v : Valid t u R x s rr w a ms f past)
    (b : PortClip.Live t u s₂ y) : Valid t u R y s₂ rr w a ms f past := by
  have p:=v.plan
  have g:=(zone p).pool
  have r:=(zone p).start
  have l:=v.bank.space.nonzero
  refine ⟨c.plan p b,b,?_,⟨?_,?_⟩,c.authority p v.bank⟩
  · intro i h
    rw [c.short p _ (by unfold PortArm.Donor.bank mark;omega) (by unfold PortArm.Donor.bank mark;omega)]
    exact v.tags i h
  · exact (c.short p _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans v.reg.base
  exact (c.short p _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans v.reg.endAt

#print axioms Moved.ready
end Clean
end PortEpoch.Physical.Reader

