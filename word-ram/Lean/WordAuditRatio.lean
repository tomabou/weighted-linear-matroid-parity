import WordAuditCycle
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)

open WordGram (Terms combination)
variable {m k j i r b v:Nat}


namespace Anchor
open PortChart.Exit.Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordOrbit.Raw (relPrice Stable LowBank probe)
open ParityConnectGate (Below)
open PortChart.Exit.Doorway (Sites)
variable {w:Books P} {s:Frontline F P} {n:Nat} {f:Nat→Int} {buf:Nat→Nat→Int}

open WordOrbit.Address (axes)
open WordRelative.Source (Phase)
open WordOrbit (Invoice)
variable {bill:Bill} {δ:Lex P} {t:Tick F P} {c₀:Cursor sc u} {ls:List (Invoice F P)}


open PortEpoch.Physical.Sparse (requestDoor bitReal doorBits)
open WordAudit.Foreign.Notify (entry)
def rawMask (u:Input F P) (x:Sheet F P) (k:Nat) :=
  Slice.reals u x.book k (requestDoor x.pre.line x.book x.pages k)
def delta (u:Input F P) (x:Sheet F P) (k:Nat) :=
  Slice.digits x.pre.line.desk.shelf.B (rawMask u x k)

theorem pulse (pre:Ready sc u x.pre) (sites:Sites pre.state k) :
    ParityRoute.small (delta u x k) ∧
    (∀d,¬Ground u x.book k d→delta u x k d=0) ∧
    Enc sc (relPrice x.book k (entry x k)) (grade (grand u) (delta u x k)) := by
  have h:=pre.state.mounted.st
  have dk:Docket x.book:=Slice.docket h pre.state.mounted.stock.cab
  have page:=Doorway.slice pre.state.toRoundInvariant sites.mem sites.pay
  refine ⟨?_,?_,?_⟩
  · intro d
    rcases Slice.trit x.pre.line.desk.shelf.B (rawMask u x k) d with eq|eq|eq <;>
      unfold delta <;> omega
  · intro d off
    unfold delta Slice.digits
    refine ite_eq_right (fun yes=>off ?_)
    exact ⟨(Slice.mem_reals.mp yes).1,(sites.door.reach _ (page.realCount h sites.mem yes)).2⟩
  unfold relPrice
  rw [dk.fromTip sites.mem]
  exact page.code h sites.mem dk pre.state.even pre.state.mounted.free sites.door.gate sites.door.mate

theorem ratio (orig:Ready sc u z) (bank:LowBank sc (grand u) z.book buf)
    (stable:Stable z.book x) (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (valid:¬Sealed x.line x.book k) :
    ∀d<grand u,bid z buf (grand u) x k (entry x k) d=delta u x k d := by
  have mk:k∈x.book.cs:=sites.mem
  obtain ⟨mz,mask,_⟩:=stable.1 _ mk valid
  obtain ⟨h,mh,above,root⟩:=Gauge.Word.common orig.state.mounted.stock.cab.top mz
  have all (i:Nat) (on:x.book.sets k i=true) (tight:Tight sc u x.book k i) :
      Covers sc u z buf h i:=by
    have q:z.book.sets k i=true:=by rw [←mask];exact on
    have r:=root i q
    have old:=inheritAt stable mk valid on tight
    have up:=ascend orig mz old mh above
    exact ⟨mh,above i q,r,extract_center bank orig mh (above i q) r up⟩
  obtain ⟨sm,off,tag⟩:=pulse pre sites
  have en:x.book.sets k (entry x k)=true:=(sites.door.reach _ sites.door.gate).2
  have live:x.book.sets k (x.book.tip k)=true:=(sites.door.reach _ sites.door.terminal).2
  have l:=(all _ en ⟨_,sm,off,tag⟩).2.2.2.1
  have r:=(all _ live (atChild (x:=x.pre) pre mk (.inl rfl))).2.2.2.1
  have e:=ParityPriceRead.add sc l (ParityPriceRead.neg sc r)
  rw [offset stable mk valid en live h] at e
  have eq:=ParityPriceDigits.inject sc _ _ (e.symm.trans tag)
  intro d lt
  have zero:ParityRoute.small (fun _:Nat=>0):=fun _=>(by decide : (-2:Int)≤0 ∧ (0:Int)≤2)
  have same:=ParityRoute.recover (limited z.book buf (grand u) (entry x k))
      (limited z.book buf (grand u) (x.book.tip k)) sm zero (List.range (grand u)) (by
        rw [tag_zero]
        unfold grade at eq
        omega) d (List.mem_range.mpr lt)
  unfold bid
  omega

theorem pair_support (pre:Ready sc u x.pre) (sites:Sites pre.state k) 
    (d:Nat) (lt:d<grand u) (hi:i=2*d ∨ i=2*d+1) :
    i∈bitReal sc u x.pre.line x.book k ↔ delta u x k d≠0 := by
  have h:=pre.state.mounted.st
  have bits:=doorBits pre.state.toRoundInvariant sites.mem sites.pay
  have page:=Doorway.slice pre.state.toRoundInvariant sites.mem sites.pay
  have rw₁:i∈bitReal sc u x.pre.line x.book k ↔ i∈rawMask u x k:=by
    refine (bits.plain i).trans ?_
    exact ⟨fun m=>Slice.mem_reals.mpr ⟨sites.real m.2,List.mem_cons_of_mem _ m.1⟩,
      fun m=>⟨page.realCount h sites.mem m,by omega⟩⟩
  have rw₂:i∈rawMask u x k ↔ 2*d∈rawMask u x k:=by
    rcases hi with rfl|rfl
    · exact Iff.rfl
    exact (page.whole (PortChartClosedPrice.pairOn pre.state.even lt)).symm
  rw [rw₁,rw₂]
  unfold delta Slice.digits ForestLine.coeff ParityGrowth.sign
  by_cases e:2*d∈rawMask u x k
  · rw [ite_eq_left e]
    split <;> exact iff_of_true e (by decide)
  rw [ite_eq_right e]
  exact iff_of_false e (fun h=>h rfl)

open WordRAM
open WordAudit.Foreign (flat)
variable {M:Mem b} {mapping:Coord→Option Nat} {name:Nat→Nat} {top:Nat}

structure Witness (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (k:Nat) (M:Mem b) (name:Nat→Nat) : Prop where
  price:∀d<grand u,WordRAM.get M .digit (name (entry x k)) d 0-
    WordRAM.get M .digit (name (x.book.tip k)) d 0=delta u x k d
  unit:∀d<grand u,∀i,i=2*d ∨ i=2*d+1→
    (i∈bitReal sc u x.pre.line x.book k ↔
      WordRAM.get M .digit (name (entry x k)) d 0≠WordRAM.get M .digit (name (x.book.tip k)) d 0)

theorem visible (orig:Ready sc u z) (bank:LowBank sc (grand u) z.book buf)
    (pin:Pinned z x name top) (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (valid:¬Sealed x.line x.book k)
    (map:∀d<grand u,mapping (d,0)=some d)
    (table:Radix.Ready M (axes z).length (grand u)
      (flat (matrix z buf (grand u) mapping)) (grand u)) :
    Witness sc u x k M name := by
  obtain ⟨mz,mask,_⟩:=pin.roots.1 k sites.mem valid
  have read (i:Nat) (on:x.book.sets k i=true) (d:Nat) (lt:d<grand u) :
      WordRAM.get M .digit (name i) d 0=centerRow z.book buf (grand u) i d:=by
    have m:=orig.state.mounted.st.escrow.loc.scope _ mz i (by rw [←mask];exact on)
    rw [pin.hold _ sites.mem valid _ on,table.cell _ ((WordOrbit.Address.start z).lt _ m) _ lt,
      flat,matrix_get m,map _ lt]
    rfl
  have price (d:Nat) (lt:d<grand u) :
      WordRAM.get M .digit (name (entry x k)) d 0-
        WordRAM.get M .digit (name (x.book.tip k)) d 0=delta u x k d:=by
    rw [read (entry x k) (sites.door.reach _ sites.door.gate).2 _ lt,
      read (x.book.tip k) (sites.door.reach _ sites.door.terminal).2 _ lt]
    exact ratio orig bank pin.roots pre sites valid d lt
  refine ⟨price,?_⟩
  intro d lt i pos
  rw [pair_support pre sites d lt pos,←price _ lt]
  omega

theorem signal (orig:Ready sc u z) (bank:LowBank sc (grand u) z.book buf)
    (pin:Pinned z x name top) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (key:t.key=some (k,δ))
    (map:∀d<grand u,mapping (d,0)=some d)
    (table:Radix.Ready M (axes z).length (grand u)
      (flat (matrix z buf (grand u) mapping)) (grand u)) :
    Witness sc u x k M name := by
  rcases issue.origin with ⟨rfl,_⟩|⟨l,d,rfl,_,won,_,_⟩
  · contradiction
  cases Option.some.inj key
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    refine visible orig bank pin (a.before closed) sites ?_ map table
    intro sealedOk
    apply Sealed.notFalling _ sites.pay
    unfold Sealed
    rw [trail.structural.1,trail.structural.2.1]
    exact sealedOk
  | _=>contradiction

#print axioms signal
#print axioms pair_support
#print axioms ratio
end Anchor
end WordAudit
