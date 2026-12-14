import BoardChronicleTiles
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout ParitySenderTrack
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs
open PortLedger (Outside Valid Record UniqueIn)
open PortPulse (Calls pause active make)
open FiveScanOuter (Chain)
variable {o : PortLedger.Outside} {prior : Calls} {δ : Lex P} {new : Record}
open Station (forgetKey)
open BoardCalendar (Log)
variable {z : Frontline F P} {l₀:Log F P} {q:Pocket F P} {a₀:RoundState sc u s w routes storage}
open BoardCalendar (Sample Adjust)
open BoardWalk
open Station (doorRead splitKey splitPool)
/-- Representatives actually scanned by the owner-file reconstruction.
No visibility or itinerary condition is imposed. -/
def FullSeat (u:Input F P) (w:Books P) (k i:Nat) :=
    i%2=0 ∧ i≠tip w k ∧ w.sets k i=true ∧
      ((∃ j,Child w j k ∧ i/2=bud w j/2) ∨
        (i/2<grand u ∧ ∀j,Child w j k→w.sets j i=false))

def AllSeats (u:Input F P) (w:Books P) (k:Nat) (d d':Record) :=
    ∀ L:List Nat,L.Nodup → (∀i∈L,FullSeat u w k i) → dust d'+L.length≤dust d

def Identifies (u:Input F P) (w:Books P) (label:Nat→Nat) (k i x:Nat) :=
    i%2=0 ∧ ((i/2=x ∧ x<grand u) ∨ ∃j,Child w j k ∧ label j=x ∧ i/2=bud w j/2)

theorem Placement.owner (p:Placement u w f label)
    (mi:Identifies u w label k i x) (mj:Identifies u w label k j x) : i=j := by
  obtain ⟨si,fi|⟨a,ma,ea,pa⟩⟩:=mi
  · obtain ⟨sj,fj|⟨b,mb,eb,pb⟩⟩:=mj
    · omega
    have:=p.high _ mb.key
    omega
  obtain ⟨sj,fj|⟨b,mb,eb,pb⟩⟩:=mj
  · have:=p.high _ ma.key
    omega
  have eq:=p.inj _ ma.key _ mb.key (ea.trans eb.symm)
  subst b
  omega

theorem Placement.codeOf (_p:Placement u w f label) (even:u.m%2=0) (m:FullSeat u w k i) :
    ∃ x,Names u w label k x ∧ Identifies u w label k i x := by
  obtain ⟨si,_,on,⟨j,jc,eq⟩|⟨real,off⟩⟩:=m
  · exact ⟨label j,.inr ⟨_,jc,rfl⟩,si,.inr ⟨_,jc,rfl,eq⟩⟩
  have e:2*(i/2)=i:=by omega
  refine ⟨i/2,.inl ⟨⟨?_,e.symm ▸ on⟩,?_⟩,si,.inl ⟨rfl,real⟩⟩
  · rw [graph,PortController.fullLabels u even,List.mem_range]
    have:=PortController.totalColumns u even
    omega
  intro j h
  rw [e]
  exact off j h

theorem Placement.identify (p:Placement u w f label) (even:u.m%2=0)
    (nd:L.Nodup) (h:∀i∈L,FullSeat u w k i) :
    ∃Y:List Nat, L.length=Y.length ∧ Y.Nodup ∧ ∀a∈Y,
      Names u w label k a ∧ ∃i∈L,Identifies u w label k i a := by
  induction L with
  | nil=> exact ⟨[],rfl,.nil,fun _ m=>False.elim (List.not_mem_nil m)⟩
  | cons i l ih=>
    obtain ⟨off,nd⟩:=List.nodup_cons.mp nd
    obtain ⟨Y,len,uniq,key⟩:=ih nd (fun _ m=>h _ (List.mem_cons_of_mem _ m))
    obtain ⟨x,m,a⟩:=p.codeOf even (h i List.mem_cons_self)
    refine ⟨x::Y,by simp only [List.length_cons,len],List.nodup_cons.mpr ⟨?_,uniq⟩,?_⟩
    · intro has
      obtain ⟨j,mj,sj⟩:=(key x has).2
      exact off ((p.owner a sj).symm ▸ mj)
    intro b mb
    rcases List.mem_cons.mp mb with rfl|my
    · exact ⟨m,i,List.mem_cons_self,a⟩
    obtain ⟨t,j,mj,z⟩:=key b my
    exact ⟨t,j,List.mem_cons_of_mem _ mj,z⟩

local notation "out" => debit d (label k)
theorem Active.chargeSeats (p:Active u s w d label) (old:RoundState.Release a₀ l₀ δ t b k q) :
    AllSeats u w k d (out) := by
  have st:=a₀.mounted.st
  have top:=highest st old.mature
  have notNew:label k∉d.out.flatMap Outside.create:=fun m=>
    (p.sealed _ old.mature.1 m).notMature old.mature
  have prior:=p.hist.discharge a₀.even st.escrow.unique p.ready top notNew
  intro L nd has
  obtain ⟨Y,len,nd,slots⟩:=p.hist.place.identify a₀.even nd has
  have bill:=credit p.hist.place p.hist.valid.final old.mature.1 nd (fun i m=>(slots i m).1)
  have room:=prior.paid
  unfold dust
  change (below (FamilyDrop d.last (label k))).length -
      ((out).out.flatMap Outside.sons).length+_ ≤ _
  rw [transfer Outside.sons rfl] at room ⊢
  change (d.out.flatMap Outside.sons).length ≤ (below (FamilyDrop d.last (label k))).length at room
  omega
#print axioms Active.chargeSeats
end PortChart.Exit.Chronicle
