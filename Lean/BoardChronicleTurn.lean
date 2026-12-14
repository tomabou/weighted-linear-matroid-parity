import BoardChroniclePulse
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
open FiveStoreBudget (adds forced)
open PortOuterCalendar (tasks)
open PortPrefix (Extends size)
open PortBill (lines physical)
open PortBufferStart (blank)
open PortEpoch (Account)
variable {V W Z : PortPrefix.Book F P} {pts : List (Sample F P)} {clock : Sample F P}
  {rank rem : Nat} {d' : Record}

open FiveStore (Mat Store Op)
open PortPulseRetire (retired ops)
open PortClip (action released)
open PortCue (sweptBook opcode)
open Sweeper (deck order)
open FiveRoundsWork (Batch Visits)
open FiveBill (touches)
variable {es fs : List (Op F)} {ds : List Nat} {bs : List Batch} {N M J n k₀ : Nat}
  {owner : Nat→Nat} {old cur : Store F}

open Sweeper (Cue Match Realized)
open FiveStore (eval dense width)
open ForestLine (Touch)
open ParityProjection (perform turn)
open PortOwnership (Owned)
variable {a:Desk F P} {target donor root:Nat}



def send (a:Desk F P) (d r i:Nat) : Cue := ⟨!(a.s.g.pos d),d,r,i⟩

theorem shear (v:a.shelf.Sparse) (o:a.Oriented)
    (m:Match a old) (edge:Touch a.shelf.M root donor)
    (eq:eval cur=dense (eval old) ((send a donor root target).code F))
    (l:Nat) (row:l∈a.shelf.rows) (k:Nat) (col:k∈a.shelf.cols) :
    perform a.shelf.M (ParityGuard.create a.s.g donor root target) l k=eval cur l k := by
  rw [eq]
  rcases edge with nz|nz
  · obtain ⟨root,bud⟩ := v.2 _ _ nz
    have side := o.2 _ bud
    simp only [perform,ParityGuard.create,side,Bool.false_eq_true,↓reduceIte,
      ParityProjection.col,send,Cue.code,StencilGraft.op,Bool.not_false,dense,
      FiveStore.colCoeff,List.mem_singleton]
    by_cases eq : k=target
    · subst k
      rw [ite_eq_left rfl,ite_eq_left rfl,m _ row _ col,m _ root _ col,m _ root _ bud,m _ row _ bud]
      exact Sweeper.sign _ _ _ _
    simp only [ite_eq_right eq,m _ row _ col,Semiring.zero_mul,AddCommMonoid.add_zero]
  obtain ⟨bud,root⟩ := v.2 _ _ nz
  have side := o.1 _ bud
  simp only [perform,ParityGuard.create,side,↓reduceIte,
    ParityProjection.col,ParityProjection.turn,send,Cue.code,StencilGraft.op,Bool.not_true,Bool.false_eq_true,dense,
    FiveStore.rowCoeff,List.mem_singleton]
  by_cases eq : l=target
  · subst l
    rw [ite_eq_left rfl,ite_eq_left rfl,m _ row _ col,m _ row _ root,m _ bud _ root,m _ bud _ col]
    exact Sweeper.sign _ _ _ _
  simp only [ite_eq_right eq,m _ row _ col,Semiring.zero_mul,AddCommMonoid.add_zero]

theorem execute (h:Station sc u s w) (actor:owns s.desk s.mark target donor)
    (base:Realized s old) (edge:Touch s.desk.shelf.M root donor) :
    ∃ post,FiveStore.step old ((send s.desk donor root target).code F)=some post ∧
      Owned post (owns s.desk s.mark) ∧ width post=width old ∧
      ∀i∈s.desk.shelf.rows,∀j∈s.desk.shelf.cols,
        perform s.desk.shelf.M (ParityGuard.create s.desk.s.g donor root target) i j=eval post i j := by
  have v:=h.armed.ready.live
  have o:=h.armed.ready.side
  obtain ⟨m,owners⟩:=base
  have free:=owns.anchored h.escrow.toNetwork actor.2
  have claims : PortOwnership.Claims (owns s.desk s.mark) donor [target] := by
    intro k mk
    rw [List.mem_singleton.mp mk]
    exact actor
  have nz : (if !(s.desk.s.g.pos donor) then eval old root donor else eval old donor root)≠0 := by
    rcases edge with x|x
    · obtain ⟨p,q⟩:=v.sparse.2 _ _ x
      simpa [o.2 _ q,←m _ p _ q] using x
    obtain ⟨q,p⟩:=v.sparse.2 _ _ x
    simpa [o.1 _ q,←m _ q _ p] using x
  obtain ⟨post,ok,own,len⟩:=owners.graft owns.unique free claims nz
  exact ⟨post,ok,own,len,shear v.sparse o m edge (FiveStore.step_exact ok)⟩

abbrev turned (s:Frontline F P) (d r:Nat) : Frontline F P :=
  ⟨s.desk.swing d r,s.mark,s.pool⟩

abbrev cleared (s:Frontline F P) (d r:Nat) : Frontline F P :=
  ⟨s.desk.scrub d r,s.mark,s.pool⟩

theorem swing (h:Station sc u s w) (t:s.desk.s.Turning sc i r)
    (key:s.mark (s.desk.s.g.block i)=some i)
    (edge:Touch s.desk.shelf.M r i) (base:Realized s old) :
    ∃post,FiveStore.step old ((send s.desk i r (s.desk.s.entry i)).code F)=some post ∧
      width post=width old ∧ Realized (turned s i r) post := by
  have actor : owns s.desk s.mark (s.desk.s.entry i) i :=
    ⟨t.different,(congrArg _ t.marked.2).trans key⟩
  obtain ⟨post,ok,own,len,new⟩:=execute h actor base edge
  exact ⟨post,ok,len,new,own⟩

theorem scrub (h:Station sc u s w) (p:s.desk.Direct i r)
    (key:s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i))
    (base:Realized s old) :
    ∃post,FiveStore.step old ((send s.desk (s.desk.s.entry i) r i).code F)=some post ∧
      width post=width old ∧ Realized (cleared s i r) post := by
  have live:=h.armed.ready.live
  have ne:i≠s.desk.s.entry i := fun eq=>
    (live.book.parent _ _ p.plus p.parent).2.2.1 ((congrArg _ eq).symm.trans p.plus)
  have actor:owns s.desk s.mark i (s.desk.s.entry i):=⟨ne,key⟩
  have edge:Touch s.desk.shelf.M r (s.desk.s.entry i):=live.links _ _ p.plus p.parent
  obtain ⟨post,ok,own,len,new⟩:=execute h actor base edge
  exact ⟨post,ok,len,new,own⟩

#print axioms swing
#print axioms scrub
end PortChart.Exit.Chronicle
