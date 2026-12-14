import BoardChronicleExpiry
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


namespace Active
variable (p:Active u s w d label)
include p
theorem ceiling : issuances d≤2*grand u :=
  Nat.le_trans (PortLedger.placed p.hist.valid.survives) (PortLedger.forest_bound p.hist.valid.final)
theorem removalCeiling : removals d≤2*grand u :=
  Nat.le_trans (PortLedger.placed p.hist.valid.old) (PortLedger.forest_bound p.hist.valid.initial)

theorem shift (δ:Lex P) : Active u (s.shift δ) (w.tick s.desk s.mark δ) d label :=
  ⟨p.hist.keep rfl (fun _ _=>rfl),fun _ m c=>(p.sealed _ m c).shift δ,p.ready⟩

theorem wake (h:Station sc u s w) (hit : s.desk.discover=some (i,j)) :
    Active u (s.rising i j) w d label :=
  ⟨p.hist,fun _ m c=>(p.sealed _ m c).wake h hit,p.ready⟩

theorem fuseAt (state:RoundState sc u s w routes storage)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    ∃ d' label', Active u (s.fuseAt i j t b) (w.fuse s i j t b) d' label' ∧ dust d'=dust d ∧ removals d'=removals d ∧
      issuances d≤issuances d' ∧ ((w.fuse s i j t b).cs≠w.cs→issuances d'=issuances d+1) ∧
      d'.out.length=d.out.length+(issuances d'-issuances d) := by
  have h:=state.mounted.st
  have keep : ∀k∈w.cs,label k∈d.out.flatMap Outside.create→
      Sealed (s.fuseAt i j t b) (w.fuse s i j t b) k :=
    fun _ m e=>(p.sealed _ m e).fuseAt h hit same fr
  let c:=s.desk.indexedFork i j
  by_cases pay : s.desk.route s.mark c=.fuse
  · have live:=h.armed.ready.live
    have f:=live.forkRead hit same
    obtain ⟨r,stem⟩:=h.plain.normal live f (live.found hit).2.2
    have add:=liveIssue p.hist.place h state.mounted.stock.cab state.even f stem fr pay
    have book : w.fuse s i j t b=w.folder s.desk c t b:=by
      change w.respond s.desk c t b (s.desk.route s.mark c)=_
      rw [pay];rfl
    rw [←book] at add
    have line:= Added.standalone (x:=assign (grand u) d) p.ready add.live
    have born:= ((Sealed.bornCase h hit same t b).resolve_left (by rw [add.keys];simp)).2
    have result:=Chronicle.join p.hist add line keep born
    obtain ⟨more,ret,eq⟩:=line.quantity
    refine ⟨_,_,result,eq,ret,by omega,fun _=>more,?_⟩
    rw [more]; simp [append,rise]
  have book : w.fuse s i j t b=w:=by
    change w.respond s.desk c t b (s.desk.route s.mark c)=_
    cases resp : s.desk.route s.mark c with
    | fuse => exact False.elim (pay resp)
    | scrub | swing => rfl
  have result:Active u (s.fuseAt i j t b) (w.fuse s i j t b) d label:=
    ⟨book.symm ▸ p.hist,fun _ m=>keep _ (book ▸ m),p.ready⟩
  exact ⟨_,_,result,rfl,rfl,Nat.le_refl _,fun ne=>False.elim (ne (congrArg Books.cs book)),by simp⟩

theorem next (state:RoundState sc u s w routes storage) (e:s.next=some z) :
    ∃ d' label', Active u z (w.next s) d' label' ∧ dust d'=dust d ∧ removals d'=removals d ∧
      issuances d≤issuances d' ∧ ((w.next s).cs≠w.cs→issuances d'=issuances d+1) ∧
      d'.out.length=d.out.length+(issuances d'-issuances d) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some pair =>
      obtain ⟨i,j⟩ := pair
      simp only [q,Option.some.injEq] at e
      subst z
      exact ⟨_,_,p.wake state.mounted.st q,rfl,rfl,Nat.le_refl _,fun ne=>False.elim (ne rfl),by simp⟩
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact p.fuseAt state m same (s.desk.fresh _)
    simp [same] at e
end Active

#print axioms Active.ceiling
#print axioms Active.next
#print axioms Active.shift
end PortChart.Exit.Chronicle
