import WordAuditAnchor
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

def bid (z:Sheet F P) (buf:Nat→Nat→Int) (n:Nat) (x:Sheet F P) (j i d:Nat) :=
  centerRow z.book buf n i d-centerRow z.book buf n (x.book.tip j) d

theorem offset (stable:Stable z.book x) (mk:k∈x.book.cs) (valid:¬Sealed x.line x.book k)
    (left:x.book.sets k i=true) (right:x.book.sets k j=true) (h:Nat) :
    relPrice z.book h i + -relPrice z.book h j=H x.book i-H x.book j := by
  have e:=stable.2 _ mk valid _ left
  have f:=stable.2 _ mk valid _ right
  unfold relPrice at *
  grind only

theorem encoded (orig:Ready sc u z) (bank:LowBank sc (grand u) z.book buf)
    (stable:Stable z.book x) (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (valid:¬Sealed x.line x.book k) (child:Child x.book j k)
    (mi:i∈chosen x j) :
    Enc sc (H x.book i-H x.book (x.book.tip j))
      (grade (grand u) (bid z buf (grand u) x j i)) := by
  obtain ⟨h,tip,all⟩:=coverage bank orig stable pre sites valid child
  have l:=(all _ mi).2.2.2.1
  have r:=tip.2.2.2.1
  have dk:=Slice.docket pre.state.mounted.st pre.state.mounted.stock.cab
  have on:=(List.mem_filter.mp mi).2
  rw [Bool.and_eq_true] at on
  have eq:=offset stable sites.mem valid (child.below _ on.1)
    (child.below (x.book.tip j) (dk.both child.key).1) h
  rw [←eq]
  unfold grade bid
  rw [subcode]
  exact ParityPriceRead.add sc l (ParityPriceRead.neg sc r)

theorem anchored (orig:Ready sc u z) (bank:LowBank sc (grand u) z.book buf)
    (stable:Stable z.book x) (pre:Ready sc u x.pre) (sites:Sites pre.state k)
    (valid:¬Sealed x.line x.book k) (child:Child x.book j k) (δ:Lex P) :
    Bids (grand u) sc x δ j (bid z buf (grand u) x j) := by
  obtain ⟨tag,src⟩:=relative pre child.key δ
  intro i mi
  have old:=real_tag pre sites child src mi
  have eq:=ParityPriceDigits.inject sc _ _ (old.symm.trans (encoded orig bank stable pre sites valid child mi))
  have identity:grade (grand u) (tag i)=grade (grand u) (bid z buf (grand u) x j i):=eq
  refine ⟨?_,?_⟩
  · intro d
    by_cases lt:d<grand u
    · have zero:ParityRoute.small (fun _:Nat=>0):=fun _=>(by decide : (-2:Int)≤0 ∧ (0:Int)≤2)
      have same:=ParityRoute.recover (limited z.book buf (grand u) i)
          (limited z.book buf (grand u) (x.book.tip j)) (src i mi).1 zero
          (List.range (grand u)) (by
            rw [tag_zero]
            unfold grade bid at identity
            rw [subcode] at identity
            omega) d (List.mem_range.mpr lt)
      have bound:=(src i mi).1 d
      unfold bid
      omega
    unfold bid
    rw [zero _ _ _ (.inl (by omega)),zero _ _ _ (.inl (by omega))]
    decide
  · change Enc sc _ (grade (grand u) _)
    rw [←identity]
    exact (src i mi).2

theorem belongs (orig:Ready sc u z) (stable:Stable z.book x)
    (pre:Ready sc u x.pre) (sites:Sites pre.state k) (valid:¬Sealed x.line x.book k)
    (child:Child x.book j k) :
    x.book.tip j∈axes z ∧ chosen x j⊆axes z := by
  obtain ⟨mk,mask,_⟩:=stable.1 k sites.mem valid
  have stay (i:Nat) (on:x.book.sets j i=true) : i∈axes z :=
    orig.state.mounted.st.escrow.loc.scope _ mk i (by rw [←mask];exact child.below _ on)
  have dk:=Slice.docket pre.state.mounted.st pre.state.mounted.stock.cab
  refine ⟨stay _ (dk.both child.key).1,?_⟩
  intro i mi
  have on:=(List.mem_filter.mp mi).2
  rw [Bool.and_eq_true] at on
  exact stay i on.1

theorem actual (orig:Ready sc u z) (bank:LowBank sc (grand u) z.book buf)
    (stable:Stable z.book x) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) :
    ∃k δ,t.key=some (k,δ) ∧ x.book.tip j∈axes z ∧ chosen x j⊆axes z ∧
      Bids (grand u) sc x δ j (bid z buf (grand u) x j) := by
  rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,_,won,_,mask⟩
  · exact False.elim (List.not_mem_nil mj)
  obtain ⟨rev,checked⟩:=List.mem_filter.mp mj
  have child:=(mask j (List.mem_reverse.mp rev)).mp checked
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    rename_i _ _ _ _ _ k _
    let pre:=a.before closed
    have valid:¬Sealed x.line x.book k:=by
      intro sealedOk
      have fresh:Sealed x.pre.line x.book k:=by
        unfold Sealed
        rw [trail.structural.1,trail.structural.2.1]
        exact sealedOk
      exact fresh.notFalling sites.pay
    obtain ⟨tip,inside⟩:=belongs orig stable pre sites valid child
    exact ⟨k,δ,rfl,tip,inside,anchored orig bank stable pre sites valid child δ⟩
  | _=>contradiction


def Served (sc:Scalars P) (u:Input F P) (z:Sheet F P) (buf:Nat→Nat→Int) (t:Tick F P) :=
  ∀j∈t.children,∃k δ,t.key=some (k,δ) ∧ t.base.book.tip j∈axes z ∧ chosen t.base j⊆axes z ∧
    Bids (grand u) sc t.base δ j (bid z buf (grand u) t.base j)

theorem phase (p:Phase c₀ ls) (bank:LowBank sc (grand u) c₀.x.book buf) :
    ∀v∈ls,Served sc u c₀.x buf v.tick := by
  have h:=(WordOrbit.Raw.stablePhase p).2
  obtain ⟨D,E,bs,ts,_,trace⟩:=p.trace
  let z:=c₀.x
  have go {ls:List (Invoice F P)} {bs:List Bill} {x y:Sheet F P} {a:Ready sc u x} {D E:Record} {ts:List (Tick F P)} (orig:Ready sc u z)
      (q:WordOrbit.Chain a D y E bs ts ls) (reg:∀v∈ls,Stable z.book v.tick.base) :
      ∀v∈ls,Served sc u z buf v.tick := by
    induction q with
    | stop =>simp
    | cons _ paid issue _ _ _ _ ih =>
      intro v mv
      rcases List.mem_cons.mp mv with rfl|later
      · have atX:=reg _ List.mem_cons_self
        unfold Served
        rw [issue.whereAt] at atX ⊢
        exact fun _ mj=>actual orig bank atX paid issue mj
      exact ih (fun _ h=>reg _ (List.mem_cons_of_mem _ h)) _ later
  exact go c₀.ok trace h

#print axioms phase

#print axioms actual
end Anchor
end WordAudit
