import WordGaugeCenters
import WordGaugeTable
/-! Permanence of every relative true height on a surviving unsealed
mask, including a simultaneous retirement/reclip. Relative values at
idle discovery can therefore use the original price table. -/
namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}

open WordOrbit.Address (axes)
open WordSize (now)
open ParityBud
open WordRelative.Source WordRelative
variable {w₀ : Books P} {ls : List (Invoice F P)} {ts : List (WordAudit.Tick F P)}
  {c₀ : Cursor sc u}

theorem fuseH (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d))
    (m : k∈s.desk.shelf.axes) :
    H (w.fuse s i j t d) k=H w k := by
  unfold Books.fuse
  dsimp only
  cases s.desk.route s.mark (s.desk.indexedFork i j) with
  | fuse => exact oldHeight w fr m
  | scrub | swing => rfl

theorem editH (s : Frontline F P) (w : Books P) (m : k∈s.desk.shelf.axes) :
    H (w.next s) k=H w k := by
  unfold Books.next
  cases s.desk.meet with
  | none=>rfl
  | some p=>exact fuseH (s.desk.fresh _) m

theorem preserveH (p : Debit a D y E b) (mk : k∈y.book.cs)
    (off : ¬Sealed y.line y.book k) (on : y.book.sets k i=true) :
    ∃δ,H y.book i=H (shifted x.line x.book δ) i ∧
      H y.book (tip y.book k)=H (shifted x.line x.book δ) (tip y.book k) := by
  obtain ⟨old,mask,link⟩:=advance p (start _ _) k mk off
  have orig := a.state.mounted.st
  have dk:=Slice.docket orig a.state.mounted.stock.cab
  have act : x.book.sets k (tip y.book k)=true := by
    unfold tip
    rw [mask,link]; exact (dk.both old).1
  rw [mask] at on
  suffices ∃δ,∀j,x.book.sets k j=true → H y.book j=H (shifted x.line x.book δ) j by
    obtain ⟨δ,v⟩:=this
    exact ⟨δ,v _ on,v _ act⟩
  have mem := fun j m=>orig.escrow.loc.scope _ old j m
  clear act on link mask
  cases p.event with
  | edit sel _ =>
    refine ⟨0,?_⟩; rw [zeroTick];exact fun j m=>editH _ _ (mem j m)
  | join hit same fr _ =>
    refine ⟨0,?_⟩;rw [zeroTick];exact fun j m=>fuseH fr (mem j m)
  | rise =>
    refine ⟨0,?_⟩;rw [zeroTick];exact fun _ _=>rfl
  | @pulse δ _ trail _ _ =>
    obtain ⟨e,m,_⟩:=trail.structural
    refine ⟨δ,fun j _=>?_⟩
    change H (x.book.tick x.pre.line.desk x.pre.line.mark δ) j=_
    simp only [shifted,Books.tick,velocity,e,m]
  | @release δ l q t d r E closed trail clean same names evt cap rel paid =>
    obtain ⟨e,m,_⟩:=trail.structural
    let next := x.book.tick x.pre.line.desk x.pre.line.mark δ
    let rest := Station.forgetKey next r
    have oldH (j : Nat) : H rest j=H (shifted x.line x.book δ) j := by
      have eq : next=shifted x.line x.book δ := by
        simp only [next,shifted,Books.tick,velocity,e,m]
      rw [←eq]
      change next.p j-depthAt rest j=next.p j-depthAt next j
      rw [show depthAt rest j=depthAt next j from Station.eraseDepth rel.zero j]
    have keep : k∈rest.cs := (rel.afterCap mk).resolve_right off
    change ∃δ,∀j,x.book.sets k j=true → H q.result.book j=H (shifted x.line x.book δ) j
    refine ⟨δ,fun j mj=>?_⟩
    obtain ⟨pre,r,y,xs,app,tree,_,_,_,_,cold,hot⟩ := rel.split.detail
    cases c : q.result.spent with
    | false => rw [(cold c).2.1]; exact oldH j
    | true =>
      obtain ⟨_,_,fr,_,book,_⟩ := hot c
      rw [book,oldHeight _ fr (app.escrow.loc.scope _ keep _ mj)]
      exact oldH j

def relPrice (w : Books P) (k i : Nat) := H w i-H w (tip w k)
theorem preserveRel (p : Debit a D y E b) (mk : k∈y.book.cs)
    (off : ¬Sealed y.line y.book k) (on : y.book.sets k i=true) :
    relPrice y.book k i=relPrice x.book k i := by
  obtain ⟨δ,act,ent⟩:=preserveH p mk off on
  obtain ⟨old,mask,link⟩:=advance p (start _ _) k mk off
  have orig := a.state.mounted.st
  have dk:=Slice.docket orig a.state.mounted.stock.cab
  have eq : tip y.book k=tip x.book k := by unfold tip;rw [mask,link]
  rw [mask] at on
  obtain ⟨d,own⟩:=orig.ports.cover k old
  rw [relPrice,relPrice,act,ent,eq,shifted,innerHeight orig.ports orig.escrow.toNetwork old own on δ,
    innerHeight orig.ports orig.escrow.toNetwork old own (dk.both old).1 δ]
  grind only


def Stable (w₀ : Books P) (x : Sheet F P) :=
  Inherited w₀ x.line x.book ∧ ∀ k∈x.book.cs,¬Sealed x.line x.book k →
    ∀i,x.book.sets k i=true → relPrice x.book k i=relPrice w₀ k i

theorem Stable.advanceStep (h : Stable w₀ x) (p : Debit a D y E b) : Stable w₀ y := by
  refine ⟨advance p h.1,?_⟩
  intro k mk off i on
  obtain ⟨old,mask,_⟩:=advance p (start _ _) k mk off
  have free : ¬Sealed x.line x.book k := by
    intro v
    let sub := {x.book with cs:=x.book.cs.filter (fun j=>j≠k)}
    have prev : Inherited sub x.line x.book := by
      intro j m o
      have ne : j≠k := by intro e;subst j;exact o v
      exact ⟨List.mem_filter.mpr ⟨m,decide_eq_true ne⟩,rfl,rfl⟩
    have e : k∈x.book.cs.filter (fun j=>j≠k) := (advance p prev k mk off).1
    simp at e
  exact (preserveRel p mk off on).trans (h.2 k old free i (by rwa [mask] at on))

theorem stableAll (p : Chain a D y E bs ts ls) (h : Stable w₀ x) :
    Stable w₀ y ∧ ∀r∈ls,Stable w₀ r.tick.base := by
  induction p with
  | stop=>exact ⟨h,by simp⟩
  | cons _ paid issued _ _ _ rest ih=>
    obtain ⟨last,all⟩:=ih (h.advanceStep paid)
    refine ⟨last,?_⟩
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · simp only [issued.whereAt];exact h
    exact all _ m

theorem stablePhase (p : Phase c₀ ls) :
    Stable c₀.x.book (contactAt c₀).x ∧ ∀r∈ls,Stable c₀.x.book r.tick.base := by
  obtain ⟨D,E,bs,ts,t,c⟩:=p.trace
  exact stableAll c ⟨start _ _,fun _ _ _ _ _=>rfl⟩

#print axioms stablePhase
#print axioms preserveRel
end WordOrbit.Raw
