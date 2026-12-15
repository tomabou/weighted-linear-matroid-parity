import WordFieldBirthOpen
namespace WordOrbit.Raw.Birth
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T:TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t r : Nat} {δ : Lex P} {c : Cutout}
open WordOrbit.Address (axes)
open WordSize (now)
open ParityBud BoardCalendar BoardWalk
open WordRelative.Source WordRelative


def Exposed (s v:Frontline F P) (i:Nat) :=
  i∈s.desk.shelf.axes ∧ (s.desk.s.candidate i=true ∨ s.desk.s.g.role i=.idle) ∧
  v.desk.s.g.h i=s.desk.s.g.h i ∧ v.desk.s.origin=s.desk.s.origin

theorem rise (st:Station sc u s w) (hit:s.desk.discover=some (j,k))
    (pos:(s.rising j k).desk.s.g.role i=.plus)
    (off:s.desk.s.g.role i≠.plus) : Exposed s (s.rising j k) i:=by
  have live:=st.armed.ready.live
  obtain ⟨_,_,idle,_,edge⟩:=live.discovered hit
  have on:=(Shelf.places live.sparse edge).2
  obtain ⟨rest,_⟩:=st.armed.ready.rest _ on idle
  change (s.desk.s.wake _ j k).g.role i=_ at pos
  simp only [Book.wake] at pos
  have site:(s.pool k).site i:=by
    unfold Roster.site
    split at pos
    · split at pos
      · rename_i e
        unfold Roster.send at e
        split at e
        · exact .inr e
        exact .inl e
      contradiction
    contradiction
  exact ⟨(rest.live _ site).1,.inr (st.armed.quiet k on idle _ site),rfl,rfl⟩

theorem join (st:Station sc u s w) (fr:s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork j k) t d))
    (pos:(s.fuseAt j k t d).desk.s.g.role i=.plus)
    (off:s.desk.s.g.role i≠.plus) : Exposed s (s.fuseAt j k t d) i:=by
  unfold Frontline.fuseAt at pos ⊢
  dsimp only at pos ⊢
  cases e:s.desk.route s.mark (s.desk.indexedFork j k) with
  | scrub=>rw [e] at pos;exact False.elim (off pos)
  | swing r l=>
    rw [e] at pos
    change (s.desk.s.reorient r).g.role i=_ at pos
    simp only [Book.reorient] at pos
    have hit:s.desk.s.candidate i=true:=by
      split at pos
      · split at pos
        · rename_i on;exact on.1
        contradiction
      contradiction
    exact ⟨st.armed.ready.live.bound _ hit,.inl hit,rfl,rfl⟩
  | fuse=>
    rw [e] at pos
    change (s.desk.s.fold (s.desk.indexedFork j k) t d).g.role i=_ at pos
    have hit:=(foldAxis pos).resolve_right off
    have on:=st.armed.ready.live.bound _ hit
    exact ⟨on,.inl hit,(Book.oldAxis fr on).1,rfl⟩

theorem editStep (st:Station sc u s w) (sel:s.next=some v)
    (pos:v.desk.s.g.role i=.plus) (off:s.desk.s.g.role i≠.plus) : Exposed s v i:=by
  unfold Frontline.next at sel
  cases yes:s.desk.meet with
  | none=>
    rw [yes] at sel
    cases hit:s.desk.discover with
    | none=>simp [hit] at sel
    | some pair=>
      obtain ⟨j,k⟩:=pair
      simp only [hit,Option.some.injEq] at sel
      subst v
      exact rise st hit pos off
  | some pair=>
    obtain ⟨j,k⟩:=pair
    simp only [yes] at sel
    split at sel
    · rw [←Option.some.inj sel] at pos ⊢
      exact join st (s.desk.fresh _) pos off
    contradiction

theorem exposed (tr:Debit a D y E b) (pos:y.line.desk.s.g.role i=.plus)
    (off:x.line.desk.s.g.role i≠.plus) :
    Exposed x.line y.line i ∨
      (i∈axes x ∧ ∃d,x.line.mark (x.line.desk.s.g.block i)=some d ∧ x.line.desk.s.g.role d=.plus ∧
        H y.book i=H x.book i+(now x-now y)):=by
  have st:=a.state.mounted.st
  cases tr.event with
  | edit e _=>exact .inl (editStep st e pos off)
  | join _ _ fr _=>exact .inl (join st fr pos off)
  | rise _ g=>exact .inl (rise st g pos off)
  | pulse _ trail _ _=>
    change x.pre.line.desk.s.g.role i=_ at pos
    rw [trail.structural.1] at pos
    contradiction
  | @release δ l q t d k E closed trail clean same names evt cap old paid=>
    obtain ⟨e,m,_,ax,_⟩:=trail.structural
    have price:=(WordRelative.release old evt same names).origin
    rw [e] at price
    have h:=opening old evt same names pos (by rw [e];exact off)
    rw [ax,e,m] at h
    right
    obtain ⟨mi,r,md,pr,eq⟩:=h
    refine ⟨mi,r,md,pr,?_⟩
    change H q.result.book i=H x.book i+(x.line.desk.s.origin-q.result.front.desk.s.origin)
    change H q.result.book i=H x.book i+δ at eq
    rw [price,eq];grind only

#print axioms exposed
end WordOrbit.Raw.Birth
