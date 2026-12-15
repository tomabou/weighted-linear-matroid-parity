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


def Marked (s:Frontline F P) (i:Nat) :=
  ∃d,s.mark (s.desk.s.g.block i)=some d ∧ s.desk.s.g.role d=.plus

theorem gate (st:Station sc u s w)
    (cand:s.desk.s.candidate i=true)
    (off:s.desk.s.g.role i≠.plus) (no:¬Marked s i) :
    ∃r,s.desk.s.prev (s.desk.s.g.block i)=some r ∧ s.desk.s.g.role r=.plus ∧
      s.desk.s.g.h i+s.desk.s.g.h r=0 := by
  have live:=st.armed.ready.live
  obtain ⟨j,pos,same⟩:=live.active i cand
  have exterior:s.desk.s.Exposed (s.desk.s.g.block j) i:=⟨cand,same.symm⟩
  have parent:s.desk.s.prev (s.desk.s.g.block j)≠none:=by
    rcases live.book.card _ pos with ⟨n,forward⟩|⟨z,n,back⟩
    · rcases (forward.ports i).mp exterior with p|⟨p,_⟩
      · exact False.elim (off ((forward.names i).mp p).1)
      exact p
    exact back.parent
  obtain ⟨r,prev⟩:=Option.ne_none_iff_exists'.mp parent
  obtain ⟨send,_,minus,tight⟩:=live.book.parent _ _ pos prev
  have entrance:=live.book.entrance pos prev
  have face:=st.armed.ready.active _ _ pos prev
  have enter:i=s.desk.s.gate (s.desk.s.g.block j):=by
    cases mark:s.mark (s.desk.s.g.block j) with
    | none=>
      rw [mark] at face
      obtain ⟨x,_,_,tiny⟩:=face
      have a:=(tiny _ (live.bound _ cand)).mp same.symm
      have b:=(tiny _ (live.live pos)).mp rfl
      have c:=(tiny _ (live.bound _ entrance.1)).mp entrance.2
      have x:i≠j:=by intro e;exact off (e.symm ▸ pos)
      have y:s.desk.s.gate (s.desk.s.g.block j)≠j:=by intro e;exact minus (e.symm ▸ pos)
      grind only
    | some d=>
      rw [mark] at face
      have flag:s.desk.s.g.role d≠.plus:=fun h=>no ⟨d,by rw [←same,mark],h⟩
      have key:s.desk.s.entry j=d:=face.2.resolve_right (fun h=>flag (h.1.symm ▸ pos))
      have md:=mark
      rw [←key] at md
      change s.mark (s.desk.s.g.block j)=some (s.desk.s.gate (s.desk.s.g.block j)) at md
      apply Classical.byContradiction
      intro sep
      have role:=st.ports.sweep _ _ md _ (live.bound _ cand) same.symm sep (.inl cand)
      have neg:=live.notIdle entrance.1
      cases e:s.desk.s.g.role (s.desk.s.gate (s.desk.s.g.block j)) with
      | plus=>exact minus e
      | idle=>exact neg e
      | minus=>rw [e] at role;exact off role
  exact ⟨r,by rw [←same,prev],send,by rw [enter];grind only⟩

#print axioms gate
end WordOrbit.Raw.Birth
