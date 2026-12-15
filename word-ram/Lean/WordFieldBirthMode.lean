import WordFieldBirthAnchor
import WordFieldBirthClock
namespace WordOrbit.Raw.Birth
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T:TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t r : Nat} {δ : ParityPrice.Lex P} {c : Cutout}
open WordOrbit.Address (axes)
open WordSize (now)
open ParityBud BoardCalendar BoardWalk
open WordRelative.Source WordRelative


open WordRAM.Native.Centers (axisPrice chargeBook tinyTip tinyPrice dk)
open WordRAM.Native.Low32.Flat (key key_mem top)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative.Signed (Tiny)
open Affine (oldTip oldTip_exact)

def leftPrice (z:Sheet F P) (i:Nat) (group:Bool):ParityPrice.Lex P :=
  if group then axisPrice z.book i else 0

def rightPrice (z:Sheet F P) (r:Nat) (group:Bool):ParityPrice.Lex P :=
  if group then axisPrice z.book (oldTip z r) else 0

def sponsor (z x:Sheet F P) (i r:Nat) (group:Bool):Prop :=
  if group then x.line.mark (x.line.desk.s.g.block i)=some r ∧ i∈axes z ∧ oldTip z r∈axes z
  else ¬Marked x.line i ∧ x.line.desk.s.prev (x.line.desk.s.g.block i)=some r

structure Packet (sc:Scalars P) (u:Input F P) (z x y:Sheet F P) (i r:Nat) (g:Bool):Prop where
  old:i∈axes x
  src:x.line.desk.s.g.role r=.plus
  use:sponsor z x i r g
  p:Tiny sc u 12 (leftPrice z i g)
  q:Tiny sc u 4 (rightPrice z r g)
  sub:Tiny sc u 12 (leftPrice z i g-rightPrice z r g)
  h:Tiny sc u 4 (offset x r)
  o:Tiny sc u 8 (now y)
  t:Tiny sc u 8 (offset x r+now y)
  fee:offset y i=leftPrice z i g-rightPrice z r g-offset x r-now y-now y

theorem active (a:Ready sc u x) (p:x.line.desk.s.g.role r=.plus):Tiny sc u 4 (offset x r):=by
  let v:x.line.desk.s.Sender:=⟨r,p⟩
  have cat:=a.state.mounted.st.armed.ready.live.book
  have t:=WordRelative.offset cat p
  rw [show WordRelative.relative sc x.line.desk.s r=cat.tree.digit v from funext (WordRelative.exact cat v)] at t
  rw [a.state.folios.correspon.labels] at t
  exact ⟨_,WordRelative.joined t t,fun l=>by have:=cat.tree.bounded v l;omega⟩

theorem packet (a₀:Ready sc u z) (h:Stable z.book x)
    (tr:Debit a D y E b) (mem:i∈birth x y) (engaged:x.line.desk.s.g.role i≠.idle):
    ∃r g, Packet sc u z x y i r g:=by
  have st:=a.state.mounted.st
  obtain ⟨m,neg⟩:=List.mem_filter.mp mem
  have pos:=(membership tr.after).mp m
  have off:x.line.desk.s.g.role i≠.plus:=fun e=>(_root_.of_decide_eq_true neg : i∉plus x) ((membership a).mpr e)
  have tick:=clock tr pos off engaged
  obtain ⟨mi,src⟩:=source a₀ h tr mem
  rcases (src.resolve_left (fun t=>engaged t.1)).2 with ⟨no,r,prev,plus,pay⟩|⟨r,own,plus,pz,pr,pay⟩
  · have small:=tick.resolve_right (fun t=>no ⟨_,t.2.choose_spec.1,t.2.choose_spec.2.1⟩)
    have h:=active a plus
    refine ⟨r,false,⟨mi,plus,⟨no,prev⟩,Tiny.zero _ _ (by decide),Tiny.zero _ _ (by decide),
      ?_,h,small.mono (by decide),h.add small,?_⟩⟩
    · rw [show leftPrice z i false-rightPrice z r false=0 by change (0:ParityPrice.Lex P)-0=0;grind]
      exact Tiny.zero _ _ (by decide)
    change _=(0:ParityPrice.Lex P)-0-_-_-_
    grind only
  have t:=active a plus
  obtain ⟨k,mk,eq,_,cover⟩:=Gauge.Signed.markTop st own
  change x.book.stalk k=r at eq
  have marker:=st.escrow.marks _ _ own
  have home:=(st.escrow.toNetwork.stalk mk).2.1
  rw [eq] at home
  have live:¬Sealed x.line x.book k:=by
    rintro ⟨_,e,me,minus⟩
    have de:=Option.some.inj (own.symm.trans ((congrArg x.line.mark
      (marker.2.1.symm.trans home)).trans me))
    exact Role.noConfusion (plus.symm.trans ((congrArg x.line.desk.s.g.role de).trans minus))
  have on:=(cover i mi).mpr ⟨rfl,fun e=>off (e.symm ▸ plus)⟩
  obtain ⟨m₀,s,l⟩:=h.1 k mk live
  have dest:=oldTip_exact a₀ m₀ (d:=r) (by unfold Books.stalk at eq ⊢;rwa [s,l] at eq)
  rw [s] at on
  have lab:=anchor a₀ m₀ on
  rw [←dest] at lab
  have amt : Tiny sc u 8 (now y) ∧ Tiny sc u 8 (offset x r+now y):=by
    rcases tick with cold|⟨hot,d,tag,_,cost⟩
    · exact ⟨cold.mono (by decide),t.add cold⟩
    have same:=Option.some.inj (tag.symm.trans own)
    subst d
    exact ⟨hot,cost.mono (by decide)⟩
  exact ⟨r,true,⟨mi,plus,⟨own,pz,pr⟩,lab.1,lab.2.1,lab.2.2,t,amt.1,amt.2,pay⟩⟩

#print axioms packet
end WordOrbit.Raw.Birth
