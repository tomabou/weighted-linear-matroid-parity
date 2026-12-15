import WordGaugeDecodeStep
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

open Ordinary
open WordBootAuxCPU (atPC inst leAt jumpAt)
open WordBootGate (captureAt save ownEnv captured)
open WordBootCursor (bump addAt bump_other bump_read write_other write_read)
open Pane (Directory key address)
open Probe (index)
namespace Decode
variable {f₀ D pc : Nat} {C : Codec F f₀} {I : InputROM b f₀}
  {σ τ υ : State b f₀} {H L : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P} {ct : Ctrl F P}

open Scan (Keep Valid load ptr done loadAt exitAt)
theorem full (loc : Placed b pc prog) (h : Lookup D N s name σ) (v : Scan.Valid σ N D i)
    (mi : i≤N) (a : Progress L H N i s name) :
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+12))) q ∧
      q≤212*(N-i)+2 ∧ Progress L Y N N s name ∧ Keep σ τ ∧ Scan.Valid τ N D N ∧ index τ 12=0 := by
  suffices aux : ∀n,N=i+n →
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+12))) q ∧
      q≤212*(N-i)+2 ∧ Progress L Y N N s name ∧ Keep σ τ ∧ Scan.Valid τ N D N ∧ index τ 12=0
      from aux _ (Nat.add_sub_of_le mi).symm
  intro n
  induction n generalizing H σ i with
  | zero =>
    intro eq
    have : i=N:=by omega
    subst i
    have test:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=10) (c:=11) (dest:=pc+11)
      (show Small b pc from loc.room.down (by omega)) (loc.atCode 0 (by decide))
    rw [v.1,v.2.1,ite_eq_left (Nat.le_refl _)] at test
    have fin:=exitAt (C:=C) (I:=I) (σ:=σ) (H:=H)
      (loc.room.down (show pc+11≤pc+12 by omega)) (loc.atCode 11 (by decide))
    have held (i : Nat) (si : Small b i) (ne : i≠12) :
        labelAt (done σ) (.reg i)=labelAt σ (.reg i):=write_other _ _ (h.reg.down (by decide)) si ne
    exact ⟨_,_,_,.more test (.one fin),by omega,a,⟨fun i s _ n _=>held i s n,rfl,rfl⟩,
      ⟨(held _ (h.reg.down (by decide)) (by decide)).trans v.1,
       (held _ (h.reg.down (by decide)) (by decide)).trans v.2.1,
       (held _ (h.reg.down (by decide)) (by decide)).trans v.2.2⟩,write_read _ _ small_zero⟩
  | succ n ih =>
    intro eq
    obtain ⟨Y,q,run,len,b⟩:=cycle (C:=C) (I:=I) loc h v (by omega) a
    obtain ⟨keep,next⟩:=advance h v (by omega)
    obtain ⟨τ,U,t,rs,c,f,fr,start,last⟩:=ih (h.keep keep) next (by omega) b (by omega)
    exact ⟨τ,U,_,run.append rs,by omega,f,keep.trans fr,start,last⟩

theorem scan (loc : Placed b pc prog) (d : Directory b n D N X s name)
    (disp : Consult.Display C ct X σ n) (model : WordField.Indexed s name t)
    (start : Scan.Valid σ N D 0) (live : Present H.main N s.desk.shelf.axes) (c : Const H.env) :
    ∃τ Y q,Run C I prog (atPC σ H pc) (.step (atPC τ Y (pc+12))) q ∧
      q≤212*N+2 ∧ Progress H Y N N s name ∧ Consult.Display C ct X τ n := by
  have a:=directory d disp model
  obtain ⟨τ,Y,q,r,l,p,k,h,z⟩:=full (C:=C) (I:=I) loc a start (Nat.zero_le _) (initial (s:=s) live c name)
  have hi:=d.hi
  refine ⟨τ,Y,q,r,l,p,?_,k.data.trans disp.data,k.out.trans disp.out,?_⟩
  · intro i si f
    unfold StencilQuiet.Fixed at f
    rw [k.fixed _ si (by omega) (by omega) (by omega),disp.fixed _ si (by unfold StencilQuiet.Fixed;omega)]
  intro i u
  by_cases e : i=11
  · subst i;have q : index τ 11=N:=h.2.1;omega
  by_cases g : i=12
  · subst i;omega
  by_cases l : i=13
  · subst i;have q : index τ 13=Pane.key D N N:=h.2.2
    unfold Pane.key at q;omega
  rw [k.fixed _ (a.reg.down (by omega)) e g l];exact disp.low i u

#print axioms scan
end Decode
end WordRAM.Native.Low32.Chrono
