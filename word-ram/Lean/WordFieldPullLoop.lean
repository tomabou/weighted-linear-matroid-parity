import WordFieldPullStep
namespace WordRAM.FieldCPU.Pull
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

theorem along (p : Segment (ParityCode.code (erase q) sc u) x y j)
    (pre : Start q u x n) (space : Small b (n+j)) :
    Start q u y (n+j) ∧ ∀ {o k}, Native.Run C (env C u weights) q (state C H y) o k →
      Native.Run C (env C u weights) q (state C H x) o (j+k) :=
  ⟨(carry (C:=C) (H:=H) (weights:=weights) (o:=.abort) (k:=0) p pre space).1,
    fun {_ _} run=>(carry p pre space).2 run⟩

def price (k : Nat) := 26*k+1

variable (layout : Site q pc)
include layout

theorem drain (sc : Scalars P) (h : Reader H α d k) (st : Start q u x n)
    (pos : x.pc=pc+5) (zero : x.index 2=0) (cur : x.index 8=k)
    (dbl : x.index 9=2*k) (lo : 12≤x.index 7) (cap : Small b (n+price k)) :
    ∃ (y : Ctrl F P) (L : File b) (j : Nat), j≤price k ∧ y.pc=pc+14 ∧
      Step x y (x.index 7) (keys α k) ∧ Start q u y (n+j) ∧
      Native.Run C (env C u weights) q (state C H x) (.step (state C L y)) j := by
  induction k generalizing x H n with
  | zero =>
    have s0 : ParityCode.code (erase q) sc u x=.step (jump x (pc+14)) := by
      rw [ParityCode.code,pos,erased,layout 5 (by decide)]
      change ParityCode.decode sc u x (.le (.reg 8) (.reg 2) (pc+14))=_
      simp [ParityCode.decode,Adr.atReg,cur,zero,jump]
    have room:=cap.down (Nat.le_add_right n (price 0))
    have size : Size b u x :=
      ⟨room.down st.rows,room.down st.pairs,room.down st.columns,room.down st.moves.1,
        fun i=>room.down (st.moves.2 i)⟩
    have sn : Start q u (jump x (pc+14)) (n+1):=
      (along (C:=C) (H:=H) (weights:=weights) (.go s0 (.stay _)) st cap).1
    exact ⟨jump x (pc+14),H,1,by decide,rfl,⟨⟨fun _ _ _ _ _=>rfl,rfl⟩,rfl,trivial⟩,sn,
      .one (FieldCPU.single s0 size (room.down st.prog))⟩
  | succ k ih =>
    obtain ⟨a,r₁,p₁,m₁,m₂,g,f⟩ := down (sc:=sc) (u:=u) layout pos zero cur dbl
    obtain ⟨s₁,t₁⟩:=along (C:=C) (weights:=weights) (H:=H) r₁ st
      (cap.down (by unfold price;omega))
    obtain ⟨s₂,r₂⟩:=probe (C:=C) (weights:=weights) layout h s₁ p₁ m₁
      (cap.down (by unfold price;omega))
    let v:=jump a (dest pc (Pulse.even (α k)))
    obtain ⟨y,i,r₃,le,p₃,e₁,e₂,o⟩:=save (sc:=sc) (u:=u) (x:=v) (yes:=Pulse.even (α k))
      layout rfl m₂ (by change 12≤a.index 7;omega)
    obtain ⟨s₃,t₃⟩:=along (C:=C) (weights:=weights) (H:=mark H k) r₃ s₂
      (cap.down (by unfold price;omega))
    have fx : Step x y (x.index 7) (hit k (Pulse.even (α k))) := by
      rw [←g]
      refine ⟨⟨?_,o.same.trans f.same⟩,o.endAt,o.stored⟩
      intro j h₁ h₂ h₃ l
      exact (o.fixed j h₁ h₂ h₃ l).trans (f.fixed j h₁ h₂ h₃ (by omega))
    have h₀ : y.index 2=0:=(fx.fixed _ (by decide) (by decide) (by decide) (by omega)).trans zero
    obtain ⟨z,L,j,sz,pz,step,s₄,t₄⟩:=ih h.next s₃ p₃ h₀ (e₁.trans m₁) (e₂.trans m₂)
      (by rw [fx.endAt];omega) (cap.down (by unfold price;omega))
    rw [fx.endAt] at step
    exact ⟨_,_,4+(19+(i+j)),by unfold price at *;omega,pz,fx.chain step lo,
      by rw [show n+(4+(19+(i+j)))=n+4+19+i+j by omega];exact s₄,t₁ (r₂.append (t₃ t₄))⟩

#print axioms drain
end WordRAM.FieldCPU.Pull
