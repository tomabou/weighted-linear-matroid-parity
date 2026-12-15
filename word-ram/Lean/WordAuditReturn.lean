import WordAuditChamber
/-! Release wrappers, including simultaneous preservation of all field
metadata, across two destructive agenda arrays of arbitrary length. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

namespace Portal.Loop
open WordAudit.Foreign.Notify (segments)
open WordRAM.Native.Probe (Lines)

open Joined (Exits exits save reload)
open WordAudit.Foreign.Weave (cycle Template)


open WordRAM.Native.Probe (index set set_index set_ok setpc)
variable {σ τ : State b f} {I : InputROM b f}


open WordAudit.Foreign.Notify (Answer)
open StencilPort (header)
variable {υ : State b f} {out : Exits} {J : File b} {p₁ p₂ len : Nat} {answer : Option Nat}

theorem returned (L : Doors b pc out q) (yes : Small b out.found) (no : Small b out.absent)
    (pre : Start q u (pack x X (pc+2)) n)
    (shown : Arena.Shown C x a.tab N D X σ n)
    (buf : Buffer a.tab S N w D X) (holes : Holes a.tab N D X p₁ p₂ len)
    (push : Native.Run C I q ⟨σ,H⟩ (.step ⟨τ,H⟩) 6) (save : Armed σ τ)
    (op : Native.Run C I q ⟨τ,H⟩ (.step ⟨υ,J⟩) j)
    (ok : Answer υ (pc+78) (pc+83) answer)
    (frame : WordAudit.Foreign.Agenda.Frame τ υ p₁ p₂ len) :
    ∃ ξ, Native.Run C I q ⟨σ,H⟩ (.step ⟨ξ,J⟩) (6+j+5) ∧
      ξ.pc.val=dest out answer ∧ (∀ i,answer=some i→index ξ 20=i) ∧
      Arena.Shown C x a.tab N D X ξ (n+(6+j+5)) ∧
      (∀i, Small b i → (i=8 ∨ i=11 ∨ i=12 ∨ i=13 ∨ 14≤i ∧ i≤16 ∨ 21≤i) → index ξ i=index υ i) := by
  have lim:=L.low
  have site : ∃ pos, Lines b pos (reload (dest out answer)) q ∧ υ.pc.val=pos ∧
      Small b (dest out answer) ∧ (∀ i,answer=some i→index υ 6=i) := by
    cases answer with
    | none => exact ⟨_,L.miss,ok,no,fun _ bad=>nomatch bad⟩
    | some i =>
      exact ⟨_,L.hit,ok.1,yes,by intro h e;cases e;exact ok.2⟩
  obtain ⟨pos,code,atPos,cap,sign⟩:=site
  obtain ⟨ξ,last,pc',eq9,eq6,eq2,got,rest,data,res⟩:=
    pop (C:=C) (I:=I) (H:=J) code atPos (lim.down (by decide)) cap
  have path:=(push.append op).append last
  refine ⟨ξ,path,pc',fun i h=>got.trans (sign i h),⟨?_,data.trans (frame.data.trans
    (save.data.trans shown.data)),res.trans (frame.out.trans (save.result.trans shown.out)),?_⟩,fun i si ok=>rest i si (by omega) (by omega) (by omega) (by omega)⟩
  · intro i si pin
    have hdr:=StencilQuiet.low a.tab
    have l:=buf.live.rptr
    have d:=buf.ptr
    have ⟨h₁,h₂,e₁,e₂⟩:=holes
    have same (k : Nat) (a₁ : 17≤k) (a₂ : k≤19) : index υ k=index τ k :=
      frame.keep _ (lim.down (by omega)) (by omega) (by omega) (by omega)
    refine Eq.trans ?_ (shown.keep i si pin)
    unfold Arena.pinned at pin
    by_cases a : i=2
    · subst i;exact eq2.trans ((same 17 (by decide) (by decide)).trans save.a)
    by_cases b : i=6
    · subst i;exact eq6.trans ((same 18 (by decide) (by decide)).trans save.b₁)
    by_cases c : i=9
    · subst i;exact eq9.trans ((same 19 (by decide) (by decide)).trans save.c)
    rw [rest _ si c b a (by omega),frame.keep i si (by omega) (by omega) (by omega)]
    exact save.keep i si (by omega) a b c
  intro i _
  have before : Arena.Low σ n := by
    intro k
    have e:=shown.low _ k.isLt
    rw [index,show idx b k.val=k from Fin.ext (idx_eq k.isLt)] at e
    exact e
  exact Arena.bound before pre.prog path (idx b i)

#print axioms returned
end Portal.Loop
end WordRAM.FieldCPU
