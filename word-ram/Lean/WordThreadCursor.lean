import WordThreadHold

/-! Fixed ordinary controller for a three-word partner roster.
Register 27 points at (partner header, negative first row, negative
second row); 28 holds the sender tree root. A null header terminates.
The index is advanced only after a rejection. -/
namespace WordRAM.Native.Consult
open Ordinary Probe ParityCode Lean.Grind FieldCPU ForestLine.Executable Threaded
open StencilRelink (Buffer)
open StencilQuiet (Fixed)
open RollCode (Tape pack)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f pc n k D ret top i j z dest exit r l t w p q : Nat} {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {I : InputROM b f}
  {S : FiveStore.Store F} {prog text : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}

def lead (dest exit : Nat) : List Code :=
  [.ordinary (.lit (.reg 2) 0),
   .ordinary (.mov (.reg 3) (.reg 28)),
   .ordinary (.le (.ptr 27) (.reg 2) exit),
   .ordinary (.mov (.reg 7) (.ptr 27)),
   .ordinary (.inc (.reg 4) (.reg 27)),
   .ordinary (.mov (.reg 5) (.ptr 4)),
   .ordinary (.inc (.reg 4) (.reg 4)),
   .ordinary (.mov (.reg 6) (.ptr 4)),
   .ordinary (.jump dest)]

def repeatAt (dest : Nat) : List Code :=
  [.ordinary (.inc (.reg 27) (.reg 27)),
   .ordinary (.inc (.reg 27) (.reg 27)),
   .ordinary (.inc (.reg 27) (.reg 27)),
   .ordinary (.jump dest)]

def high (σ : State b f) (X : Tape F) := ∀ l, 27≤l → Small b l → index σ l=X.ix l

theorem Saved.high (a : Saved C x X σ n 2) : high σ X :=
  fun l hl sl => a.fixed _ sl (by unfold Fixed;omega) (by omega)

theorem ptrRead (a : Saved C x X σ n 2) (e : index σ j=l)
    (hl : 27≤l) (sl : Small b l) : labelAt σ (.ptr j)=X.ix l := by
  have h : σ.ix (idx b j) = idx b l := Fin.ext (e.trans (idx_eq sl).symm)
  unfold labelAt
  simp only [socket,h]
  exact a.high l hl sl

structure Wrote (σ τ : State b f) (j w : Nat) : Prop where
  value : index τ j=w
  same : ∀ l, Small b l → l≠j → index τ l=index σ l

theorem Wrote.get (a : Wrote σ τ j w) (room : Small b 28)
    (e : index σ l=z) (hl : l≤28) (ne : l≠j) : index τ l=z :=
  (a.same l (room.down hl) ne).trans e

theorem write (L : Lines b pc text prog) (room : Small b 28)
    (a : Saved C x X σ n 2) (pos : σ.pc.val=pc+t)
    {op : Inst} (lt : t<text.length)
    (atOp : text.getD t (.ordinary .abort) = .ordinary op)
    (act : dispatch C I.data σ op = .step (Probe.set σ j w))
    (target : 2≤j ∧ j≤7) (fit : Small b w) (ok : j=7 → w≤n) :
    ∃ τ, Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 ∧ Saved C x X τ n 2 ∧ τ.pc.val=pc+(t+1) ∧
      Wrote σ τ j w := by
  have sj := room.down (show j≤28 by omega)
  refine ⟨Probe.set σ j w,L.issue lt pos atOp act,⟨?_,a.data,a.out,?_,?_⟩,?_,
    set_ok fit,fun l sl ne => set_index sl sj ne⟩
  · intro l sl fl h
    unfold Fixed at fl
    rw [set_index sl sj (by omega)];exact a.fixed l sl fl h
  · intro l hl h
    by_cases e : l=j
    · subst l;rw [set_ok fit];exact ok (by omega)
    rw [set_index (room.down (by omega)) sj e];exact a.low _ hl h
  · intro l hl ll
    rw [set_index (room.down (by omega)) sj (by omega)];exact a.saved l hl ll
  rw [←Nat.add_assoc]
  exact setpc pos (L.cap.down (by omega))

theorem check (L : Lines b pc (lead dest exit) prog) (room : Small b 28)
    (a : Saved C x X σ n 2) (pos : σ.pc.val=pc)
    (cur : X.ix 27=l) (hl : 27≤l) (sl : Small b l) :
    ∃ τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 3 ∧ Saved C x X τ n 2 ∧
      τ.pc.val=(if X.ix l=0 then idx b exit |>.val else pc+3) ∧
      index τ 2=0 ∧ index τ 3=X.ix 28 := by
  have cap : Small b (pc+9) := L.cap
  obtain ⟨ρ,t₀,a₁,p₁,w₁⟩ := write (I:=I) (H:=H) (t:=0) (j:=2) (w:=0)
    (op:=.lit (.reg 2) 0) L room a pos (by simp [lead]) rfl rfl (by decide)
    (room.down (by decide)) (by omega)
  have root := a₁.high 28 (by decide) room
  have e : dispatch C I.data ρ (.mov (.reg 3) (.reg 28)) = .step (Probe.set ρ 3 (X.ix 28)) := by
    change Next.step (Probe.set ρ 3 (index ρ 28)) = _
    rw [root]
  obtain ⟨ζ,t₁,a₂,p₂,w₂⟩ := write (I:=I) (H:=H) (t:=1) L room a₁ p₁
    (by simp [lead]) rfl e (by decide) (by rw [←root];exact (slot ρ _).isLt) (by omega)
  have z := w₂.get room w₁.value (by decide) (by decide)
  have ptr := (a₂.high 27 (by decide) (room.down (by decide))).trans cur
  have r := ptrRead a₂ ptr hl sl
  let endAt := if X.ix l=0 then exit else pc+3
  have t₂ : Tick C I prog ⟨ζ,H⟩ (.step ⟨go ζ endAt,H⟩) 1 := by
    refine L.issue (i:=2) (by simp [lead]) p₂ (op:=.le (.ptr 27) (.reg 2) exit) rfl ?_
    change Next.step (if labelAt ζ (.ptr 27) ≤ index ζ 2 then _ else _) = _
    simp only [r,z,Nat.le_zero]
    unfold endAt
    split
    · rfl
    have pc₂ : ζ.pc.val=pc+2 := p₂
    simp only [Ordinary.next,go,pc₂]
  refine ⟨go ζ endAt,.more t₀ (.more t₁ (.one t₂)),
    ⟨a₂.fixed,a₂.data,a₂.out,a₂.low,a₂.saved⟩,?_,z,w₂.value⟩
  change (idx b endAt).val=_
  unfold endAt;split
  · rfl
  exact idx_eq (cap.down (by omega))

theorem readNext (L : Lines b pc (lead dest exit) prog) (room : Small b 28)
    (a : Saved C x X σ n 2) (pos : σ.pc.val=pc+t) (ptr : index σ p=l)
    (hl : 27≤l) (sl : Small b l) (lt : t<9) (target : 2≤j ∧ j≤7)
    (op : (lead dest exit).getD t (.ordinary .abort) = .ordinary (.mov (.reg j) (.ptr p)))
    (ok : j=7 → X.ix l≤n) :
    ∃ τ, Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 ∧ Saved C x X τ n 2 ∧ τ.pc.val=pc+(t+1) ∧
      Wrote σ τ j (X.ix l) := by
  refine write L room a pos lt op ?_ target
    (by rw [←a.high _ hl sl];exact (slot σ _).isLt) ok
  change Next.step (Probe.set σ j (labelAt σ (.ptr p))) = _
  rw [ptrRead a ptr hl sl]

theorem plusPtr (L : Lines b pc (lead dest exit) prog) (room : Small b 28)
    (a : Saved C x X σ n 2) (pos : σ.pc.val=pc+t) (ptr : index σ p=l)
    (sl : Small b (l+1)) (lt : t<9)
    (op : (lead dest exit).getD t (.ordinary .abort) = .ordinary (.inc (.reg 4) (.reg p))) :
    ∃ τ, Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 ∧ Saved C x X τ n 2 ∧ τ.pc.val=pc+(t+1) ∧
      Wrote σ τ 4 (l+1) := by
  refine write L room a pos lt op ?_ (by decide) sl (by omega)
  change Next.step (Probe.set σ 4 (index σ p+1)) = _
  rw [ptr]

theorem enter (L : Lines b pc (lead dest exit) prog) (room : Small b 28)
    (a : Saved C x X σ n 2) (pos : σ.pc.val=pc)
    (cur : X.ix 27=l) (hl : 27≤l) (sl : Small b (l+2))
    (non : X.ix l ≠ 0) (fit : X.ix l≤n) (target : Small b dest) :
    ∃ τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 9 ∧ Saved C x X τ n 2 ∧
      At τ dest (X.ix 28) ∧ index τ 2=0 ∧ index τ 7=X.ix l ∧
        index τ 5=X.ix (l+1) ∧ index τ 6=X.ix (l+2) := by
  obtain ⟨ρ,prev,a₃,p₃,z,r₀⟩ := check (I:=I) (H:=H) L room a pos cur hl (sl.down (by omega))
  rw [ite_eq_right non] at p₃
  have ptr := (a₃.high _ (by decide : 27≤27) (room.down (by decide))).trans cur
  obtain ⟨_,t₃,a₄,p₄,w₄⟩ := readNext (I:=I) (H:=H) (t:=3) (j:=7) L room a₃ p₃ ptr
    hl (sl.down (by omega)) (by decide) (by decide) rfl (fun _ => fit)
  obtain ⟨_,t₄,a₅,p₅,w₅⟩ := plusPtr (I:=I) (H:=H) (t:=4) L room a₄ p₄
    (w₄.get room ptr (by decide) (by decide)) (sl.down (by omega)) (by decide) rfl
  obtain ⟨_,t₅,a₆,p₆,w₆⟩ := readNext (I:=I) (H:=H) (t:=5) (j:=5) L room a₅ p₅ w₅.value
    (by omega) (sl.down (by omega)) (by decide) (by decide) rfl (by omega)
  obtain ⟨_,t₆,a₇,p₇,w₇⟩ := plusPtr (I:=I) (H:=H) (t:=6) L room a₆ p₆
    (w₆.get room w₅.value (by decide) (by decide)) sl (by decide) rfl
  obtain ⟨ζ,t₇,a₈,p₈,w₈⟩ := readNext (I:=I) (H:=H) (t:=7) (j:=6) L room a₇ p₇ w₇.value
    (by omega) sl (by decide) (by decide) rfl (by omega)
  have t₈ : Tick C I prog ⟨ζ,H⟩ (.step ⟨go ζ dest,H⟩) 1 :=
    L.issue (i:=8) (by simp [lead]) p₈ (op:=.jump dest) rfl rfl
  have same (i : Nat) (lo : i≤3) : index ζ i=index ρ i := by
    have si := room.down (show i≤28 by omega)
    rw [w₈.same i si (by omega),w₇.same i si (by omega),w₆.same i si (by omega),
      w₅.same i si (by omega),w₄.same i si (by omega)]
  refine ⟨go ζ dest,prev.append (.more t₃ (.more t₄ (.more t₅ (.more t₆ (.more t₇ (.one t₈)))))),
    ⟨a₈.fixed,a₈.data,a₈.out,a₈.low,a₈.saved⟩,⟨idx_eq target,(same 3 (by decide)).trans r₀⟩,
    (same 2 (by decide)).trans z,?_,?_,w₈.value⟩
  · have si := room.down (show 7≤28 by decide)
    change index ζ 7=_
    rw [w₈.same 7 si (by decide),w₇.same 7 si (by decide),w₆.same 7 si (by decide),
      w₅.same 7 si (by decide),w₄.value]
  exact w₈.get room (w₇.get room w₆.value (by decide) (by decide)) (by decide) (by decide)

theorem tickCursor (L : Lines b pc (repeatAt dest) prog) (room : Small b 28)
    (a : Saved C x X σ n 2) (pos : σ.pc.val=pc+t)
    (cur : X.ix 27=l) (sl : Small b (l+1)) (lt : t<3) :
    ∃ τ, Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 ∧ Saved C x (advance X (l+1)) τ n 2 ∧
      τ.pc.val=pc+(t+1) := by
  have cap : Small b (pc+4) := L.cap
  have op : (repeatAt dest).getD t (.ordinary .abort) = .ordinary (.inc (.reg 27) (.reg 27)) := by
    have : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases this with rfl|rfl|rfl <;> rfl
  refine ⟨Probe.set σ 27 (l+1),L.issue (show t<4 by omega) pos op ?_,
    shift a (room.down (by decide)) sl,?_⟩
  · change Next.step (Probe.set σ 27 (index σ 27+1)) = _
    rw [a.high _ (by decide) (room.down (by decide)),cur]
  rw [←Nat.add_assoc]
  exact setpc pos (cap.down (by omega))

theorem twice (X : Tape F) (i j : Nat) : advance (advance X i) j = advance X j := by
  unfold advance
  congr 1
  funext k
  split <;> simp_all only [ite_false]

theorem resume (L : Lines b pc (repeatAt dest) prog) (room : Small b 28)
    (a : Saved C x X σ n 2) (pos : σ.pc.val=pc)
    (cur : X.ix 27=l) (sl : Small b (l+3)) (target : Small b dest) :
    ∃ τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 4 ∧ Saved C x (advance X (l+3)) τ n 2 ∧
      τ.pc.val=dest := by
  obtain ⟨_,t₀,a₁,p₁⟩ := tickCursor (H:=H) (I:=I) (t:=0) L room a pos cur
    (sl.down (by omega)) (by decide)
  obtain ⟨_,t₁,a₂,p₂⟩ := tickCursor (H:=H) (I:=I) (t:=1) (l:=l+1) L room a₁ p₁ rfl
    (sl.down (by omega)) (by decide)
  obtain ⟨ζ,t₂,a₃,p₃⟩ := tickCursor (H:=H) (I:=I) (t:=2) (l:=l+2) L room a₂ p₂ rfl
    sl (by decide)
  have t₃ : Tick C I prog ⟨ζ,H⟩ (.step ⟨go ζ dest,H⟩) 1 :=
    L.issue (i:=3) (by simp [repeatAt]) p₃ (op:=.jump dest) rfl rfl
  rw [twice,twice] at a₃
  exact ⟨go ζ dest,.more t₀ (.more t₁ (.more t₂ (.one t₃))),
    ⟨a₃.fixed,a₃.data,a₃.out,a₃.low,a₃.saved⟩,idx_eq target⟩

#print axioms resume
#print axioms enter
#print axioms check
end WordRAM.Native.Consult
