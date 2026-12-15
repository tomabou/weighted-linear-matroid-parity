import WordThreadRestore

/-! Block rejection and actual physical row/column routing for a successful
search. A three-word header at each live label contains its block,
row marker and current FiveStore allocation. No pair-specific materialization. -/
namespace WordRAM.Native.Consult
open Ordinary Probe ParityCode Lean.Grind Threaded ForestLine.Executable
open StencilQuiet (Fixed)
open RollCode (Tape pack)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {F P : Type} [Field F] [DecidableEq F]
  {b f pc n t i j u v miss z p q : Nat} {C : Codec F f} {x : Ctrl F P} {X : Tape F}
  {σ τ : State b f} {H : File b} {prog text : List Code} {I : InputROM b f}
  {s : Frontline F P} {name : Nat → Nat}

structure Header (b n : Nat) (X : Tape F) (s : Frontline F P)
    (name : Nat → Nat) (i u : Nat) : Prop where
  base : 27≤u
  endAt : u+2≤n
  cap : Small b (u+2)
  block : X.ix u=s.desk.s.g.block i
  row : X.ix (u+1)=0 ↔ i∈s.desk.shelf.rows
  label : X.ix (u+2)=name i
  limit : name i≤n

structure Cursor (C : Codec F f) (x : Ctrl F P) (X : Tape F)
    (σ : State b f) (n u v : Nat) : Prop where
  keep : Saved C x X σ n 2
  zero : index σ 2=0
  left : index σ 4=u
  right : index σ 7=v

theorem Cursor.jump (a : Cursor C x X σ n u v) (z : Nat) :
    Cursor C x X (go σ z) n u v :=
  ⟨⟨a.keep.fixed,a.keep.data,a.keep.out,a.keep.low,a.keep.saved⟩,a.zero,a.left,a.right⟩

theorem Cursor.read (a : Cursor C x X σ n u v) {i : Nat} (reg : i=4 ∨ i=7)
    (operand : (if i=4 then u else v)=z) (base : 27≤z) (cap : Small b z) :
    labelAt σ (.ptr i)=X.ix z := by
  have m : index σ i=z := by
    rcases reg with rfl|rfl
    · exact a.left.trans operand
    exact a.right.trans operand
  have e : σ.ix (idx b i) = idx b z := Fin.ext (m.trans (idx_eq cap).symm)
  unfold labelAt
  simp only [socket,e]
  exact a.keep.fixed z cap (by unfold Fixed;omega) (by omega)

def gate (pc miss : Nat) : List Code :=
  [.ordinary (.le (.ptr 4) (.ptr 7) (pc+2)),
   .ordinary (.jump (pc+3)),
   .ordinary (.le (.ptr 7) (.ptr 4) miss)]

theorem blocked (I : InputROM b f) (H : File b) (L : Lines b pc (gate pc miss) prog)
    (a : Cursor C x X σ n u v) (a₁ : Header b n X s name i u) (a₂ : Header b n X s name j v)
    (pos : σ.pc.val=pc) :
    let target := if s.desk.s.g.block i = s.desk.s.g.block j then miss else pc+3
    Run C I prog ⟨σ,H⟩ (.step ⟨go σ target,H⟩) 2 := by
  have cap : Small b (pc+3) := L.cap
  have l := (a.read (z:=u) (.inl rfl) rfl a₁.base (a₁.cap.down (by omega))).trans a₁.block
  have r := (a.read (z:=v) (.inr rfl) rfl a₂.base (a₂.cap.down (by omega))).trans a₂.block
  let left := s.desk.s.g.block i
  let right := s.desk.s.g.block j
  have t0 : Tick C I prog ⟨σ,H⟩ (.step ⟨if left≤right then go σ (pc+2) else next σ,H⟩) 1 := by
    refine L.issue (i:=0) (by simp [gate]) pos
      (op:=.le (.ptr 4) (.ptr 7) (pc+2)) rfl ?_
    change Next.step (if labelAt σ (.ptr 4)≤labelAt σ (.ptr 7) then _ else _) = _
    rw [l,r]
  dsimp only
  by_cases e : left≤right
  · rw [ite_eq_left e] at t0
    refine Run.more (q:=1) t0 (.one (L.issue (i:=2) (by simp [gate])
      (idx_eq (cap.down (by omega))) (op:=.le (.ptr 7) (.ptr 4) miss) rfl ?_))
    change Next.step (if labelAt σ (.ptr 7)≤labelAt σ (.ptr 4)
      then go (go σ (pc+2)) miss else next (go σ (pc+2))) = _
    rw [l,r]
    have after : next (go σ (pc+2))=go σ (pc+3) := by
      simp only [next,go,idx_eq (cap.down (show pc+2≤pc+3 by omega))]
    rw [after,show go (go σ (pc+2)) miss=go σ miss from rfl]
    unfold left right at e
    split <;> split <;> first | rfl | omega
  rw [ite_eq_right e] at t0
  unfold left right at e
  rw [ite_eq_right (show s.desk.s.g.block i ≠ s.desk.s.g.block j by omega)]
  exact Run.more (q:=1) t0 (.one (L.issue (i:=1) (by simp [gate])
    (nextpc pos (cap.down (by omega))) (op:=.jump (pc+3)) rfl rfl))

def stepTo (pc : Nat) : List Code :=
  [.ordinary (.inc (.reg 4) (.reg 4)),
   .ordinary (.inc (.reg 7) (.reg 7)),
   .ordinary (.inc (.reg 7) (.reg 7)),
   .ordinary (.le (.ptr 4) (.reg 2) (pc+8)),
   .ordinary (.inc (.reg 4) (.reg 4)),
   .ordinary (.mov (.reg 20) (.ptr 7)),
   .ordinary (.mov (.reg 21) (.ptr 4)),
   .ordinary (.jump (pc+11)),
   .ordinary (.inc (.reg 4) (.reg 4)),
   .ordinary (.mov (.reg 20) (.ptr 4)),
   .ordinary (.mov (.reg 21) (.ptr 7))]

theorem incLeft (L : Lines b pc (stepTo pc) prog) (small : Small b 26)
    (a : Cursor C x X σ n u v) (pos : σ.pc.val=pc+t) (cap : Small b (u+1))
    (lt : t<11) (op : (stepTo pc).getD t (.ordinary .abort) = .ordinary (.inc (.reg 4) (.reg 4))) :
    ∃ τ, Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 ∧ Cursor C x X τ n (u+1) v ∧ τ.pc.val=pc+(t+1) := by
  have room : Small b (pc+11) := L.cap
  refine ⟨Probe.set σ 4 (u+1),L.issue lt pos op ?_,
    ⟨a.keep.scratch small (by decide) (by omega),?_,set_ok cap,?_⟩,?_⟩
  · change Next.step (Probe.set σ 4 (index σ 4+1)) = _
    rw [a.left]
  · rw [set_index (small.down (by omega)) (small.down (by omega)) (by omega),a.zero]
  · rw [set_index (small.down (by omega)) (small.down (by omega)) (by omega),a.right]
  rw [←Nat.add_assoc]
  exact setpc pos (room.down (by omega))

theorem incRight (L : Lines b pc (stepTo pc) prog) (small : Small b 26)
    (a : Cursor C x X σ n u v) (pos : σ.pc.val=pc+t) (cap : Small b (v+1)) (fit : v+1≤n)
    (lt : t<11) (op : (stepTo pc).getD t (.ordinary .abort) = .ordinary (.inc (.reg 7) (.reg 7))) :
    ∃ τ, Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 ∧ Cursor C x X τ n u (v+1) ∧ τ.pc.val=pc+(t+1) := by
  have room : Small b (pc+11) := L.cap
  refine ⟨Probe.set σ 7 (v+1),L.issue lt pos op ?_,
    ⟨a.keep.scratch small (by decide) (fun _ => fit),?_,?_,set_ok cap⟩,?_⟩
  · change Next.step (Probe.set σ 7 (index σ 7+1)) = _
    rw [a.right]
  · rw [set_index (small.down (by omega)) (small.down (by omega)) (by omega),a.zero]
  · rw [set_index (small.down (by omega)) (small.down (by omega)) (by omega),a.left]
  rw [←Nat.add_assoc]
  exact setpc pos (room.down (by omega))

theorem commit (L : Lines b pc (stepTo pc) prog) (small : Small b 26)
    (a : Cursor C x X σ n u v) (pos : σ.pc.val=pc+t) (lt : t+1<11)
    (op : (stepTo pc).getD t (.ordinary .abort) = .ordinary (.mov (.reg 20) (.ptr p)))
    (op' : (stepTo pc).getD (t+1) (.ordinary .abort) = .ordinary (.mov (.reg 21) (.ptr q)))
    (qok : q=4 ∨ q=7)
    (target : 27 ≤ if q=4 then u else v)
    (fits : Small b (if q=4 then u else v))
    (e₁ : labelAt σ (.ptr p)=i) (e₂ : labelAt σ (.ptr q)=j) (hi : i≤n) (hj : j≤n) :
    ∃ τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 2 ∧ Saved C x X τ n 2 ∧ τ.pc.val=pc+(t+2) ∧
      index τ 20=i ∧ index τ 21=j := by
  have room : Small b (pc+11) := L.cap
  have si : Small b i := by rw [←e₁];exact (σ.ix _).isLt
  have sj : Small b j := by rw [←e₂];exact (σ.ix _).isLt
  let ρ := Probe.set σ 20 i
  have t₁ : Tick C I prog ⟨σ,H⟩ (.step ⟨ρ,H⟩) 1 := by
    refine L.issue (show t<11 by omega) pos op ?_
    change Next.step (Probe.set σ 20 (labelAt σ (.ptr p)))=_
    rw [e₁]
  have p₁ : ρ.pc.val=pc+(t+1) := by rw [←Nat.add_assoc];exact setpc pos (room.down (by omega))
  have k : Cursor C x X ρ n u v :=
    ⟨a.keep.scratch small (by decide) (fun _ => hi),
     (set_index (small.down (by omega)) (small.down (by omega)) (by omega)).trans a.zero,
     (set_index (small.down (by omega)) (small.down (by omega)) (by omega)).trans a.left,
     (set_index (small.down (by omega)) (small.down (by omega)) (by omega)).trans a.right⟩
  have qr : labelAt ρ (.ptr q)=j :=
    ((k.read qok rfl target fits).trans (a.read qok rfl target fits).symm).trans e₂
  refine ⟨Probe.set ρ 21 j,.more t₁ (.one (L.issue lt p₁ op' ?_)),
    k.keep.scratch small (by decide) (fun _ => hj),?_,?_,set_ok sj⟩
  · change Next.step (Probe.set ρ 21 (labelAt ρ (.ptr q)))=_
    rw [qr]
  · exact (setpc p₁ (room.down (by omega))).trans (Nat.add_assoc pc (t+1) 1)
  rw [set_index (small.down (by omega)) (small.down (by omega)) (by omega)]
  exact set_ok si

theorem names (L : Lines b pc (stepTo pc) prog) (small : Small b 26)
    (a : Cursor C x X σ n u v) (a₁ : Header b n X s name i u) (a₂ : Header b n X s name j v)
    (pos : σ.pc.val=pc) :
    ∃ τ k, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) k ∧ k≤8 ∧ Saved C x X τ n 2 ∧ τ.pc.val=pc+11 ∧
      index τ 20=first s name i j ∧ index τ 21=second s name i j := by
  have room : Small b (pc+11) := L.cap
  have ub := a₁.base
  have vb := a₂.base
  have vl := a₂.endAt
  obtain ⟨_,t₀,c₁,p₁⟩ := incLeft (H:=H) (I:=I) (t:=0) L small a pos
    (a₁.cap.down (by omega)) (by decide) rfl
  obtain ⟨_,t₁,c₂,p₂⟩ := incRight (H:=H) (I:=I) (t:=1) L small c₁ p₁
    (a₂.cap.down (by omega)) (by omega) (by decide) rfl
  obtain ⟨ρ,t₂,c₃,p₃⟩ := incRight (H:=H) (I:=I) (t:=2) L small c₂ p₂
    a₂.cap vl (by decide) rfl
  have sign : labelAt ρ (.ptr 4) ≤ index ρ 2 ↔ i∈s.desk.shelf.rows := by
    rw [c₃.read (z:=u+1) (.inl rfl) rfl (by omega) (a₁.cap.down (by omega)),
      c₃.zero,Nat.le_zero,a₁.row]
  have t₃ : Tick C I prog ⟨ρ,H⟩
      (.step ⟨if i∈s.desk.shelf.rows then go ρ (pc+8) else next ρ,H⟩) 1 := by
    refine L.issue (i:=3) (show 3<11 by decide) p₃
      (op:=.le (.ptr 4) (.reg 2) (pc+8)) rfl ?_
    change Next.step (if labelAt ρ (.ptr 4)≤index ρ 2 then _ else _) = _
    simp only [sign]
  unfold first second
  by_cases e : i∈s.desk.shelf.rows
  · rw [ite_eq_left e] at t₃
    rw [ite_eq_left e,ite_eq_left e]
    obtain ⟨ζ,t₄,c₅,p₅⟩ := incLeft (H:=H) (I:=I) (t:=8) L small (c₃.jump (pc+8))
      (idx_eq (room.down (by omega))) a₁.cap (by decide) rfl
    obtain ⟨τ,run,d,pτ,iu,jv⟩ := commit (H:=H) (I:=I) (t:=9) (p:=4) (q:=7)
      L small c₅ p₅ (by decide) rfl rfl (.inr rfl)
      (show 27≤v+2 by omega) a₂.cap
      ((c₅.read (z:=u+2) (.inl rfl) rfl (by omega) a₁.cap).trans a₁.label)
      ((c₅.read (z:=v+2) (.inr rfl) rfl (by omega) a₂.cap).trans a₂.label) a₁.limit a₂.limit
    exact ⟨τ,7,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄ run)))),by decide,d,pτ,iu,jv⟩
  rw [ite_eq_right e] at t₃
  rw [ite_eq_right e,ite_eq_right e]
  have c₄ : Cursor C x X (next ρ) n (u+1) (v+2) := c₃.jump (ρ.pc.val+1)
  obtain ⟨ζ,t₄,c₅,p₅⟩ := incLeft (H:=H) (I:=I) (t:=4) L small c₄
    (nextpc p₃ (room.down (by omega))) a₁.cap (by decide) rfl
  obtain ⟨τ,run,d,pτ,iu,jv⟩ := commit (H:=H) (I:=I) (t:=5) (p:=7) (q:=4)
    L small c₅ p₅ (by decide) rfl rfl (.inl rfl)
    (show 27≤u+2 by omega) a₁.cap
    ((c₅.read (z:=v+2) (.inr rfl) rfl (by omega) a₂.cap).trans a₂.label)
    ((c₅.read (z:=u+2) (.inl rfl) rfl (by omega) a₁.cap).trans a₁.label) a₂.limit a₁.limit
  have t₇ : Tick C I prog ⟨τ,H⟩ (.step ⟨go τ (pc+11),H⟩) 1 :=
    L.issue (i:=7) (show 7<11 by decide) pτ (op:=.jump (pc+11)) rfl rfl
  exact ⟨go τ (pc+11),8,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄
      (run.append (.one t₇)))))),by decide,⟨d.fixed,d.data,d.out,d.low,d.saved⟩,idx_eq room,iu,jv⟩

#print axioms names
#print axioms blocked
end WordRAM.Native.Consult
