import WordCPUProbe

/-! Physical join/rise/contact/clock routing after signed-price lookups.
The two candidate tapes carry field addresses, not zero-test flags. A
meeting pointer has two natural metadata cells containing independent
ancestor names; the equality test itself is performed by the CPU. -/
namespace WordRAM.Native.Probe
open Ordinary ParityCode Lean.Grind ForestLine.Executable
open PortChart.Exit.RoundState.Rotor

structure Ports where
  first : Nat
  gate : Nat
  loadIdle : Nat
  second : Nat
  join : Nat
  rise : Nat
  contact : Nat
  clock : Nat

def relay (P : Ports) : List Code :=
  [.ordinary (.mov (.reg 3) (.reg 6)),.ordinary (.mov (.reg 4) (.reg 7)),
   .ordinary (.jump P.second)]

def gate (P : Ports) : List Code :=
  [.ordinary (.mov (.reg 3) (.ptr 5)),.ordinary (.inc (.reg 5) (.reg 5)),
   .ordinary (.le (.reg 3) (.ptr 5) (P.gate+4)),.ordinary (.jump P.contact),
   .ordinary (.le (.ptr 5) (.reg 3) P.join),.ordinary (.jump P.contact)]

structure Lines (b start : Nat) (text prog : List Code) : Prop where
  cap : Small b (start+text.length)
  line : ∀ i < text.length, prog.getD (start+i) (.ordinary .abort) = text.getD i (.ordinary .abort)

structure Routing (b : Nat) (P : Ports) (prog : List Code) : Prop where
  first : Layout b P.first P.gate P.loadIdle prog
  relayOK : Lines b P.loadIdle (relay P) prog
  second : Layout b P.second P.rise P.clock prog
  fork : Lines b P.gate (gate P) prog
  joined : Small b P.join
  cut : Small b P.contact

variable {b f base idle : Nat} {F W : Type} [Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ τ : State b f} {H : File b}
  {a : Desk F W} {prog : List Code} {P : Ports}

/-- A record for a potential meeting. Metadata addresses are distinct
from scratch, in bounds, and resolved by the same pointer as the field. -/
def Metadata (σ : State b f) (a : Desk F W) (p : Nat) (q : Nat × Nat) :=
  6 ≤ p ∧ Small b (p+1) ∧ index σ p = a.ancestorAt q.1 ∧
  index σ (p+1) = a.ancestorAt q.2

theorem Lines.issue {start : Nat} {text : List Code} {i : Nat}
    (L : Lines b start text prog) (hi : i < text.length) (atPc : σ.pc.val = start+i)
    {op : Inst} (atOp : text.getD i (.ordinary .abort) = .ordinary op)
    (act : dispatch C I.data σ op = .step τ) :
    Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 := by
  unfold Tick Native.fetch
  dsimp only
  rw [atPc,L.line i hi,atOp]
  have e := Do.core (C := C) (I := I) (σ := σ) (H := H) op
  rw [act] at e
  exact e

theorem nextpc {pc : Nat} (p : σ.pc.val = pc) (hp : Small b (pc+1)) :
    (Ordinary.next σ).pc.val = pc+1 := by
  change (idx b (σ.pc.val+1)).val = _
  rw [p,idx_eq hp]

theorem setpc {pc i v : Nat} (p : σ.pc.val = pc) (hp : Small b (pc+1)) :
    (set σ i v).pc.val = pc+1 := nextpc p hp

def other (σ : State b f) (P : Ports) :=
  go (set (set σ 3 (index σ 6)) 4 (index σ 7)) P.second

theorem relay_run (L : Routing b P prog) (atPc : σ.pc.val = P.loadIdle)
    (hs : Small b 7) :
    Run C I prog ⟨σ,H⟩ (.step ⟨other σ P,H⟩) 3 := by
  let t := set σ 3 (index σ 6)
  let v := set t 4 (index σ 7)
  have cap : Small b (P.loadIdle+3) := L.relayOK.cap
  have p1 : t.pc.val = P.loadIdle+1 := setpc atPc (cap.down (by omega))
  have p2 : v.pc.val = P.loadIdle+2 := setpc p1 (cap.down (by omega))
  have h : index t 7 = index σ 7 := set_index hs (hs.down (by decide)) (by decide)
  refine .more (q := 2) (L.relayOK.issue (C := C) (I := I) (H := H) (i := 0) (τ := t) (by simp [relay]) atPc
    (op := .mov (.reg 3) (.reg 6)) rfl rfl) ?_
  refine .more (q := 1) (L.relayOK.issue (C := C) (I := I) (H := H) (i := 1) (τ := v) (by simp [relay]) p1
    (op := .mov (.reg 4) (.reg 7)) rfl ?_)
    (.one (L.relayOK.issue (C := C) (I := I) (H := H) (i := 2) (by simp [relay]) p2 (op := .jump P.second) rfl rfl))
  change Next.step (set t 4 (index t 7)) = _
  rw [h]

omit [Field F] [DecidableEq F] in
theorem relay_clean (σ : State b f) (P : Ports) (hs : Small b 7) :
    Clean σ (other σ P) ∧ index (other σ P) 3 = index σ 6 ∧
      index (other σ P) 4 = index σ 7 := by
  let t := set σ 3 (index σ 6)
  have h3 := hs.down (show 3 ≤ 7 by decide)
  have h4 := hs.down (show 4 ≤ 7 by decide)
  have c1 : Clean σ t := set_clean h3 (by decide)
  have c2 : Clean t (set t 4 (index σ 7)) := set_clean h4 (by decide)
  refine ⟨⟨(c1.trans c2).keep,rfl,rfl⟩,?_,?_⟩
  · change index (set t 4 (index σ 7)) 3 = _
    rw [set_index h3 h4 (by decide)]
    exact set_ok (σ := σ) (i := 3) (show Small b (index σ 6) from (slot σ 6).isLt)
  exact set_ok (σ := t) (i := 4) (show Small b (index σ 7) from (slot σ 7).isLt)

def splitAfter (σ : State b f) :=
  set (set σ 3 (index σ (index σ 5))) 5 (index σ 5+1)

theorem fork_run (L : Routing b P prog) (atPc : σ.pc.val = P.gate)
    (lo : 6 ≤ index σ 5) (hi : Small b (index σ 5+1)) :
    ∃ υ p, Run C I prog ⟨σ,H⟩ (.step ⟨υ,H⟩) p ∧ p ≤ 5 ∧ Clean σ υ ∧
      index υ 4 = index σ 4 ∧
      υ.pc.val = (if index σ (index σ 5) = index σ (index σ 5+1) then P.join else P.contact) := by
  let k := index σ 5
  let t := set σ 3 (index σ k)
  let v := splitAfter σ
  have cap : Small b (P.gate+6) := L.fork.cap
  have p1 : t.pc.val = P.gate+1 := setpc atPc (cap.down (by omega))
  have p2 : v.pc.val = P.gate+2 := setpc p1 (cap.down (by omega))
  have h5 := cap.down (show 5 ≤ P.gate+6 by omega)
  have h3 := cap.down (show 3 ≤ P.gate+6 by omega)
  have h4 := cap.down (show 4 ≤ P.gate+6 by omega)
  have k5 : index t 5 = k := set_index h5 h3 (by decide)
  have e1 : Tick C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 1 := by
    refine L.fork.issue (i := 0) (by simp [gate]) atPc (op := .mov (.reg 3) (.ptr 5)) rfl ?_
    have h : idx b k = σ.ix (idx b 5) := Fin.ext (idx_eq (show Small b k from (slot σ 5).isLt))
    change Next.step (set σ 3 (σ.ix (σ.ix (idx b 5))).val) = Next.step (set σ 3 (σ.ix (idx b k)).val)
    rw [h]
  have e2 : Tick C I prog ⟨t,H⟩ (.step ⟨v,H⟩) 1 := by
    refine L.fork.issue (i := 1) (by simp [gate]) p1 (op := .inc (.reg 5) (.reg 5)) rfl ?_
    change Next.step (set t 5 (index t 5+1)) = _
    rw [k5]
    rfl
  have c1 : Clean σ t := set_clean h3 (by decide)
  have c2 : Clean t v := set_clean h5 (by decide)
  have cv := c1.trans c2
  have ptr : index v 4 = index σ 4 := by
    change index (set t 5 (k+1)) 4 = _
    rw [set_index h4 h5 (by decide)]
    exact set_index h4 h3 (by decide)
  have left : index v 3 = index σ k := by
    change index (set t 5 (k+1)) 3 = _
    rw [set_index h3 h5 (by decide)]
    exact set_ok (σ := σ) (i := 3) (show Small b (index σ k) from (slot σ k).isLt)
  have right : (v.ix (v.ix (idx b 5))).val = index σ (k+1) := by
    have h : v.ix (idx b 5) = idx b (k+1) := by
      apply Fin.ext
      rw [idx_eq hi]
      exact set_ok (σ := t) (i := 5) hi
    rw [h]
    exact congrArg Fin.val (cv.keep _ hi (by omega) (by omega) (by omega))
  let q := if index σ k ≤ index σ (k+1) then go v (P.gate+4) else Ordinary.next v
  have e3 : Tick C I prog ⟨v,H⟩ (.step ⟨q,H⟩) 1 := by
    refine L.fork.issue (i := 2) (by simp [gate]) p2 (op := .le (.reg 3) (.ptr 5) (P.gate+4)) rfl ?_
    change Next.step (if index v 3 ≤ (v.ix (v.ix (idx b 5))).val then _ else _) = _
    rw [left,right]
  have toContact {ξ : State b f} {i : Nat} (s : i=3 ∨ i=5) (pc : ξ.pc.val = P.gate+i) :
      Tick C I prog ⟨ξ,H⟩ (.step ⟨go ξ P.contact,H⟩) 1 := by
    rcases s with rfl|rfl <;> exact L.fork.issue (by simp [gate]) pc (op := .jump P.contact) rfl rfl
  unfold q at e3
  by_cases l : index σ k ≤ index σ (k+1)
  · rw [ite_eq_left l] at e3
    let ξ := go v (P.gate+4)
    have pc : ξ.pc.val = P.gate+4 := idx_eq (cap.down (by omega))
    have e4 : Tick C I prog ⟨ξ,H⟩ (.step ⟨if index σ (k+1) ≤ index σ k
        then go ξ P.join else Ordinary.next ξ,H⟩) 1 := by
      refine L.fork.issue (i := 4) (by simp [gate]) pc (op := .le (.ptr 5) (.reg 3) P.join) rfl ?_
      change Next.step (if (v.ix (v.ix (idx b 5))).val ≤ index v 3 then _ else _) = _
      rw [left,right]
    by_cases r : index σ (k+1) ≤ index σ k
    · rw [ite_eq_left r] at e4
      refine ⟨_,_,.more e1 (.more e2 (.more e3 (.one e4))),by decide,
        ⟨cv.keep,cv.data,cv.out⟩,ptr,?_⟩
      have eq : index σ k=index σ (k+1) := Nat.le_antisymm l r
      rw [ite_eq_left eq]
      exact idx_eq L.joined
    rw [ite_eq_right r] at e4
    have e5 := toContact (i := 5) (.inr rfl) (nextpc pc (cap.down (by omega)))
    refine ⟨_,_,.more e1 (.more e2 (.more e3 (.more e4 (.one e5)))),by decide,
      ⟨cv.keep,cv.data,cv.out⟩,ptr,?_⟩
    rw [ite_eq_right (show index σ k ≠ index σ (k+1) by omega)]
    exact idx_eq L.cut
  rw [ite_eq_right l] at e3
  have e4 := toContact (i := 3) (.inl rfl) (nextpc p2 (cap.down (by omega)))
  refine ⟨_,_,.more e1 (.more e2 (.more e3 (.one e4))),by decide,
    ⟨cv.keep,cv.data,cv.out⟩,ptr,?_⟩
  rw [ite_eq_right (show index σ k ≠ index σ (k+1) by omega)]
  exact idx_eq L.cut

#print axioms fork_run
end WordRAM.Native.Probe
