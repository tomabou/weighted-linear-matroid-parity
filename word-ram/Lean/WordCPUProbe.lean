import WordCPUSource
namespace WordRAM.Native.Probe
open Ordinary ParityCode Lean.Grind ForestLine.Executable

/-! The tape consists of field *addresses*, never precomputed truth values.
Only scratch index registers 3,4,5 may change. A successful return leaves
the pointer to the winning query row in register 4 and the field address
in register 5. -/

def loop (pc hit miss : Nat) : List Code :=
  [.ordinary (.le (.reg 3) (.reg 2) miss),
   .ordinary (.mov (.reg 5) (.ptr 4)),
   .ordinary (.iszero (.ptr 5) (pc+4)),
   .ordinary (.jump hit),
   .ordinary (.inc (.reg 4) (.reg 4)),
   .ordinary (.dec (.reg 3) (.reg 3)),
   .ordinary (.jump pc)]

variable {b f pc hit miss base : Nat} {F P : Type} [Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {a : Desk F P} {prog : List Code}

def index (σ : State b f) (i : Nat) := (σ.ix (idx b i)).val
def slot (σ : State b f) (i : Nat) := σ.ix (idx b i)
def value (C : Codec F f) (σ : State b f) (i : Nat) :=
  C.dec (σ.data (slot σ i))

def oriented (a : Desk F P) (q : Nat × Nat) :=
  if q.1 ∈ a.shelf.rows then a.shelf.M q.1 q.2 else a.shelf.M q.2 q.1

theorem test (a : Desk F P) (q : Nat × Nat) : a.test q = decide (oriented a q ≠ 0) := by
  unfold Desk.test oriented
  split <;> rfl

structure Layout (b pc hit miss : Nat) (prog : List Code) : Prop where
  room : Small b (pc+6)
  yes : Small b hit
  no : Small b miss
  atPC : ∀ i < 7, prog.getD (pc+i) (.ordinary .abort) = (loop pc hit miss).getD i (.ordinary .abort)

structure Tape (C : Codec F f) (σ : State b f) (a : Desk F P)
    (base : Nat) (xs : List (Nat × Nat)) : Prop where
  vacant : 6 ≤ base
  room : Small b (base+xs.length)
  zero : index σ 2 = 0
  count : index σ 3 = xs.length
  ptr : index σ 4 = base
  cells : ∀ i q, xs[i]? = some q → value C σ (base+i) = oriented a q

structure Clean (σ τ : State b f) : Prop where
  keep : ∀ i, Small b i → i ≠ 3 → i ≠ 4 → i ≠ 5 → slot τ i = slot σ i
  data : τ.data = σ.data
  out : τ.out = σ.out

theorem Clean.refl : Clean σ σ := ⟨fun _ _ _ _ _ => rfl,rfl,rfl⟩
theorem Clean.trans {τ υ : State b f} (p : Clean σ τ) (q : Clean τ υ) : Clean σ υ :=
  ⟨fun i si h3 h4 h5 => (q.keep i si h3 h4 h5).trans (p.keep i si h3 h4 h5),
    q.data.trans p.data,q.out.trans p.out⟩

def set (σ : State b f) (i k : Nat) := si σ (.reg i) k

theorem set_ok {i k : Nat} (hk : Small b k) : index (set σ i k) i = k := by
  simp [set,index,si,socket,ParityMachine.put,idx_eq hk]

theorem set_keep {i j k : Nat} (hi : Small b i) (hj : Small b j) (ne : i ≠ j) :
    slot (set σ j k) i = slot σ i := by
  have h : idx b i ≠ idx b j := by
    intro e
    have q := congrArg Fin.val e
    rw [idx_eq hi,idx_eq hj] at q
    contradiction
  simp only [set,slot,si,socket,ParityMachine.put,ite_eq_right h]

theorem set_clean {i k : Nat} (hi : Small b i) (choice : i=3 ∨ i=4 ∨ i=5) :
    Clean σ (set σ i k) :=
  ⟨fun _ s _ _ _ => set_keep s hi (by omega),rfl,rfl⟩

theorem set_index {i j k : Nat} (hi : Small b i) (hj : Small b j) (ne : i ≠ j) :
    index (set σ j k) i = index σ i := congrArg Fin.val (set_keep hi hj ne)

theorem runAt {j : Nat} (L : Layout b pc hit miss prog) (hj : j < 7)
    (atPc : σ.pc.val = pc+j) {op : Inst}
    (atOp : (loop pc hit miss).getD j (.ordinary .abort) = .ordinary op)
    {τ : State b f} (exec : dispatch C I.data σ op = .step τ) :
    Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 := by
  unfold Tick fetch
  dsimp only
  rw [atPc,L.atPC j hj,atOp]
  have e := Do.core (C := C) (I := I) (σ := σ) (H := H) op
  rw [exec] at e
  exact e

theorem test_count {xs : List (Nat × Nat)} (L : Layout b pc hit miss prog)
    (t : Tape C σ a base xs) (atPc : σ.pc.val = pc) :
    Tick C I prog ⟨σ,H⟩ (.step ⟨if xs.length=0 then go σ miss else Ordinary.next σ,H⟩) 1 := by
  refine runAt (j := 0) L (by decide) atPc
    (op := .le (.reg 3) (.reg 2) miss) rfl ?_
  change Next.step (if index σ 3 ≤ index σ 2 then go σ miss else Ordinary.next σ) = _
  rw [t.zero,t.count]
  simp only [Nat.le_zero]

def loaded (σ : State b f) (base : Nat) := set (Ordinary.next σ) 5 (index σ base)

theorem load {q : Nat × Nat} {xs : List (Nat × Nat)}
    (L : Layout b pc hit miss prog)
    (t : Tape C σ a base (q::xs)) (atPc : σ.pc.val = pc) :
    Tick C I prog ⟨Ordinary.next σ,H⟩ (.step ⟨loaded σ base,H⟩) 1 := by
  have hp : (Ordinary.next σ).pc.val = pc+1 := by
    change (idx b (σ.pc.val+1)).val = _
    rw [atPc,idx_eq (L.room.down (by omega))]
  refine runAt (j := 1) L (by decide) hp (op := .mov (.reg 5) (.ptr 4)) rfl ?_
  have e : σ.ix (idx b 4) = idx b base := by
    apply Fin.ext
    rw [idx_eq (t.room.down (Nat.le_add_right ..))]
    exact t.ptr
  change Next.step (si (Ordinary.next σ) (.reg 5) (σ.ix (σ.ix (idx b 4))).val) = _
  rw [e]
  rfl

theorem loaded_pc (L : Layout b pc hit miss prog) (atPc : σ.pc.val = pc) :
    (loaded σ base).pc.val = pc+2 := by
  change (idx b (idx b (σ.pc.val+1) |>.val |>.succ)).val = _
  rw [atPc,idx_eq (L.room.down (show pc+1 ≤ pc+6 by omega)),idx_eq (L.room.down (by omega))]

theorem read {q : Nat × Nat} {xs : List (Nat × Nat)}
    (L : Layout b pc hit miss prog)
    (t : Tape C σ a base (q::xs)) (atPc : σ.pc.val = pc) :
    Tick C I prog ⟨loaded σ base,H⟩
      (.step ⟨if a.test q then Ordinary.next (loaded σ base) else go (loaded σ base) (pc+4),H⟩) 1 := by
  refine runAt (j := 2) L (by decide) (loaded_pc L atPc)
    (op := .iszero (.ptr 5) (pc+4)) rfl ?_
  have e : (loaded σ base).ix (idx b 5) = slot σ base := by
    apply Fin.ext
    exact set_ok (show Small b (index σ base) from (slot σ base).isLt)
  simp only [dispatch,socket,e]
  have v : C.dec ((loaded σ base).data (slot σ base)) = oriented a q :=
    t.cells 0 q rfl
  rw [v,test]
  by_cases nz : oriented a q ≠ 0 <;> simp [nz] <;> grind

def shifted (σ : State b f) (base pc : Nat) :=
  set (go (loaded σ base) (pc+4)) 4 (base+1)
def reduced (σ : State b f) (base pc n : Nat) := set (shifted σ base pc) 3 n
def resume (σ : State b f) (base pc n : Nat) := go (reduced σ base pc n) pc

theorem shifted_pc (L : Layout b pc hit miss prog) :
    (shifted σ base pc).pc.val = pc+5 := by
  change (idx b ((idx b (pc+4)).val+1)).val = _
  rw [idx_eq (L.room.down (show pc+4 ≤ pc+6 by omega)),idx_eq (L.room.down (by omega))]

theorem shifted_ptr (L : Layout b pc hit miss prog)
    (ptr : index σ 4 = base) : index (go (loaded σ base) (pc+4)) 4 = base := by
  change index (set (Ordinary.next σ) 5 (index σ base)) 4 = base
  rw [set_index (L.room.down (by omega)) (L.room.down (by omega)) (by decide)]
  exact ptr

theorem shifted_count (L : Layout b pc hit miss prog) :
    index (shifted σ base pc) 3 = index σ 3 := by
  have hs := L.room.down (show 3 ≤ pc+6 by omega)
  unfold shifted
  rw [set_index hs (L.room.down (by omega)) (by decide)]
  change index (set (Ordinary.next σ) 5 (index σ base)) 3 = index σ 3
  rw [set_index hs (L.room.down (by omega)) (by decide)]
  rfl

theorem shift {q : Nat × Nat} {xs : List (Nat × Nat)}
    (L : Layout b pc hit miss prog) (t : Tape C σ a base (q::xs)) :
    Run C I prog ⟨go (loaded σ base) (pc+4),H⟩
      (.step ⟨resume σ base pc xs.length,H⟩) 3 := by
  have t4 : Tick C I prog ⟨go (loaded σ base) (pc+4),H⟩
      (.step ⟨shifted σ base pc,H⟩) 1 := by
    refine runAt (j := 4) L (by decide) (idx_eq (L.room.down (by omega)))
      (op := .inc (.reg 4) (.reg 4)) rfl ?_
    change Next.step (set _ 4 (index (go (loaded σ base) (pc+4)) 4 + 1)) = _
    rw [shifted_ptr L t.ptr]
    rfl
  have t5 : Tick C I prog ⟨shifted σ base pc,H⟩
      (.step ⟨reduced σ base pc xs.length,H⟩) 1 := by
    refine runAt (j := 5) L (by decide) (shifted_pc L) (op := .dec (.reg 3) (.reg 3)) rfl ?_
    change Next.step (set _ 3 (index (shifted σ base pc) 3 - 1)) = _
    rw [shifted_count L,t.count,List.length_cons]
    rfl
  have p6 : (reduced σ base pc xs.length).pc.val = pc+6 := by
    change (idx b ((shifted σ base pc).pc.val+1)).val = _
    rw [shifted_pc L,idx_eq L.room]
  exact .more t4 (.more t5 (.one (runAt (j := 6) L (by decide) p6
    (op := .jump pc) rfl rfl)))

omit [Field F] [DecidableEq F] in
theorem after {q : Nat × Nat} {xs : List (Nat × Nat)}
    (L : Layout b pc hit miss prog) (t : Tape C σ a base (q::xs)) :
    Clean σ (resume σ base pc xs.length) ∧
    Tape C (resume σ base pc xs.length) a (base+1) xs := by
  have h3 := L.room.down (show 3 ≤ pc+6 by omega)
  have h4 := L.room.down (show 4 ≤ pc+6 by omega)
  have h5 := L.room.down (show 5 ≤ pc+6 by omega)
  have e1 : Clean σ (Ordinary.next σ) := ⟨fun _ _ _ _ _ => rfl,rfl,rfl⟩
  have e2 : Clean σ (loaded σ base) := e1.trans (set_clean h5 (by decide))
  have e3 : Clean σ (go (loaded σ base) (pc+4)) := ⟨e2.keep,rfl,rfl⟩
  have e4 : Clean σ (shifted σ base pc) := e3.trans (set_clean h4 (by decide))
  have e5 : Clean σ (reduced σ base pc xs.length) := e4.trans (set_clean h3 (by decide))
  have keep : Clean σ (resume σ base pc xs.length) := ⟨e5.keep,rfl,rfl⟩
  have large := t.vacant
  have room := t.room
  rw [List.length_cons] at room
  refine ⟨keep,⟨by omega,room.down (by omega),?_,?_,?_,?_⟩⟩
  · exact (congrArg Fin.val (keep.keep 2 (L.room.down (by omega))
      (by decide) (by decide) (by decide))).trans t.zero
  · exact set_ok (σ := shifted σ base pc) (i := 3) (room.down (by omega))
  · change index (set (shifted σ base pc) 3 xs.length) 4 = base+1
    rw [set_index h4 h3 (by decide)]
    exact set_ok (room.down (by omega))
  intro i x hx
  have li : i < xs.length := List.getElem?_eq_some_iff.mp hx |>.choose
  unfold value
  rw [keep.data,keep.keep _ (room.down (by omega)) (by omega) (by omega) (by omega),
    show base+1+i = base+(i+1) by omega]
  exact t.cells (i+1) x hx

structure Result (σ τ : State b f) (base hit miss : Nat) (a : Desk F P)
    (xs : List (Nat × Nat)) : Prop where
  frame : Clean σ τ
  missPC : xs.find? a.test = none → τ.pc.val = miss
  hitPC : ∀ q, xs.find? a.test = some q →
    τ.pc.val = hit ∧ ∃ i, xs[i]? = some q ∧ index τ 4 = base+i ∧ slot τ 5 = slot σ (base+i)

theorem scan (L : Layout b pc hit miss prog) (I : InputROM b f) (H : File b)
    (xs : List (Nat × Nat)) (t : Tape C σ a base xs) (atPc : σ.pc.val = pc) :
    ∃ τ p, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) p ∧ p ≤ 7*xs.length+1 ∧
      Result σ τ base hit miss a xs := by
  induction xs generalizing σ base with
  | nil =>
    have s := test_count (I := I) (H := H) L t atPc
    simp only [List.length_nil,ite_true] at s
    exact ⟨_,_,.one s,by simp,⟨⟨fun _ _ _ _ _ => rfl,rfl,rfl⟩,fun _ => idx_eq L.no,by simp⟩⟩
  | cons q qs ih =>
    have s := test_count (I := I) (H := H) L t atPc
    rw [ite_eq_right (by simp : (q::qs).length ≠ 0)] at s
    have u := load (I := I) (H := H) L t atPc
    have v := read (I := I) (H := H) L t atPc
    by_cases nz : a.test q = true
    · rw [ite_eq_left nz] at v
      have pc3 : (Ordinary.next (loaded σ base)).pc.val = pc+3 := by
        change (idx b ((loaded σ base).pc.val+1)).val = _
        rw [loaded_pc L atPc,idx_eq (L.room.down (by omega))]
      have j := runAt (C := C) (I := I) (H := H) (j := 3) L (by decide) pc3
        (op := .jump hit) (τ := go (Ordinary.next (loaded σ base)) hit) rfl rfl
      have e1 : Clean σ (Ordinary.next σ) := ⟨fun _ _ _ _ _ => rfl,rfl,rfl⟩
      have e2 : Clean σ (loaded σ base) :=
        e1.trans (set_clean (L.room.down (by omega)) (by decide))
      refine ⟨_,_,.more s (.more u (.more v (.one j))),by rw [List.length_cons];omega,
        ⟨⟨e2.keep,rfl,rfl⟩,by simp [nz],?_⟩⟩
      intro q' eq
      simp [nz] at eq
      subst q'
      refine ⟨idx_eq L.yes,0,rfl,shifted_ptr L t.ptr,?_⟩
      apply Fin.ext
      exact set_ok (σ := Ordinary.next σ) (i := 5)
        (show Small b (index σ base) from (slot σ base).isLt)
    rw [ite_eq_right nz] at v
    obtain ⟨frame,nt⟩ := after L t
    obtain ⟨τ,p,rest,fee,good⟩ := ih nt (idx_eq (L.room.down (by omega)))
    refine ⟨τ,_,.more s (.more u (.more v ((shift L t).append rest))),
      by rw [List.length_cons];omega,⟨frame.trans good.frame,?_,?_⟩⟩
    · simpa [nz] using good.missPC
    intro q' eq
    simp [nz] at eq
    obtain ⟨done,i,hi,ptr,win⟩ := good.hitPC q' eq
    have li : i < qs.length := List.getElem?_eq_some_iff.mp hi |>.choose
    have room := nt.room
    have large := t.vacant
    rw [frame.keep _ (room.down (by omega)) (by omega) (by omega) (by omega)] at win
    rw [show base+1+i=base+(i+1) by omega] at win ptr
    exact ⟨done,i+1,hi,ptr,win⟩

theorem layout {head tail : List Code} (len : head.length=pc)
    (room : Small b (pc+6)) (yes : Small b hit) (no : Small b miss) :
    Layout b pc hit miss (head ++ (loop pc hit miss ++ tail)) := by
  refine ⟨room,yes,no,?_⟩
  intro i hi
  have cap : (loop pc hit miss).length=7 := rfl
  simp only [List.getD,List.getElem?_append_right (show head.length ≤ pc+i by omega),
    len, Nat.add_sub_cancel_left,List.getElem?_append_left (show i < (loop pc hit miss).length by omega)]

open ParityGuard
variable [IntModule P] [DecidableEq P]
theorem probe (L : Layout b pc hit miss prog) (I : InputROM b f) (H : File b)
    (r : Role) (t : Tape C σ a base (a.queries r)) (atPc : σ.pc.val = pc) :
    ∃ τ p, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) p ∧ p ≤ 7*(a.queries r).length+1 ∧
      Clean σ τ ∧ (a.probe r = none → τ.pc.val = miss) ∧
      (∀ q, a.probe r = some q → τ.pc.val = hit ∧
        ∃ i, (a.queries r)[i]? = some q ∧ index τ 4 = base+i ∧ slot τ 5 = slot σ (base+i)) := by
  obtain ⟨τ,p,run,fee,good⟩ := scan L I H _ t atPc
  exact ⟨τ,p,run,fee,good.frame,good.missPC,good.hitPC⟩

omit [Field F] [DecidableEq F] in
theorem probe_cost (a : Desk F P) :
    7*(a.queries .plus).length+1 + (7*(a.queries .idle).length+1) ≤
      7*a.shelf.axes.length+2 := by
  have h := a.linear
  omega

#print axioms scan
#print axioms probe
end WordRAM.Native.Probe
