import WordBootWeightStep
import Mathlib.Tactic.Ring

/-! Input weights and their exact absolute sum are read by one native
loop, with no padded weight or scalar radius supplied as advice. -/
namespace WordBootWeightRun
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC leAt jumpAt)
open WordBootCursor (bump bump_read bump_other addAt)
open WordBootGate (sameEnv ownEnv)

def code (p done : Nat) : List Code :=
  [.ordinary (.le (.reg 1) (.reg 2) done)] ++ WordBootWeightStep.code (p+1) ++
  [.ordinary (.inc (.reg 2) (.reg 2)),.ordinary (.jump p)]

structure Placed (pr : List Code) (p done : Nat) : Prop where
  test : pr.getD p (.ordinary .abort) = .ordinary (.le (.reg 1) (.reg 2) done)
  lap : WordBootWeightStep.Placed pr (p+1)
  advance : pr.getD (p+9) (.ordinary .abort) = .ordinary (.inc (.reg 2) (.reg 2))
  back : pr.getD (p+10) (.ordinary .abort) = .ordinary (.jump p)

def sum (w : Nat → Int) (j : Nat) := ((List.range j).map fun i => (w i).natAbs).sum

theorem sum_step (w : Nat → Int) (j : Nat) : sum w (j+1) = sum w j+(w j).natAbs := by
  simp only [sum,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem sum_bound {w : Nat → Int} {W g : Nat}
    (bounded : ∀ j<g, (w j).natAbs≤W) (j : Nat) (le : j≤g) : sum w j≤j*W := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [sum_step,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (bounded j (by omega))

variable {b f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {pr : List Code} {p done : Nat}

structure Ready (σ : State b f) (H : File b) (w : Nat → Int) (g j : Nat) : Prop where
  top : labelAt σ (.reg 1)=g
  next : labelAt σ (.reg 2)=j
  mass : atReg H.env .hit (sum w j)
  one : atReg H.env .outer 1
  neg : atReg H.env .scale (-1)
  weights : ∀ i<j, get H.main .digit i 0 0=w i

theorem preserve_slot (σ : State b f) (H : File b) (a : Int)
    (r : Reg) (h₁ : r≠.old) (h₂ : r≠.seen) (h₃ : r≠.hit) (h₄ : r≠.labels) :
    ((WordBootWeightStep.state I σ H a).env r).val=(H.env r).val := by
  unfold WordBootWeightStep.state
  simp [WordBootGate.save,WordRAM.bind,h₁,h₂,h₃,h₄]

theorem actual_weight {w : Nat → Int} (loaded : ∀ j<I.data.g.val, (I.weights (idx b j)).val=w j)
    {j : Nat} (actual : labelAt σ (.reg 2)=j) (room : Small b j) (inside : j<I.data.g.val) :
    WordBootWeightStep.raw I σ = w j := by
  have e : σ.ix (socket σ (.reg 2))=idx b j := by
    apply Fin.eq_of_val_eq
    rw [idx_eq room]
    exact actual
  rw [WordBootWeightStep.raw,e,loaded _ inside]

theorem state_row {w : Nat → Int} {g j : Nat}
    (s : Ready σ H w g j) (ra : WordBootWeightStep.raw I σ=w j)
    (jr : Small b j) (jr1 : Small b (j+1))
    (fit : Fits b (sum w (j+1) : Int)) (regs : Small b 2) :
    Ready (bump σ 2) (WordBootWeightStep.state I σ H (sum w j : Int)) w g (j+1) := by
  have eq := WordBootCursor.bump_other σ regs (regs.down (by decide : 1≤2)) (by decide : 1≠2)
  refine ⟨eq.trans s.top,?_,?_,?_,?_,?_⟩
  · have e := WordBootCursor.bump_read σ 2 (by rwa [s.next])
    exact e.trans (by rw [s.next])
  · have e : ((sum w j : Nat) : Int)+(WordBootWeightStep.raw I σ).natAbs = ((sum w (j+1) : Nat) : Int) := by
      rw [ra,sum_step,Int.natCast_add]
    unfold atReg WordBootWeightStep.state
    simp [WordBootGate.save,WordRAM.bind,
      e,WordRAM.decode fit]
  · exact (preserve_slot σ H _ .outer (by decide) (by decide) (by decide) (by decide)).trans s.one
  · exact (preserve_slot σ H _ .scale (by decide) (by decide) (by decide) (by decide)).trans s.neg
  · intro i mi
    have ri : Small b i := jr.down (by omega)
    unfold WordBootWeightStep.state
    simp only
    have rf : Fits b (WordBootWeightStep.raw I σ) := (I.weights (σ.ix (socket σ (.reg 2)))).property
    rw [s.next,read_put _ _ _ ri small_zero small_zero j 0 0 rf]
    by_cases eq : i=j
    · subst i
      simp [ra]
    · simp [eq]
      exact s.weights i (by omega)

theorem iterate (L : Placed pr p done) (room : Small b (p+10))
    (regs : Small b 2) {w : Nat → Int} {W g j : Nat}
    (length : I.data.g.val=g) (loaded : ∀ j<g, (I.weights (idx b j)).val=w j)
    (bounded : ∀ j<g, (w j).natAbs≤W)
    (dim : Small b g) (massRoom : Small b (g*W))
    (cur : j≤g) (start : Ready σ H w g j) :
    ∃ T fee, Run C I pr (atPC σ H p) (.step (atPC
      (WordBootCursor.write σ 2 g) T done)) fee ∧ fee≤32*(g-j)+1 ∧
      Ready (WordBootCursor.write σ 2 g) T w g g ∧ T.aux=H.aux := by
  let n := g-j
  have amount : n=g-j := rfl
  clear_value n
  induction n generalizing σ H j with
  | zero =>
    have eq : j=g := by omega
    have q := leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=1) (c:=2) (dest:=done)
      (room.down (show p≤p+10 by omega)) L.test
    have id : WordBootCursor.write σ 2 g=σ := by
      have eq' : idx b g = σ.ix (idx b 2) := by
        apply Fin.eq_of_val_eq
        rw [idx_eq dim]
        exact (start.next.trans eq).symm
      unfold WordBootCursor.write
      rw [eq']
      have p : ParityMachine.put σ.ix (idx b 2) (σ.ix (idx b 2))=σ.ix := by
        funext a
        by_cases e : a=idx b 2
        · subst a; simp [ParityMachine.put]
        · simp [ParityMachine.put,e]
      rw [p]
    rw [start.top,start.next,ite_eq_left (by omega : g≤j)] at q
    have ready : Ready σ H w g g := eq ▸ start
    rw [id]
    exact ⟨H,1,.one q,by omega,ready,rfl⟩
  | succ n ih =>
    have sub : j<g := by omega
    have q := leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=1) (c:=2) (dest:=done)
      (room.down (show p≤p+10 by omega)) L.test
    rw [start.top,start.next,ite_eq_right (by omega : ¬g≤j)] at q
    have l : j<I.data.g.val := by omega
    have jr := dim.down (show j≤g by omega)
    have jr1 := dim.down (show j+1≤g by omega)
    have raw := actual_weight (I:=I)
      (fun j hj => loaded j (by omega)) start.next jr l
    have inside : labelAt σ (.reg 2)<I.data.g.val := by rw [start.next,length]; exact sub
    have room' : Fits b (sum w (j+1) : Int) := nat_fits
      (massRoom.down (Nat.le_trans (sum_bound bounded _ (by omega)) (Nat.mul_le_mul_right W (by omega))))
    have f : Fits b ((sum w j : Int)+(WordBootWeightStep.raw I σ).natAbs) := by
      rw [raw,←Int.natCast_add,←sum_step]
      exact room'
    obtain ⟨cost,t,fee⟩ := WordBootWeightStep.lap (C:=C) (I:=I) (H:=H) (σ:=σ)
      L.lap (room.down (by omega : p+1+7≤p+10)) inside start.mass start.one start.neg f
    let T := WordBootWeightStep.state I σ H (sum w j)
    have a9 := addAt (C:=C) (I:=I) (H:=T) (σ:=σ) (r:=2)
      (room.down (by omega : p+9≤p+10)) L.advance
    have a10 := jumpAt (C:=C) (I:=I) (H:=T) (σ:=bump σ 2) room L.back
    obtain ⟨Z,q',rest,lim,last,fr⟩ :=
      ih (σ:=bump σ 2) (H:=T) (j:=j+1) (by omega) (state_row start raw jr jr1 room' regs) (by omega)
    have e : WordBootCursor.write (bump σ 2) 2 g=WordBootCursor.write σ 2 g := by
      unfold bump WordBootCursor.write
      have same : ParityMachine.put (ParityMachine.put σ.ix (idx b 2) (idx b (labelAt σ (.reg 2)+1)))
          (idx b 2) (idx b g) = ParityMachine.put σ.ix (idx b 2) (idx b g) := by
        funext x; by_cases e : x=idx b 2 <;> simp [ParityMachine.put,e]
      rw [same]
    have run := Run.more q (t.append (.more a9 (.more a10 rest)))
    rw [e] at run last
    exact ⟨Z,1+(cost+(1+(1+q'))),run,by omega,last,fr⟩

#print axioms iterate
end WordBootWeightRun
