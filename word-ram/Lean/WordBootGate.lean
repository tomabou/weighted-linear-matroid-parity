import WordBootPrimaryCPU
import WordRAMRows

/-! Initial scan reads actual oriented field cells and primary line
weights. No predicate bit or price comparison outcome is preloaded. -/
namespace WordBootGate
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC inst jumpAt)

variable {b f : Nat} {F : Type} [Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {pr : List Code} {p yes no : Nat}

def sample (C : Codec F f) (s : State b f) (a : Adr) := C.dec (s.data (socket s a))
def gateCode (p yes no : Nat) : List Code :=
  [.ordinary (.iszero (.ptr 11) (p+2)),.ordinary (.jump yes),
   .ordinary (.iszero (.ptr 12) no),.ordinary (.jump yes)]

structure Gate (pr : List Code) (p yes no : Nat) : Prop where
  point : ∀ j<4, pr.getD (p+j) (.ordinary .abort) = (gateCode p yes no).getD j (.ordinary .abort)

theorem zeroAt {pc dest : Nat} {a : Adr} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .ordinary (.iszero a dest)) :
    Tick C I pr (atPC σ H pc)
      (.step (atPC σ H (if sample C σ a = 0 then dest else pc+1))) 1 := by
  apply inst room entry (R:=.step _)
  have e : sample C (go σ pc) a = sample C σ a := by cases a <;> rfl
  change Next.step
    (if sample C (go σ pc) a = 0 then go (go σ pc) dest else next (go σ pc)) = _
  rw [e]
  simp only [next,go,idx_eq room]
  split <;> rfl

theorem gate (h : Gate pr p yes no) (r : Small b (p+3)) :
    ∃ q, Run C I pr (atPC σ H p)
      (.step (atPC σ H (if sample C σ (.ptr 11) ≠ 0 ∨ sample C σ (.ptr 12) ≠ 0 then yes else no))) q ∧ q≤3 := by
  have s0 := zeroAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=.ptr 11) (dest:=p+2)
    (show Small b p from r.down (by omega)) (h.point 0 (by decide))
  by_cases e : sample C σ (.ptr 11)=0
  · rw [ite_eq_left e] at s0
    have s2 := zeroAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=.ptr 12) (dest:=no)
      (r.down (show p+2≤p+3 by omega)) (h.point 2 (by decide))
    by_cases f : sample C σ (.ptr 12) = 0
    · rw [ite_eq_left f] at s2
      have out : ¬(sample C σ (.ptr 11) ≠ 0 ∨ sample C σ (.ptr 12) ≠ 0) :=
        fun h => h.elim (· e) (· f)
      rw [ite_eq_right out]
      exact ⟨2,.more s0 (.one s2),by decide⟩
    · rw [ite_eq_right f] at s2
      rw [ite_eq_left (show sample C σ (.ptr 11) ≠ 0 ∨ sample C σ (.ptr 12) ≠ 0 from .inr f)]
      have s3 := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=H) r (h.point 3 (by decide))
      exact ⟨3,.more s0 (.more s2 (.one s3)),by decide⟩
  rw [ite_eq_right e] at s0
  rw [ite_eq_left (show sample C σ (.ptr 11) ≠ 0 ∨ sample C σ (.ptr 12) ≠ 0 from .inl e)]
  have s1 := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=H)
    (r.down (show p+1≤p+3 by omega)) (h.point 1 (by decide))
  exact ⟨2,.more s0 (.one s1),by decide⟩

def price (r : Reg) : Expr := .load .digit (.reg r) .zero .zero

def prepCode : List Code :=
  [.capture .labels (.reg 2), .capture .width (.reg 4),
   .compute false .old (price .labels), .compute false .seen (price .width)]

structure Primer (pr : List Code) (p : Nat) : Prop where
  point : ∀ j<4, pr.getD (p+j) (.ordinary .abort) = prepCode.getD j (.ordinary .abort)

def save (H : File b) (r : Reg) (z : Int) : File b := {H with env := bind H.env r z}

theorem captureAt {pc : Nat} {dst : Reg} {a : Adr} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .capture dst a) :
    Tick C I pr (atPC σ H pc) (.step (atPC σ (save H dst (labelAt σ a)) (pc+1))) 3 := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) H (pr.getD (idx b pc).val _) _ _
  rw [idx_eq room,entry]
  have eq : onward (go σ pc) { H with env := bind H.env dst (labelAt (go σ pc) a) } =
      .step (atPC σ (save H dst (labelAt σ a)) (pc+1)) := by
    cases a <;> simp only [onward,next,go,save,atPC,idx_eq room,labelAt,socket]
  simp only [atPC] at eq
  rw [←eq]
  exact .capture _ _

theorem priceAt {pc j : Nat} {dst r : Reg} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .compute false dst (price r))
    (key : atReg H.env r j) :
    Tick C I pr (atPC σ H pc)
      (.step (atPC σ (save H dst (get H.main .digit j 0 0)) (pc+1))) 6 := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) H (pr.getD (idx b pc).val _) _ _
  rw [idx_eq room,entry]
  have eq : onward (go σ pc) { H with env := bind H.env dst (get H.main .digit j 0 0) } =
      .step (atPC σ (save H dst (get H.main .digit j 0 0)) (pc+1)) := by
    simp only [onward,next,go,save,atPC,idx_eq room]
  simp only [atPC] at eq
  rw [←eq]
  exact .compute (.load (var_read key) zero_read zero_read)
    (H.main .digit (idx b j) (idx b 0) (idx b 0)).property

theorem captured (σ : State b f) (d : Adr) :
    Fits b (labelAt σ d : Int) := nat_fits (σ.ix (socket σ d)).isLt

theorem sameEnv (H : File b) {r s : Reg} (e : r ≠ s) (z : Int) :
    ((save H s z).env r).val = (H.env r).val := by simp [save,WordRAM.bind,e]

theorem ownEnv (H : File b) (r : Reg) {z : Int} (h : Fits b z) :
    ((save H r z).env r).val = z := by simp [save,WordRAM.bind,WordRAM.decode h]

def stagedLines (σ : State b f) (H : File b) : File b :=
  let x := labelAt σ (.reg 2)
  let y := labelAt σ (.reg 4)
  let A := save (save H .labels x) .width y
  save (save A .old (get H.main .digit x 0 0)) .seen (get H.main .digit y 0 0)

theorem prepare (h : Primer pr p) (room : Small b (p+3)) :
    Run C I pr (atPC σ H p) (.step (atPC σ (stagedLines σ H) (p+4))) 18 := by
  let x := labelAt σ (.reg 2)
  let y := labelAt σ (.reg 4)
  let X := save H .labels x
  let Y := save X .width y
  let Z := save Y .old (get H.main .digit x 0 0)
  have x0 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H)
    (dst:=.labels) (a:=.reg 2) (room.down (show p≤p+3 by omega)) (h.point 0 (by decide))
  have x1 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=X)
    (dst:=.width) (a:=.reg 4) (room.down (show p+1≤p+3 by omega)) (h.point 1 (by decide))
  have keyX : atReg Y.env .labels x := by
    unfold Y atReg
    rw [sameEnv _ (by decide : Reg.labels ≠ .width)]
    exact ownEnv H .labels (captured σ (.reg 2))
  have keyY : atReg Z.env .width y := by
    unfold Z atReg
    rw [sameEnv _ (by decide : Reg.width ≠ .old)]
    exact ownEnv X .width (captured σ (.reg 4))
  have x2 := priceAt (C:=C) (I:=I) (σ:=σ) (H:=Y)
    (dst:=.old) (r:=.labels) (room.down (show p+2≤p+3 by omega)) (h.point 2 (by decide)) keyX
  have x3 := priceAt (C:=C) (I:=I) (σ:=σ) (H:=Z)
    (dst:=.seen) (r:=.width) room (h.point 3 (by decide)) keyY
  exact .more x0 (.more x1 (.more x2 (.one x3)))

#print axioms prepare
#print axioms gate
#print axioms priceAt
end WordBootGate
