import WordBootProgram
import WordCPUAddress

/-! Direct finite-field replay for the padded, initial matrix loader
(legacy PCs 32..62). No weights or radix operations in this region. -/
namespace WordBootLoader
open Lean.Grind ParityCode ParityRectRun ParityMachine
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.Address

def source : Program := PortController.program (PortController.loader [])
def ops : List Code := (PortController.loader []).map Code.ordinary

def jumpSafe : Inst → Prop
  | .le _ _ j | .leW _ _ j | .iszero _ j | .jump j => 32≤j ∧ j≤63
  | _ => True

local instance (op : Inst) : Decidable (jumpSafe op) := by
  cases op <;> unfold jumpSafe <;> infer_instance

theorem old_fetch {pc : Nat} (low : 32≤pc) (_high : pc<63) :
    source.getD pc .abort = (PortController.loader []).getD (pc-32) .abort := by
  have e : source=PortController.program [] ++ PortController.loader [] := rfl
  have length : (PortController.program []).length=32 := rfl
  simp only [e,List.getD,List.getElem?_append_right (by rwa [length]),length]

theorem old_typed {pc : Nat} (low : 32≤pc) (high : pc<63) :
    price (source.getD pc .abort)=false ∧ jumpSafe (source.getD pc .abort) := by
  rw [old_fetch low high]
  have a : ∀ j : Fin 31, price ((PortController.loader []).getD j.val .abort)=false ∧
      jumpSafe ((PortController.loader []).getD j.val .abort) := by decide
  exact a ⟨pc-32,by omega⟩

theorem native_fetch (front back : List Code) (pre : front.length=32)
    {pc : Nat} (low : 32≤pc) (high : pc<63) :
    (front++ops++back).getD pc (.ordinary .abort) = .ordinary (source.getD pc .abort) := by
  rw [old_fetch low high,show pc=front.length+(pc-32) by rw [pre]; omega,
    WordBootCell.embedded front ops back (pc-32) (by change pc-32<31; omega)]
  simp only [ops,List.getD,List.getElem?_map]
  rw [show front.length+(pc-32)-32=pc-32 by rw [pre]; omega]
  cases (PortController.loader [])[pc-32]? <;> rfl

variable {b f : Nat} {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {u : Input F P} {sc : Scalars P} {x y z : Ctrl F P} {C : Codec F f}
    {weights : Ix b → Word b} {H : File b}

theorem step_pc {op : Inst} (lo : 32≤x.pc) (hi : x.pc<63)
    (w : jumpSafe op) (s : decode sc u x op = .step y) : 32≤y.pc ∧ y.pc≤63 := by
  cases op <;> simp only [ParityCode.decode,jumpSafe] at s w
  all_goals try split at s
  all_goals try contradiction
  all_goals cases s
  all_goals dsimp only
  all_goals omega

def atNative (C : Codec F f) (x : Ctrl F P) (H : File b) : Machine b f :=
  ⟨lower b C x,H⟩

theorem step_native (front back : List Code) (pre : front.length=32)
    (lo : 32≤x.pc) (hi : x.pc<63) {n : Nat} (h : Bounded x n)
    (base : WordRAM.Address.initial source u ≤ n)
    (room : Small b n) (s : code source sc u x = .step y) :
    Tick C ⟨image b C u,weights⟩ (front++ops++back) (atNative C x H)
      (.step (atNative C y H)) 1 := by
  have natural (z : Nat) (p : z≤n) : Small b z := room.down p
  have w : Size b u x := by
    refine ⟨natural _ ?_,natural _ ?_,natural _ ?_,natural _ h.1,fun i => natural _ (h.2 i)⟩
    all_goals simp only [WordRAM.Address.initial,Input.n] at base ⊢; omega
  have p := native_fetch front back pre lo hi
  change Do C ⟨image b C u,weights⟩ (lower b C x) H
    ((front++ops++back).getD (idx b x.pc).val _) _ _
  rw [idx_eq w.pc,p]
  have ok := WordRAM.Address.ok (source.getD x.pc .abort)
    (room.down (Nat.le_trans (static_ok _ _) (by unfold WordRAM.Address.initial at base; omega))) (old_typed lo hi).1
  have t := Ordinary.simulate sc C w (source.getD x.pc .abort) ok
  rw [show ParityCode.decode sc u x (source.getD x.pc .abort) = .step y from s] at t
  change dispatch C (image b C u) (lower b C x) (source.getD x.pc .abort) = .step (lower b C y) at t
  have out : lift H (dispatch C (image b C u) (lower b C x) (source.getD x.pc .abort)) =
      .step (atNative C y H) := by rw [t]; rfl
  rw [←out]
  exact .core _

theorem segment (front back : List Code) (pre : front.length=32) {t n : Nat}
    (s : Segment (code source sc u) x y t) (lo : 32≤x.pc) (hi : x.pc≤63)
    (h : Bounded x n) (base : WordRAM.Address.initial source u ≤ n)
    (room : Small b (n+t)) :
    (t=0 ∧ x=y) ∨
      Run C ⟨image b C u,weights⟩ (front++ops++back) (atNative C x H)
        (.step (atNative C y H)) t := by
  induction s generalizing n with
  | stay => exact .inl ⟨rfl,rfl⟩
  | @go x z y t act chain ih =>
    have kn : Small b n := room.down (by omega)
    have pc : x.pc<63 := by
      by_cases less : x.pc<63
      · exact less
      have eq : x.pc=63 := by omega
      unfold ParityCode.code at act
      rw [eq] at act
      contradiction
    have load := step_native (C:=C) (weights:=weights) (H:=H) front back pre lo pc h base kn act
    have pos := step_pc lo pc (old_typed lo pc).2 act
    have hb := growth h
      (Nat.le_trans (static_ok source x.pc) (by unfold WordRAM.Address.initial at base; omega)) act
    have rr := ih pos.1 pos.2 hb (by omega) (by rwa [show n+1+t=n+(t+1) by omega])
    rcases rr with ⟨rfl,rfl⟩|run
    · exact .inr (.one load)
    · exact .inr (by
        have e := Run.more load run
        simpa only [Nat.add_comm 1 t] using e)

theorem segment_bound {n t : Nat} (s : Segment (code source sc u) x y t)
    (h : Bounded x n) (base : WordRAM.Address.initial source u≤n) :
    Bounded y (n+t) := by
  induction s generalizing n with
  | stay => simpa only [Nat.add_zero] using h
  | @go x z y t act _ ih =>
    have cut : span (source.getD x.pc .abort) ≤ n := Nat.le_trans (static_ok source x.pc) (by unfold WordRAM.Address.initial at base; omega)
    have now := growth h cut act
    have after := ih now (by omega)
    simpa only [show n+1+t=n+(t+1) by omega] using after

theorem load (front back : List Code) (pre : front.length=32)
    (legal : u.Legal) (even : u.m%2=0) (entry : PortController.Entry sc u x)
    {n : Nat} (h : Bounded x n) (base : WordRAM.Address.initial source u ≤ n)
    (room : Small b (n+32*u.m*u.n)) :
    ∃ y t, Run C ⟨image b C u,weights⟩ (front++ops++back) (atNative C x H)
      (.step (atNative C y H)) t ∧ PortController.Loaded sc u y ∧ t≤32*u.m*u.n ∧
      Bounded y (n+32*u.m*u.n) := by
  obtain ⟨y,t,s,lim,load⟩ := PortController.load [] sc legal even entry
  have d := segment (C:=C) (weights:=weights) (H:=H) front back pre s
    (by rw [entry.pc]; exact Nat.le_refl _) (by rw [entry.pc]; decide) h base (room.down (by omega))
  rcases d with ⟨_,rfl⟩|real
  · have e := entry.pc
    rw [load.pc] at e
    contradiction
  have final := segment_bound s h base
  exact ⟨y,t,real,load,lim,⟨by have := final.1; omega,fun i => by have := final.2 i; omega⟩⟩

#print axioms load
end WordBootLoader
