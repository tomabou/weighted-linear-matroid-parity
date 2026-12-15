import WordBootCount

/-! A fixed-width translation of the ordinary opcodes reaching the first
pivot. The program counter is the only renamed component. Ordinary
fallthroughs make one explicit charged jump between blocks. -/
namespace WordBootReloc
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC)

def translate (jump : Nat) : Inst → Inst
  | .jump _ => .jump jump
  | .le x y _ => .le x y jump
  | .iszero x _ => .iszero x jump
  | op => op

def branchTarget : Inst → Option Nat
  | .jump q | .le _ _ q | .iszero _ q => some q
  | _ => none

def taken [Lean.Grind.Field F] [DecidableEq F] (C : Codec F f) (v : State b f) : Inst → Bool
  | .jump _ => true
  | .le x y _ => decide (labelAt v x≤labelAt v y)
  | .iszero x _ => decide (C.dec (v.data (socket v x))=0)
  | _ => false

def retag (pc : Nat) : Next b f → Next b f
  | .step y => .step (go y pc)
  | other => other

def place (a : Nat→Nat) (C : Codec F f) (x : Ctrl F P) (H : File b) : Machine b f :=
  atPC (lower b C x) H (a x.pc)

variable {b f : Nat} {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {v : State b f} {op : Inst}

theorem socket_pc (v : State b f) (pc : Nat) (r : Adr) :
    socket (go v pc) r=socket v r := by cases r <;> rfl

set_option linter.unusedSimpArgs false in
theorem jump_dispatch {pc : Nat} (size : Small b pc) (straight : Address.price op = false) :
    dispatch C I.data (go v pc) (translate (pc+2) op) =
      retag (if taken C v op then pc+2 else pc+1) (dispatch C I.data v op) := by
  have sock (r : Adr) : socket (⟨idx b pc, v.ix, v.data, v.out⟩ : State b f) r=socket v r :=
    socket_pc v pc r
  cases op <;> simp only [Address.price,translate,taken,Bool.false_eq_true,
    Bool.true_eq,ite_false,ite_true,decide_eq_true_eq] at straight ⊢
  all_goals try contradiction
  all_goals
    unfold dispatch
    simp only [socket_pc,labelAt]
  case le x y j =>
    by_cases h : (v.ix (socket v x)).val≤(v.ix (socket v y)).val <;>
      simp [go,next,idx_eq size,h,retag] 
  case iszero x j =>
    by_cases h : C.dec (v.data (socket v x))=0 <;>
      simp [go,next,idx_eq size,h,retag]
  case entry d x y =>
    by_cases h : (v.ix (socket v x)).val<I.data.m.val ∧ (v.ix (socket v y)).val<I.data.n.val <;>
      simp [h,retag,sf,next,go,idx_eq size,socket_pc,sock]
  case inv d x =>
    by_cases h : C.dec (v.data (socket v x))=0 <;>
      simp [h,retag,sf,next,go,idx_eq size,socket_pc,sock]
  case emit x =>
    by_cases h : (v.ix (socket v x)).val<I.data.g.val <;>
      simp [h,retag,next,go,idx_eq size,socket_pc,sock]
  all_goals simp only [retag,sf,si,socket_pc,next,go,idx_eq size,sock]

variable {P : Type} [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}

set_option linter.unusedSimpArgs false in
theorem original_pc (size : Size b u x) (all : Address.span op < 2^b)
    (act : ParityCode.decode sc u x op = .step y) (plain : Address.price op=false)
    (can : Small b (x.pc+1)) :
    y.pc = if taken C (lower b C x) op then (branchTarget op).getD (x.pc+1) else x.pc+1 := by
  have old := simulate sc C size op (Address.ok op all plain)
  rw [act] at old
  change dispatch C (image b C u) (lower b C x) op = .step (lower b C y) at old
  have h : y.pc < 2^b := by
    cases op <;> simp only [ParityCode.decode,Address.span,Address.price] at act all plain
    all_goals try contradiction
    all_goals repeat first | split at act | contradiction
    all_goals cases act
    all_goals dsimp only
    all_goals exact (by unfold Small at can; omega)
  have f (p q : State b f) (e : Next.step p=Next.step q) : p.pc.val=q.pc.val :=
    congrArg (fun z : Next b f => match z with | .step t => t.pc.val | _ => 0) e
  have en := idx_eq size.pc
  have yn := idx_eq h
  cases op <;> simp only [Address.price,taken,branchTarget,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false,
    decide_eq_true_eq, Option.getD_some] at plain ⊢
  all_goals try contradiction
  all_goals
    unfold dispatch at old
    try simp only [next,go,si,sf,lower,en,labelAt] at old ⊢
    all_goals repeat first | split at old | contradiction
    all_goals try contradiction
    all_goals
      have v := f _ _ old
      simp_all only [idx_eq can,yn,idx_eq,ite_eq_left,ite_eq_right,Option.getD_some,Nat.add_comm]
      try exact v.symm
      try rfl
      all_goals
        simp only [Address.span] at all
        rw [idx_eq (show Small b _ from by unfold Small; omega)] at v
        exact v.symm

#print axioms jump_dispatch
end WordBootReloc
