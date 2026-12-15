import WordBootLoader

/-! Counting ordinary and padded lines before any signed weight operation.
The only legacy trace replayed here consists of single ordinary opcodes. -/
namespace WordBootCount
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.Address
open WordBootLoader (source atNative)
open PortController (Counting)

def ops : List Code := ((source.take 9).map Code.ordinary)

def above : Inst → Prop
  | .le _ _ j | .leW _ _ j | .iszero _ j | .jump j => 9≤j
  | _ => True
local instance (op : Inst) : Decidable (above op) := by
  cases op <;> unfold above <;> infer_instance

theorem old_upper {pc : Nat} (lo : 9≤pc) : above (source.getD pc .abort) := by
  by_cases h : pc<63
  · have check : ∀ i : Fin 54, above (source.getD (9+i.val) .abort) := by decide
    have e := check ⟨pc-9,by omega⟩
    rwa [show 9+(pc-9)=pc by omega] at e
  · have sl : source.length=63 := rfl
    simp only [List.getD,List.getElem?_eq_none (by omega : source.length≤pc),Option.getD_none]
    trivial

theorem plain {pc : Nat} (hi : pc<9) : price (source.getD pc .abort)=false := by
  have checked : ∀ i : Fin 9, price (source.getD i.val .abort)=false := by decide
  exact checked ⟨pc,hi⟩

theorem fetch_core (rest : List Code) {pc : Nat} (hi : pc<9) :
    (ops++rest).getD pc (.ordinary .abort)=.ordinary (source.getD pc .abort) := by
  have e : pc<ops.length := by change pc<9; exact hi
  simp only [List.getD,List.getElem?_append_left e]
  simp only [ops,List.getElem?_map]
  rw [show (source.take 9)[pc]?=source[pc]? by simp only [List.getElem?_take,ite_eq_left hi]]
  cases source[pc]? <;> rfl

variable {b f : Nat} {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {x y : Ctrl F P} {C : Codec F f}
  {weights : Ix b → Word b} {H : File b}

theorem next_above (lo : 9≤x.pc) (act : ParityCode.code source sc u x = .step y) : 9≤y.pc := by
  have ok := old_upper lo
  change decode sc u x (source.getD x.pc .abort)=.step y at act
  generalize source.getD x.pc .abort=op at act ok
  cases op <;> simp only [ParityCode.decode] at act <;> simp only [above] at ok
  all_goals repeat first | split at act | contradiction
  all_goals try contradiction
  all_goals cases act
  all_goals dsimp only
  all_goals omega

theorem trace_above {t : Nat} (lo : 9≤x.pc)
    (s : Segment (ParityCode.code source sc u) x y t) : 9≤y.pc := by
  induction s with
  | stay => exact lo
  | go step _ ih => exact ih (next_above lo step)

theorem segment (rest : List Code) {t j : Nat}
    (s : Segment (ParityCode.code source sc u) x y t) (finish : y.pc<9)
    (pre : Prefix source sc u j x) (room : Small b (initial source u+j+t)) :
    (t=0 ∧ x=y) ∨
    Run C ⟨image b C u,weights⟩ (ops++rest) (atNative C x H) (.step (atNative C y H)) t := by
  induction s generalizing j with
  | stay => exact .inl ⟨rfl,rfl⟩
  | @go x z y t e s ih =>
    have hi : x.pc<9 := by
      by_cases h : 9≤x.pc
      · exact False.elim ((Nat.not_le_of_gt finish) (trace_above h (.go e s)))
      · omega
    have hroom : Small b (initial source u+j) := room.down (by omega)
    have rs := ordinary_prefix pre hroom (plain hi) C weights H
    rw [e] at rs
    have st : Tick C ⟨image b C u,weights⟩ (ops++rest) (atNative C x H)
      (.step (atNative C z H)) 1 := by
      change Do C ⟨image b C u,weights⟩ (lower b C x) H
        ((ops++rest).getD (idx b x.pc).val _) _ _
      rw [idx_eq (address pre hroom).pc, fetch_core rest hi]
      exact rs
    have next := ih finish (.step pre e) (by
      rwa [show initial source u+(j+1)+t=initial source u+j+(t+1) by omega])
    rcases next with ⟨rfl,rfl⟩ | actual
    · exact .inr (.one st)
    · exact .inr (by simpa only [Nat.add_comm 1 t] using Run.more st actual)

theorem raises {t j : Nat} (s : Segment (ParityCode.code source sc u) x y t)
    (prior : Prefix source sc u j x) : Prefix source sc u (j+t) y := by
  induction s generalizing j with
  | stay => simpa only [Nat.add_zero] using prior
  | @go x z y t act _ ih =>
    have h := ih (.step prior act)
    simpa only [show j+1+t=j+(t+1) by omega] using h

theorem count (sc : Scalars P) (rest : List Code) (room : Small b (initial source u+(6*(u.m/2)+2))) :
    ∃ y, Run C ⟨image b C u,weights⟩ (ops++rest) (atNative C u.start H)
      (.step (atNative C y H)) (6*(u.m/2)+2) ∧ Counting u y (u.m%2) ∧ Bounded y (initial source u+(6*(u.m/2)+2)) := by
  obtain ⟨y,s,c⟩ := PortController.counted (PortController.loader []) sc u
  obtain h | h := segment (C:=C) (weights:=weights) (H:=H) rest s (by rw [c.pc]; decide)
    (Prefix.start (p:=source) (sc:=sc) (u:=u)) (by simpa only [Nat.add_zero] using room)
  · omega
  · exact ⟨y,h,c,prefix_bound (by simpa only [Nat.zero_add] using raises s Prefix.start)⟩

#print axioms count
end WordBootCount
