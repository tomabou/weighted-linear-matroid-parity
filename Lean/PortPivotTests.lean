import PortPivotQueue

/-! Real comparison instructions PC 228–242. The sentinel path does not read an uninitialized price. All equal-key ties preserve the earlier line. -/
namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

variable {a b r s : Nat} {d e : Bid}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem tests (s : Compare u x y j) (lt : (record y).line < j)
    (prev : y.index 33 = slot (record y).line) :
    (∃ t ≤ 6, Segment (live tail sc u) (jump y 229) (jump y 239) t ∧
      cheaper x (current y) (record y)) ∨
    (∃ t ≤ 6, Segment (live tail sc u) (jump y 229) (jump y 243) t ∧
      cheaper x (record y) (current y)) := by
  have k := s.openBid.ptr
  have val : y.value (y.index 28) = mainKey x (current y) := by
    change _ = x.value (slot (y.index 25))
    rw [k.keep.vals,k.price,k.line]
  have old : y.value (y.index 33) = mainKey x (record y) := by
    rw [k.keep.vals,prev];rfl
  have h1 : live tail sc u (jump y 229) = .step
      (if mainKey x (current y) ≤ mainKey x (record y) then jump y 231 else jump y 230) := by
    rw [pc tail sc (n:=37) (y:=jump y 229) rfl]
    change Op.step (if y.value (y.index 28) ≤ y.value (y.index 33)
        then jump y 231 else jump y 230) = _
    rw [val,old]
  have j1 : live tail sc u (jump y 230) = .step (jump y 243) := by
    rw [pc tail sc (n:=38) (y:=jump y 230) rfl]; rfl
  have h2 : live tail sc u (jump y 231) = .step
      (if mainKey x (record y) ≤ mainKey x (current y) then jump y 233 else jump y 232) := by
    rw [pc tail sc (n:=39) (y:=jump y 231) rfl]
    change Op.step (if y.value (y.index 33) ≤ y.value (y.index 28)
        then jump y 233 else jump y 232) = _
    rw [val,old]
  have j2 : live tail sc u (jump y 232) = .step (jump y 239) := by
    rw [pc tail sc (n:=40) (y:=jump y 232) rfl]; rfl
  have h3 : live tail sc u (jump y 233) = .step
      (if (current y).top ≤ (record y).top then jump y 235 else jump y 234) := by
    rw [pc tail sc (n:=41) (y:=jump y 233) rfl]; rfl
  have j3 : live tail sc u (jump y 234) = .step (jump y 239) := by
    rw [pc tail sc (n:=42) (y:=jump y 234) rfl]; rfl
  have h4 : live tail sc u (jump y 235) = .step
      (if (record y).top ≤ (current y).top then jump y 237 else jump y 236) := by
    rw [pc tail sc (n:=43) (y:=jump y 235) rfl];rfl
  have j4 : live tail sc u (jump y 236) = .step (jump y 243) := by
    rw [pc tail sc (n:=44) (y:=jump y 236) rfl];rfl
  have h5 : live tail sc u (jump y 237) = .step
      (if (current y).mate ≤ (record y).mate then jump y 243 else jump y 238) := by
    rw [pc tail sc (n:=45) (y:=jump y 237) rfl];rfl
  have j5 : live tail sc u (jump y 238) = .step (jump y 239) := by
    rw [pc tail sc (n:=46) (y:=jump y 238) rfl];rfl
  have cur : (current y).line = j := k.line
  by_cases s1 : mainKey x (current y) ≤ mainKey x (record y)
  case neg =>
    rw [ite_eq_right s1] at h1
    exact .inr ⟨2,by decide,.go h1 (.go j1 (.stay _)),by unfold cheaper;grind⟩
  rw [ite_eq_left s1] at h1
  by_cases s2 : mainKey x (record y) ≤ mainKey x (current y)
  case neg =>
    rw [ite_eq_right s2] at h2
    exact .inl ⟨3,by decide,.go h1 (.go h2 (.go j2 (.stay _))),s1,fun l => False.elim (s2 l)⟩
  rw [ite_eq_left s2] at h2
  by_cases s3 : (current y).top ≤ (record y).top
  case neg =>
    rw [ite_eq_right s3] at h3
    exact .inl ⟨4,by decide,.go h1 (.go h2 (.go h3 (.go j3 (.stay _)))),s1,fun _ => .inl (by omega)⟩
  rw [ite_eq_left s3] at h3
  by_cases s4 : (record y).top ≤ (current y).top
  case neg =>
    rw [ite_eq_right s4] at h4
    exact .inr ⟨5,by decide,.go h1 (.go h2 (.go h3 (.go h4 (.go j4 (.stay _))))),
      s2,fun _ => .inl (by omega)⟩
  rw [ite_eq_left s4] at h4
  by_cases s5 : (current y).mate ≤ (record y).mate
  · rw [ite_eq_left s5] at h5
    exact .inr ⟨5,by decide,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.stay _))))),s2,fun _ => by unfold rowKey;omega⟩
  · rw [ite_eq_right s5] at h5
    exact .inl ⟨6,by decide,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go j5 (.stay _)))))),
      s1,fun _ => by unfold rowKey;omega⟩

theorem update (s : Compare u x y j) (p : Written sc u x (grand u)) :
    ∃ z t, Segment (live tail sc u) y z t ∧ t ≤ 11 ∧ After u x z j := by
  have h : live tail sc u y = .step
      (if count u ≤ (record y).line then jump y 239 else jump y 229) := by
    rw [pc tail sc (n:=36) s.pc]
    change Op.step (if y.index 4 ≤ y.index 30 then jump y 239 else jump y (y.pc+1)) = _
    rw [s.pc,s.openBid.ptr.keep.bound];rfl
  obtain ⟨take,pt⟩ := takeSteps tail sc s
  rcases s.openBid.old with ⟨none,_⟩|⟨before,o,price,_⟩
  · have eq : (record y).line = count u := none
    have := s.offer.line
    rw [ite_eq_left (by omega)] at h
    exact ⟨_,5,.go h take,by decide,rfl,pt,accept sc s p (fun bad => by omega)⟩
  · have := s.offer.line
    rw [ite_eq_right (by omega)] at h
    rcases tests tail sc s before price with ⟨t,ht,walk,c⟩|⟨t,ht,walk,c⟩
    · have new := accept sc s p (fun _ => cheap p s.real o c)
      exact ⟨_,_,.go h (join walk take),by omega,rfl,pt,new⟩
    · have keep := decline sc s p before (cheap p o s.real c)
      exact ⟨_,_,.go h walk,by omega,rfl,s.openBid.ptr.move,keep.same rfl rfl⟩

end PortPivot

