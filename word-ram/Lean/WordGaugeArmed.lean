import WordGaugeSpray
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

variable {d r : Nat} {gate stem : Expr} {elig : Bool} {f : Nat→Tags} {dom site : Nat→Bool}
def vote (gate stem : Expr) :=
  iteE (eq gate stem) (notE (eq (.reg .inner) stem)) (eq (.reg .inner) stem)

theorem voted (c : Const ρ) (si : atReg ρ .inner i)
    (in₀ : Reads h ρ gate d) (st : Reads h ρ stem r) (sd : Small b d) (sr : Small b r) :
    Reads h ρ (vote gate stem) (bit (decide (if d=r then i≠r else i=r))) := by
  have eq₀:=Reads.equal c in₀ st sd sr
  have eq₁:=Reads.equal c (.reg si) st si.small sr
  apply Reads.ite eq₀
  · intro e
    simpa [_root_.of_decide_eq_true e] using Reads.neg c eq₁
  intro ne
  simpa [_root_.of_decide_eq_false ne] using eq₁

def armed (scope enable gate stem : Expr) : Figure :=
  ⟨iteE scope (andE enable (vote gate stem)) (readAt 15),
    iteE scope enable (readAt 17),iteE scope .zero (readAt 16)⟩

def replace (f : Nat→Tags) (dom site : Nat→Bool) (d r i : Nat) :=
  if dom i then localAt (site i) (some d) r i else f i

structure Look (h y : Mem b) (i : Nat) : Prop where
  gr : ∀x,Small b x→∀j,Small b j→x≠8 ∨ j<15 ∨ 17<j→∀z,get y .gram x j z=get h .gram x j z
  old : ∀j,15<j→j≤17→get y .gram 8 j i=get h .gram 8 j i

theorem UpTo.look (u : UpTo old h i) (c : Const ρ) (si : Small b i) : Look old h i :=
  ⟨fun _ a _ b ne _=>u.gr _ a _ b _ (by omega),fun j l r=>u.gr _ (c.space.down (by decide))
    _ (c.space.down (by omega)) _ (by grind)⟩

theorem Look.first (a : Look old h i) (c : Const ρ) (t : Tags) : Look old (First h i t) i:=by
  have fr : Frame h (First h i t) 8 15:=Frame.id.put _ _
  exact ⟨fun _ sx _ sy ne z=>(fr.gr _ sx _ sy (by omega) z).trans (a.gr _ sx _ sy ne z),
    fun j l r=>(fr.gr _ (c.space.down (by decide)) _ (c.space.down (by omega)) (.inr (by omega)) i).trans
      (a.old j l r)⟩

theorem First.outside (t : Tags) : Frame h (First h i t) 8 15:=Frame.id.put _ _
theorem Second.outside (t : Tags) : Frame (First h i t) (Second h i t) 8 17:=Frame.id.put _ _

def Supply (h : Mem b) (ρ : Env b) (N : Nat) (scope enable : Expr) (dom site : Nat→Bool) :=
  ∀i<N,∀y,Look h y i→Reads y (bind ρ .inner i) scope (bit (dom i)) ∧
    (dom i=true→Reads y (bind ρ .inner i) enable (bit (site i)))

theorem armedAt (a : Const ρ) (len : atReg ρ .terms N) (hit : atReg ρ .ti d)
    (tip : atReg ρ .tj r) (prior : Data h N f) (s : Supply h ρ N e₁ e₂ dom site)
    (s₀ : ∀i<N,∀y,(∀x,Small b x→∀j,Small b j→x≠8 ∨ j<15 ∨ 17<j→∀z,get y .gram x j z=get h .gram x j z)→
      Reads y (bind ρ .inner i) e₁ (bit (dom i))) :
    Supplied (armed e₁ e₂ (.reg .ti) (.reg .tj)) h ρ N (replace f dom site d r) := by
  intro i m y u
  let σ:=bind ρ .inner i
  have c : Const σ:=⟨a.one,a.neg,a.space⟩
  have si : atReg σ .inner i:=one_bound (len.small.down (by omega))
  have seen:=u.look a si.small
  obtain ⟨first,fok⟩:=s i m y seen
  let t:=replace f dom site d r i
  obtain ⟨second,sok⟩:=s i m _ (seen.first a t)
  have step:= (show Frame (First y i t) (Second y i t) 8 17 from Frame.id.put _ _)
  have third : Reads (Second y i t) σ e₁ (bit (dom i)):=by
    -- scope is independent of the candidate flag
    exact s₀ i m _ (fun x sx j sj ne z=>(step.gr _ sx _ sj (by omega) z).trans
      ((seen.first a t).gr x sx j sj ne z))
  obtain ⟨pa,pb,pc⟩:=prior i m
  refine ⟨first.ite ?_ ?_,second.ite ?_ ?_,third.ite ?_ ?_⟩
  · intro hm
    rw [replace,ite_eq_left hm,localAt]
    exact (fok hm).conj (voted c si (.reg (show atReg σ .ti d from hit))
      (.reg (show atReg σ .tj r from tip)) hit.small tip.small)
  · intro hm
    have v:=read8 (h:=y) c si (p:=15) (by decide)
    rw [u.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) _
      (.inr (.inr (.inr ⟨Nat.le_refl _,si.small⟩))),pa] at v
    rw [replace,ite_eq_right (by simp [hm])]
    exact v
  · intro hm;rw [replace,ite_eq_left hm,localAt];exact sok hm
  · intro hm
    have v:=read8 (h:=First y i t) c si (p:=17) (by decide)
    rw [(seen.first a t).old 17 (by decide) (by decide),pb] at v
    show Reads _ _ _ (bit t.candidate)
    have eq₁ : t=f i:=ite_eq_right (by simp [hm])
    rw [eq₁];rw [eq₁] at v;exact v
  · intro hm
    have eq₁ : t=localAt (site i) (some d) r i:=ite_eq_left hm
    change Reads _ _ _ (bit t.idle)
    rw [eq₁,localAt];exact .zero
  intro hm
  have v:=read8 (h:=Second y i t) c si (p:=16) (by decide)
  rw [step.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) (.inr (by decide)),
    (seen.first a t).old 16 (by decide) (by decide),pc] at v
  have eq₁ : t=f i:=ite_eq_right (by simp [hm])
  change Reads _ _ _ (bit t.idle)
  rw [eq₁];rw [eq₁] at v;exact v

#print axioms armedAt
end Tint
end WordRAM.Native.Low32.Chrono
