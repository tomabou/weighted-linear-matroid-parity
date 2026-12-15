import WordGaugeFlags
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

def apex : Cmd := .store .gram (lit 7) (.reg .ti) (.reg .tj) (.reg .labels)
def pair : Cmd := .both (.store .gram (lit 2) (.reg .ti) .zero (.reg .dig))
  (.store .gram (lit 2) (.reg .ti) (.reg .labels) (.reg .seen))
def cmd : Cmd := .both flag (.both arrange (.both apex pair))
def tariff (N m : Nat) := flags N m+(4+N*64+(19+(9+9)))

theorem fee (N m : Nat) : tariff N m=109*N+51*m+49 := by
  unfold tariff flags writes;omega

theorem pin (s : Setup ρ N k g) (l : ∀i<N,get h .gram 7 k (dir i)=bit (touched g i)) :
    ∃out,Exec h ρ apex out 19 ∧ Frame h out 7 k ∧
      ∀i<N,get out .gram 7 k (dir i)=bit (g.mask i) := by
  refine ⟨_,.store (s.literal _ (by decide)) (var_read s.cut) (var_read s.tip) (var_read s.one),
    Frame.id.put _ _,?_⟩
  intro i mi
  rw [read_put _ _ _ (s.space.down (by decide)) s.cut.small (s.wide.small.down (show dir i≤N from mi))
    _ _ _ s.one.fit,l _ mi]
  by_cases e : i=g.tip
  · subst i;simp [Birth.mask,atTip,bit]
  have eq : g.mask i=touched g i := by
    unfold Birth.mask area touched keys
    exact Bool.eq_iff_iff.mpr (by simp [e])
  rw [eq,ite_eq_right (by unfold dir;omega)]

theorem links (s : Setup ρ N k g) (h : Mem b) :
    ∃out,Exec h ρ pair out (9+9) ∧ Frame h out 2 k ∧
      get out .gram 2 k 0=dir g.link.1 ∧ get out .gram 2 k 1=dir g.link.2 := by
  have two : Small b 2:=s.space.down (by decide)
  have one : Small b 1:=s.space.down (by decide)
  refine ⟨_,.both (.store (s.literal _ (by decide)) (var_read s.cut) zero_read (var_read s.first))
    (.store (s.literal _ (by decide)) (var_read s.cut) (var_read s.one) (var_read s.last)),
    (Frame.id.put _ _).put _ _,?_,written two s.cut.small one s.last.fit⟩
  rw [read_put _ _ _ two s.cut.small small_zero _ _ _ s.last.fit,ite_eq_right (by simp)]
  exact written two s.cut.small small_zero s.first.fit

structure Index (h : Mem b) (N : Nat) (w : Books P) : Prop where
  first : ∀k∈w.cs,get h .gram 2 k 0=dir (w.link k).1
  last : ∀k∈w.cs,get h .gram 2 k 1=dir (w.link k).2
  bits : ∀k∈w.cs,∀i<N,get h .gram 7 k (dir i)=bit (w.sets k i)

structure Effects (h out : Mem b) (k : Nat) : Prop where
  gr : ∀p,Small b p→∀j,Small b j→(p≠8 ∨ j≠1)→(p≠7 ∧ p≠2 ∨ j≠k)→
    ∀z,get out .gram p j z=get h .gram p j z
  other : ∀a,a≠.gram→out a=h a

theorem change (s : Setup ρ N k g) (tr : Marks h N g) :
    ∃out,Exec h ρ cmd out (tariff N (keys g).length) ∧ Effects h out k ∧
      get out .gram 2 k 0=dir g.link.1 ∧ get out .gram 2 k 1=dir g.link.2 ∧
      ∀i<N,get out .gram 7 k (dir i)=bit (g.mask i) := by
  obtain ⟨a,r₀,f₀,ready⟩:=mark s tr
  obtain ⟨b,r₁,f₁,m⟩:=paintRun s ready
  obtain ⟨c,r₂,f₂,t⟩:=pin s m
  obtain ⟨d,r₃,f₃,u,v⟩:=links s c
  refine ⟨d,.both r₀ (.both r₁ (.both r₂ r₃)),⟨?_,?_⟩,u,v,?_⟩
  · intro p sp j sj n l z
    rw [f₃.gr _ sp _ sj (by omega),f₂.gr _ sp _ sj (by omega),f₁.gr _ sp _ sj (by omega),f₀.gr _ sp _ sj n]
  · intro b ne;rw [f₃.other _ ne,f₂.other _ ne,f₁.other _ ne,f₀.other _ ne]
  intro i mi
  rw [f₃.gr 7 (s.space.down (by decide)) _ s.cut.small (.inl (by decide)),t i mi]

#print axioms change
end WordRAM.Native.Low32.Chrono
