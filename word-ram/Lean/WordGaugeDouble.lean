import WordGaugeMasker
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

namespace Double
open ParityUnits WordOrbit.Stamp.Arm
variable {U : Units g.desk.s.g Nat} {c z e l : Nat}

open Ordinary
variable {loss : Option Nat} {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}

structure Boot (ρ : Env b) (N k : Nat) (g : Birth F P) : Prop extends Pins ρ N k g where
  room : Small b (N+1)
  fork : ∃ (U : Units g.desk.s.g Nat) (i j : Nat),Valid N g U ∧ Fork U i j g.fork ∧
     atReg ρ .blocks i ∧ atReg ρ .width j

structure Holds (h out : Mem b) (k : Nat) : Prop where
  gr : ∀p,Small b p→∀j,Small b j→(p≠8 ∨ j≠2 ∧ j≠5 ∧ j≠6)→(p≠7 ∧ p≠2 ∨ j≠k)→
    ∀z,get out .gram p j z=get h .gram p j z
  other : ∀a,a≠.gram→out a=h a

def solve := Cmd.both arms (.both arrange (.both apex pair))
def time (N : Nat) := (bill 5 N+bill 6 N)+(4+N*149+(19+(9+9)))
theorem charge : time N=649*N+107:=by unfold time bill price fee;omega

theorem compute (s : Boot ρ N k g) (tr : Links h N g) :
    ∃out,Exec h ρ solve out (time N) ∧ Holds h out k ∧
      get out .gram 2 k 0=dir g.link.1 ∧ get out .gram 2 k 1=dir g.link.2 ∧
      ∀i<N,get out .gram 7 k (dir i)=bit (g.mask i) := by
  obtain ⟨U,i,j,v,tree,left,right⟩:=s.fork
  obtain ⟨q,a,r₀,l₀,f₀,ready⟩:=double s.toConst s.room v tr left right tree s.wide
  obtain ⟨b,r₁,f₁,m⟩:=paintRun s.toPins ready
  obtain ⟨c,r₂,f₂,t⟩:=pin s.toPins m
  obtain ⟨d,r₃,f₃,u,v⟩:=links s.toPins c
  refine ⟨d,.both r₀ (.both r₁ (.both r₂ r₃)),⟨?_,?_⟩,u,v,?_⟩
  · intro p sp j sj n l z
    rw [f₃.gr _ sp _ sj (by omega),f₂.gr _ sp _ sj (by omega),f₁.gr _ sp _ sj (by omega),
      f₀.gr _ sp _ sj (by omega),l₀.gr _ sp _ sj (by omega)]
  · intro b ne;rw [f₃.other _ ne,f₂.other _ ne,f₁.other _ ne,f₀.other _ ne,l₀.other _ ne]
  intro i mi
  rw [f₃.gr 7 (s.space.down (by decide)) _ s.cut.small (.inl (by decide)),t i mi]

theorem renew (prior : Index h N w) (p : Patch w W loss (some g))
    (s : Boot ρ N (slot w loss) g) (tr : Links h N g) :
    ∃out,Exec h ρ solve out (time N) ∧ Holds h out (slot w loss) ∧ Index out N W := by
  obtain ⟨y,r,frame,l,t,q⟩:=compute s tr
  have split (j : Nat) (m : j∈W.cs) : j=slot w loss ∨ j∈rest w.cs loss:=by
    rw [p.order] at m;exact List.mem_cons.mp m
  have stable (j : Nat) (m : j∈rest w.cs loss) (a : Nat) (ha : a=2 ∨ a=7) (i : Nat) :
      get y .gram a j i=get h .gram a j i := by
    have lt : j<slot w loss:=Desk.spareGt m
    exact frame.gr _ (s.space.down (by omega)) _ (s.cut.small.down (by omega)) (by omega) (by omega) i
  have birth:=p.born _ rfl
  refine ⟨y,r,frame,?_,?_,?_⟩
  · intro j m
    rcases split j m with rfl|u
    · rw [birth.2];exact l
    rw [(p.keep _ u).2,stable _ u _ (.inl rfl)]
    exact prior.first _ (sub _ _ u)
  · intro j m
    rcases split j m with rfl|u
    · rw [birth.2];exact t
    rw [(p.keep _ u).2,stable _ u _ (.inl rfl)]
    exact prior.last _ (sub _ _ u)
  intro j m i mi
  rcases split j m with rfl|u
  · rw [birth.1];exact q i mi
  rw [(p.keep _ u).1,stable _ u _ (.inr rfl)]
  exact prior.bits _ (sub _ _ u) _ mi

theorem native (prior : Index file.main N w) (p : Patch w W loss (some g))
    (s : Boot file.env N (slot w loss) g) (tr : Links file.main N g)
    (code : Native.fetch prog σ=.execute false solve) :
    ∃out,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩)
      (649*N+108) ∧ Holds file.main out (slot w loss) ∧ Index out N W := by
  obtain ⟨y,r,f,m⟩:=renew prior p s tr
  refine ⟨y,.one ?_,f,m⟩
  unfold Tick;rw [code]
  rw [charge] at r
  exact .execute r


#print axioms native
end Double
end WordRAM.Native.Low32.Chrono
