import WordFieldBirthPhoto
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Photo
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

def album:Cmd:=.both (pass false 15) (.both (pass false 16) (.both (pass true 18) (pass true 4)))

def Same8 (h u:Mem b):Prop:=
  ∀j,j≤33→∀i,get u .gram 8 j i=get h .gram 8 j i

theorem same8 (a:Const ρ) (f:Frame old h 28 j):Same8 old h:=
  fun _ l=>f.gr _ (a.space.down (by decide)) _ (a.space.down (by omega)) (Or.inl (by decide))

theorem Same8.extend {t:Mem b} (a:Same8 old h) (c:Same8 h t):Same8 old t:=
  fun _ l i=>(c _ l i).trans (a _ l i)

theorem Same8.row (a:Same8 old h) (r:tracks old 0 N f):tracks h 0 N f:=
  fun i m=>(a _ (by decide) i).trans (r i m)

theorem Stored.pre {t:Mem b} (r:Stored h t N group j) (eq:Same8 old h) (l:j≤33):
    Stored old t N group j:=by
  intro i m
  rw [r i m,value,value,eq 0 (by decide),eq j l]
theorem Stored.post {t:Mem b} (r:Stored old h N group j) (a:Const ρ)
    (f:Frame h t 28 k) (l:j≤33) (ne:j≠k):
    Stored old t N group j:=by
  intro i m;rw [f.gr 28 (a.space.down (by decide)) j (a.space.down (by omega)) (Or.inr ne),r i m]

structure Safe (old h:Mem b):Prop where
  gr:∀x,Small b x→∀y,Small b y→x≠28→∀z,get h .gram x y z=get old .gram x y z
  other:∀a,a≠.gram→h a=old a
theorem guard (f:Frame old h 28 j):Safe old h:=
  ⟨fun _ l _ q ne=>f.gr _ l _ q (Or.inl ne),f.other⟩
theorem Safe.trans {t:Mem b} (a:Safe old h) (c:Safe h t):Safe old t:=
  ⟨fun _ l _ q ne i=>(c.gr _ l _ q ne i).trans (a.gr _ l _ q ne i),
    fun _ ne=>(c.other _ ne).trans (a.other _ ne)⟩

structure Copies (h u:Mem b) (N:Nat):Prop where
  plus:Stored h u N false 15
  idle:Stored h u N false 16
  mark:Stored h u N true 18
  prev:Stored h u N true 4

theorem record (a:Const ρ) (len:atReg ρ .terms N) (r:tracks h 0 N f):
    ∃u q,Exec h ρ album u q ∧ q≤16+960*N ∧ Safe h u ∧ Copies h u N:=by
  obtain ⟨h₁,_,e₁,l₁,f₁,s₁⟩:=shoot a len (j:=15) (by decide) false r
  have g₁:=same8 a f₁
  obtain ⟨h₂,_,e₂,l₂,f₂,s₂⟩:=shoot a len (j:=16) (by decide) false (g₁.row r)
  have g₂:=g₁.extend (same8 a f₂)
  obtain ⟨h₃,_,e₃,l₃,f₃,s₃⟩:=shoot a len (j:=18) (by decide) true (g₂.row r)
  have g₃:=g₂.extend (same8 a f₃)
  obtain ⟨h₄,_,e₄,l₄,f₄,s₄⟩:=shoot a len (j:=4) (by decide) true (g₃.row r)
  refine ⟨_,_,.both e₁ (.both e₂ (.both e₃ e₄)),by omega,
    (((guard f₁).trans (guard f₂)).trans (guard f₃)).trans (guard f₄),?_,?_,?_,?_⟩
  · exact ((s₁.post a f₂ (by decide) (by decide)).post a f₃ (by decide) (by decide)).post a f₄
      (by decide) (by decide)
  · exact ((s₂.pre g₁ (by decide)).post a f₃ (by decide) (by decide)).post a f₄ (by decide) (by decide)
  · exact (s₃.pre g₂ (by decide)).post a f₄ (by decide) (by decide)
  exact s₄.pre g₃ (by decide)

open WordOrbit.Address (axes)
def shows (x:Sheet F P) (i:Nat):Nat:=
  ((x.line.mark (x.line.desk.s.g.block i)).map dir).getD 0
structure Archive (h:Mem b) (x:Sheet F P) (N:Nat):Prop where
  plus:∀i∈axes x,get h .gram 28 15 i=bit (decide (x.line.desk.s.g.role i=.plus))
  idle:∀i∈axes x,get h .gram 28 16 i=bit (decide (x.line.desk.s.g.role i=.idle))
  mark:∀i∈axes x,get h .gram 28 18 i=shows x i
  prev:∀i∈axes x,∀j,x.line.desk.s.g.role j=.plus→x.line.desk.s.g.block j=x.line.desk.s.g.block i→
    get h .gram 28 4 i=((x.line.desk.s.prev (x.line.desk.s.g.block i)).getD N:Nat)

theorem native (a:Const file.env) (len:atReg file.env .terms N)
    (r:tracks file.main 0 N (number x.line.desk))
    (room:∀i∈axes x,i<N) (active:Model file.main N x.line.desk)
    (marks:Marker.Stored file.main x.line) (parents:Relay.Live file.main N x.line.desk.s)
    (op:Native.fetch prog σ=.execute false album):
    ∃u q,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=u}⟩) q ∧
      q≤17+960*N ∧ Safe file.main u ∧ Archive u x N:=by
  obtain ⟨u,q,e,l,f,s⟩:=record a len r
  refine ⟨u,q+1,.one ?_,by omega,f,?_,?_,?_,?_⟩
  · unfold Tick;rw [op];exact .execute e
  · intro i m
    obtain ⟨p,v,g⟩:=active
    have y:=(v i (room _ m)).1
    rw [g i m] at y
    exact (s.plus _ (room _ m)).trans y
  · intro i m
    obtain ⟨p,v,g⟩:=active
    have y:=(v i (room _ m)).2.2
    rw [g i m] at y
    exact (s.idle _ (room _ m)).trans y
  · intro i m
    rw [s.mark _ (room _ m),value,r i (room _ m),number,ite_eq_left m]
    exact marks i m
  intro i m j pos same
  rw [s.prev _ (room _ m),value,r i (room _ m),number,ite_eq_left m]
  have u:=parents.valid _ pos
  have t:=parents.toTable.read (parents.room j pos)
  rw [same] at u t
  exact t.trans (congrArg Nat.cast u)

#print axioms native
end Tint.Photo
end WordRAM.Native.Low32.Chrono
