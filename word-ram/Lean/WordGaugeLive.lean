import WordGaugeApply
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

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

open Ordinary
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}

def code := Cmd.both shift writeSeq
structure Args (ρ : Env b) (N : Nat) (A : Agenda) : Prop extends Const ρ where
  len : atReg ρ .terms N
  from_ : atReg ρ .ti A.old
  to_ : atReg ρ .tj A.new
  num : atReg ρ .blocks A.write.length

structure Live (h : Mem b) (N : Nat) (s : Book P) : Prop where
  toTable : Table h
  valid : Matches N s (parent h)
  room : ∀i,s.g.role i=.plus→Small b (s.g.block i+1)

theorem compute (s : Args ρ N A) (m : tracks h 0 N f) (live : Live h N oldBook)
    (covered : ∀i,oldBook.g.role i=.plus → Seen f N (oldBook.g.block i+1))
    (valid : WordOrbit.Parent.Valid N oldBook newBook A)
    (room : ∀i,newBook.g.role i=.plus→Small b (newBook.g.block i+1))
    (text : Text h A) :
    ∃y,Exec h ρ code y (4+N*149+(4+A.write.length*100)) ∧ Frame h y 8 4 ∧ Live y N newBook := by
  obtain ⟨u,run,r,t,w⟩:=redirect s.toConst m live.toTable s.len s.from_ s.to_
  have side : Used N oldBook A.old A.new (parent u) := by
    intro i h₀
    obtain ⟨j,m,e⟩:=covered i h₀
    have now : result A.old A.new f N (oldBook.g.block i+1) (parent h (oldBook.g.block i)) =
        Book.reroute A.old A.new (parent h (oldBook.g.block i)) := by
      have mem:(oldBook.g.block i+1)∈(List.range N).map f:=
        List.mem_map.mpr ⟨j,List.mem_range.mpr m,e⟩
      simp only [result,List.contains_iff_mem.mpr mem,ite_true]
    exact (w _ (live.room i h₀)).trans (now.trans (congrArg _ (live.valid i h₀)))
  have eq:=valid _ side
  have feed : Text u A:=⟨across s.toConst text.atKey r (by decide) (by decide),
    across s.toConst text.assign r (by decide) (by decide)⟩
  obtain ⟨z,op,fr,tb,wrote⟩:=edits s.toConst feed t s.num
  exact ⟨z,.both run op,r.trans fr,tb,fun i hp=>(wrote _ (room i hp)).trans (eq i hp),room⟩

theorem native (s : Args file.env N A) (m : tracks file.main 0 N f) (live : Live file.main N oldBook)
    (covered : ∀i,oldBook.g.role i=.plus → Seen f N (oldBook.g.block i+1))
    (valid : WordOrbit.Parent.Valid N oldBook newBook A)
    (room : ∀i,newBook.g.role i=.plus→Small b (newBook.g.block i+1))
    (text : Text file.main A) (size : A.write.length≤N+1)
    (atCmd : Native.fetch prog σ=.execute false code) :
    ∃out q,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩) q ∧
      q≤249*N+109 ∧ Frame file.main out 8 4 ∧ Live out N newBook := by
  obtain ⟨y,r,f,m⟩:=compute s m live covered valid room text
  refine ⟨y,4+N*149+(4+A.write.length*100)+1,.one ?_,by omega,f,m⟩
  unfold Tick;rw [atCmd]
  exact .execute r

#print axioms native
end Relay
end WordRAM.Native.Low32.Chrono
