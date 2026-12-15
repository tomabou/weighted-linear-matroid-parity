import WordFieldBirthAlbum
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


def photograph := Cmd.both album (pass false 3)
structure Taken (h:Mem b) (x:Sheet F P) (N:Nat):Prop extends Archive h x N where
  present:∀i<N,get h .gram 28 3 i=if i∈WordOrbit.Address.axes x then 1 else 0
open WordOrbit.Address (axes)
theorem full (a:Const file.env) (len:atReg file.env .terms N)
    (r:tracks file.main 0 N (number x.line.desk))
    (on:Present file.main N (axes x)) (room:∀i∈axes x,i<N) (active:Model file.main N x.line.desk)
    (marks:Marker.Stored file.main x.line) (parents:Relay.Live file.main N x.line.desk.s)
    (op:Native.fetch prog σ=.execute false photograph):
    ∃u q,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=u}⟩) q ∧
      q≤21+1200*N ∧ Safe file.main u ∧ Taken u x N:=by
  obtain ⟨h,q,e,l,f,s⟩:=record a len r
  have row:tracks h 0 N (number x.line.desk):=fun i hi=>by
    rw [f.gr 8 (a.space.down (by decide)) 0 (a.space.down (by decide)) (by decide),r _ hi]
  obtain ⟨u,d,g,ld,fr,st⟩:=shoot a len (j:=3) (by decide) false row
  refine ⟨u,q+d+1,.one ?_,by omega,f.trans (guard fr),⟨?_,?_,?_,?_⟩,?_⟩
  · unfold Tick;rw [op];exact .execute (.both e g)
  all_goals have z (j:Nat) (sj:j≤33) (ne:j≠3) :=fr.gr 28 (a.space.down (by decide)) j (a.space.down (by omega)) (Or.inr ne)
  · intro i m
    rw [z 15 (by decide) (by decide)]
    obtain ⟨p,v,g⟩:=active
    have y:=(v i (room _ m)).1
    rw [g i m] at y
    exact (s.plus _ (room _ m)).trans y
  · intro i m
    rw [z 16 (by decide) (by decide)]
    obtain ⟨p,v,g⟩:=active
    have y:=(v i (room _ m)).2.2
    rw [g i m] at y
    exact (s.idle _ (room _ m)).trans y
  · intro i m
    rw [z 18 (by decide) (by decide),s.mark _ (room _ m),value,r i (room _ m),number,ite_eq_left m]
    exact marks i m
  · intro i m j pos same
    rw [z 4 (by decide) (by decide),s.prev _ (room _ m),value,r i (room _ m),number,ite_eq_left m]
    have u:=parents.valid _ pos
    have t:=parents.toTable.read (parents.room j pos)
    rw [same] at u t
    exact t.trans (congrArg Nat.cast u)
  intro i hi;rw [st i hi,value, f.gr 8 (a.space.down (by decide)) 3 (a.space.down (by decide)) (by decide)]
  exact on _ hi

#print axioms full
end Tint.Photo
end WordRAM.Native.Low32.Chrono
