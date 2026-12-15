import WordGaugeSentinel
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
open WordOrbit.Address (axes)
variable {loss : Option Nat} {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}
def capture := Cmd.both sealCmd (.both Double.solve (Chrono.set 1))

theorem maintained {j : Nat} (a : Live h N oldBook) (s : Small b 8) (fr : Frame h out 8 j) (ne : 4≠j) :
    Live out N oldBook:=by
  have eq:=fr.gr 8 s 4 (s.down (by decide)) (.inr ne)
  refine ⟨fun k sk=>by rw [eq];exact a.toTable k sk,?_,a.room⟩
  intro i mi;unfold parent key;rw [eq];exact a.valid i mi

theorem snap (a : Ready sc u y) (p : Patch w y.book loss (some g))
    (s : Double.Boot ρ N (slot w loss) g) (m : tracks h 0 N (block g)) (v : Live h N g.desk.s)
    (prior : Index h N w) (labels : ∀j∈w.cs,Small b j)
    (xs : Present h N (domain u w (WordOrbit.Stamp.rest w.cs loss))) :
    ∃z,Exec h ρ capture z (649*N+235) ∧ Index z N y.book ∧ Present z N (axes y) ∧
      Live z N g.desk.s ∧ ∀a,a≠.gram→z a=h a := by
  have ss : Small b 8:=s.space.down (by decide)
  obtain ⟨r,z,run,f,t,edges,lv⟩:=close s m v
  have base:=((prior.keep f labels ss (by decide)).keep t labels ss (by decide))
  obtain ⟨q,e,fr,idx⟩:=Double.renew base p s edges
  have keep:=fr.gr 8 ss 3 (ss.down (by decide)) (by decide) (.inl (by decide))
  have alive : Present q N (domain u w (WordOrbit.Stamp.rest w.cs loss)):=by
    intro i l
    rw [keep,t.gr _ ss _ (ss.down (by decide)) (.inr (by decide)),
      f.gr _ ss _ (ss.down (by decide)) (.inr (by decide)),xs i l]
  obtain ⟨o,done,delta,new⟩:=attach a s.toConst p s.cut idx alive s.wide.small
  have labels' : ∀j∈y.book.cs,Small b j:=by
    intro j mj;rw [p.order] at mj
    have l : j=slot w loss ∨ j∈WordOrbit.Stamp.rest w.cs loss:=List.mem_cons.mp mj
    rcases l with rfl|old
    · exact s.cut.small
    exact labels _ (WordOrbit.Stamp.sub _ _ old)
  have live : Live q N g.desk.s:=by
    have eq:=fr.gr 8 ss 4 (ss.down (by decide)) (by decide) (.inl (by decide))
    refine ⟨fun k sk=>by rw [eq];exact lv.toTable k sk,?_,lv.room⟩
    intro i mi;unfold parent key;rw [eq];exact lv.valid i mi
  rw [Double.charge] at e
  have eq : 649*N+235=21+29+(649*N+107+78):=by omega
  rw [eq]
  refine ⟨o,.both run (.both e done),idx.keep delta labels' ss (by decide),new,
    maintained live ss delta (by decide),?_⟩
  intro b eb
  rw [delta.other _ eb,fr.other _ eb,t.other _ eb,f.other _ eb]

theorem issued (a : Ready sc u y) (p : Patch w y.book loss (some g))
    (s : Double.Boot file.env N (slot w loss) g) (m : tracks file.main 0 N (block g))
    (v : Live file.main N g.desk.s)
    (prior : Index file.main N w) (labels : ∀j∈w.cs,Small b j)
    (xs : Present file.main N (domain u w (WordOrbit.Stamp.rest w.cs loss)))
    (atCmd : Native.fetch prog σ=.execute false capture) :
    ∃out,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩) (649*N+236) ∧
      Index out N y.book ∧ Present out N (axes y) ∧ Live out N g.desk.s ∧
      ∀a,a≠.gram→out a=file.main a := by
  obtain ⟨out,e,b,h,t,f⟩:=snap a p s m v prior labels xs
  refine ⟨out,.one ?_,b,h,t,f⟩
  unfold Tick;rw [atCmd];exact .execute e

#print axioms issued
end Relay
end WordRAM.Native.Low32.Chrono
