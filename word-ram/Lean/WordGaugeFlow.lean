import WordGaugePaint
import WordGaugePriced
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

variable {loss:Option Nat}
abbrev slot (w:Books P) (loss:Option Nat) := Desk.spare (rest w.cs loss)
theorem Index.change (prior : Index h N w) (p : Patch w W loss (some g))
    (s : Setup ρ N (slot w loss) g) (tr : Marks h N g) :
    ∃out,Exec h ρ cmd out (tariff N (keys g).length) ∧ Effects h out (slot w loss) ∧ Index out N W := by
  obtain ⟨y,r,frame,l,t,q⟩:=Chrono.change s tr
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

theorem Index.drop (before : Index h N w) (p : Patch (F:=F) w W loss none) : Index h N W:=by
  have keep (k:Nat) (mk:k∈W.cs) : k∈rest w.cs loss:=by rw [p.order] at mk;exact mk
  constructor
  · intro k mk;have v:=keep _ mk;rw [(p.keep _ v).2];exact before.first _ (sub _ _ v)
  · intro k mk;have v:=keep _ mk;rw [(p.keep _ v).2];exact before.last _ (sub _ _ v)
  intro k mk i mi;have v:=keep _ mk;rw [(p.keep _ v).1];exact before.bits _ (sub _ _ v) _ mi

variable {f₀ : Nat} {codec : Ordinary.Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code}
theorem native (prior : Index file.main N w) (p : Patch w W loss (some g))
    (s : Setup file.env N (slot w loss) g) (tr : Marks file.main N g)
    (code : Native.fetch prog σ=.execute false cmd) :
    ∃out,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩)
      (109*N+51*(keys g).length+50) ∧ Effects file.main out (slot w loss) ∧ Index out N W := by
  obtain ⟨y,r,f,m⟩:=prior.change p s tr
  refine ⟨y,.one ?_,f,m⟩
  unfold Tick;rw [code]
  rw [fee] at r
  exact .execute r



open PortChart.Exit.Reopen
theorem Index.incoming {xs:List Nat} {a:Harvest F P} (prior:Index h N a.ledger)
    (dim:∀i∈a.front.desk.shelf.axes,i<N)
    (labels:∀j<(reserve a.board).cs.length,get h .gram 5 (j+1) 5=WordOrbit.Packed.old a j)
    (turns:∀j<(reserve a.board).cs.length,get h .gram 5 (j+1) 7=Ingest.sw a j)
    (roster:∀j<xs.length,get h .gram 5 (j+1) 6=dir (Flat.atAxis xs j)):
    Ingest.Incoming h a xs:=
  ⟨⟨labels,turns,prior.first,prior.last⟩,roster,fun _ mk i mi=>prior.bits _ mk i (dim i mi)⟩

#print axioms native
#print axioms Index.incoming
end WordRAM.Native.Low32.Chrono
