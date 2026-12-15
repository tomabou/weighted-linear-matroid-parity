import WordGaugeLinks
/-! One fixed layout compiler, retaining price planes. -/
namespace WordRAM.Native.Low32.Ingest
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open Reopen
open WordOrbit.Packed WordOrbit.Address WordRelative.Source
open Flat (key atAxis)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w : Books P}
  {R : Reg} {f : Nat→Nat→Int} {e : Expr} {xs : List Nat}

def install : Cmd := .both roster (.both masks links)
def fee (m t : Nat) :=
  cost 3 0 t 1 28+(cost 4 1 m t 58+
    (cost 2 0 m 1 7+(cost 2 1 m 1 9+cost 2 2 m 1 30)))

structure Keep (h out : Mem b) : Prop where
  gr : ∀ p,Small b p → p≠2 → p≠3 → p≠4 → ∀i j,get out .gram p i j=get h .gram p i j
  other : ∀a,a≠.gram → out a=h a

theorem assemble (c : Config ρ n w.cs.length xs.length)
    (a : Dense n w) (s : Source h w xs) (dim : ∀i∈xs,i<xs.length) (le : xs.length≤N) :
    ∃ out,Exec h ρ install out (fee w.cs.length xs.length) ∧ Keep h out ∧
      Flat.Index out w xs dir (N+1) := by
  obtain ⟨g,ea,ka,da⟩:=readAxes c s dim
  obtain ⟨r,em,km,dm⟩:=readMasks c s ka
  obtain ⟨l,el,kl,dl⟩:=load (p:=2) (d:=0) (e:=lhs) (f:=left n) (t:=7) (old:=r)
    c.toConst (by decide) (by decide) c.cuts c.one (by decide) (c.space.down (by decide))
    (fun _ mj i _ g _=>calcL g c mj i)
  obtain ⟨v,er,kr,dr⟩:=load (p:=2) (d:=1) (e:=rhs) (f:=right n) (t:=9) (old:=l)
    c.toConst (by decide) (by decide) c.cuts c.one (by decide) (c.space.down (by decide))
    (fun _ mj i _ g _=>calcR g c mj i)
  have s₂ : Small b 2 := c.space.down (by decide)
  have s₃ : Small b 3 := c.space.down (by decide)
  have s₄ : Small b 4 := c.space.down (by decide)
  have moved (o : Mem b) (ko : Same v o 2 2 1) : Grid o 4 1 w.cs.length xs.length (mesh w) := by
    intro j mj i mi
    have small : Small b (1+i) := c.room.down (by omega)
    rw [ko.gr 4 s₄ _ _ small (.inl (by decide)),kr.gr 4 s₄ _ _ small (.inl (by decide)),
      kl.gr 4 s₄ _ _ small (.inl (by decide)),dm _ mj _ mi]
  obtain ⟨o,et,kt,dt⟩:=load (p:=2) (d:=2) (e:=apex) (f:=center w) (t:=30) (old:=v)
    c.toConst (by decide) (by decide) c.cuts c.one (by decide) (c.space.down (by decide))
    (fun _ mj i _ g e=>calcT c a (moved g e) mj i)
  refine ⟨o,.both ea (.both em (.both el (.both er et))),⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro p sp e₂ e₃ e₄ i j
    have general {d n r : Nat} {x y : Mem b} (a : Same x y r d n) (ne : p≠r) :
        get y .gram p i j=get x .gram p i j := by
      have eq := a.gr p sp i (idx b j).val (idx b j).isLt (.inl ne)
      simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] using eq
    rw [general kt e₂,general kr e₂,general kl e₂,general km e₄,general ka e₃]
  · intro q ne
    rw [kt.other _ ne,kr.other _ ne,kl.other _ ne,km.other _ ne,ka.other _ ne]
  · intro i mi;unfold dir;have := dim _ mi;omega
  · intro j mj
    rw [kt.gr 2 s₂ _ 0 small_zero (by omega),kr.gr 2 s₂ _ 0 small_zero (by omega),named a mj]
    exact dl j mj 0 (by decide)
  · intro j mj
    rw [kt.gr 2 s₂ _ 1 (c.space.down (by decide)) (by omega),named a mj]
    exact dr j mj 0 (by decide)
  · exact fun j mj=>dt j mj 0 (by decide)
  · intro j mj
    rw [kt.gr 3 s₃ _ 0 small_zero (.inl (by decide)),kr.gr 3 s₃ _ 0 small_zero (.inl (by decide)),
      kl.gr 3 s₃ _ 0 small_zero (.inl (by decide)),km.gr 3 s₃ _ 0 small_zero (.inl (by decide))]
    exact da j mj 0 (by decide)
  intro j mj i mi
  rw [dir,Nat.add_comm]
  exact moved _ kt j mj i (dim _ mi)

theorem feeExact (m t : Nat) : fee m t=20+50*t+119*m+77*m*t := by
  unfold fee cost;grind

#print axioms assemble
end WordRAM.Native.Low32.Ingest
