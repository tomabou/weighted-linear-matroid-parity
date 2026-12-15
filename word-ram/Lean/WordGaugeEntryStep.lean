import WordGaugeEntry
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

namespace Entry
open WordOrbit.Parent BoardCalendar BoardWalk Trail
open Relay (parent Table)
variable {q₀ : Tiles} {v e : Nat} {Gph : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}
  {l : Log F P} {A : Desk F P} {c : Cutout}


def step := Cmd.both (Double.putAt 19 (Double.read 0 ptr) ptr) Trail.step
structure Delta (h out : Mem b) : Prop where
  gr : ∀x,Small b x→∀y,Small b y→(x≠8 ∨ y≠4 ∧ y≠11 ∧ y≠19)→∀z,
    get out .gram x y z=get h .gram x y z
  other : ∀a,a≠.gram→out a=h a

theorem Delta.trans (f : Delta old h) (t : Delta h out) : Delta old out:=
  ⟨fun _ sx _ sy e z=>(t.gr _ sx _ sy e z).trans (f.gr _ sx _ sy e z),
    fun _ e=>(t.other _ e).trans (f.other _ e)⟩

theorem advance (a : Const ρ) (end_ : atReg ρ .width p)
    (m : Map h q₀ f xs p) (mi : (i,j)∈xs) (s : Slot h i r) (t : Relay.Table h) :
    ∃out,Exec h ρ step out 739 ∧ Delta h out ∧ Relay.Table out ∧ Map out q₀ f xs p ∧
      Slot out (forward q₀ i j p) (back j r p) ∧
      (∀k,Small b (k+1)→parent out k=WordOrbit.Parent.set (parent h) (f i) r k) ∧
      ∀k, Small b (k+1)→ view out k=assign (view h) (f i) i k := by
  let w:=WordRAM.put h .gram 8 19 (f i+1) i
  have fr : Frame h w 8 19:=Frame.id.put _ _
  have same := fun k (sk:Small b k) (ne:k≠19)=>fr.gr 8 (a.space.down (by decide)) k sk (.inr ne)
  have note : ∀k,k≤11→∀j,get w .gram 8 k j=get h .gram 8 k j:=
    fun _ _=>same _ (a.space.down (by omega)) (by omega)
  have mw : Map w q₀ f xs p :=
    ⟨fun _ _ e=>⟨(note _ (by decide) _).trans (m.data _ _ e).1,(note _ (by decide) _).trans (m.data _ _ e).2⟩,
      fun _ _ e n=>(note _ (by decide) _).trans (m.next _ _ e n)⟩
  have sl:Slot w i r:=⟨(note _ (by decide) _).trans s.1,(note _ (by decide) _).trans s.2⟩
  have tw:Relay.Table w:=fun k sk=>by rw [note _ (by decide)];exact t k sk
  obtain ⟨o,ex,dl,to,mo,slot,eq⟩:=Trail.turn a end_ mw mi sl tw
  obtain ⟨x,_,si,_⟩:=refs a s
  obtain ⟨u,_⟩:=Double.load a (by decide) x (m.data _ _ mi).1
  have ep : parent w=parent h:=by funext j;unfold parent Relay.key;rw [note _ (by decide)]
  rw [ep] at eq
  refine ⟨o,.both (.store (a.literal _ (by decide)) (a.literal _ (by decide)) u x) ex,
    ⟨fun _ sx _ sy ne z=>(dl.gr _ sx _ sy (by omega) z).trans (fr.gr _ sx _ sy (by omega) z),
    fun _ ne=>(dl.other _ ne).trans (fr.other _ ne)⟩,to,mo,slot,eq,?_⟩
  intro k sk
  unfold view
  rw [dl.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) (by decide)]
  unfold w
  rw [read_put _ _ _ (a.space.down (by decide)) (a.space.down (by decide)) sk _ _ _ (nat_fits si)]
  simp [assign]

#print axioms advance
end Entry

end Tint
end WordRAM.Native.Low32.Chrono
