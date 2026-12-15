import WordGaugeMerge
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

namespace Marker
open ParityConnectGate (Below)
variable {D : Nat} {xs : List Nat}

def blockId (s : Frontline F P) (w : Books P) (k : Nat) :=
  s.desk.s.g.block (w.link k).1+1

def pick (s : Frontline F P) (w : Books P) (D : Nat) (xs : List Nat) :=
  xs.find? (fun k=> decide (blockId s w k=D))

def value (s : Frontline F P) (w : Books P) (D : Nat) (xs : List Nat) :=
  ((pick s w D xs).map (fun k=>dir (w.stalk k))).getD 0

theorem next (s : Frontline F P) (w : Books P) (D k : Nat) (xs : List Nat) :
    value s w D (k::xs) = if blockId s w k=D then dir (w.stalk k) else value s w D xs := by
  unfold value pick
  by_cases e:blockId s w k=D <;> simp [e]

theorem first (s : Frontline F P) (w : Books P) (D l : Nat)
    (key : blockId s w l=D) (mem : l∈xs)
    (ord : xs.Pairwise (fun i j=>¬Below w.sets i j))
    (cover : ∀k∈xs,blockId s w k=D→Below w.sets k l) :
    value s w D xs = dir (w.stalk l) := by
  induction xs with
  | nil=>contradiction
  | cons k xs ih=>
    rw [next]
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ite_eq_left key
    have p:=List.pairwise_cons.mp ord
    have ne:blockId s w k≠D:=fun h=>p.1 _ mem (cover k List.mem_cons_self h)
    exact (ite_eq_right ne).trans (ih mem p.2 (fun j m=>cover _ (List.mem_cons_of_mem _ m)))

theorem readout (a : Ready sc u x) (D : Nat) :
    value x.line x.book (D+1) x.book.cs=((x.line.mark D).map dir).getD 0 := by
  have st:=a.state.mounted.st
  have net:=st.escrow.toNetwork
  cases e:x.line.mark D with
  | none=>
    have off:pick x.line x.book (D+1) x.book.cs=none:=by
      apply List.find?_eq_none.mpr
      intro k m
      obtain ⟨d,marked⟩:=st.ports.cover _ m
      intro q
      have eq:=_root_.of_decide_eq_true q
      unfold blockId at eq
      rw [Nat.succ.inj eq,e] at marked
      contradiction
    simp [value,off]
  | some d=>
    obtain ⟨l,ml,hl,_,cov⟩:=Reopen.Gauge.Signed.markTop st e
    change x.book.stalk l=d at hl
    have owner: x.line.desk.s.g.block d=D:=(net.marks _ _ e).2.1
    have h : blockId x.line x.book l=D+1:=by
      unfold blockId
      rw [←(net.stalk ml).2.1,hl,owner]
    have t:=List.pairwise_reverse.mp a.state.mounted.stock.cab.top.order
    change _=dir d
    rw [←hl]
    apply first _ _ _ _ h ml t
    intro k m hs i yes
    have mi:=net.loc.scope _ m _ yes
    refine (cov _ mi).mpr ⟨(net.atKey m yes).symm.trans (Nat.succ.inj hs),?_⟩
    intro eq
    rw [eq,(net.marks _ _ e).2.2 _ m] at yes
    contradiction

def Stored (h : Mem b) (s : Frontline F P) :=
  ∀i∈s.desk.shelf.axes,get h .gram 8 18 (s.desk.s.g.block i+1)=
    (((s.mark (s.desk.s.g.block i)).map dir).getD 0:Nat)

structure Keys (h : Mem b) (xs : List Nat) : Prop where
  count : get h .gram 5 0 9 = xs.length
  row : ∀j<xs.length,get h .gram 14 2 j=Flat.atAxis xs j

#print axioms readout
end Marker

end Tint
end WordRAM.Native.Low32.Chrono
