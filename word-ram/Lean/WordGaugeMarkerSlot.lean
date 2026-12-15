import WordGaugeMarker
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

def countE := Expr.load .gram (lit 5) .zero (lit 9)
def revE := Expr.add (.add countE (.reg .scale)) (.mul (.reg .scale) (.reg .inner))
def slotE := Expr.load .gram (lit 14) (lit 2) revE
def startE := Expr.load .gram (lit 2) slotE .zero
def endE := Expr.load .gram (lit 2) slotE (.reg .labels)
def blockE := Double.read 0 (.add startE (.reg .scale))
def bitE := Expr.load .gram (lit 7) slotE startE
def ownerE := Expr.test bitE startE endE
def write := Double.putAt 18 blockE ownerE
def clear := Cmd.loop .inner (.reg .terms) (Double.putAt 18 (readAt 0) .zero)
def mark := Cmd.both clear (.loop .inner countE write)

theorem countAt (a : Const ρ) (keys : Keys h xs) : Eval h ρ countE xs.length 32 := by
  rw [←keys.count];exact .load (a.literal _ (by decide)) zero_read (a.literal _ (by decide))

theorem slotAt (a : Const ρ) (keys : Keys h xs) (idx : atReg ρ .inner i)
    (mi : i<xs.reverse.length) : Eval h ρ slotE xs.reverse[i] 73 := by
  have c:=countAt a keys
  have space : Fits b xs.length:=by rw [←keys.count];exact Subtype.property _
  rw [List.length_reverse] at mi
  have hi:=idx.fit
  have e : (xs.length:Int)+ -1 + -1*i=(xs.length-1-i:Nat):=by omega
  unfold Fits at space hi
  have val := Eval.add (Eval.add c (var_read a.neg) (by unfold Fits;omega))
    (Eval.mul (var_read a.neg) (var_read idx) (by unfold Fits;omega))
    (by unfold Fits;omega)
  rw [e] at val
  rw [List.getElem_reverse]
  have he:=keys.row (xs.length-1-i) (by omega)
  rw [Flat.atAxis,List.getElem?_eq_getElem (by omega),Option.getD_some] at he
  rw [←he]
  exact .load (a.literal _ (by decide)) (a.literal _ (by decide)) val

structure Setup (h : Mem b) (N : Nat) (s : Frontline F P) (w : Books P) : Prop where
  rows : tracks h 0 N (number s.desk)
  idx : Index h N w
  keys : Keys h w.cs
  live : ∀k∈w.cs,(w.link k).1∈s.desk.shelf.axes
  room : ∀i∈s.desk.shelf.axes,i<N

theorem accept (a : Const ρ) (setup : Setup h N s w) (idx : atReg ρ .inner i)
    (mi : i<w.cs.reverse.length) :
    let k:=w.cs.reverse[i]
    Eval h ρ blockE (blockId s w k) 101 ∧
      Eval h ρ ownerE (dir (w.stalk k)) 250 ∧ Fits b (dir (w.stalk k)) := by
  let k:=w.cs.reverse[i]
  have mk:k∈w.cs:= List.mem_reverse.mp (List.getElem_mem ..)
  have live:=setup.live k mk
  have mx:=setup.room _ live
  have l : Eval h ρ slotE k 73:=slotAt a setup.keys idx mi
  have f : Eval h ρ startE (dir (w.link k).1) 80:=by
    rw [←setup.idx.first k mk];exact .load (a.literal _ (by decide)) l zero_read
  have r : Eval h ρ endE (dir (w.link k).2) 80:=by
    rw [←setup.idx.last k mk];exact .load (a.literal _ (by decide)) l (var_read a.one)
  have sel : Eval h ρ bitE (bit (w.sets k (w.link k).1)) 169:=by
    rw [←setup.idx.bits k mk _ mx];exact .load (a.literal _ (by decide)) l f
  have fit : Fits b (dir (w.link k).1):=by rw [←setup.idx.first k mk];exact Subtype.property _
  have p := Eval.add f (var_read a.neg) (by unfold dir Fits at fit ⊢;omega)
  rw [show (dir (w.link k).1:Int) + -1 = (w.link k).1 by unfold dir;omega] at p
  have e : get h .gram 8 0 (w.link k).1=blockId s w k:=by
    rw [setup.rows _ mx,number,ite_eq_left live];rfl
  dsimp only
  refine ⟨(Double.load a (by decide) p e).1,?_⟩
  change Eval h ρ ownerE (dir (w.stalk k)) 250 ∧ Fits b (dir (w.stalk k))
  unfold Books.stalk
  split
  next h₀=>
    rw [h₀] at sel
    exact ⟨.no sel (by decide) r,by rw [←setup.idx.last k mk];exact Subtype.property _⟩
  next h₀=>
    rw [Bool.eq_false_iff.mpr h₀] at sel
    exact ⟨.yes sel f,fit⟩

#print axioms accept
end Marker

end Tint
end WordRAM.Native.Low32.Chrono
