import WordAliasQuote
import WordRollRows
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
variable {K n d : Nat} {X Y : ParityPrice.Lex P} {α β : Nat→Int}
    {z t : Int} {v : Coord→Int} {D : File b}

/-- Three actual input handles. The broad signed window is sufficient because
the reached sender is independently certified within two of the center. -/
structure Supply (sc : Scalars P) (u : Input F P) (a : Sheet F P)
    (x : a.line.desk.s.Sender) (V : Store) (M : Nat→Int) (dec : Coord→Option Nat)
    (m i j k : Nat) : Prop where
  left : i<m
  right : j<m
  origin : k<m
  source : ∃α, Piece sc (Ground u) (bias a x) (M i+M j+ -M k) α ∧
    (∀l∈Ground u,-29≤α l-mid a.line.desk.shelf.B l ∧ α l-mid a.line.desk.shelf.B l≤29) ∧
    ∀c,V i c+V j c+ -V k c = fill dec α c

def legs (i j k : Nat) : Terms Nat := [(i,1),(j,1),(k,-1)]

abbrev twice (α : Nat→Int) := fun l=>α l+α l
def grow {Z : Type} (f : Nat→Z) (m : Nat) (a b : Z) :=
  putAt (putAt f m a) (m+1) b

theorem preserve (old : Resident sc (Ground u) V M dec m i X)
    (v₁ v₂ : Coord→Int) (z₁ z₂ : Int) :
    Resident sc (Ground u) (grow V m v₁ v₂) (grow M m z₁ z₂) dec (m+2) i X := by
  have e:=old.live
  refine ⟨by omega,?_,?_⟩
  · rw [grow,before _ _ (show i<m+1 by omega),before _ _ e];exact old.main
  rw [grow,before _ _ (show i<m+1 by omega),before _ _ e];exact old.aux

theorem rules (h : Enabled T sc u a) (input : WordSize.Axis.Integers sc u W)
    (p : Supply sc u a x V M dec m i j k)
    (cover : WordRoll.Covers dec (grand u)) (big : 2*maxPrice u W≤K) :
    ∃ z α, let v:=fill dec (twice α); let v' := fill dec α
           let V' := grow V m v v'; let M' := grow M m (z+z) z
           Rule V M m K 1 (legs i j k) 1 1 (z+z) v ∧
           Rule (putAt V m v) (putAt M m (z+z)) (m+1) K 1 [(m,1)] 2 2 z v' ∧
           Label sc (Ground u) V' M' dec (m+2) m (bias a x) ∧
           Label sc (Ground u) V' M' dec (m+2) (m+1) (half sc (bias a x)) := by
  obtain ⟨z,bz,halfP,nr,tiny⟩:=Alarm.split h input x
  have both := halfP.add halfP
  rw [halves] at both
  obtain ⟨α,rel,wide,lift⟩:=p.source
  have zs := (WordSize.Axis.scalar sc).unique rel.main both.main
  have same := WordRoll.squeeze rel.aux both.aux (fun l hl=>by
    have b:=wide l hl;have n:=nr l;unfold near at n;omega)
  have lim (c : Coord) : (fill dec (halfTag h x) c).natAbs≤2 ∧
      (fill dec (twice (halfTag h x)) c).natAbs≤4 ∧
      fill dec (twice (halfTag h x)) c=2*fill dec (halfTag h x) c := by
    cases e : dec c with
    | none => simp [fill,e]
    | some l => simp only [fill,twice,e,Option.map_some,Option.getD_some];have:=tiny l;omega
  have sm:=p.left
  refine ⟨z,halfTag h x,⟨?_,?_,?_,by omega,fun c=>by have:=lim c;omega,by decide,by decide⟩,
      ⟨?_,?_,?_,by omega,fun c=>by have:=lim c;omega,by decide,by decide⟩,?_,?_⟩
  · simp [legs,p.left,p.right,p.origin]
  · simp [legs,WordGram.row];omega
  · intro c
    rw [show combination V (legs i j k) c = V i c+V j c+ -V k c by
          simp [legs,combination];omega,lift]
    cases e : dec c with
    | none => simp [fill,e]
    | some l =>
      have u:=same l (List.mem_range.mpr (cover _ _ e))
      simp [fill,twice,e,u]
  · simp
  · simp [WordGram.row,putAt];omega
  · intro c;simp [combination,putAt];exact (lim c).2.2
  · refine ⟨⟨by omega,?_,twice (halfTag h x),both.aux,fun l=>?_,?_⟩,by omega⟩
    · simpa [grow,putAt] using both.main
    · have := tiny l;unfold twice;omega
    simp [grow,putAt]
  refine ⟨⟨by omega,?_,halfTag h x,halfP.aux,fun l=>?_,?_⟩,by omega⟩
  · simpa [grow,putAt] using halfP.main
  · have:=tiny l;omega
  simp [grow,putAt]

#print axioms rules
end Bias
end WordRAM.Native
