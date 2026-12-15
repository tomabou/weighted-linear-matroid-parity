import WordFieldBirthAlign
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
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

def recipe (i j k d:Nat) : Terms Nat := [(i,1),(j,-1),(k,-1),(d,-1),(d,-1)]
theorem rules (h : Enabled T sc u a) (input : WordSize.Axis.Integers sc u W)
    (p : Rows sc u a x V M dec m i j k d)
    (cover : WordRoll.Covers dec (grand u)) (big : 2*maxPrice u W≤K) :
    ∃ z α, let v:=fill dec (twice α); let v' := fill dec α
           let V' := grow V m v v'; let M' := grow M m (z+z) z
           Rule V M m K 1 (recipe i j k d) 1 1 (z+z) v ∧
           Rule (putAt V m v) (putAt M m (z+z)) (m+1) K 1 [(m,1)] 2 2 z v' ∧
           Label sc (Ground u) V' M' dec (m+2) m (bias a x) ∧
           Label sc (Ground u) V' M' dec (m+2) (m+1) (half sc (bias a x)) := by
  obtain ⟨z,bz,halfP,nr,tiny⟩:=Alarm.split h input x
  have both := halfP.add halfP
  rw [halves] at both
  obtain ⟨α,rel,wide,lift⟩:=p.value
  have zs := (WordSize.Axis.scalar sc).unique rel.main both.main
  have same := WordRoll.squeeze rel.aux both.aux (fun l hl=>by
    have b:=wide l hl;have n:=tiny l;omega)
  have lim (c : Coord) : (fill dec (halfTag h x) c).natAbs≤2 ∧
      (fill dec (twice (halfTag h x)) c).natAbs≤4 ∧
      fill dec (twice (halfTag h x)) c=2*fill dec (halfTag h x) c := by
    cases e : dec c with
    | none => simp [fill,e]
    | some l => simp only [fill,twice,e,Option.map_some,Option.getD_some];have:=tiny l;omega
  have sm:=p.good.1
  refine ⟨z,halfTag h x,⟨?_,?_,?_,by omega,fun c=>by have:=lim c;omega,by decide,by decide⟩,
      ⟨?_,?_,?_,by omega,fun c=>by have:=lim c;omega,by decide,by decide⟩,?_,?_⟩
  · simp [recipe,p.good.1,p.good.2.1,p.good.2.2.1,p.good.2.2.2]
  · simp [recipe,WordGram.row];omega
  · intro c
    rw [show combination V (recipe i j k d) c = V i c+ -V j c+ -V k c+ -V d c+ -V d c by
          simp [recipe,combination];omega,lift]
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
end Rise
end Account
end Bias
end WordRAM.Native
