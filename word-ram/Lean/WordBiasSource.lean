import WordBiasRule
import WordAliasBook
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

open WordOrbit.Address (axes)
open WordOrbit.Raw (Stable LowBank)
open WordClockMin (role)
variable {buf : Nat→Nat→Int} {prior start : Sheet F P} {L R name : Nat→Nat} {N : Nat}

/-- Source potential with the same public centering convention as the clock. -/
structure Focused (sc:Scalars P) (u:Input F P) (a:Sheet F P)
    (V:Store) (M:Nat→Int) (dec:Coord→Option Nat) (m k:Nat) : Prop where
  live : k<m
  value : ∃β,Piece sc (Ground u) (WordClockMin.o a) (M k) β ∧ V k=fill dec β ∧
    ∀l,-14≤β l+mid a.line.desk.shelf.B l ∧ β l+mid a.line.desk.shelf.B l≤14

theorem fromPair (li : i<m) (lj : j<m)
    (p : Piece sc (Ground u) (hgt a x.val) (M i+M j) α)
    (v : ∀c,V i c+V j c=fill dec α c)
    (ε : ∀l,-13≤α l ∧ α l≤13)
    (focus : Focused sc u a V M dec m k) :
    Supply sc u a x V M dec m i j k := by
  obtain ⟨β,b,e,g⟩:=focus.value
  have t:=p.add b.neg
  rw [show hgt a x.val+ -WordClockMin.o a=bias a x by unfold bias;grind only] at t
  refine ⟨li,lj,focus.live,_,t,?_,?_⟩
  · intro l _;have := ε l;have := g l;omega
  intro c
  rw [v,e]
  cases y:dec c <;> simp [fill,y]

theorem direct (p : Resident sc (Ground u) V M dec m i (hgt a x.val))
    (zero : Resident sc (Ground u) V M dec m j 0)
    (orig : Resident sc (Ground u) V M dec m k (WordClockMin.o a))
    (small : Tiny sc u 11 (WordClockMin.o a)) (cover : WordRoll.Covers dec (grand u)) :
    Supply sc u a x V M dec m i j k := by
  obtain ⟨α,r,d,l⟩:=p.aux
  obtain ⟨β,b,g⟩:=small
  have pb : Piece sc (Ground u) (WordClockMin.o a) (M k) β := ⟨b,orig.main⟩
  have pp : Piece sc (Ground u) (hgt a x.val) (M i) α := ⟨r,p.main⟩
  have z : Piece sc (Ground u) (0:ParityPrice.Lex P) (M j) (fun _=>0) :=
    by
      refine ⟨?_,zero.main⟩
      rw [Tagged,ParityChain.code_zero _ _ (fun _ _ => rfl),ParityPriceRead.Enc,IntModule.zero_zsmul]
      change ((0:P)+0)+(0+0)=0
      grind
  have t:=(pp.add z).add pb.neg
  rw [show hgt a x.val+0+ -WordClockMin.o a=bias a x by unfold bias;grind only] at t
  have order (c j) (e:dec c=some j) : j∈Ground u := List.mem_range.mpr (cover c j e)
  have vk:=orig.exactAux (α:=β) ⟨b,fun y=>by have:=g y;omega⟩ order
  have vz:=zero.exactAux (α:=fun _=>0) ⟨z.aux,fun _=>by dsimp;omega⟩ order
  refine ⟨p.live,zero.live,orig.live,_,t,?_,?_⟩
  · intro n _;have :=d n;have :=g n;have:=center a.line.desk.shelf.B n;omega
  intro c;rw [l,vz,vk];cases y:dec c <;> simp [fill,y]

theorem rising (h:Enabled T sc u prior) (a₀:Ready sc u start) (stable:Stable start.book prior)
    (bank:LowBank sc (grand u) start.book buf)
    (live:x.val∈axes prior) (idle:role prior x.val=.idle)
    (height : hgt prior x.val=hgt a x.val)
    (rows:Virtual.IdleRows sc u start prior buf V M L R name N dec)
    (st:Virtual.StateOf H V M m r w K L R N)
    (focus : Focused sc u a V M dec m k)
    (cover : WordRoll.Covers dec (grand u)) :
    Supply sc u a x V M dec m (L (name x.val)) (R (name x.val)) k := by
  obtain ⟨lo,top,left,right,l,p,tiny,bound,d⟩:=rows.slots x.val live idle
  have label:=Virtual.resolveIdle h a₀ stable bank live idle tiny bound lo top left right l d
  obtain ⟨_,_,t⟩:=WordOrbit.Raw.Affine.resolve h a₀ stable bank live idle
  obtain ⟨tag,small⟩:=t p tiny bound
  have hit:=label.toResident.exactAux ⟨tag,fun j=>by have := small j;omega⟩
    (fun c j e=>List.mem_range.mpr (cover c j e))
  change Tagged _ _ (hgt prior x.val) _ at tag
  rw [height] at label tag
  exact fromPair (st.tags.left _ lo top).1 (st.tags.right _ lo top).1
    ⟨tag,label.main⟩ (congrFun hit) (fun j=>by have:=small j;omega) focus

#print axioms rising
#print axioms direct
end Bias
end WordRAM.Native
