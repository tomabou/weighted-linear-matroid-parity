import WordFieldBirthRoom
import WordHighIdle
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

open Centers (Assembled addressPair)
variable {base N start : Nat} {tag ctr : Nat→Nat} {buf:Nat→Nat→Int}
  {rd:Ready sc u old}

/-- Recover the two old idle rows from the physical anchor and raw-price
directories alone. No post-calendar alias tables need to remain installed. -/
theorem idle (en:Enabled T sc u old) (a₀:Ready sc u z) (st:Raw.Stable z.book old)
    (bank:Raw.LowBank sc (grand u) z.book buf)
    (record:Assembled sc u z old buf V M dec m base tag ctr)
    (bound:∀i∈axes old,i<N)
    (tr:Debit rd G a E bill) (mem:x.val∈Raw.birth old a) (sl:role old x.val=.idle)
    (focus:Focused sc u a V' M' dec n d) (cover:WordRoll.Covers dec (grand u))
    (up:m≤n) (ext:∀l<m,V' l=V l ∧ M' l=M l):
    let p:=addressPair old base tag ctr x.val
    Supply sc u a x V' M' dec n p.1 p.2 d:=by
  obtain ⟨live,src⟩:=Raw.Birth.source a₀ st tr mem
  have hgtEq:hgt old x.val=hgt a x.val:=by
    have pay:=(src.resolve_right (fun t=>t.1 sl)).2
    change hgt a x.val-WordClockMin.o a=hgt old x.val-WordClockMin.o a at pay
    grind only
  let L:Nat→Nat:=fun t=>(addressPair old base tag ctr (t-1)).1
  let R:Nat→Nat:=fun t=>(addressPair old base tag ctr (t-1)).2
  have rows:=record.idleRows (name:=fun i=>i+1) (N:=N+1) (left:=L) (right:=R)
    a₀ en st bank cover (fun i h _=>⟨Nat.succ_pos _,Nat.succ_lt_succ (bound _ h),rfl⟩)
  obtain ⟨lo,top,left,right,l,p,tiny,s,dv⟩:=rows.slots x.val live sl
  have label:=Virtual.resolveIdle en a₀ st bank live sl tiny s lo top left right l dv
  obtain ⟨_,_,t⟩:=Raw.Affine.resolve en a₀ st bank live sl
  obtain ⟨tagged,small⟩:=t p tiny s
  have hit:=label.toResident.exactAux ⟨tagged,fun j=>by have:=small j;omega⟩
    (fun c j e=>List.mem_range.mpr (cover c j e))
  change Tagged _ _ (hgt old x.val) _ at tagged
  rw [hgtEq] at label tagged
  obtain ⟨ml,mr⟩:=record.live a₀ en st bank cover live sl
  obtain ⟨vl,hl⟩:=ext _ ml
  obtain ⟨vr,hr⟩:=ext _ mr
  refine fromPair (lt_of_lt_of_le ml up) (lt_of_lt_of_le mr up) ⟨tagged,?_⟩ ?_
    (fun j=>by have:=small j;omega) focus
  · rw [hl,hr];exact label.main
  · intro c;rw [vl,vr];exact congrFun hit c

/-- For a non-idle source the sponsor is the old plus mark if present,
otherwise its immediate gate parent. The zero row replaces unused anchors. -/
theorem engaged (a₀:Ready sc u z) (st:Raw.Stable z.book old)
    (record:Assembled sc u z old buf V M dec m base tag ctr)
    (src:∀v,role old v=.plus→Seen H sc u V M dec m v 1 (Raw.offset old v))
    (tr:Debit rd G a E bill) (mem:x.val∈Raw.birth old a) (awake:role old x.val≠.idle)
    (focus:Focused sc u a V' M' dec n d) (cover:WordRoll.Covers dec (grand u))
    (up:m≤n) (ext:∀l<m,V' l=V l ∧ M' l=M l):
    ∃v g,∃k:Nat,Packet sc u z old a x.val v g ∧ get H.main .gram 13 (v+1) 1=k ∧
    Rows sc u a x V' M' dec n (if g then base+x.val else 0)
      (if g then base+Raw.Affine.oldTip z v else 0) k d:=by
  obtain ⟨v,g,p⟩:=Raw.Birth.packet a₀ st tr mem awake
  obtain ⟨k,h,l⟩:=(src v p.src).move (D:=H) up ext rfl
  have b:=record.fixed.keep ext up
  refine ⟨v,g,k,p,h,aligned p (sharp p tr mem awake) ?_ ?_ l.toResident focus cover⟩
  · cases g with
    | false => exact b.zero
    | true => exact (b.anchor _ p.use.2.1).toResident
  · cases g with
    | false => exact b.zero
    | true => exact (b.anchor _ p.use.2.2).toResident

#print axioms idle
#print axioms engaged
end Rise
end Account
end Bias
end WordRAM.Native
