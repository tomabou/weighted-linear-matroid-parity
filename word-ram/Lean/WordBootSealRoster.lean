import WordBootSealBudget
import WordBootRosterAt

/-! A fixed warm-end fragment: archive the dimensions, publish the live
comparator handle directory, and leave the same numeric buffer ready at
the next physical instruction. -/
namespace WordBootSealRoster
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootFullWarm (pc0 pc1 bill)
open WordBootSealLink (ret whole cap)
open WordRAM.FieldCPU (state Start place)
open WordRAM.FieldCPU.Gauss (Result)
open WordRAM.FieldCPU.Seal (kept fee)
open WordRAM.Native.Low32.Salary.Opening (dirAt free)
open WordRAM.Native.Repack.Active (Directory)
open WordRelative.Source (Good boot seed)
open StencilStartup (directory)
open PortBill (physical)
open RollCode (pack Tape)
open PortController (grand span)
open TensorBlocks (Table)
open WordAudit (blockWidth)

set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

def code (T : Table) (back : List Code) := whole T (WordBootRosterAt.slot::back)

theorem prefix_length (T : Table) : (whole T []).length=ret T := by
  rw [WordBootSealLink.exact_link]
  simp only [WordRAM.FieldCPU.link,WordRAM.FieldCPU.place,List.append_nil,List.length_append,List.length_map,List.length_cons,
    List.length_nil,StencilCode.length,WordBootFullWarm.code_length,ret,Nat.zero_add,Nat.add_assoc]

theorem split (T : Table) (back : List Code) :
    code T back=whole T []++[WordBootRosterAt.slot]++back := by
  rw [code,WordBootSealLink.exact_link,WordBootSealLink.exact_link]
  simp only [WordRAM.FieldCPU.link,List.append_nil,List.cons_append,List.nil_append,List.append_assoc]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {b f : Nat} {T : Table} {sc : Scalars P} {C : Codec F f}

def loadCap (T : Table) (back : List Code) (u : Input F P) :=
  cap T (WordBootRosterAt.slot::back) u

theorem append (back : List Code) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (ok : Good T sc u (boot T sc u)) {w : Nat→Int} {W K : Nat}
    (bounded : ∀ i<u.g,(w i).natAbs≤W) (correct : WordBootWeightSpec.weightsOK u sc w)
    (space : Small b (WordBootBasisBudget.oldBound u))
    (codes : Small b (pc0 T+54)) (field : Small b ((u.m+1)*span u+2))
    (price : Small b (2*(2*(u.g*W)+W+1))) (basis : Small b (9*grand u))
    (mainSpace : Small b K) (mainCap : 3*(2*(u.g*W)+2)≤K)
    (safe : Linear.RoomFor b 7 4 K (blockWidth (grand u)) 2 1)
    (room : Small b (loadCap T back u+55+fee u.n)) :
    ∃ (x : Ctrl F P) (H : File b) (Y : Tape F) (z : Nat),
      Run C (rom b C u w) (code T back) (cold C (rom b C u w))
        (.step (state C H (pack x Y (ret T+1)))) z ∧ z≤bill u+fee u.n+1+(5+(span u+1)*49) ∧
      Birth.First ok w K H ∧ WordRAM.Native.Low32.Salary.Cash.Live sc H.main
        (grand u) (free u) (seed ok).x (dirAt u) ∧
      Directory H.main (fun i=>Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
        (Birth.shift (grand u)+grand u+span u) ∧
      Result T u x b (loadCap T back u+55) (seed ok).x.line Y ∧
      kept (directory T u.n) (physical u.n) u Y ∧
      Start (code T back) u (pack x Y (ret T+1)) (loadCap T back u+55+fee u.n+1) := by
  let I := rom b C u w
  obtain ⟨x,H,Y,z,rz,c,first,cash,field,saved,ready⟩ :=
    WordBootSealLink.append (C:=C) (WordBootRosterAt.slot::back)
      legal even large ok bounded correct space codes field price basis mainSpace mainCap safe room
  have pc : Small b (ret T) := room.down ready.moves.1
  obtain ⟨B,r,f,h,a⟩ := WordBootRosterAt.segment (C:=C) (I:=I) (x:=x) (Y:=Y)
    (whole T []) back (code T back) (ret T) (prefix_length _) (split _ _) pc ok first cash
  change Run C I (code T back) (cold C I) (.step (state C H (pack x Y (ret T)))) z at rz
  have fin := WordBootRosterAt.Start.next ready
  exact ⟨x,B,Y,_,rz.append r,by omega,f,h,a,field,saved,fin⟩

#print axioms append
end WordBootSealRoster
