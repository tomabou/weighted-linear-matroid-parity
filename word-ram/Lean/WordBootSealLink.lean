import WordBootWarmLaunch
import WordFieldSealLight

/-! Append the dimension seal to the same executable that produces the
initial field buffer and both comparator banks. The two saved dimensions
are calculated by emitted native instructions, not passed as arguments
in the initial file. -/
namespace WordBootSealLink
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU (Start state place)
open WordRAM.FieldCPU.Gauss (Result)
open WordRelative.Source (Good boot seed)
open WordBootFullWarm (pc0 pc1 code bill)
open WordRAM.Native.Low32.Salary.Opening (warm free dirAt)
open WordRAM.FieldCPU.Seal (kept save fee)
open StencilStartup (directory)
open PortBill (physical)
open RollCode (pack Tape)
open PortController (grand span)
open WordAudit (blockWidth)
open TensorBlocks (Table)

set_option maxRecDepth 9200
set_option maxHeartbeats 1500000

def ret (T : Table) := pc1 T+StencilCode.size (save T)+1
def tail (T : Table) (back : List Code) := place (save T) (pc1 T) (ret T)++back
def whole (T : Table) (back : List Code) := code T (tail T back)

theorem exact_link (T : Table) (back : List Code) :
    whole T back=WordRAM.FieldCPU.link (code T []) (save T) (ret T) back := by
  unfold WordRAM.FieldCPU.link
  rw [WordBootFullWarm.code_length]
  simp only [whole,tail,WordBootFullWarm.link,List.append_nil,List.append_assoc]

theorem ret_static (front back : List Code) (c : StencilCode.Cmd) (p : Nat) :
    p ≤ Address.static (WordRAM.FieldCPU.erase (WordRAM.FieldCPU.link front c p back)) := by
  rw [WordRAM.FieldCPU.linked]
  unfold Address.static
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,Address.span]
  omega

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {b f : Nat} {T : Table} {sc : Scalars P} {C : Codec F f}

def cap (T : Table) (back : List Code) (u : Input F P) :=
  WordBootBasisBudget.cap T (pc0 T) (warm (pc0 T)++tail T back) u

theorem append (back : List Code) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (ok : Good T sc u (boot T sc u)) {w : Nat→Int} {W K : Nat}
    (bounded : ∀ i<u.g,(w i).natAbs≤W) (correct : WordBootWeightSpec.weightsOK u sc w)
    (space : Small b (WordBootBasisBudget.oldBound u))
    (codes : Small b (pc0 T+54)) (field : Small b ((u.m+1)*span u+2))
    (price : Small b (2*(2*(u.g*W)+W+1))) (basis : Small b (9*grand u))
    (mainSpace : Small b K) (mainCap : 3*(2*(u.g*W)+2)≤K)
    (safe : Linear.RoomFor b 7 4 K (blockWidth (grand u)) 2 1)
    (room : Small b (cap T back u+55+fee u.n)) :
    ∃ (x : Ctrl F P) (H : File b) (Y : Tape F) (z : Nat),
      Run C (rom b C u w) (whole T back) (cold C (rom b C u w))
        (.step (state C H (pack x Y (ret T)))) z ∧ z≤bill u+fee u.n+1 ∧
      Birth.First ok w K H ∧ WordRAM.Native.Low32.Salary.Cash.Live sc H.main
        (grand u) (free u) (seed ok).x (dirAt u) ∧
      Result T u x b (cap T back u+55) (seed ok).x.line Y ∧
      kept (directory T u.n) (physical u.n) u Y ∧
      Start (whole T back) u (pack x Y (ret T)) (cap T back u+55+fee u.n) := by
  let I := rom b C u w
  let B := cap T back u+55
  let preC := code T []
  let q := WordRAM.FieldCPU.link preC (save T) (ret T) back
  have eq : whole T back=q := exact_link _ _
  have len : preC.length=pc1 T := WordBootFullWarm.code_length _
  obtain ⟨x,H,X,p,pRun,pFee,first,cash,data,ready⟩ :=
    WordBootFullWarm.linked (C:=C) (tail T back) legal even large ok bounded correct space codes
      field price basis mainSpace mainCap safe (room.down (show cap T back u≤cap T back u+55+fee u.n by omega))
  have pre : Start q u (pack x X preC.length) B := by
    rw [←eq,len]
    exact ready
  have hs : Small b B := room.down (Nat.le_add_right _ _)
  have data' : Result T u x b B (seed ok).x.line X := by
    obtain ⟨dir,buf,limit,model⟩ := data
    refine ⟨⟨dir.lo,Nat.le_trans dir.hi (Nat.le_add_right _ _),hs,?_,dir.absent,dir.ptr,dir.list⟩,
      buf,limit,model⟩
    intro i hi
    have h := dir.hdr i hi
    exact ⟨h.base,Nat.le_trans h.endAt (Nat.le_add_right _ _),h.cap,h.block,h.row,h.label,
      Nat.le_trans h.limit (Nat.le_add_right _ _)⟩
  obtain ⟨Y,j,r,c,_,s,g,fin⟩ := WordRAM.FieldCPU.Seal.lightPhysical
    (front:=preC) (back:=back) (ret:=ret T) C H I.weights large even legal ok data' pre
    (Nat.le_trans (ret_static preC back (save T) _) pre.prog) room
  have r' : Run C I (whole T back) (state C H (pack x X (pc1 T)))
      (.step (state C H (pack x Y (ret T)))) j := by
    rw [len] at r
    change Run C I q (state C H (pack x X (pc1 T))) (.step (state C H (pack x Y (ret T)))) j at r
    rw [←eq] at r
    exact r
  change Start q u (pack x Y (ret T)) (B+fee u.n) at fin
  rw [←eq] at fin
  exact ⟨x,H,Y,p+j,pRun.append r',by omega,first,cash,g,s,fin⟩

#print axioms append
end WordBootSealLink
