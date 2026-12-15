import WordClockFeed
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock.Cuts
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}

theorem cut_split (xs:List Nat) (p:Nat→Bool) (order:xs.Pairwise (fun i j=>p j=true → p i=true)) :
    xs.filter p ++ xs.filter (fun z=> !p z)=xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.pairwise_cons] at order
    have e:=ih order.2
    by_cases h:p i=true
    · simp only [List.filter_cons,h,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,List.cons_append,e]
    have zero:xs.filter p=[]:=List.filter_eq_nil_iff.mpr (fun j m a=>h (order.1 j m a))
    simp only [zero,List.nil_append] at e
    simp [h,zero,e]

theorem cut_take (xs:List Nat) (p:Nat→Bool) (order:xs.Pairwise (fun i j=>p j=true → p i=true)) :
    xs.take (xs.filter p).length=xs.filter p ∧
    xs.drop (xs.filter p).length=xs.filter (fun z=> !p z) := by
  have h:=cut_split xs p order
  constructor
  · conv => lhs;rhs;rw [←h]
    simp
  conv => lhs;rhs;rw [←h]
  simp

def window (x:Sheet F P) (k:Nat) (lane sideBit:Bool) :=
  ((bank x lane sideBit).take (gap x k lane sideBit true)).drop (gap x k lane sideBit false)

theorem filtered (x:Sheet F P) (k:Nat) (lane sideBit:Bool) :
    window x k lane sideBit=
      ((bank x lane sideBit).filter (FiveScanFast.lower (task x) k)).filter
        (FiveScanFast.upper (task x) k lane) := by
  let z:=bank x lane sideBit
  have lo: z.drop (gap x k lane sideBit false)=z.filter (FiveScanFast.lower (task x) k):=by
    rw [gap,(cut_take _ _ (prefixLaw x k lane sideBit false)).2]
    simp [dir,mask,z]
  have high:dir true (mask x k lane true)=FiveScanFast.upper (task x) k lane:=by
    funext i;simp [dir,mask]
  have hi: z.take (gap x k lane sideBit true)=z.filter (FiveScanFast.upper (task x) k lane):=by
    rw [gap,(cut_take _ _ (prefixLaw x k lane sideBit true)).1]
    rw [high]
  let low:=gap x k lane sideBit false
  let top:=gap x k lane sideBit true
  let l:=FiveScanFast.lower (task x) k
  let h:=FiveScanFast.upper (task x) k lane
  have zz:=cut_split z (dir true (mask x k lane true)) (prefixLaw x k lane sideBit true)
  have split:z.filter h ++ z.filter (fun i=> !h i)=z:=by simpa [high,h] using zz
  have no:((z.filter (fun i=> !h i)).drop (low-(z.filter h).length)).filter h=[]:=by
    apply List.filter_eq_nil_iff.mpr
    intro j m
    simpa using (List.mem_filter.mp (List.mem_of_mem_drop m)).2
  have all:((z.filter h).drop low).filter h=(z.filter h).drop low:=
    List.filter_eq_self.mpr (fun j m=>(List.mem_filter.mp (List.mem_of_mem_drop m)).2)
  change (z.take top).drop low=(z.filter l).filter h
  rw [hi,←lo]
  change (z.filter h).drop low=(z.drop low).filter h
  conv => rhs;rhs;rhs;rw [←split]
  rw [List.drop_append,List.filter_append,no,all,List.append_nil]

theorem seed (send:role x k=.plus) :
    let t:=task x
    let side:= !t.g.pos k
    ((window x k lane side).filter (fun i=>decide (t.g.block i≠t.g.block k))).map (k,·)=
      FiveScan.stream t (k,FiveScan.group t lane) := by
  intro t side
  have start : t.g.role k=.plus:=send
  rw [←FiveScanFast.seed]
  simp only [FiveScanFast.start,start,ite_true,FiveScanFast.series,FiveScanIndex.remaining,
    (FiveScanFast.trimmed t k lane _ (FiveScanFast.arranged t lane _)).2.1,
    FiveScanFast.contents,filtered]
  rfl

#print axioms seed
end Clock.Cuts
end WordAudit

