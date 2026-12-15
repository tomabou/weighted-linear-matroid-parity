import WordClockFind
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

abbrev bank (x:Sheet F P) (lane sideBit:Bool) := FiveScanFast.axis (task x) lane sideBit

def mask (x:Sheet F P) (k:Nat) (lane up:Bool) (i:Nat) : Bool :=
  if up then !FiveScanFast.upper (task x) k lane i else !FiveScanFast.lower (task x) k i

theorem prefixLaw (x:Sheet F P) (k:Nat) (lane sideBit up:Bool) :
    (bank x lane sideBit).Pairwise (fun i j =>
      dir up (mask x k lane up) j=true → dir up (mask x k lane up) i=true) := by
  have h:=FiveScanFast.arranged (task x) lane sideBit
  rw [FiveScanFast.Sorted,FiveScanFast.contents] at h
  apply h.imp
  intro i j e
  cases up
  · simp [dir,mask,FiveScanFast.lower];grind
  simp only [dir,mask,FiveScanFast.upper,FiveScan.below]
  cases (task x).cap <;> cases lane <;> simp <;> grind

structure Pivot (sc:Scalars P) (u:Input F P) (x:Sheet F P) (up:Bool) (mapping:Coord→Option Nat)
    (m r₂ r₃:Nat) (V:Store) (M:Nat→Int) : Prop where
  token : ∃ X S T, Quote sc u x X S T ∧
    Alarm.Label sc (Ground u) V M mapping m r₂ S ∧
    Alarm.Label sc (Ground u) V M mapping m r₃ T ∧
    (if up then ∃j, first x=some j ∧ X=bid x j else X= -WordClockMin.o x)

theorem Pivot.cap (bids:ReadyClock sc u x) (key:first x=some j)
    (l:Alarm.Label sc (Ground u) V M mapping m r₂ (capLegs x j).1)
    (r:Alarm.Label sc (Ground u) V M mapping m r₃ (capLegs x j).2) :
    Pivot sc u x true mapping m r₂ r₃ V M := by
  have t:=key
  rw [WordClockMin.stable] at t
  obtain ⟨m,f,_⟩:=Books.won t
  exact ⟨_,_,_,quoteCap bids.1 m f,l,r,by rw [ite_eq_left rfl];exact ⟨_,key,rfl⟩⟩

theorem Pivot.origin {X Y:Lex P} (p:Quote sc u x (-WordClockMin.o x) X Y)
    (l:Alarm.Label sc (Ground u) V M mapping m r₂ X)
    (r:Alarm.Label sc (Ground u) V M mapping m r₃ Y) :
    Pivot sc u x false mapping m r₂ r₃ V M :=
  ⟨_,_,_,p,l,r,by simp⟩

theorem actualDesk (bids:ReadyClock sc u x) (sender:role x k=.plus)
    (t:Virtual.Table H V M m r w K)
    (order:(WordRAM.order r w).filterMap mapping=(Ground u).reverse)
    (covers:∀ c j,mapping c=some j → j∈Ground u)
    (size:Small b (8*K)) (room:Room b 8 1 16 w)
    (data:∀ i∈raw x lane sideBit,
      Alarm.Label sc (Ground u) V M mapping m r₁ (legs sc x (k,i)).1 ∧
      Alarm.Label sc (Ground u) V M mapping m (name i) (legs sc x (k,i)).2)
    (pivot:Pivot sc u x up mapping m r₂ r₃ V M) :
    Desk sc u x lane sideBit up (mask x k lane up) H name mapping K m r w r₁ r₂ r₃ V M := by
  refine ⟨t,order,covers,size,room,?_⟩
  intro i hit
  obtain ⟨p,lo,hi⟩:=quoteCut bids sender hit
  obtain ⟨s,z⟩:=data _ hit
  obtain ⟨X,S,T,h,l,r,g⟩:=pivot.token
  refine ⟨_,_,_,_,_,_,p,h,s,z,l,r,?_⟩
  cases up
  · simp only [Bool.false_eq_true,ite_false] at g
    simp [mask,lo,g]
  simp only [ite_true] at g
  obtain ⟨j,kj,rfl⟩:=g
  simp [mask,hi,cutoff,kj]

theorem actualRun (L:Lines b pc (code up pc stop) prog) (atPc:σ.pc.val=pc) (fin:Small b stop)
    (bids:ReadyClock sc u x)
    (eq:Desk sc u x lane sideBit up (mask x k lane up) H name mapping K m r w r₁ r₂ r₃ V M)
    (aa:index σ 3=r₁) (bb:index σ 4=r₂) (cc:index σ 5=r₃)
    (tape:Data σ base (tree up (FiveScanFast.height (task x)) q (bank x lane sideBit).length base))
    (ptr:index σ 7=base) (zero:index σ 2=0)
    (lo:7<q) (hi:Small b (q+1+(bank x lane sideBit).length))
    (cells:Loaded σ (q+1) name (bank x lane sideBit)) :
    ∃τ Y t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) t ∧ τ.pc.val=stop ∧
      index τ 6=q+((bank x lane sideBit).filter (dir up (mask x k lane up))).length ∧
      Desk sc u x lane sideBit up (mask x k lane up) Y name mapping K m r w r₁ r₂ r₃ V M ∧
      Frame σ τ ∧ t≤5+FiveScanFast.height (task x)*(274+2427*r+209*w) := by
  refine boundary L atPc fin eq aa bb cc _ tape ptr zero lo hi cells
    (FiveScanFast.size _ _ _) ?_ (prefixLaw _ _ _ _ _)
  rw [bank,stableAxis bids]
  exact fun _ h=>List.mem_mergeSort.mp h

#print axioms actualDesk
#print axioms actualRun
end Clock.Cuts
end WordAudit

