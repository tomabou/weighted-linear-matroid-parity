import WordClockCapPivot
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3300000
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

namespace Clock.Cap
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



variable {X Y:Lex P}


variable {amount:Nat→Lex P}


open WordClockMin (falling stable)



variable {N:Nat}

/-- The third panel runs at fixed stride after the winner's left panel.
The cursor used by the actual signed comparisons also points to the key. -/
def Mirrored (s : State b f) (N : Nat) (x : Sheet F P) :=
  ∀i k,(queue x)[i]?=some k→
    19<index s 6+i+N ∧ Small b (index s 6+i+N) ∧ index s (index s 6+i+N)=k

def Located (s : State b f) (N k : Nat) :=
  19<index s 6+N ∧ Small b (index s 6+N) ∧ index s (index s 6+N)=k

theorem findKey (L:CodeAt b start pc stop dst done prog) (atPc:σ.pc.val=start)
    (a:ReadyClock sc u x) (e:Engine sc u H mapping K m r w V M)
    (view:View sc u x σ mapping m V M name) (mirror:Mirrored σ N x) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧
      (match first x with
       | none=> τ.pc.val=done
       | some k=> τ.pc.val=dst ∧ Located τ N k ∧
          Cuts.Pivot sc u x true mapping m (index τ 4) (index τ 5) V M) ∧
      Preserve σ τ ∧ Engine sc u H' mapping K m r w V M ∧
      t≤8+x.book.cs.length*(268+2427*r+209*w)+6*x.book.cs.length := by
  have cap:Small b (pc+9):=L.find.cap
  have small:Small b 7:=cap.down (by omega)
  cases eq:queue x with
  | nil =>
    obtain ⟨run,stop,silent⟩:=noCap (C:=C) (I:=I) (H:=H) L.init atPc L.no view eq
    exact ⟨_,_,_,run,by rw [silent];exact stop,⟨fun _ _ _ _ _ _ _=>rfl,rfl,rfl⟩,e,by omega⟩
  | cons j xs =>
    obtain ⟨υ,startRun,atU,cells,fr⟩:=goLive (C:=C) (I:=I) (H:=H) L.init atPc
      (cap.down (by omega)) small view eq
    have fin:Small b stop:=L.emit.cap.down (Nat.le_add_right _ _)
    obtain ⟨η,Y,t,pick,atE,won,hrow,site,fs,eng,fee⟩:=winner (C:=C) (I:=I) L.find atU fin a.1 e eq cells
    rw [←WordClockMin.stable] at won
    obtain ⟨τ,last,atT,hit,k6,_,pr⟩:=deliver (C:=C) (I:=I) (H:=Y) L.emit atE L.yes small a won hrow
    refine ⟨τ,Y,_,startRun.append (pick.append last),?_,Preserve.trans (fr.trans fs) pr,eng,by omega⟩
    rw [won]
    refine ⟨atT,?_,hit⟩
    obtain ⟨d,h,m6,_⟩:=site
    have old6 : index υ 6=index σ 6:=by
      have len:=view.count
      rw [eq,List.length_cons] at len
      have h:=fr.keep 5 (small.down (by decide)) (by decide) (by decide) (by decide) (by decide)
      have:=cells.count
      have:=cells.first
      omega
    let k:=(queue x)[d]
    have mk : (queue x)[d]?=some k:=List.getElem?_eq_getElem h
    obtain ⟨lo,fit,read⟩:=mirror d k mk
    have address:=(view.values d k mk).address
    have ret:=Preserve.trans (fr.trans fs) pr
    unfold Located
    rw [k6,m6,old6,address]
    exact ⟨lo,fit,(ret.keep _ fit (by omega) (by omega) (by omega) (by omega) (by omega)).trans read⟩


#print axioms findKey
end Clock.Cap
end WordAudit
