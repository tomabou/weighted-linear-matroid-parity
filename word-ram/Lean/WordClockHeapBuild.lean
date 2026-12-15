import WordClockHeapWired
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

namespace Clock.Heap
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} 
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


open WordAudit.Clock.Cap (Engine Offer)
open FiveScanTree (prefer)
variable {A:Type} {price:A→Lex P} {l z:Option A}


open Cap (Frame)




open FiveScanTree (Tree join)
variable {S:Type} {t l₀ r₀:Tree A S} {pt here:Nat}



namespace Seed


def Drive (C:Codec F f) (I:InputROM b f) (prog:List Code)
    (s t:Machine b f) (n:Nat) :=
  (s=t ∧ n=0) ∨ Run C I prog s (.step t) n

theorem Drive.append {s t v:Machine b f} (a:Drive C I prog s t n)
    (c:Run C I prog t (.step v) i) : Run C I prog s (.step v) (n+i) := by
  rcases a with ⟨rfl,rfl⟩|run
  · rw [Nat.zero_add];exact c
  exact run.append c

def launchPc (start stop dst:Nat) := if dst=0 then stop else start

theorem build (L:Route b start pc q stop prog)
    (atPc:σ.pc.val=launchPc start stop (firstNode t base dst))
    (e:Engine sc u H mapping K m r w V M) (zero:index σ 2=0)
    (wired:Wired sc u x mapping m V M price σ t base p dst)
    (ptr:index σ 8=firstNode t base dst) :
    ∃τ Y cost, Drive C I prog ⟨σ,H⟩ ⟨τ,Y⟩ cost ∧
      τ.pc.val=launchPc start stop dst ∧ index τ 8=dst ∧
      Sound sc u x mapping m V M price τ t base p ∧
      Touched σ τ base (words t) ∧ Pins σ τ t base ∧ Engine sc u Y mapping K m r w V M ∧
      cost≤20*jobs t+(WordClockTrace.start t).length*(268+2427*r+209*w) := by
  induction t generalizing σ H base p dst with
  | leaf v=>
    exact ⟨σ,H,0,.inl ⟨rfl,rfl⟩,atPc,ptr,wired,⟨⟨rfl,fun _ _ _ _=>rfl,rfl,rfl⟩,fun _ _ _=>rfl,fun _ _ _=>.inl rfl⟩,fun _ _ _ _=>rfl,e,Nat.zero_le _⟩
  | node key l u₀ il ir =>
    obtain ⟨nd,fit,lw,rw,key₀,next⟩:=wired
    have big:=nd.big
    rw [firstNode] at atPc ptr
    obtain ⟨α,Y,s,runL,atA,l8,lh,fr,pl,eng,fee⟩:=il atPc e zero lw ptr
    have rw':=rw.keep (fr.quiet (by omega) fit (by omega))
    obtain ⟨β,Z,d,runR,atB,r8,rh,fs,pr,eng',fee'⟩:=ir atA eng (fr.key.trans zero) rw' l8
    have nd':=nd.keep (fr.quiet (by omega) (fit.down (by omega)) (by omega))
    have nd'':=nd'.keep (fs.quiet (by omega) (fit.down (by omega)) (by omega))
    have link:index β base=dst:=by
      rw [fs.keep base (fit.down (by omega)) big (by omega),
        fr.keep base (fit.down (by omega)) big (by omega),next]
    have lh':=lh.keep (fs.quiet (by omega) (fit.down (by omega)) (by omega))
    rw [launchPc,ite_eq_right (by omega : base≠0)] at atB
    obtain ⟨τ,G,last,run,atT,out,ok,touch,pin,g,limit⟩:=fresh (C:=C) (I:=I)
      L atB eng' (fs.key.trans (fr.key.trans zero)) nd'' fit lh' rh r8 link
    subst key
    have joined:=fr.before (fs.before touch (by omega) (by rw [pairWords];omega))
      (by omega) (by rw [pairWords];omega)
    refine ⟨τ,G,_,.inr (runL.append (runR.append run)),atT,out,ok,joined,pl.onLeft (pr.onRight pin),g,?_⟩
    rw [jobs,WordClockTrace.start,List.length_append,List.length_append,←trialDuel,Nat.add_mul,
      Nat.add_mul]
    omega

#print axioms build
end Seed
end Clock.Heap
end WordAudit


