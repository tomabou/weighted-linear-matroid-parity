import WordClockHeapFresh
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



inductive Pending (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (price:A→Lex P) (σ:State b f) : Tree A S→Nat→Nat→Nat→Nat→Nat→Prop
  | join {l r:Tree A S} {n p:Nat}
    (node:Node σ n (n+4) (n+4+words l) p)
    (fit:Small b (n+4+words l+words r))
    (lhs:Sound sc u x mapping m V M price σ l (n+4) n)
    (rhs:Sound sc u x mapping m V M price σ r (n+4+words l) n) :
    Pending sc u x mapping m V M price σ (mend price l r) n p n 1 (trial l r)
  | left {l r:Tree A S} {n p i h d:Nat}
    (node:Node σ n (n+4) (n+4+words l) p)
    (fit:Small b (n+4+words l+words r))
    (lhs:Pending sc u x mapping m V M price σ l (n+4) n i h d)
    (rhs:Sound sc u x mapping m V M price σ r (n+4+words l) n) :
    Pending sc u x mapping m V M price σ (mend price l r) n p i (h+1) (d+trial l r)
  | right {l r:Tree A S} {n p i h d:Nat}
    (node:Node σ n (n+4) (n+4+words l) p)
    (fit:Small b (n+4+words l+words r))
    (lhs:Sound sc u x mapping m V M price σ l (n+4) n)
    (rhs:Pending sc u x mapping m V M price σ r (n+4+words l) n i h d) :
    Pending sc u x mapping m V M price σ (mend price l r) n p i (h+1) (d+trial l r)

theorem climb (L:Route b start pc q stop prog) (atPc:σ.pc.val=start)
    (e:Engine sc u H mapping K m r w V M) (zero:index σ 2=0)
    (pg:Pending sc u x mapping m V M price σ t base p here n d)
    (ptr:index σ 8=here) :
    ∃τ H' cost, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) cost ∧
      τ.pc.val=(if p=0 then stop else start) ∧ index τ 8=p ∧
      Sound sc u x mapping m V M price τ t base p ∧
      Touched σ τ base (words t) ∧ Pins σ τ t base ∧
      Engine sc u H' mapping K m r w V M ∧
      cost≤19*n+d*(268+2427*r+209*w) := by
  induction pg with
  | join nd fit a c =>exact fresh L atPc e zero nd fit a c ptr
  | @left l u₀ b₀ p i h d nd fit a c ih =>
    have big:=nd.big
    obtain ⟨υ,Y,s,run,ret,next,ok,fr,pin,eng,fee⟩:=ih ptr
    rw [ite_eq_right (by omega : b₀≠0)] at ret
    have bound:=fr.quiet (i:=b₀+1) (d:=3) (by omega) (fit.down (by omega)) (by omega)
    have side:=fr.quiet (i:=b₀+4+words l) (d:=words u₀) (by omega) fit (by omega)
    obtain ⟨τ,Z,cost,last,atT,back,out,fs,pin',ez,pay⟩:=fresh (C:=C) (I:=I) L ret eng (fr.key.trans zero)
      (nd.keep bound) fit ok (c.keep side) next
    refine ⟨τ,Z,_,run.append last,atT,back,out,fr.before fs (by omega) ?_,pin.onLeft pin',ez,?_⟩
    · rw [pairWords];omega
    rw [Nat.add_mul d,Nat.mul_succ]
    omega
  | @right l u₀ b₀ p i h d nd fit a c ih =>
    have big:=nd.big
    obtain ⟨υ,Y,s,run,ret,next,ok,fr,pin,eng,fee⟩:=ih ptr
    rw [ite_eq_right (by omega : b₀≠0)] at ret
    have bound:=fr.quiet (i:=b₀+1) (d:=3) (by omega) (fit.down (by omega)) (by omega)
    have side:=fr.quiet (i:=b₀+4) (d:=words l) (by omega) (fit.down (by omega)) (by omega)
    obtain ⟨τ,Z,cost,last,atT,back,out,fs,pin',ez,pay⟩:=fresh (C:=C) (I:=I) L ret eng (fr.key.trans zero)
      (nd.keep bound) fit (a.keep side) ok next
    refine ⟨τ,Z,_,run.append last,atT,back,out,fr.before fs (by omega) ?_,pin.onRight pin',ez,?_⟩
    · rw [pairWords];omega
    rw [Nat.add_mul d,Nat.mul_succ]
    omega

#print axioms climb
end Clock.Heap
end WordAudit


