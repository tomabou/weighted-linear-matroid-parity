import WordClockHeapDuel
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

structure Fork (b pc q:Nat) (prog:List Code) : Prop where
  left:Lines b pc (duel pc (q+6) q) prog
  right:Lines b q (patch q) prog

theorem fork (L:Fork b pc q prog) (atPc:σ.pc.val=pc)
    (e:Engine sc u H mapping K m r w V M)
    (zero:index σ 2=0)
    (off:tag σ sc u x mapping m V M price (index σ 3) l)
    (inc:tag σ sc u x mapping m V M price (index σ 6) z) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧ τ.pc.val=q+6 ∧
      index τ 6=select price l z (index σ 3) (index σ 6) ∧
      Frame σ τ ∧ Engine sc u H' mapping K m r w V M ∧
      t≤7+(if l.isSome && z.isSome then 268+2427*r+209*w else 0) := by
  have cap:Small b (pc+7):=L.left.cap
  have bound:Small b (q+6):=L.right.cap
  have top:WordRAM.Native.Tick C I prog ⟨σ,H⟩
      (.step ⟨if index σ 3=0 then go σ (q+6) else next σ,H⟩) 1:=by
    apply L.left.issue (i:=0) (op:=.le (.reg 3) (.reg 2) (q+6)) (show 0<7 by decide) atPc rfl
    change Next.step (if index σ 3≤index σ 2 then _ else _)=_
    simp only [zero,Nat.le_zero]
  cases l with
  | none=>
    rw [ite_eq_left (show index σ 3=0 from off)] at top
    exact ⟨_,_,_,.one top,idx_eq bound,rfl,Frame.changePc _ _,e,by simp⟩
  | some a=>
    have lt:9<index σ 3:=off.1
    rw [ite_eq_right (by omega : index σ 3≠0)] at top
    have pos:(next σ).pc.val=pc+1:=nextpc atPc (cap.down (by omega))
    have alt:WordRAM.Native.Tick C I prog ⟨next σ,H⟩
        (.step ⟨if index σ 6=0 then go (next σ) (pc+5) else next (next σ),H⟩) 1:=by
      apply L.left.issue (i:=1) (op:=.le (.reg 6) (.reg 2) (pc+5)) (show 1<7 by decide) pos rfl
      change Next.step (if index σ 6≤index σ 2 then _ else _)=_
      simp only [zero,Nat.le_zero]
    cases z with
    | none=>
      rw [ite_eq_left (show index σ 6=0 from inc)] at alt
      let s:=go (next σ) (pc+5)
      let t:=set s 6 (index s 3)
      have p5:s.pc.val=pc+5:=idx_eq (cap.down (by omega))
      have p6:t.pc.val=pc+6:=setpc p5 (cap.down (by omega))
      have fr:Frame σ s:=⟨fun _ _ _ _ _ _=>rfl,rfl,rfl⟩
      refine ⟨_,_,_,.more top (.more alt (.more (L.left.issue (i:=5)
        (op:=.mov (.reg 6) (.reg 3)) (τ:=t) (show 5<7 by decide) p5 rfl rfl)
        (.one (L.left.issue (i:=6) (op:=.jump (q+6)) (τ:=go t (q+6))
          (show 6<7 by decide) p6 rfl rfl)))),idx_eq bound,?_,?_,e,by simp⟩
      · exact set_ok (inside s 3)
      exact fr.trans ((Frame.move s (cap.down (by omega)) (.inr (.inr (.inl rfl))) _).trans
        (Frame.changePc t _))
    | some a' =>
      have ht:9<index σ 6:=inc.1
      rw [ite_eq_right (by omega : index σ 6≠0)] at alt
      have p2:(next (next σ)).pc.val=pc+2:=nextpc pos (cap.down (by omega))
      have fr:Frame σ (next (next σ)):=⟨fun _ _ _ _ _ _=>rfl,rfl,rfl⟩
      obtain ⟨τ,Y,t,run,st,out,fs,en,fee⟩:=both (C:=C) (I:=I) L.left p2 L.right e
        (off.2.keep fr) (inc.2.keep fr)
      refine ⟨τ,Y,_,.more top (.more alt run),st,?_,fr.trans fs,en,?_⟩
      · simp only [select,prefer,le,decide_eq_true_eq];exact out
      simp only [Option.isSome_some,Bool.true_and,ite_true]
      omega

#print axioms fork
end Clock.Heap
end WordAudit

