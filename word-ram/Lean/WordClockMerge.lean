import WordClockDeck
import WordCPUFork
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

namespace Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {n:Nat}
def mergeFee (r w n:Nat) := 2+n*(7+unit r w)

theorem merge_run (L:Lines b pc (code pc done) prog) (exit:Small b done)
    (src:ReadyClock sc u x)
    (atPc:σ.pc.val=pc) (cap:10<index σ 8) (space:Small b (index σ 8+n))
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (length:xs.length+ys.length=n)
    (P:Deck σ 6 name xs n) (Q:Deck σ 7 name ys n)
    (h:xs⊆raw x lane sideBit) (g:ys⊆raw x lane sideBit) :
    ∃τ Y cost, Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧
      Done σ τ done n name (xs.merge ys (compareBy (bankKey x lane))) ∧
      Equipped x lane sideBit Y name mapping m r w (grand u) K V M sc ∧
      cost≤mergeFee r w n := by
  have lim:Small b (pc+15):=L.cap
  have pc0:Small b pc:=lim.down (by omega)
  let le:=compareBy (bankKey x lane)
  induction n generalizing xs ys σ H with
  | zero =>
    have l:xs=[]:=List.length_eq_zero_iff.mp (by omega)
    have r:ys=[]:=List.length_eq_zero_iff.mp (by omega)
    subst xs;subst ys
    have left:index σ 9≤index σ 6:=Nat.le_of_eq P.stop.symm
    have right:index σ 10≤index σ 7:=Nat.le_of_eq Q.stop.symm
    refine ⟨_,_,_,both_over L atPc left right,⟨idx_eq exit,?_,rfl,fun _ _ _ _ _ _=>rfl,rfl,rfl⟩,
      eq,by simp [mergeFee]⟩
    simp [Loaded]
  | succ n ih =>
    have dest:Small b (index σ 8+1):=space.down (by omega)
    have extend (s i:Nat) (Y:File b) (cost:Nat) (hs:s=6 ∨ s=7)
        (path:Run C I prog ⟨σ,H⟩ (.step ⟨pushed σ s pc,Y⟩) cost)
        (state:Equipped x lane sideBit Y name mapping m r w (grand u) K V M sc)
        (fee:cost≤7+unit r w) (cell:labelAt σ (.ptr s)=name i)
        (ok:Small b (index σ s+1)) (rs ts:List Nat)
        (splitX:xs=xs.take (if 6=s then 1 else 0)++rs)
        (splitY:ys=ys.take (if 7=s then 1 else 0)++ts)
        (lx:xs.length=rs.length+(if 6=s then 1 else 0))
        (ly:ys.length=ts.length+(if 7=s then 1 else 0))
        (answer:xs.merge ys le=i::rs.merge ts le) :
        ∃τ Z total,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Z⟩) total ∧
          Done σ τ done (n+1) name (xs.merge ys le) ∧
          Equipped x lane sideBit Z name mapping m r w (grand u) K V M sc ∧
          total≤mergeFee r w (n+1) := by
      have st:=written pc0 cap hs ok dest cell
      have p':=P.advance (.inl rfl) st cap splitX lx
      have q':=Q.advance (.inr rfl) st cap splitY ly
      have hd:=st.moved
      have next:Small b (index (pushed σ s pc) 8+n):=by
        rw [hd,show index σ 8+1+n=index σ 8+(n+1) by omega]
        exact space
      have len:rs.length+ts.length=n:=by rcases hs with rfl|rfl <;> simp at lx ly <;> omega
      have hr:rs⊆raw x lane sideBit:=by
        intro y z
        apply h
        rw [splitX]
        exact List.mem_append_right _ z
      have ht:ts⊆raw x lane sideBit:=by
        intro y z
        apply g
        rw [splitY]
        exact List.mem_append_right _ z
      obtain ⟨τ,Z,t,run,out,kept,charge⟩:=ih st.head (by omega) next state len p' q' hr ht
      rw [answer]
      refine ⟨τ,Z,_,path.append run,out.extend st cap,kept,?_⟩
      unfold mergeFee at charge ⊢
      rw [Nat.succ_mul];omega
    cases xs with
    | nil =>
      cases ys with
      | nil => simp at length
      | cons v vs =>
        have right:index σ 7<index σ 10:=by
          have e:=Q.stop;rw [List.length_cons,show 7+3=10 by decide] at e; omega
        have left:index σ 9≤index σ 6:=Nat.le_of_eq P.stop.symm
        exact extend 7 v H 6 (.inr rfl) (right_only L atPc left right cap) eq
          (by omega) Q.head Q.small [] vs rfl rfl rfl rfl (by simp)
    | cons i is =>
      have left:index σ 6<index σ 9:=by
        have e:=P.stop;rw [List.length_cons,show 6+3=9 by decide] at e;omega
      cases ys with
      | nil =>
        have right:index σ 10≤index σ 7:=Nat.le_of_eq Q.stop.symm
        exact extend 6 i H 6 (.inl rfl) (left_only L atPc left right cap) eq
          (by omega) P.head P.small is [] rfl rfl rfl rfl (by simp)
      | cons v vs =>
        have right:index σ 7<index σ 10:=by
          have e:=Q.stop;rw [List.length_cons,show 7+3=10 by decide] at e;omega
        obtain ⟨Y,cost,run,e,t⟩:=contest (C:=C) (I:=I) L atPc left right cap eq src
          (h List.mem_cons_self) (g List.mem_cons_self) P.head Q.head
        by_cases yes:bankKey x lane i≤bankKey x lane v
        · rw [side,ite_eq_left yes] at run
          exact extend 6 i Y cost (.inl rfl) run e t P.head P.small is (v::vs) rfl rfl rfl rfl
            (by rw [List.merge];simp [le,compareBy,yes])
        rw [side,ite_eq_right yes] at run
        exact extend 7 v Y cost (.inr rfl) run e t Q.head Q.small (i::is) vs rfl rfl rfl rfl
          (by rw [List.merge];simp [le,compareBy,yes])

#print axioms merge_run
end Clock.Merge
end WordAudit

