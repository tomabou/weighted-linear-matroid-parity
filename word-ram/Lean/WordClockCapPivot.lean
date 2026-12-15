import WordClockCapBoot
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



def returnAt (dest:Nat) : List Code := [
  .ordinary (.mov (.reg 4) (.ptr 6)),
  .ordinary (.mov (.reg 5) (.ptr 7)),
  .ordinary (.jump dest)]

structure Preserve (σ τ:State b f) : Prop where
  keep:∀i,Small b i→i≠3→i≠4→i≠5→i≠6→i≠7→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Preserve.trans {υ:State b f} (fr:Frame σ τ) (p:Preserve τ υ) : Preserve σ υ :=
  ⟨fun i h a b c d e=>(p.keep i h a b c d e).trans (fr.keep i h a b d e),
    p.data.trans fr.data,p.out.trans fr.out⟩

theorem deliver (L:Lines b stop (returnAt dst) prog) (atPc:σ.pc.val=stop)
    (fin:Small b dst) (large:Small b 7)
    (a:ReadyClock sc u x) (chosen:first x=some j)
    (row:Row sc u x σ mapping m V M name (index σ 6) (index σ 7) j) :
    ∃τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 3 ∧ τ.pc.val=dst ∧
      Cuts.Pivot sc u x true mapping m (index τ 4) (index τ 5) V M ∧
      index τ 6=index σ 6 ∧ index τ 7=index σ 7 ∧ Preserve σ τ := by
  have cap:Small b (stop+3):=L.cap
  let s:=set σ 4 (labelAt σ (.ptr 6))
  let t:=set s 5 (labelAt s (.ptr 7))
  have p1:s.pc.val=stop+1:=setpc atPc (cap.down (by omega))
  have p2:t.pc.val=stop+2:=setpc p1 (cap.down (by omega))
  have s7:index s 7=index σ 7:=Probe.set_index large (large.down (by omega)) (by decide)
  have l:index t 4=index σ (index σ 6):=by
    unfold t s
    rw [Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide),
      value,set_ok (inside σ _)]
  have r:index t 5=index σ (index σ 7):=by
    unfold t
    rw [value,set_ok (inside s _),s7]
    have:=row.leg₂
    exact Probe.set_index (inside σ 7) (large.down (by omega)) (by omega)
  refine ⟨go t dst,.more (L.issue (i:=0) (op:=.mov (.reg 4) (.ptr 6)) (τ:=s)
    (show 0<3 by decide) atPc rfl rfl)
    (.more (L.issue (i:=1) (op:=.mov (.reg 5) (.ptr 7)) (τ:=t)
    (show 1<3 by decide) p1 rfl rfl)
    (.one (L.issue (i:=2) (op:=.jump dst) (τ:=go t dst)
    (show 2<3 by decide) p2 rfl rfl))),idx_eq fin,?_,?_,?_,⟨?_,rfl,rfl⟩⟩
  · change Cuts.Pivot _ _ _ _ _ _ (index t 4) (index t 5) _ _
    rw [l,r]
    exact Cuts.Pivot.cap a chosen row.left row.right
  · change index t 6=_
    unfold t s;rw [Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide),
      Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide)]
  · change index t 7=_
    unfold t;rw [Probe.set_index large (large.down (by omega)) (by decide),s7]
  intro i fit _ n4 n5 _ _
  change index t i=_
  unfold t s
  rw [Probe.set_index fit (large.down (by omega)) n5,Probe.set_index fit (large.down (by omega)) n4]

structure CodeAt (b start pc stop dst done:Nat) (prog:List Code) : Prop where
  init:Lines b start (setupAt pc done) prog
  find:Lines b pc (loop pc stop) prog
  emit:Lines b stop (returnAt dst) prog
  yes:Small b dst
  no:Small b done

theorem pivot (L:CodeAt b start pc stop dst done prog) (atPc:σ.pc.val=start)
    (a:ReadyClock sc u x) (e:Engine sc u H mapping K m r w V M)
    (view:View sc u x σ mapping m V M name) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧
      (match first x with
       | none=> τ.pc.val=done
       | some k=> τ.pc.val=dst ∧ k=name (index τ 6) ∧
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
    obtain ⟨η,Y,t,pick,atE,won,hrow,_,fs,eng,fee⟩:=winner (C:=C) (I:=I) L.find atU fin a.1 e eq cells
    rw [←WordClockMin.stable] at won
    obtain ⟨τ,last,atT,hit,k6,_,pr⟩:=deliver (C:=C) (I:=I) (H:=Y) L.emit atE L.yes small a won hrow
    refine ⟨τ,Y,_,startRun.append (pick.append last),?_,Preserve.trans (fr.trans fs) pr,eng,by omega⟩
    rw [won]
    exact ⟨atT,by rw [k6],hit⟩

#print axioms pivot
end Clock.Cap
end WordAudit

