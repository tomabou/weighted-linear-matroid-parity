import WordClockWash
import WordClockSqueezeNative
import WordClockTrimmed
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)


theorem orderedWashed (L:Program b start stop pc prog) (bids:ReadyClock sc u x)
    (z:Lines b stop (emit Squeeze.machine stop) prog)
    (hxs:xs++[i]=raw x lane sideBit)
    (ready:Tape σ start base (agenda d p q (2^d)))
    (region:Area b (base+(agenda d p q (2^d)).length) p q (2^d))
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (source:Loaded σ (seed d p q) name (pad (xs++[i]) i k))
    (len:(xs++[i]).length+k=2^d)
    (inj:∀ a∈xs++[i],∀b∈xs++[i],name a=name b→a=b)
    (nz:∀a∈xs++[i],name a≠0)
    (r13:index σ 13=q) (r14:index σ 14=q+2^d) (lo:14<base)
    (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n) (cap:Small b (n+trimmedFee r w d)):
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ τ.pc.val=stop+width Squeeze.machine ∧
      Loaded τ q name (FiveScanFast.axis (task x) lane sideBit) ∧
      index τ 8=q+(FiveScanFast.axis (task x) lane sideBit).length ∧
      Equipped x lane sideBit Y name mapping m r w (grand u) K V M sc ∧
      Frame σ τ p q (2^d) ∧ Scratch.Washed H Y ∧ cost≤trimmedFee r w d:=by
  let le:=compareBy (bankKey x lane)
  have tr:∀i j k,le i j→le j k→le i k:=
    fun _ _ _ a b=>decide_eq_true (Std.le_trans (of_decide_eq_true a) (of_decide_eq_true b))
  have total:∀i j,le i j || le j i:=by intro i j;simp [le,compareBy];exact Std.le_total
  let us:=pad (xs++[i]) i k
  have lu:us.length=2^d:=by simp only [us,pad,List.length_append,List.length_replicate];simpa using len
  have sub:us⊆raw x lane sideBit:=by
    intro j h;rw [←hxs];exact (pad_mem i (by simp) k j).mp h
  have nd:(xs++[i]).Nodup:=by rw [hxs];exact bids.1.state.mounted.st.armed.ready.live.sparse.1.filter _
  let vs:=(sort le d us).1
  have lv:vs.length=2^d:=((sorted le tr total d us (Nat.le_of_eq lu)).1.length_eq).trans lu
  have g:trim name 0 vs=FiveScanFast.axis (task x) lane sideBit:=by
    have h: FiveScan.heightLe (task x)=le:=by funext i j;exact bankOrder _ _ _ _
    rw [stableAxis bids,←hxs,h]
    exact pad_sorted le tr total d i 0 k xs (Nat.le_of_eq lu) nd inj nz
  have safe:Program b start stop pc (Scratch.curtain prog):=
    ⟨Scratch.cover L.read rfl,Scratch.cover L.loop rfl,L.finish⟩
  obtain ⟨s,Y,cost,run',pos,output,eq',frame,pay⟩:=
    ordered (C:=C) (I:=I) safe bids d (xs:=us) (by rw [lu];exact ready)
      (by rw [lu];exact region) eq source (Nat.le_of_eq lu) sub
  obtain ⟨run,pr⟩:=Scratch.expose run'
  rw [lu] at frame pay
  have a:=region.left;have b:=region.right
  have fix (i:Nat) (m:12≤i) (m':i≤14):index s i=index σ i:=
    frame.keep _ (region.hi.down (by omega)) (.inr m) (.inl (by omega)) (.inl (by omega))
  have low':Arena.Low s (n+cost):=Arena.bound low lit run
  obtain ⟨τ,h,go,bill,exit,next,done,stable,data,out⟩:=
    Squeeze.run (C:=C) (H:=Y) (I:=I) (xs:=vs) z pos (by omega)
      ((fix _ (by decide) (by decide)).trans r13) (by rw [lv,fix 14 (by decide) (by decide),r14])
      output (n:=n+cost) (fun i=>low' (idx _ i)) (cap.down (by unfold trimmedFee;omega))
  rw [g] at next done
  refine ⟨τ,Y,_,run.append go,exit,done,next,eq',⟨?_,data.trans frame.data,out.trans frame.out⟩,pr,
    by unfold trimmedFee;omega⟩
  intro i sm ok l r
  exact (stable _ sm (by unfold Squeeze.safe;omega) (by omega)).trans (frame.keep _ sm ok l r)

#print axioms orderedWashed
end Clock.Agenda
end WordAudit
