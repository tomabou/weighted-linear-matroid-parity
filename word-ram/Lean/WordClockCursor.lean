import WordClockCycle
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

namespace Clock.Cycle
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

open Cuts (Frame pop)
open WordClockJump (Good)
variable {color J:Nat→Nat} {win fail:Nat}


theorem skip (L:Lines b pc (code pc win fail) prog) (atPc:σ.pc.val=pc+1)
    (a:Array σ base xs color J name) (hit:xs[p]?=some i)
    (ptr:index σ 6=loc base p) (arg:index σ 5=k) :
    ∃t n,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) n ∧ t.pc.val=pc+7 ∧
      index t 6=loc base (if color i=k then J p else p) ∧ Frame σ t ∧ n≤4 := by
  have cap:Small b (pc+13):=L.cap
  have val:labelAt σ (.ptr 6)=color i:=by rw [value,ptr,(a.cells _ _ hit).1]
  have t:WordRAM.Native.Tick C I prog ⟨σ,H⟩
      (.step ⟨if color i≤k then go σ (pc+3) else next σ,H⟩) 1:=by
    apply L.issue (i:=1) (op:=.le (.ptr 6) (.reg 5) (pc+3)) (show 1<13 by decide) atPc rfl
    change Next.step (if labelAt σ (.ptr 6)≤index σ 5 then _ else _)=_
    rw [val,arg]
  have done:(go σ (pc+7)).pc.val=pc+7:=idx_eq (cap.down (by omega))
  have keep:Frame σ (go σ (pc+7)):=⟨fun _ _ _ _=>rfl,rfl,rfl⟩
  by_cases first:color i≤k
  · rw [ite_eq_left first] at t
    let s:=go σ (pc+3)
    have p3:s.pc.val=pc+3:=idx_eq (cap.down (by omega))
    have u:WordRAM.Native.Tick C I prog ⟨s,H⟩
        (.step ⟨if k≤color i then go σ (pc+5) else next s,H⟩) 1:=by
      apply L.issue (i:=3) (op:=.le (.reg 5) (.ptr 6) (pc+5)) (show 3<13 by decide) p3 rfl
      change Next.step (if index σ 5≤labelAt σ (.ptr 6) then _ else _)=_
      rw [val,arg];rfl
    by_cases second:k≤color i
    · rw [ite_eq_left second] at u
      have pos:(go σ (pc+5)).pc.val=pc+5:=idx_eq (cap.down (by omega))
      have aa:Array (go σ (pc+5)) base xs color J name:=⟨a.lo,a.hi,a.cells⟩
      obtain ⟨v,run,pc',after,fr⟩:=leap (C:=C) (I:=I) (H:=H) L pos aa hit ptr
      rw [ite_eq_left (Nat.le_antisymm first second)]
      exact ⟨v,4,.more t (.more u run),pc',after,⟨fr.keep,fr.data,fr.out⟩,by decide⟩
    rw [ite_eq_right second] at u
    have p4:(next s).pc.val=pc+4:=nextpc p3 (cap.down (by omega))
    rw [ite_eq_right (by omega : color i≠k)]
    exact ⟨go σ (pc+7),3,.more t (.more u (.one
      (L.issue (i:=4) (op:=.jump (pc+7)) (show 4<13 by decide) p4 rfl rfl))),done,ptr,keep,by decide⟩
  rw [ite_eq_right first] at t
  have p2:(next σ).pc.val=pc+2:=nextpc atPc (cap.down (by omega))
  rw [ite_eq_right (by omega : color i≠k)]
  exact ⟨go σ (pc+7),2,.more t (.one
    (L.issue (i:=2) (op:=.jump (pc+7)) (show 2<13 by decide) p2 rfl rfl)),done,ptr,keep,by decide⟩

def result (τ:State b f) (base win fail:Nat) (name:Nat→Nat) : Option (Nat×Nat)→Prop
  | none=>τ.pc.val=fail
  | some (i,z)=>τ.pc.val=win ∧ index τ 6=loc base z ∧ index τ 7=name i

theorem cursor (L:Lines b pc (code pc win fail) prog) (atPc:σ.pc.val=pc)
    (a:Array σ base xs color J name) (limit:stop≤xs.length)
    (ptr:index σ 6=loc base p) (endp:index σ 4=loc base stop) (arg:index σ 5=k)
    (sf:Small b fail) (sw:Small b win) :
    ∃t n,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) n ∧
      result t base win fail name (pop xs color J k stop p) ∧ Frame σ t ∧ n≤11 := by
  have cap:Small b (pc+13):=L.cap
  have l:=a.lo;have h:=a.hi
  have init:WordRAM.Native.Tick C I prog ⟨σ,H⟩
      (.step ⟨if stop≤p then go σ fail else next σ,H⟩) 1:=by
    apply L.issue (i:=0) (op:=.le (.reg 4) (.reg 6) fail) (show 0<13 by decide) atPc rfl
    change Next.step (if index σ 4≤index σ 6 then _ else _)=_
    simp only [ptr,endp,show loc base stop ≤ loc base p ↔ stop≤p by unfold loc;omega]
  by_cases less:p<stop
  · rw [ite_eq_right (Nat.not_le_of_gt less)] at init
    have hp:p<xs.length:=by omega
    let i:=xs[p]
    have hit:xs[p]?=some i:=List.getElem?_eq_getElem hp
    have p1:(next σ).pc.val=pc+1:=nextpc atPc (cap.down (by omega))
    obtain ⟨s,n,run,p7,after,e,fee⟩:=skip (C:=C) (I:=I) (H:=H) L p1
      (show Array (next σ) base xs color J name from ⟨a.lo,a.hi,a.cells⟩) hit ptr arg
    let j:=Cuts.seek xs color J k stop p
    have s6:index s 6=loc base j:=by
      unfold j Cuts.seek
      rw [ite_eq_left less,hit,Option.getD_some]
      exact after
    have f:Frame σ s:=⟨e.keep,e.data,e.out⟩
    have s4:index s 4=loc base stop:=(f.keep _ (h.down (by unfold loc;omega)) (by decide) (by decide)).trans endp
    have gate:WordRAM.Native.Tick C I prog ⟨s,H⟩
        (.step ⟨if stop≤j then go s fail else next s,H⟩) 1:=by
      apply L.issue (i:=7) (op:=.le (.reg 4) (.reg 6) fail) (show 7<13 by decide) p7 rfl
      change Next.step (if index s 4≤index s 6 then _ else _)=_
      simp only [s4,s6,show loc base stop ≤ loc base j ↔ stop≤j by unfold loc;omega]
    by_cases usable:j<stop
    · rw [ite_eq_right (Nat.not_le_of_gt usable)] at gate
      have p8:(next s).pc.val=pc+8:=nextpc p7 (cap.down (by omega))
      have lj:j<xs.length:=by omega
      have hitj:xs[j]?=some xs[j]:=List.getElem?_eq_getElem lj
      have clean:Frame σ (next s):=⟨f.keep,f.data,f.out⟩
      obtain ⟨v,vv,z,z6,z7,post⟩:=take (C:=C) (I:=I) (H:=H) L p8 sw (a.keep clean) hitj s6
      rw [pop,ite_eq_left usable,hitj,Option.getD_some]
      exact ⟨v,_,.more init (run.append (.more gate vv)),⟨z,z6,z7⟩,clean.trans post,by omega⟩
    rw [ite_eq_left (Nat.le_of_not_gt usable)] at gate
    rw [pop,ite_eq_right usable]
    exact ⟨go s fail,_,.more init (run.append (.one gate)),idx_eq sf,⟨f.keep,f.data,f.out⟩,by omega⟩
  rw [ite_eq_left (Nat.le_of_not_gt less)] at init
  simp only [pop,Cuts.seek,ite_eq_right less]
  exact ⟨go σ fail,1,.one init,idx_eq sf,⟨fun _ _ _ _=>rfl,rfl,rfl⟩,by decide⟩

#print axioms cursor
end Clock.Cycle
end WordAudit


