import WordFieldRosterMirror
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

def expose (pc : Nat) : List Code :=
  [.ordinary (.mov (.reg 14) (.reg 6)),.ordinary (.lit (.reg 3) 0),
   .ordinary (.le (.reg 19) (.reg 3) (pc+6)),.ordinary (.inc (.reg 14) (.reg 14)),
   .ordinary (.inc (.reg 3) (.reg 3)),.ordinary (.jump (pc+2)),
   .ordinary (.mov (.reg 14) (.ptr 14))]

structure Held (s t : State b f) : Prop where
  keep:∀i,Small b i→i≠3→i≠14→index t i=index s i
  data:t.data=s.data
  out:t.out=s.out

theorem Held.join {υ : State b f} (a : Held σ τ) (b : Held τ υ) : Held σ υ :=
  ⟨fun i h n j=>(b.keep i h n j).trans (a.keep i h n j),b.data.trans a.data,b.out.trans a.out⟩

theorem Held.put (s : State b f) (large : Small b 19) (i x : Nat) (tag : i=3 ∨ i=14) :
    Held s (set s i x):=⟨fun _ h _ _=>Probe.set_index h (large.down (by omega)) (by omega),rfl,rfl⟩

theorem exposeLoop (L:Lines b pc (expose pc) prog) (atPc:σ.pc.val=pc+2)
    (large : Small b 19) (offset : index σ 19=index σ 3+j)
    (high : 19<index σ 14+j) (fit : Small b (index σ 14+j)) (read:index σ (index σ 14+j)=k) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) (4*j+2) ∧ τ.pc.val=pc+7 ∧
      index τ 14=k ∧ Held σ τ := by
  have cap : Small b (pc+7):=L.cap
  induction j generalizing σ with
  | zero=>
    let u:=go σ (pc+6)
    have op : WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨u,H⟩) 1:=by
      refine L.issue (i:=2) (op:=.le (.reg 19) (.reg 3) (pc+6)) (show 2<7 by decide) atPc rfl ?_
      change Next.step (if index σ 19≤index σ 3 then _ else _)=_
      rw [ite_eq_left (by omega)]
    have u6:u.pc.val=pc+6:=idx_eq (cap.down (by omega))
    let y:=set u 14 (labelAt u (.ptr 14))
    have v:=L.issue (C:=C) (I:=I) (H:=H) (τ:=y) (i:=6) (op:=.mov (.reg 14) (.ptr 14))
      (show 6<7 by decide) u6 rfl rfl
    rw [show 4*0+2=1+1 by decide]
    refine ⟨y,.more op (.one v),setpc u6 cap,?_,Held.join
      (show Held σ u from ⟨fun _ _ _ _=>rfl,rfl,rfl⟩) (Held.put _ large _ _ (.inr rfl))⟩
    unfold y
    rw [value,set_ok (inside u _)]
    exact read
  | succ j ih=>
    have op : WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,H⟩) 1:=by
      refine L.issue (i:=2) (op:=.le (.reg 19) (.reg 3) (pc+6)) (show 2<7 by decide) atPc rfl ?_
      change Next.step (if index σ 19≤index σ 3 then _ else _)=_
      rw [ite_eq_right (by omega)]
    let A:=set (next σ) 14 (index σ 14+1)
    let B:=set A 3 (index A 3+1)
    let U:=go B (pc+2)
    have p3:(next σ).pc.val=pc+3:=nextpc atPc (cap.down (by omega))
    have p4:A.pc.val=pc+4:=setpc p3 (cap.down (by omega))
    have p5:B.pc.val=pc+5:=setpc p4 (cap.down (by omega))
    have p2:U.pc.val=pc+2:=idx_eq (cap.down (by omega))
    have stay:Held σ U:=Held.join (show Held σ (next σ) from ⟨fun _ _ _ _=>rfl,rfl,rfl⟩)
      ((Held.put (next σ) large 14 _ (.inr rfl)).join
        ((Held.put A large 3 _ (.inl rfl)).join (show Held B U from ⟨fun _ _ _ _=>rfl,rfl,rfl⟩)))
    have a3 : index A 3=index σ 3:=Probe.set_index (large.down (by decide))
      (large.down (by decide)) (by decide)
    have b3:index U 3=index σ 3+1:=by
      change index (set A 3 _) 3=_
      rw [a3,set_ok ((inside σ 19).down (by omega))]
    have b14:index U 14=index σ 14+1:=by
      change index B 14=_
      unfold B A
      rw [Probe.set_index (large.down (by decide)) (large.down (by decide)) (by decide),
        set_ok (fit.down (by omega))]
    have cnt : index U 19=index U 3+j:=by
      rw [stay.keep _ large (by decide) (by decide),b3,offset];omega
    have addr:index U 14+j=index σ 14+j.succ:=by omega
    obtain ⟨τ,run,endPc,v,fr⟩:=ih p2 cnt (by omega) (by rw [addr];exact fit)
      (by rw [addr,stay.keep _ fit (by omega) (by omega)];exact read)
    rw [show 4*j.succ+2=1+(1+(1+(1+(4*j+2)))) by omega]
    exact ⟨τ,.more op (.more
      (L.issue (i:=3) (op:=.inc (.reg 14) (.reg 14)) (τ:=A) (show 3<7 by decide) p3 rfl rfl)
      (.more (L.issue (i:=4) (op:=.inc (.reg 3) (.reg 3)) (τ:=B) (show 4<7 by decide) p4 rfl rfl)
      (.more (L.issue (i:=5) (op:=.jump (pc+2)) (τ:=U) (show 5<7 by decide) p5 rfl rfl)
      run))),endPc,v,stay.join fr⟩

theorem exposeKey (L:Lines b pc (expose pc) prog) (atPc:σ.pc.val=pc)
    (large : Small b 19) (value : index σ 19=N) (hit : Located σ N k) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) (4*N+4) ∧ τ.pc.val=pc+7 ∧
      index τ 14=k ∧ Held σ τ := by
  have cap : Small b (pc+7):=L.cap
  let A:=set σ 14 (index σ 6)
  let B:=set A 3 0
  have p1:A.pc.val=pc+1:=setpc atPc (cap.down (by omega))
  have p2:B.pc.val=pc+2:=setpc p1 (cap.down (by omega))
  have stay:Held σ B:=(Held.put σ large 14 _ (.inr rfl)).join
      (Held.put A large 3 _ (.inl rfl))
  have b3:index B 3=0:=set_ok small_zero
  have b14:index B 14=index σ 6:=by
    unfold B A
    rw [Probe.set_index (large.down (by decide)) (large.down (by decide)) (by decide),
      set_ok (inside σ 6)]
  obtain ⟨hi,fit,l⟩:=hit
  obtain ⟨τ,run,endPc,v,fr⟩:=exposeLoop (C:=C) (I:=I) (H:=H) (j:=N) (k:=k) L p2 large
    (by rw [stay.keep _ large (by decide) (by decide),b3,value,Nat.zero_add])
    (by rw [b14];exact hi) (by rw [b14];exact fit)
    (by rw [b14,stay.keep _ fit (by omega) (by omega)];exact l)
  rw [show 4*N+4=1+(1+(4*N+2)) by omega]
  exact ⟨τ,.more (L.issue (i:=0) (op:=.mov (.reg 14) (.reg 6)) (τ:=A)
    (show 0<7 by decide) atPc rfl rfl)
    (.more (L.issue (i:=1) (op:=.lit (.reg 3) 0) (τ:=B)
      (show 1<7 by decide) p1 rfl rfl) run),endPc,v,stay.join fr⟩

#print axioms exposeKey
end Clock.Cap
end WordAudit
