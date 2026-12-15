import WordClockHeapFork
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


structure Verge (σ τ:State b f) : Prop where
  keep:∀i,Small b i→i≠3→i≠4→i≠6→i≠7→i≠9→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Verge.trans {υ:State b f} (s:Verge σ τ) (t:Verge τ υ) : Verge σ υ :=
  ⟨fun i h a e j k w=>(t.keep i h a e j k w).trans (s.keep i h a e j k w),t.data.trans s.data,t.out.trans s.out⟩

theorem Verge.move (σ:State b f) (s:Small b i) (e:i=3 ∨ i=6 ∨ i=9) (j:Nat) :
    Verge σ (set σ i j) := ⟨fun _ h _ _ _ _ _=>Probe.set_index h s (by omega),rfl,rfl⟩

theorem Verge.frame (s:Frame σ τ) : Verge σ τ :=
  ⟨fun i h a e j k _=>s.keep i h a e j k,s.data,s.out⟩

theorem keepTag (e:Verge σ τ) (a:tag σ sc u x mapping m V M price i l) :
    tag τ sc u x mapping m V M price i l := by
  cases l with
  | none=>exact a
  | some k=>
    obtain ⟨n,r,p,h,g,z,w,qt,ol,or⟩:=a
    refine ⟨n,r,p,h,g,z,w,qt,?_,?_⟩
    · rw [e.keep _ h (by omega) (by omega) (by omega) (by omega) (by omega)];exact ol
    rw [e.keep _ g (by omega) (by omega) (by omega) (by omega) (by omega)];exact or

def read (pc:Nat):List Code := [
  .ordinary (.inc (.reg 9) (.reg 8)),
  .ordinary (.mov (.reg 3) (.ptr 9)),
  .ordinary (.mov (.reg 3) (.ptr 3)),
  .ordinary (.inc (.reg 9) (.reg 9)),
  .ordinary (.mov (.reg 6) (.ptr 9)),
  .ordinary (.mov (.reg 6) (.ptr 6)),
  .ordinary (.inc (.reg 9) (.reg 9)),
  .ordinary (.jump pc)]

structure Node (σ:State b f) (n left right p:Nat) : Prop where
  big:9<n
  lo:9<left
  hi:9<right
  space:Small b (n+3)
  child₁:index σ (n+1)=left
  child₂:index σ (n+2)=right
  parent:index σ (n+3)=p

theorem load (L:Lines b start (read pc) prog) (atPc:σ.pc.val=start)
    (fin:Small b pc) (node:Node σ n left right p) (ptr:index σ 8=n) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 8 ∧ τ.pc.val=pc ∧
      index τ 3=index σ left ∧ index τ 6=index σ right ∧
      index τ 9=n+3 ∧ Verge σ τ := by
  have cap:Small b (start+8):=L.cap
  have space:=node.space
  have big:=node.big
  have lo:=node.lo
  have hi:=node.hi
  have row:Small b 9:=space.down (by omega)
  have lfit:Small b left:=node.child₁ ▸ inside σ (n+1)
  have rfit:Small b right:=node.child₂ ▸ inside σ (n+2)
  let s1:=set σ 9 (index σ 8+1)
  have p1:s1.pc.val=start+1:=setpc atPc (cap.down (by omega))
  have fr1:Verge σ s1:=(Verge.move σ (row.down (by decide)) (by decide) _)
  let s2:=set s1 3 (labelAt s1 (.ptr 9))
  have p2:s2.pc.val=start+2:=setpc p1 (cap.down (by omega))
  have fr2:Verge σ s2:=fr1.trans (Verge.move s1 (row.down (by decide)) (by decide) _)
  let s3:=set s2 3 (labelAt s2 (.ptr 3))
  have p3:s3.pc.val=start+3:=setpc p2 (cap.down (by omega))
  have fr3:Verge σ s3:=fr2.trans (Verge.move s2 (row.down (by decide)) (by decide) _)
  let s4:=set s3 9 (index s3 9+1)
  have p4:s4.pc.val=start+4:=setpc p3 (cap.down (by omega))
  have fr4:Verge σ s4:=fr3.trans (Verge.move s3 (row.down (by decide)) (by decide) _)
  let s5:=set s4 6 (labelAt s4 (.ptr 9))
  have p5:s5.pc.val=start+5:=setpc p4 (cap.down (by omega))
  have fr5:Verge σ s5:=fr4.trans (Verge.move s4 (row.down (by decide)) (by decide) _)
  let s6:=set s5 6 (labelAt s5 (.ptr 6))
  have p6:s6.pc.val=start+6:=setpc p5 (cap.down (by omega))
  have fr6:Verge σ s6:=fr5.trans (Verge.move s5 (row.down (by decide)) (by decide) _)
  let s7:=set s6 9 (index s6 9+1)
  have p7:s7.pc.val=start+7:=setpc p6 (cap.down (by omega))
  have fr7:Verge σ s7:=fr6.trans (Verge.move s6 (row.down (by decide)) (by decide) _)
  have run:Run C I prog ⟨σ,H⟩ (.step ⟨go s7 pc,H⟩) 8:=
    .more (L.issue (i:=0) (op:=.inc (.reg 9) (.reg 8)) (τ:=s1) (show 0<8 by decide) atPc rfl rfl) (.more (L.issue (i:=1) (op:=.mov (.reg 3) (.ptr 9)) (τ:=s2) (show 1<8 by decide) p1 rfl rfl) (.more (L.issue (i:=2) (op:=.mov (.reg 3) (.ptr 3)) (τ:=s3) (show 2<8 by decide) p2 rfl rfl) (.more (L.issue (i:=3) (op:=.inc (.reg 9) (.reg 9)) (τ:=s4) (show 3<8 by decide) p3 rfl rfl) (.more (L.issue (i:=4) (op:=.mov (.reg 6) (.ptr 9)) (τ:=s5) (show 4<8 by decide) p4 rfl rfl) (.more (L.issue (i:=5) (op:=.mov (.reg 6) (.ptr 6)) (τ:=s6) (show 5<8 by decide) p5 rfl rfl) (.more (L.issue (i:=6) (op:=.inc (.reg 9) (.reg 9)) (τ:=s7) (show 6<8 by decide) p6 rfl rfl) (.one (L.issue (i:=7) (op:=.jump pc) (τ:=go s7 pc) (show 7<8 by decide) p7 rfl rfl))))))))
  have d1:index s1 9=n+1:=by unfold s1;rw [ptr,set_ok (space.down (by omega))]
  have a1:index s2 3=left:=by
    unfold s2
    rw [value,set_ok (inside s1 _),d1,fr1.keep _ (space.down (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega),node.child₁]
  have a2:index s3 3=index σ left:=by
    unfold s3
    rw [value,set_ok (inside s2 _),a1,fr2.keep _ lfit (by omega) (by omega) (by omega) (by omega) (by omega)]
  have d2:index s4 9=n+2:=by
    have i9:index s3 9=n+1:=by
      unfold s3 s2;rw [Probe.set_index row (row.down (by decide)) (by decide),
        Probe.set_index row (row.down (by decide)) (by decide),d1]
    unfold s4;rw [i9,set_ok (space.down (by omega))]
  have b1:index s5 6=right:=by
    unfold s5
    rw [value,set_ok (inside s4 _),d2,fr4.keep _ (space.down (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega),node.child₂]
  have b2:index s6 6=index σ right:=by
    unfold s6
    rw [value,set_ok (inside s5 _),b1,fr5.keep _ rfit (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine ⟨_,run,idx_eq fin,?_,?_,?_,⟨fr7.keep,fr7.data,fr7.out⟩⟩
  · change index s7 3=_
    unfold s7 s6 s5 s4
    rw [Probe.set_index (row.down (by decide)) row (by decide),
        Probe.set_index (row.down (by decide)) (row.down (by decide)) (by decide),
        Probe.set_index (row.down (by decide)) (row.down (by decide)) (by decide),
        Probe.set_index (row.down (by decide)) row (by decide),a2]
  · change index s7 6=_
    unfold s7;rw [Probe.set_index (row.down (by decide)) row (by decide),b2]
  change index s7 9=_
  have i9:index s6 9=n+2:=by
    unfold s6 s5;rw [Probe.set_index row (row.down (by decide)) (by decide),
      Probe.set_index row (row.down (by decide)) (by decide),d2]
  unfold s7;rw [i9,set_ok space]

#print axioms load
end Clock.Heap
end WordAudit

