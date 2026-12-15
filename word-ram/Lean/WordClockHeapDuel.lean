import WordClockCapPivot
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

def le (price:A→Lex P) (a b:A) := decide (price a≤price b)

def select (price:A→Lex P) (l z:Option A) (i k:Nat) :=
  if prefer (le price) l z then i else k

def tie (price:A→Lex P) (l z:Option A) :=
  if prefer (le price) l z then l else z

def tag (σ:State b f) (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (mapping:Coord→Option Nat) (m:Nat) (V:Store) (M:Nat→Int)
    (price:A→Lex P) (i:Nat) : Option A→Prop
  | none=>i=0
  | some a=>9<i ∧ Offer sc u x σ mapping m V M i (i+1) (price a)

theorem preserve (e:Cap.Frame σ τ)
    (a:tag σ sc u x mapping m V M price i l) :
    tag τ sc u x mapping m V M price i l := by
  cases l with
  | none=>exact a
  | some k=>exact ⟨a.1,a.2.keep e⟩

def patch (pc:Nat) : List Code := [
  .ordinary (.jump (pc+1)),.prepare Cap.refs,
  .branch Alias.digitRow Alias.compareGram (pc+4),
  .ordinary (.jump (pc+6)),
  .ordinary (.mov (.reg 6) (.reg 3)),
  .ordinary (.mov (.reg 7) (.reg 4))]
open Cap (Frame Engine Offer refs)

theorem take (L:Lines b pc (patch pc) prog) (large:Small b 7) (atPc:σ.pc.val=pc+4) :
    ∃τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 2 ∧ τ.pc.val=pc+6 ∧
      index τ 6=index σ 3 ∧ index τ 7=index σ 4 ∧
      index τ 3=index σ 3 ∧ index τ 4=index σ 4 ∧ Frame σ τ := by
  have cap:Small b (pc+6):=L.cap
  let s:=set σ 6 (index σ 3)
  let t:=set s 7 (index s 4)
  have p5:s.pc.val=pc+5:=setpc atPc (cap.down (by omega))
  have p6:t.pc.val=pc+6:=setpc p5 (cap.down (by omega))
  refine ⟨t,.more (L.issue (i:=4) (op:=.mov (.reg 6) (.reg 3)) (τ:=s)
    (show 4<6 by decide) atPc rfl rfl)
    (.one (L.issue (i:=5) (op:=.mov (.reg 7) (.reg 4)) (τ:=t)
    (show 5<6 by decide) p5 rfl rfl)),p6,?_,?_,?_,?_,?_⟩
  · rw [show t=set s 7 (index s 4) from rfl,Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide)]
    exact set_ok (inside σ 3)
  · unfold t;rw [set_ok (inside s 4)]
    exact Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide)
  · unfold t s;rw [Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide),
      Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide)]
  · unfold t s;rw [Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide),
      Probe.set_index (large.down (by omega)) (large.down (by omega)) (by decide)]
  exact (Frame.move σ (large.down (by omega)) (.inr (.inr (.inl rfl))) _).trans
    (Frame.move s (large.down (by omega)) (.inr (.inr (.inr rfl))) _)

theorem choose (L:Lines b pc (patch pc) prog) (large:Small b 7) (atPc:σ.pc.val=pc+1)
    (e:Engine sc u H mapping K m r w V M)
    (off:Offer sc u x σ mapping m V M (index σ 3) (index σ 4) X)
    (inc:Offer sc u x σ mapping m V M (index σ 6) (index σ 7) Y) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧ τ.pc.val=pc+6 ∧
      index τ 6=(if X≤Y then index σ 3 else index σ 6) ∧
      index τ 7=(if X≤Y then index σ 4 else index σ 7) ∧
      index τ 3=index σ 3 ∧ index τ 4=index σ 4 ∧ Frame σ τ ∧
      Engine sc u H' mapping K m r w V M ∧ t≤270+2427*r+209*w := by
  have cap:Small b (pc+6):=L.cap
  have pos:(next σ).pc.val=pc+2:=nextpc atPc (cap.down (by omega))
  have pos':(next (next σ)).pc.val=pc+3:=nextpc pos (cap.down (by omega))
  have fa:WordRAM.Native.fetch prog σ=.prepare refs:=by
    unfold WordRAM.Native.fetch;rw [atPc,L.line _ (show 1<6 by decide)];rfl
  have fb:WordRAM.Native.fetch prog (next σ)=.branch Alias.digitRow Alias.compareGram (pc+4):=by
    unfold WordRAM.Native.fetch;rw [pos,L.line _ (show 2<6 by decide)];rfl
  obtain ⟨_,_,h,a,b⟩:=off.content
  obtain ⟨_,_,j,c,d⟩:=inc.content
  rw [←value] at a b c d
  obtain ⟨t,run,fee,keep⟩:=h.aliased (C:=C) (I:=I) j e.table (.ptr 3) (.ptr 4) (.ptr 6) (.ptr 7)
    _ fa fb e.order e.covers a b c d e.size e.room
  let H':=setup σ H refs
  have ek:Engine sc u H' mapping K m r w V M:=⟨keep,e.order,e.covers,e.size,e.room⟩
  by_cases yes:X≤Y
  · rw [ite_eq_left yes] at run
    obtain ⟨τ,z,p,r6,r7,r3,r4,fr⟩:=take (C:=C) (I:=I) (H:=H') (σ:=go (next σ) (pc+4)) L large
      (idx_eq (cap.down (by omega)))
    refine ⟨τ,H',_,run.append z,p,?_,?_,r3,r4,⟨fr.keep,fr.data,fr.out⟩,ek,by omega⟩
    · rw [ite_eq_left yes];exact r6
    rw [ite_eq_left yes];exact r7
  rw [ite_eq_right yes] at run
  let q:=go (next (next σ)) (pc+6)
  have jump:=L.issue (C:=C) (I:=I) (H:=H') (i:=3) (op:=.jump (pc+6)) (τ:=q)
    (show 3<6 by decide) pos' rfl rfl
  refine ⟨q,H',_,run.append (.one jump),idx_eq (cap.down (by omega)),?_,?_,rfl,rfl,
    ⟨fun _ _ _ _ _ _=>rfl,rfl,rfl⟩,ek,by omega⟩
  · rw [ite_eq_right yes];rfl
  rw [ite_eq_right yes];rfl

def duel (pc d q:Nat):List Code := [
  .ordinary (.le (.reg 3) (.reg 2) d),
  .ordinary (.le (.reg 6) (.reg 2) (pc+5)),
  .ordinary (.inc (.reg 4) (.reg 3)),
  .ordinary (.inc (.reg 7) (.reg 6)),
  .ordinary (.jump (q+1)),
  .ordinary (.mov (.reg 6) (.reg 3)),
  .ordinary (.jump d)]

theorem both (L:Lines b pc (duel pc (q+6) q) prog) (atPc:σ.pc.val=pc+2)
    (P₀:Lines b q (patch q) prog)
    (e:Engine sc u H mapping K m r w V M)
    (off:Offer sc u x σ mapping m V M (index σ 3) (index σ 3+1) X)
    (inc:Offer sc u x σ mapping m V M (index σ 6) (index σ 6+1) Y) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧ τ.pc.val=q+6 ∧
      index τ 6=(if X≤Y then index σ 3 else index σ 6) ∧
      Cap.Frame σ τ ∧ Engine sc u H' mapping K m r w V M ∧ t≤273+2427*r+209*w := by
  have cap:Small b (pc+7):=L.cap
  have other:Small b (q+6):=P₀.cap
  let s:=set σ 4 (index σ 3+1)
  let t:=set s 7 (index s 6+1)
  let y:=go t (q+1)
  have p3:s.pc.val=pc+3:=setpc atPc (cap.down (by omega))
  have p4:t.pc.val=pc+4:=setpc p3 (cap.down (by omega))
  have y1:y.pc.val=q+1:=idx_eq (other.down (by omega))
  have run:Run C I prog ⟨σ,H⟩ (.step ⟨y,H⟩) 3:=
    .more (L.issue (i:=2) (op:=.inc (.reg 4) (.reg 3)) (τ:=s) (show 2<7 by decide) atPc rfl rfl)
    (.more (L.issue (i:=3) (op:=.inc (.reg 7) (.reg 6)) (τ:=t) (show 3<7 by decide) p3 rfl rfl)
      (.one (L.issue (i:=4) (op:=.jump (q+1)) (τ:=y) (show 4<7 by decide) p4 rfl rfl)))
  have fr:Cap.Frame σ y:=(Cap.Frame.move σ (cap.down (by omega)) (.inr (.inl rfl)) _).trans
    ((Cap.Frame.move s (cap.down (by omega)) (.inr (.inr (.inr rfl))) _).trans (Cap.Frame.changePc t _))
  have a:index s 6=index σ 6:=Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)
  have i6:index y 6=index σ 6:=(Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)).trans a
  have i3:index y 3=index σ 3:=by
    change index t 3=_
    unfold t s
    rw [Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide),
        Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)]
  have g:=off.keep fr
  have h:=inc.keep fr
  have i4:index y 4=index σ 3+1:=(Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)).trans (set_ok off.fit₂)
  have i7:index y 7=index σ 6+1:=by
    change index t 7=_
    unfold t
    rw [a,set_ok inc.fit₂]
  rw [←i4,←i3] at g
  rw [←i7,←i6] at h
  obtain ⟨τ,Z,_,cmp,atT,v,_,_,_,post,eng,fee⟩:=choose (C:=C) (I:=I) P₀ (cap.down (by omega)) y1 e g h
  rw [i3,i6] at v
  exact ⟨τ,Z,_,run.append cmp,atT,v,fr.trans post,eng,by omega⟩

#print axioms both
end Clock.Heap
end WordAudit

