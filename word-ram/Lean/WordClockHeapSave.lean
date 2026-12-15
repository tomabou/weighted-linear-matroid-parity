import WordClockHeapRead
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



def write (start stop:Nat):List Code := [
  .ordinary (.mov (.ptr 8) (.reg 6)),
  .ordinary (.mov (.reg 8) (.ptr 9)),
  .ordinary (.le (.reg 8) (.reg 2) stop),
  .ordinary (.jump start)]

structure Update (σ τ:State b f) (n row:Nat) : Prop where
  cell:index τ n=row
  keep:∀i,Small b i→i≠3→i≠4→i≠6→i≠7→i≠8→i≠9→i≠n→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Update.trans {υ:State b f} (e:Verge σ τ) (a:Update τ υ n i) : Update σ υ n i :=
  ⟨a.cell,fun j h u v w x y z d=>(a.keep j h u v w x y z d).trans (e.keep j h u v w x z),
    a.data.trans e.data,a.out.trans e.out⟩

theorem save (L:Lines b dst (write start stop) prog) (atPc:σ.pc.val=dst)
    (fs:Small b start) (ft:Small b stop) (zero:index σ 2=0)
    (big:9<n) (room:Small b (n+3)) (par:index σ (n+3)=p)
    (ptr:index σ 8=n) (link:index σ 9=n+3) :
    ∃τ t,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) t ∧
      τ.pc.val=(if p=0 then stop else start) ∧ index τ 8=p ∧
      Update σ τ n (index σ 6) ∧ t≤4 := by
  have cap:Small b (dst+4):=L.cap
  let s:=si σ (.ptr 8) (index σ 6)
  let t:=set s 8 (labelAt s (.ptr 9))
  have p1:s.pc.val=dst+1:=nextpc atPc (cap.down (by omega))
  have p2:t.pc.val=dst+2:=setpc p1 (cap.down (by omega))
  have p3:(next t).pc.val=dst+3:=nextpc p2 (cap.down (by omega))
  have run:Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 2:=
    .more (L.issue (i:=0) (op:=.mov (.ptr 8) (.reg 6)) (τ:=s) (show 0<4 by decide) atPc rfl rfl)
      (.one (L.issue (i:=1) (op:=.mov (.reg 8) (.ptr 9)) (τ:=t) (show 1<4 by decide) p1 rfl rfl))
  have same (i:Nat) (hi:Small b i) (ne:i≠n) : index s i=index σ i:=by
    apply Eq.trans (cell hi (inside σ 6))
    rw [ptr,ite_eq_right ne]
  have pg:index t 8=p:=by
    unfold t
    rw [value,set_ok (inside s _),same 9 (room.down (by omega)) (by omega),link,same _ room (by omega),par]
  have upd:Update σ t n (index σ 6):=by
    refine ⟨?_,?_,rfl,rfl⟩
    · unfold t
      rw [Probe.set_index (room.down (by omega)) (room.down (by omega)) (by omega)]
      apply Eq.trans (cell (room.down (by omega)) (inside σ 6))
      rw [ptr,ite_eq_left rfl]
    intro i hi _ _ _ _ no _ ne
    unfold t;rw [Probe.set_index hi (room.down (by omega)) no,same _ hi ne]
  have z:index t 2=0:=(upd.keep 2 (room.down (by omega)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega)).trans zero
  have test:WordRAM.Native.Tick C I prog ⟨t,H⟩
      (.step ⟨if p=0 then go t stop else next t,H⟩) 1:=by
    apply L.issue (i:=2) (op:=.le (.reg 8) (.reg 2) stop) (show 2<4 by decide) p2 rfl
    change Next.step (if index t 8≤index t 2 then _ else _)=_
    simp only [z,pg,Nat.le_zero]
  by_cases none:p=0
  · rw [ite_eq_left none] at test ⊢
    exact ⟨_,_,run.append (.one test),idx_eq ft,pg,⟨upd.cell,upd.keep,upd.data,upd.out⟩,by decide⟩
  rw [ite_eq_right none] at test ⊢
  exact ⟨_,_,run.append (.more test (.one (L.issue (i:=3) (op:=.jump start)
    (τ:=go (next t) start) (show 3<4 by decide) p3 rfl rfl))),idx_eq fs,pg,
    ⟨upd.cell,upd.keep,upd.data,upd.out⟩,by decide⟩

structure Route (b start pc q stop:Nat) (prog:List Code) : Prop where
  load:Lines b start (read pc) prog
  fork:Fork b pc q prog
  save:Lines b (q+6) (write start stop) prog
  exit:Small b stop

theorem node (L:Route b start pc q stop prog) (atPc:σ.pc.val=start)
    (e:Engine sc u H mapping K m r w V M)
    (zero:index σ 2=0)
    (node:Node σ n left right p) (ptr:index σ 8=n)
    (off:tag σ sc u x mapping m V M price (index σ left) l)
    (inc:tag σ sc u x mapping m V M price (index σ right) z) :
    ∃τ H' t, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) t ∧
      τ.pc.val=(if p=0 then stop else start) ∧ index τ 8=p ∧
      Update σ τ n (select price l z (index σ left) (index σ right)) ∧
      Engine sc u H' mapping K m r w V M ∧
      t≤19+(if l.isSome && z.isSome then 268+2427*r+209*w else 0) := by
  have fs:Small b start:=L.load.cap.down (Nat.le_add_right _ _)
  have fp:Small b pc:=L.fork.left.cap.down (Nat.le_add_right _ _)
  have room:=node.space
  have big:=node.big
  obtain ⟨υ,run,atU,v3,v6,v9,ver⟩:=load (C:=C) (I:=I) (H:=H) L.load atPc fp node ptr
  have a:=keepTag ver off
  have c:=keepTag ver inc
  rw [←v3] at a
  rw [←v6] at c
  have u0:index υ 2=0:=(ver.keep 2 (room.down (by omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans zero
  obtain ⟨η,Y,t,chk,atE,f6,f,eng,fee⟩:=fork (C:=C) (I:=I) L.fork atU e u0 a c
  have v:=ver.trans (Verge.frame f)
  have e0:index η 2=0:=(f.keep 2 (room.down (by omega)) (by decide) (by decide) (by decide)
    (by decide)).trans u0
  have e8:index η 8=n:=(v.keep 8 (room.down (by omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans ptr
  have e9:index η 9=n+3:=(f.keep 9 (room.down (by omega)) (by decide) (by decide) (by decide)
    (by decide)).trans v9
  have ep:index η (n+3)=p:=(v.keep _ room (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans node.parent
  obtain ⟨τ,bill,fin,atT,next,out,cost⟩:=save (C:=C) (I:=I) (H:=Y) L.save atE fs L.exit e0 big room ep e8 e9
  rw [f6,v3,v6] at out
  exact ⟨τ,Y,_,run.append (chk.append fin),atT,next,Update.trans v out,eng,by omega⟩

#print axioms node
end Clock.Heap
end WordAudit

