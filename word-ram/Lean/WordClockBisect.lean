import WordClockFork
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

namespace Clock.Cuts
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
structure Frame (σ τ:State b f) : Prop where
  keep:∀i,Small b i→i≠6→i≠7→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Frame.trans {υ:State b f} (s:Frame σ τ) (t:Frame τ υ) : Frame σ υ :=
  ⟨fun i h a e=>(t.keep i h a e).trans (s.keep i h a e),t.data.trans s.data,t.out.trans s.out⟩

theorem Frame.move (σ:State b f) (s:Small b i) (e:i=6 ∨ i=7) (j:Nat) :
    Frame σ (set σ i j) := ⟨fun _ h a b=>Probe.set_index h s (by omega),rfl,rfl⟩

structure Row (σ:State b f) (base q right left:Nat) : Prop where
  lo:7<base
  hi:Small b (base+2)
  cell:index σ base=q
  yes:index σ (base+1)=right
  no:index σ (base+2)=left

theorem Row.survives (h:Row σ base q right left) (t:Frame σ τ) : Row τ base q right left := by
  have room:=h.hi
  have :=h.lo
  exact ⟨this,room,(t.keep _ (room.down (by omega)) (by omega) (by omega)).trans h.cell,
    (t.keep _ (room.down (by omega)) (by omega) (by omega)).trans h.yes,
    (t.keep _ room (by omega) (by omega)).trans h.no⟩

theorem fetchRow (L:Lines b pc (code up pc stop) prog) (atPc:σ.pc.val=pc)
    (row:Row σ base q right left) (ptr:index σ 7=base) (zero:index σ 2=0) :
    ∃t,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 3 ∧ t.pc.val=(if right=0 then pc+8 else pc+3) ∧
      index t 6=q ∧ index t 7=base+1 ∧ Frame σ t := by
  have cap:Small b (pc+10):=L.cap
  have lo:=row.lo
  have room:=row.hi
  let s:=set σ 6 (labelAt σ (.ptr 7))
  have ms:Frame σ s:=Frame.move σ (room.down (by omega)) (.inl rfl) _
  have s7:index s 7=base:=by
    unfold s
    rw [Probe.set_index (room.down (by omega)) (room.down (by omega)) (by decide),ptr]
  have s6:index s 6=q:=by
    rw [show s=set σ 6 (labelAt σ (.ptr 7)) from rfl,
      set_ok (show Small b (labelAt σ (.ptr 7)) from (σ.ix _).isLt),value,ptr,row.cell]
  let t:=set s 7 (index s 7+1)
  have mt:Frame s t:=Frame.move s (room.down (by omega)) (.inr rfl) _
  have mp:=ms.trans mt
  have t7:index t 7=base+1:=by
    unfold t
    rw [set_ok (room.down (by omega)),s7]
  have t6:index t 6=q:=by
    unfold t
    rw [Probe.set_index (room.down (by omega)) (room.down (by omega)) (by decide),s6]
  have p1:s.pc.val=pc+1:=setpc atPc (cap.down (by omega))
  have p2:t.pc.val=pc+2:=setpc p1 (cap.down (by omega))
  have p3:(next t).pc.val=pc+3:=nextpc p2 (cap.down (by omega))
  have v:labelAt t (.ptr 7)=right:=by rw [value,t7,(row.survives mp).yes]
  have v':index t 2=0:=(mp.keep _ (room.down (by omega)) (by decide) (by decide)).trans zero
  let y:=if right=0 then go t (pc+8) else next t
  have z:Run C I prog ⟨σ,H⟩ (.step ⟨y,H⟩) 3:=by
    refine .more (L.issue (i:=0) (op:=.mov (.reg 6) (.ptr 7)) (τ:=s) (show 0<10 by decide) atPc rfl rfl)
      (.more (L.issue (i:=1) (op:=.inc (.reg 7) (.reg 7)) (τ:=t) (show 1<10 by decide) p1 rfl rfl)
      (.one (L.issue (i:=2) (op:=.le (.ptr 7) (.reg 2) (pc+8)) (show 2<10 by decide) p2 rfl ?_)))
    change Next.step (if labelAt t (.ptr 7)≤index t 2 then _ else _)=_
    simp [v,v',y]
  refine ⟨y,z,?_⟩
  unfold y
  split
  · exact ⟨idx_eq (cap.down (by omega)),t6,t7,⟨mp.keep,mp.data,mp.out⟩⟩
  exact ⟨p3,t6,t7,⟨mp.keep,mp.data,mp.out⟩⟩


theorem leaf (L:Lines b pc (code up pc stop) prog) (atPc:σ.pc.val=pc+8) (fin:Small b stop)
    (large:Small b 6) (read:index σ 6=i) :
    ∃t,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 2 ∧ t.pc.val=stop ∧ index t 6=i ∧ Frame σ t := by
  let s:=set σ 6 (index σ 6)
  have cap:Small b (pc+10):=L.cap
  have p9:s.pc.val=pc+9:=setpc atPc (cap.down (by omega))
  have e:=Frame.move σ large (.inl rfl) (index σ 6)
  refine ⟨go s stop,.more (L.issue (i:=8) (op:=.mov (.reg 6) (.reg 6)) (τ:=s)
    (show 8<10 by decide) atPc rfl rfl) (.one (L.issue (i:=9) (op:=.jump stop)
    (show 9<10 by decide) p9 rfl rfl)),idx_eq fin,?_,⟨e.keep,e.data,e.out⟩⟩
  exact (set_ok (σ:=σ) (i:=6) (show Small b (index σ 6) from (σ.ix _).isLt)).trans read

theorem follow (L:Lines b pc (code up pc stop) prog) (atPc:σ.pc.val=pc+6)
    (large:Small b 7) (read:labelAt σ (.ptr 7)=i) :
    ∃t,Run C I prog ⟨σ,H⟩ (.step ⟨t,H⟩) 2 ∧ t.pc.val=pc ∧ index t 7=i ∧ Frame σ t := by
  let s:=set σ 7 (labelAt σ (.ptr 7))
  have cap:Small b (pc+10):=L.cap
  have p7:s.pc.val=pc+7:=setpc atPc (cap.down (by omega))
  have e:=Frame.move σ large (.inr rfl) (labelAt σ (.ptr 7))
  refine ⟨go s pc,.more (L.issue (i:=6) (op:=.mov (.reg 7) (.ptr 7)) (τ:=s)
    (show 6<10 by decide) atPc rfl rfl) (.one (L.issue (i:=7) (op:=.jump pc)
    (show 7<10 by decide) p7 rfl rfl)),idx_eq (cap.down (by omega)),?_,⟨e.keep,e.data,e.out⟩⟩
  exact (set_ok (σ:=σ) (i:=7) (show Small b (labelAt σ (.ptr 7)) from (σ.ix _).isLt)).trans read

theorem selected (L:Lines b pc (code up pc stop) prog) (row:Row σ base q right left)
    (ptr:index σ 7=base+1) (yes:Prop) [Decidable yes] :
    let t:=fork σ pc yes
    t.pc.val=pc+6 ∧ labelAt t (.ptr 7)=(if yes then right else left) ∧ Frame σ t := by
  have cap:Small b (pc+10):=L.cap
  have lo:=row.lo
  have room:=row.hi
  have s7:Small b 7:=room.down (by omega)
  unfold fork
  split
  · refine ⟨idx_eq (cap.down (by omega)),?_,⟨fun _ _ _ _=>rfl,rfl,rfl⟩⟩
    change labelAt σ (.ptr 7)=right
    rw [value,ptr,row.yes]
  have mf:Frame σ (set (go σ (pc+5)) 7 (index σ 7+1)):=by
    have f:=Frame.move (go σ (pc+5)) s7 (.inr rfl) (index σ 7+1)
    exact ⟨f.keep,f.data,f.out⟩
  refine ⟨setpc (idx_eq (cap.down (show pc+5≤pc+10 by omega))) (cap.down (by omega)),?_,mf⟩
  rw [value,set_ok (room.down (by omega)),ptr]
  have v:=(row.survives mf).no
  rw [ptr] at v
  exact v



theorem descend (L:Lines b pc (code up pc stop) prog) (atPc:σ.pc.val=pc)
    (eq:Desk sc u x lane sideBit up test H name mapping K m r w r₁ r₂ r₃ V M)
    (mi:i∈raw x lane sideBit)
    (aa:index σ 3=r₁) (bb:index σ 4=r₂) (cc:index σ 5=r₃)
    (row:Row σ base q right left) (ptr:index σ 7=base) (zero:index σ 2=0)
    (test0:right≠0) (cell:index σ q=name i) (lo:7<q) (hi:Small b q) :
    ∃τ Y t,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) t ∧ τ.pc.val=pc ∧
      index τ 7=(if test i then right else left) ∧
      Desk sc u x lane sideBit up test Y name mapping K m r w r₁ r₂ r₃ V M ∧
      Frame σ τ ∧ t≤274+2427*r+209*w := by
  obtain ⟨s,init,p,h6,h7,A⟩:=fetchRow (H:=H) (C:=C) (I:=I) L atPc row ptr zero
  rw [ite_eq_right test0] at p
  have h:labelAt s (.ptr 6)=name i:=by
    rw [value,h6,A.keep _ hi (by omega) (by omega),cell]
  obtain ⟨Y,cost,middle,d,fee⟩:=decideAt (C:=C) (I:=I) L p eq mi h
    ((A.keep _ (hi.down (by omega)) (by decide) (by decide)).trans aa)
    ((A.keep _ (hi.down (by omega)) (by decide) (by decide)).trans bb)
    ((A.keep _ (hi.down (by omega)) (by decide) (by decide)).trans cc)
  obtain ⟨p6,read,B⟩:=selected L (row.survives A) h7 (test i=true)
  obtain ⟨τ,last,pc',h7',D⟩:=follow (C:=C) (I:=I) (H:=Y) L p6
    (hi.down (by omega)) read
  exact ⟨τ,Y,_,(init.append middle).append last,pc',h7',d,(A.trans B).trans D,by omega⟩

#print axioms descend
end Clock.Cuts
end WordAudit


