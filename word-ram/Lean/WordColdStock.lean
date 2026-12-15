import WordColdRows
import WordHighRooted
import WordTurnAccount
import WordRollStrip
import WordColdPad
import WordFieldSeedLoop




namespace WordRAM.Native.Birth.Cold
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before Resident)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
open WordRelative WordRelative.Signed WordRelative.Source
open WordPairMachine WordForest25 ForestLine.Executable WordRadixTrace WordTags
open Alarm (Ground Label)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}


variable {C:Codec F f} {I:InputROM b f} {σ:State b f} {T:TensorBlocks.Table}
  {A:Sheet F P} {limit W base p N:Nat} {R:Nat→Nat} {Y:File b}


open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult.Track.Flow.Grow (digits)
open Centers (Intact)


open Centers (Control Archived Counters pointed clear cleanAt edit)
def header := Cmd.both (.store .gram (lit 13) .zero (.reg .labels)
  (.add (.reg .seen) (.reg .scale))) (.both (.store .gram (lit 13) .zero (lit 3) (.reg .seen))
  (.loop .old (.reg .outer) clear))

structure Keep (h g : Mem b) : Prop where
  rows : ∀j, Small b j→∀k,Small b k→ k=0 ∨ 4<k →
    get g .gram 13 j k=get h .gram 13 j k
  matrix : ∀p,Small b p→p≠13→∀j k,get g .gram p j k=get h .gram p j k

theorem printHeader (cfg:Control H (m+1+n) (m+1) N n n)
    (tab:TripleTable H V M (m+1+n) r w K)
    (empty:A.book.cs=[]) (pc:Small b p) {prog:List Code}
    (site:prog.getD p (.ordinary .abort)=.execute false header):
    ∃D j,Run C I prog (atPC σ H p) (.step (atPC σ D (p+1))) j ∧
      j≤110+42*N ∧ TripleTable D V M (m+1+n) r w K ∧ Control D (m+1+n) (m+1) N n n ∧
      Keep H.main D.main ∧ Archived D.main A (m+1) N ∧ get D.main .gram 13 0 1=m:=by
  let a:=pointed H.main 0 1 m
  let z:=pointed a 0 3 (m+1)
  have ct:Counters H.env (m+1) 0 n N:=⟨cfg.const,cfg.beginAt,cfg.dst,cfg.count,cfg.top⟩
  have sm:=ct.space
  have sm₀:=sm.down (show 0≤66 by decide)
  have sm₁:=sm.down (show 1≤66 by decide)
  have sm₃:=sm.down (show 3≤66 by decide)
  have sm₁₃:=sm.down (show 13≤66 by decide)
  have ev:Eval H.main H.env (.add (.reg .seen) (.reg .scale)) m 3:=by
    rw [show (m:Int)=((m+1:Nat):Int)+ -1 by omega]
    exact .add (var_read cfg.beginAt) (var_read cfg.const.neg) (cfg.beginAt.small.down (by omega))
  have ex₀:Exec H.main H.env (.store .gram (lit 13) .zero (.reg .labels)
    (.add (.reg .seen) (.reg .scale))) a 33:=
    .store (cfg.const.literal 13 (by decide)) zero_read (var_read cfg.const.one) ev
  have ex₁:Exec a H.env (.store .gram (lit 13) .zero (lit 3) (.reg .seen)) z 37:=
    .store (cfg.const.literal 13 (by decide)) zero_read (cfg.const.literal 3 (by decide))
      (var_read cfg.beginAt)
  have hz:get z .gram 13 0 3=(m+1:Nat):=by
    simp [z,get,pointed,put,idx_eq sm₀,idx_eq sm₃,idx_eq sm₁₃]
    exact decode (nat_fits cfg.beginAt.small)
  obtain ⟨g,q,e,bd,f,anch,cl⟩:=cleanAt z ct hz
  have fr:Centers.Frame a g:=(edit a 0 3 (m+1) (.inr ⟨rfl,rfl⟩)).trans f
  have run:=Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=H) (l:=false) (c:=header)
    pc site (.both ex₀ (.both ex₁ (.loop (var_read cfg.top) e)))
  refine ⟨_,_,.one run,by omega,⟨tab.br,tab.bw,tab.aux,?_,tab.norm,tab.size⟩,
    ⟨⟨⟨cfg.src,cfg.dst,cfg.blk,cfg.dig,cfg.count,cfg.top⟩,cfg.const⟩,cfg.beginAt⟩,
    ⟨?_,?_⟩,⟨anch,?_⟩,?_⟩
  · intro i hi
    change get g .digit 0 i 0=M i
    unfold get
    rw [fr.other .digit (by decide)]
    exact tab.main _ hi
  · intro j sj k sk h
    change get g .gram 13 j k=_
    rw [fr.rows _ sm₁₃ _ sj _ sk (by omega)]
    have ne:k≠1:=by omega
    simp [a,pointed,get,put,idx_eq sk,ne]
  · intro d sd ne j k
    change get g .gram d j k=_
    rw [fr.matrix _ sd ne]
    simp [a,pointed,get,put,idx_eq sd,ne]
  · intro d hd
    simp [empty]
    exact cl (d+1) hd
  change get g .gram 13 0 1=m
  rw [fr.rows _ sm₁₃ _ sm₀ _ sm₁ (by decide)]
  simp [a,get,pointed,put,idx_eq sm₀,idx_eq sm₁,idx_eq sm₁₃,decode (nat_fits (cfg.beginAt.small.down (Nat.le_succ m)))]
#print axioms printHeader
end WordRAM.Native.Birth.Cold







namespace WordRAM.Native.Birth.Cold
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before Resident)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
open WordRelative WordRelative.Signed WordRelative.Source
open WordPairMachine WordForest25 ForestLine.Executable WordRadixTrace WordTags
open Alarm (Ground Label)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}


variable {C:Codec F f} {I:InputROM b f} {σ:State b f} {T:TensorBlocks.Table}
  {A:Sheet F P} {limit W base p N:Nat} {R:Nat→Nat} {Y:File b}


open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult.Track.Flow.Grow (digits)
open Centers (Intact)


open Centers (Control Archived)
open Bias.Pay.Cycle (Rooted Fixed assignedAt)
open PortBill (physical)
open Reentry (ReadyFile)

def total (u:Input F P):=row u+1+span u
def Directory (h:Mem b) (u:Input F P) (A:Sheet F P):Prop:=
  Repack.Active.Directory h (fun i=>start u+i) (axes A) (row u)

theorem zeroResident (h:V i=fun _=>0) (t:M i=0) (le:i<m) :
    Resident sc (Ground u) V M (digits u) m i 0:=by
  have q:Tagged sc (List.range (grand u)) 0 (fun _=>0):=by
    rw [Tagged,ParityChain.code_zero _ _ (fun _ _ => rfl),ParityPriceRead.Enc,IntModule.zero_zsmul]
    change ((0:P)+0)+(0+0)=0
    grind
  refine Reentry.unroll ⟨le,?_,?_⟩ q (fun _ _=>by decide)
  · rw [t];exact (mainAxis sc).zero
  intro c
  rw [h]
  cases (desc (highWidth u) (grand u) c)<;>rfl

theorem rooted (en:Enabled T sc u A) (empty:A.book.cs=[])
    (dir:Directory H.main u A) (rows:Rows sc u A V M (total u))
    (pad:Padded (row u+1) (span u) V M)
    (arc:Archived H.main A (row u+1) (physical u.n+1)):
    Rooted T sc u A V M (total u) H:=by
  have ok (i:Nat) (hi:i∈axes A):i<span u:=by have:=dir.bound _ hi;unfold row at this;omega
  have bk:Centers.Bank sc u A V M (digits u) (total u) (row u+1):=by
    refine ⟨zeroResident rows.empty rows.main (by unfold total;omega),?_⟩
    intro i hi
    have q:=ok _ hi
    obtain ⟨m₁,m₂⟩:=pad (row u+1+i) (by omega)
    rw [Centers.axisPrice,empty]
    exact ⟨zeroResident m₂ m₁ (by unfold total;omega),by omega⟩
  refine Rooted.seed en (buf:=fun _ _=>0)
    ⟨fun k hk=>by simp [empty] at hk⟩ (Nat.succ_pos (row u)) ?_ arc
  refine ⟨⟨bk,?_,?_⟩,?_,?_⟩
  · intro i hi _
    rw [assignedAt (dir.row _ hi)]
    exact rows.priced _ hi
  · intro i hi _ k hk; simp [empty] at hk
  · intro i hi _
    rw [assignedAt (dir.row _ hi)]
    exact dir.row _ hi
  intro i hi _ h
  simp [empty] at h
#print axioms rooted
end WordRAM.Native.Birth.Cold








namespace WordRAM.Native.Birth.Cold
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before Resident)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
open WordRelative WordRelative.Signed WordRelative.Source
open WordPairMachine WordForest25 ForestLine.Executable WordRadixTrace WordTags
open Alarm (Ground Label)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}


variable {C:Codec F f} {I:InputROM b f} {σ:State b f} {T:TensorBlocks.Table}
  {A:Sheet F P} {limit W base p N:Nat} {R:Nat→Nat} {Y:File b}


open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult.Track.Flow.Grow (digits)
open Centers (Intact)


open Centers (Control Archived)
open Bias.Pay.Cycle (Rooted Fixed assignedAt)
open PortBill (physical)
open Reentry (ReadyFile)

open Bias.Account.Seeds (Tag)
theorem offer (ok:Good T sc u (boot T sc u))
    (dir:Directory H.main u (seed ok).x) (orig:get H.main .gram 13 0 1=row u)
    (rows:Rows sc u (seed ok).x V M m)
    (tag:Tag H (seed ok).x (physical u.n)):
    Bias.Account.Seeds.Feed H sc u (seed ok).x V M (digits u) m:=by
  refine ⟨tag,?_⟩
  intro t
  have hi: t.val∈axes (seed ok).x:=(seed ok).ok.state.mounted.st.armed.ready.live.live t.property
  obtain ⟨f,p,v,g⟩:=rows.tiny _ hi
  have li:=(rows.priced _ hi).live
  have hk:=rows.focus.live
  refine ⟨_,_,dir.row _ hi,orig,Bias.fromPair li (show 0<m by omega) (α:=f) ?_ ?_ g rows.focus⟩
  · rw [rows.main,Int.add_zero]
    exact p
  intro c
  rw [v,rows.empty]
  simp

def incr : List Code:=[.compute false .outer (.add (.reg .outer) (.reg .labels))]
def build (pc:Nat) := saveOrigin++launchPad++incr++Centers.Pad.loopAt false (pc+42)++[.execute false header]

def overhead (u:Input F P) :=
  cashAt (highRows u) (highWidth u) (row u)+22+
  Centers.Batch (span u) (row u+1) (highRows u) (highWidth u)+
  110+42*(physical u.n+1)

theorem sizeBuild (pc:Nat):(build pc).length=68:=by
  simp only [build,List.length_append,Centers.Pad.length]
  rfl

#print axioms offer
end WordRAM.Native.Birth.Cold







namespace WordRAM.Native.Birth.Cold
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before Resident)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
open WordRelative WordRelative.Signed WordRelative.Source
open WordPairMachine WordForest25 ForestLine.Executable WordRadixTrace WordTags
open Alarm (Ground Label)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}


variable {C:Codec F f} {I:InputROM b f} {σ:State b f} {T:TensorBlocks.Table}
  {A:Sheet F P} {limit W base p N:Nat} {R:Nat→Nat} {Y:File b}


open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult.Track.Flow.Grow (digits)
open Centers (Intact)


open Centers (Control Archived)
open Bias.Pay.Cycle (Rooted Fixed assignedAt)
open PortBill (physical)
open Reentry (ReadyFile)

theorem buildAt (ok:Good T sc u (boot T sc u)) (en:Enabled T sc u (seed ok).x)
    (orig:First ok L limit H) (dir:Directory H.main u (seed ok).x)
    (input:weightsOK u sc L) (le:limit≤K) {B:Nat} (caps:∀j,(Launch.ext u L j).natAbs≤B)
    (bound:2*B≤K) (safe:Linear.RoomFor b 6 1 K (highWidth u) 1 1)
    (low:Linear.RoomFor b 3 1 K (highWidth u) 1 1)
    (sm:Small b (total u)) (num:labelAt σ (.reg 19)=physical u.n)
    (wide:Small b 66) (top:Small b (physical u.n+1))
    (front tail:List Code) (pc:Small b (front.length+67)):
    ∃D z V M,Run C I (front++build front.length++tail) (atPC σ H front.length)
       (.step (atPC σ D (front.length+68))) z ∧ z≤overhead u ∧
       TripleTable D V M (total u) (highRows u) (highWidth u) K ∧
       ReadyFile D (total u) ∧ Keep H.main D.main ∧
       Rows sc u (seed ok).x V M (total u) ∧ Rooted T sc u (seed ok).x V M (total u) D ∧
       Directory D.main u (seed ok).x ∧ get D.main .gram 13 0 1=row u:=by
  let p:=front++saveOrigin
  let q:=p++launchPad
  let t:=q++incr
  let loop:=Centers.Pad.loopAt false (front.length+42)
  let y:=t++loop
  let back:List Code:=[.execute false header]
  have pl:p.length=front.length+34:=by rw [List.length_append];rfl
  have ql:q.length=front.length+41:=by rw [List.length_append,pl];rfl
  have tl:t.length=front.length+42:=by rw [List.length_append,ql];rfl
  have yl:y.length=front.length+67:=by rw [List.length_append,tl,Centers.Pad.length]
  have empty:(seed ok).x.book.cs=[]:=rfl
  obtain ⟨D,z,V,M,r₀,c₀,tb,pt,gr,prices⟩:=raw (C:=C) (I:=I) (σ:=σ)
    ok orig input le caps bound safe (sm.down (Nat.le_add_right _ _)) front
    (launchPad++incr++loop++back++tail) (pc.down (by omega))
  obtain ⟨E,r₁,tb₁,ct,eq⟩:=setUp (C:=C) (I:=I)
    p (incr++loop++back++tail) (pc.down (by omega)) tb pt wide num (top.down (by omega))
  have up:Eval E.main E.env (.add (.reg .outer) (.reg .labels)) (physical u.n+1:Nat) 3:=by
    rw [Nat.cast_add,Nat.cast_one]
    exact .add (var_read ct.top) (var_read ct.const.one) (by simpa using nat_fits top)
  have r₂:=WordBootWeightAbs.compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.outer)
    (pc.down (show q.length+0≤front.length+67 by omega))
    (WordBootCell.embedded q incr (loop++back++tail) 0 (by change 0<1;decide)) up (nat_fits top)
  let F₀:=WordBootGate.save E .outer (physical u.n+1:Nat)
  have cf: Control F₀ (row u+1) (row u+1) (physical u.n+1) 0 (span u):=
    ⟨⟨⟨ct.src,ct.dst,ct.blk,ct.dig,ct.count,WordBootGate.ownEnv E .outer (nat_fits top)⟩,
      ⟨ct.const.one,ct.const.neg,wide⟩⟩,ct.beginAt⟩
  have tf:TripleTable F₀ V M (row u+1) (highRows u) (highWidth u) K:=
    ⟨tb₁.br,tb₁.bw,tb₁.aux,tb₁.main,tb₁.norm,tb₁.size⟩
  obtain ⟨G,d,V',M',r₃,c₃,tb₃,g,ff,old,zero⟩:=pad (C:=C) (I:=I) (σ:=σ)
    t (back++tail) (pc.down (by omega)) low sm tf cf (Nat.succ_pos _) prices.main prices.empty
  obtain ⟨U,e,r₄,c₄,tb₄,cc,kept,arc,here⟩:=printHeader (C:=C) (I:=I) (σ:=σ)
    g tb₃ empty (pc.down (show y.length+0≤front.length+67 by omega))
    (WordBootCell.embedded y back tail 0 (by change 0<1;decide))
  have ge:G.main .gram=H.main .gram:=ff.trans ((congrFun eq .gram).trans gr)
  have frame:Keep H.main U.main:=by
    refine ⟨fun j sj k sk h=>?_,fun d sd h j k=>?_⟩
    · rw [kept.rows j sj k sk h]
      unfold get;rw [ge]
    rw [kept.matrix d sd h j k];unfold get;rw [ge]
  have placed:Directory U.main u (seed ok).x:=
    ⟨dir.zero,dir.addr,fun i hi=>(frame.rows _ (dir.addr _ hi) _ (wide.down (by decide))
      (.inl rfl)).trans (dir.row i hi),dir.bound⟩
  have hp:=prices.keep old (Nat.le_add_right _ (span u))
  rw [pl] at r₁
  rw [ql] at r₂
  rw [tl] at r₃
  rw [yl] at r₄
  simp only [y,t,q,p,build,loop,back,List.append_assoc] at r₀ r₁ r₂ r₃ r₄ ⊢
  exact ⟨_,_,_,_,r₀.append (r₁.append (.more r₂ (r₃.append r₄))),by unfold overhead;omega,
    tb₄,⟨cc.dst,cc.blk,cc.dig,cc.const⟩,frame,hp,rooted en empty placed hp zero arc,placed,here⟩
#print axioms buildAt
end WordRAM.Native.Birth.Cold
