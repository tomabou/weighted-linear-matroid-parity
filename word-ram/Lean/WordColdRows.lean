import WordBasisFirst
import WordHighRooted
import WordTurnAccount
import WordRollStrip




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


def primary (J:Job F P) (L:Nat→Int):=Launch.ext J.u L (up J)-Launch.ext J.u L J.d.line
def aux (J:Job F P) (l:Nat):= - Low32.Seed.bid J l
def legs (J:Job F P) (s:Nat):Terms Nat:=
  let n:=grand J.u
  [(s+up J,1),(s+J.d.line,-1),(n-J.d.line,-1),(n-J.d.line,-1),
   (n-up J,1),(n-down J,1)]

def data : List (Expr×Expr) :=
  [(high (shared 1),.reg .labels),(high (shared 0),.reg .scale),
   (low (shared 0),.reg .scale),(low (shared 0),.reg .scale),
   (low (shared 1),.reg .labels),(low (shared 2),.reg .labels)]

theorem model {B:Nat} (caps:∀j,(Launch.ext J.u L j).natAbs≤B) (bound:2*B≤K)
    (supply:Supports M V (grand J.u) s m w (Launch.ext J.u L)):
    Linear.Rule V M m K 1 (legs J s) 1 1 (primary J L) (decodeAt (grand J.u) w (aux J)):=by
  have c:J.d.line<grand J.u:=by have:=J.offer.line;unfold grand;omega
  have f:up J<grand J.u:=by have:=J.offer.row;unfold up grand;omega
  have g:down J<grand J.u:=by have:=J.offer.col;unfold down grand;omega
  have room:=supply.room
  refine ⟨?_,?_,?_,?_,?_,by decide,by decide⟩
  · simp only [legs,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    have := supply.cover
    repeat' first | omega | constructor
  · simp only [legs,WordGram.row,supply.low _ c,supply.low _ f,supply.low _ g,
      supply.scalar _ c,supply.scalar _ f,primary]
    ring
  · intro z
    simp only [legs,combination,supply.one _ c,supply.one _ f,supply.one _ g,supply.empty _ f,
      supply.empty _ c,decodeAt]
    cases desc w (grand J.u) z <;> simp only [Option.map_some,Option.map_none,Option.getD_none,
      Option.getD_some,aux,Low32.Seed.bid] <;> ring
  · have a:=caps (up J)
    have b:=caps J.d.line
    unfold primary
    omega
  intro z
  unfold decodeAt
  cases desc w (grand J.u) z with
  | none=>exact Nat.zero_le _
  | some l=>
    change (aux J l).natAbs≤16
    unfold aux Low32.Seed.bid unit
    repeat' first | split | omega

theorem compile (panel:Metadata J H.main) (c:Low32.Const H.env)
    (nAt:atReg H.env .terms (grand J.u)) (sAt:atReg H.env .outer s)
    (room:Small b (s+grand J.u)):Feed H data (legs J s):=by
  have stable (D : File b) (p : Same H D) : Low32.Write.Stable H.main D.main := by
    refine ⟨?_,p.data⟩
    intro k _ _ i j;unfold get;rw [p.tape]
  have g (k : Nat) (hk : k≤33) {z : Int} (h : get H.main .gram 6 0 k=z) :
      Source H (shared k) z (16+2*k) :=
    fun D p=>shared_read (p.const c) (stable D p) hk h
  have ln := g 0 (by decide) panel.line
  have upper := g 1 (by decide) panel.top
  have lower := g 2 (by decide) panel.mate
  have minus : Source H (.reg .scale) (-1) 1 := fun _ p=>var_read (p.const c).neg
  have bump : Source H (.reg .outer) s 1 :=
    fun _ p=>var_read ((p.env .outer (by decide) (by decide)).trans sAt)
  have num : Source H (.reg .terms) (grand J.u) 1 :=
    fun _ p=>var_read ((p.env .terms (by decide) (by decide)).trans nAt)
  have highRead {j k : Nat} {e : Expr} (h : Source H e j k) (lt : j<grand J.u) (fee : k≤24) :
      Exact H (high e) (s+j : Nat) := by
    rw [Int.natCast_add]
    exact (bump.add h (by rw [←Int.natCast_add];exact nat_fits (room.down (by omega)))).get (by omega)
  have lowRead {j k : Nat} {e : Expr} (h : Source H e j k) (lt : j<grand J.u) (fee : k≤24) :
      Exact H (low e) (grand J.u-j : Nat) := by
    rw [show ((grand J.u-j : Nat):Int)=(grand J.u:Int)+ -1*(j:Int) by omega]
    exact (num.add (minus.mul h (room.down (by omega))) (room.down (by omega))).get (by omega)

  have valid:J.d.line<grand J.u:=by have:=J.offer.line;unfold grand;omega
  have top:up J<grand J.u:=by have:=J.offer.row;unfold up grand;omega
  have bot:down J<grand J.u:=by have:=J.offer.col;unfold down grand;omega
  have one:Exact H (.reg .labels) 1:=fun _ p=>⟨_,var_read (p.const c).one,by decide⟩
  have neg:=minus.get (by decide)
  exact .cons (highRead upper top (by decide)) one
    (.cons (highRead ln valid (by decide)) neg
    (.cons (lowRead ln valid (by decide)) neg
    (.cons (lowRead ln valid (by decide)) neg
    (.cons (lowRead upper top (by decide)) one
    (.cons (lowRead lower bot (by decide)) one .nil)))))

theorem focused {prog:PortChart.Cmd} (beg:PortWeighted.Started T prog J x)
    (input:weightsOK J.u J.sc L) (p:m<n)
    (mm:M m=primary J L) (vv:V m=decodeAt (grand J.u) w (aux J)):
    Bias.Focused J.sc J.u (initialSheet T J.sc J.u x) V M (desc w (grand J.u)) n m:=by
  refine ⟨p,aux J,?_,vv,?_⟩
  · have y:Piece J.sc (Ground J.u) (PortLaunch.stamp J)
        (Launch.ext J.u L J.d.line-Launch.launch J.u L) (Low32.Seed.bid J):=
      ⟨bid_tag J,stamped input⟩
    change Piece _ _ (-PortLaunch.signedTime J.u J.sc x) _ _
    rw [PortLaunch.exactTime beg.fresh.signed,mm,primary,
      show Launch.ext J.u L (up J)=Launch.launch J.u L by rw [Launch.ext,ite_eq_right (by unfold up;omega)],
      show Launch.launch J.u L-Launch.ext J.u L J.d.line=
        -(Launch.ext J.u L J.d.line-Launch.launch J.u L) by omega]
    exact y.neg
  intro l
  have h:=center (initialSheet T J.sc J.u x).line.desk.shelf.B l
  unfold aux Low32.Seed.bid unit
  repeat' first | split | omega

#print axioms focused
#print axioms compile
#print axioms model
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


open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)

def issue:=Dynamic.text data 1 1
def select : List Code:=[.compute false .labels (.add (.reg .hit) (.reg .scale))]
def saveOrigin:=issue++select++Repack.Strip.code

theorem issueLength:issue.length=31:=rfl
theorem originLength:saveOrigin.length=34:=rfl

structure Point (D:File b) (m n s:Nat):Prop where
  count:atReg D.env .labels (m+1:Nat)
  one:atReg D.env .scale 1
  old:atReg D.env .old (n+1:Nat)
  shift:atReg D.env .outer s
  hold:atReg D.env .hit m
  bl:atReg D.env .blk 0
  dg:atReg D.env .dig 0

def cashAt (r w m:Nat):=2101+Dynamic.fee r w m 6+5+Repack.Strip.fee r w (m+1)

theorem advance (front tail:List Code) (pc:Small b (front.length+33)) {B:Nat}
    (tab:TripleTable H V M m r w K) (p:Metadata J H.main)
    (caps:∀j,(Launch.ext J.u L j).natAbs≤B) (bound:2*B≤K)
    (supply:Supports M V (grand J.u) s m w (Launch.ext J.u L))
    (ok:Live H (grand J.u) s (span J.u)) (len:m=s+grand J.u+span J.u)
    (safe:Linear.RoomFor b 6 1 K w 1 1) (sm:Small b (m+1)):
    ∃D z,Run C I (front++saveOrigin++tail) (atPC σ H front.length)
       (.step (atPC σ D (front.length+34))) z ∧ z≤cashAt r w m ∧
       TripleTable D (Repack.Strip.blank (putAt V m (decodeAt (grand J.u) w (aux J))))
         (Repack.Strip.blank (putAt M m (primary J L))) (m+1) r w K ∧
       Point D m (span J.u) s ∧ D.main .gram=H.main .gram:=by
  have raw:=model caps bound supply
  have pre:=compile p ok.fixed ok.num ok.shift (ok.next.small.down (Nat.le_add_right _ _))
  have dst:atReg H.env .hit m:=len.symm ▸ ok.next
  obtain ⟨D,z,e,l,bk,fr,sg,frm⟩:=Dynamic.update (C:=C) (I:=I) (σ:=σ)
    front (select++Repack.Strip.code++tail) (es:=data)
    (pc.down (by change front.length+4*6+6≤_;omega))
    tab raw safe dst ok.blk ok.dig ok.fixed (show (legs J s).length≤7 by change 6≤7;decide) pre
  have ht:atReg D.env .hit m:=(frm .hit (by decide) (by decide) (by decide) (by decide) (by decide)).trans dst
  have inc:Eval D.main D.env (.add (.reg .hit) (.reg .scale)) (m+1:Nat) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read ht) (var_read sg) (nat_fits sm)
  let E:=save D .labels (m+1:Nat)
  have p₁:(front++issue).length=front.length+31:=by rw [List.length_append,issueLength]
  have p₂:(front++issue++select).length=front.length+32:=by rw [List.length_append,p₁];rfl
  have ed:=compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.labels)
    (pc.down (show (front++issue).length+0≤front.length+33 by omega))
    (WordBootCell.embedded (front++issue) select (Repack.Strip.code++tail) 0 (by decide)) inc inc.fits
  have tabE:TripleTable E _ _ (m+1) r w K:=
    (show TripleTable E (putAt V m (decodeAt (grand J.u) w (aux J))) (putAt M m (primary J L))
      (m+1) r w K from ⟨bk.br,bk.bw,bk.aux,bk.main,bk.norm,bk.size⟩)
  have count:atReg E.env .labels (m+1:Nat):=ownEnv D .labels inc.fits
  obtain ⟨Y,run,tb,v,keep⟩:=Repack.Strip.two (C:=C) (I:=I) (σ:=σ)
    (front++issue++select) tail (pc.down (by omega)) tabE count
  have pt:Point Y m (span J.u) s:=by
    constructor <;>rw [v]
    · exact count
    · exact sg
    · exact (frm .old (by decide) (by decide) (by decide) (by decide) (by decide)).trans ok.ix
    · exact (frm .outer (by decide) (by decide) (by decide) (by decide) (by decide)).trans ok.shift
    · exact ht
    · exact (frm .blk (by decide) (by decide) (by decide) (by decide) (by decide)).trans ok.blk
    · exact (frm .dig (by decide) (by decide) (by decide) (by decide) (by decide)).trans ok.dig
  rw [p₁] at ed
  rw [p₂] at run
  simp only [Nat.add_zero,saveOrigin,issue,List.append_assoc] at e ed run ⊢
  rw [show (Dynamic.text data 1 1).length=31 by rfl] at e
  refine ⟨Y,_,e.append (.more ed run),?_,tb,pt,keep.keep.trans fr⟩
  change z≤2101+Dynamic.fee r w m 6 at l
  unfold cashAt;omega
#print axioms advance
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

def start (u:Input F P):=shift (grand u)+grand u
def row (u:Input F P):=start u+span u

structure Rows (sc:Scalars P) (u:Input F P) (a:Sheet F P) (V:Store) (M:Nat→Int) (m:Nat) : Prop where
  main:M 0=0
  empty:V 0=fun _=>0
  focus:Bias.Focused sc u a V M (digits u) m (row u)
  priced:∀i∈axes a,Label sc (Ground u) V M (digits u) m (start u+i) (a.book.p i)
  tiny:∀i∈axes a,∃β,Piece sc (Ground u) (a.book.p i) (M (start u+i)) β ∧
    V (start u+i)=fill (digits u) β ∧ ∀l,-13≤β l ∧ β l≤13

theorem Rows.keep {V':Store} {M':Nat→Int} (a:Rows sc u A V M m)
    (e:Intact V M m V' M') (le:m≤n):Rows sc u A V' M' n:=by
  have l:=a.focus.live
  obtain ⟨e₀,p₀⟩:=e 0 (by omega)
  refine ⟨p₀.trans a.main,e₀.trans a.empty,⟨l.trans_le le,?_⟩,fun i h=>e.label le (a.priced i h),?_⟩
  · obtain ⟨f,q,z,g⟩:=a.focus.value
    rw [(e _ l).2,(e _ l).1]
    exact ⟨f,q,z,g⟩
  intro i h
  have t:=(a.priced i h).live
  rw [(e _ t).2,(e _ t).1]
  exact a.tiny _ h

theorem raw (ok:Good T sc u (boot T sc u)) (orig:First ok L limit H)
    (input:weightsOK u sc L) (le:limit≤K) {B:Nat}
    (caps:∀j,(Launch.ext u L j).natAbs≤B) (bound:2*B≤K)
    (safe:Linear.RoomFor b 6 1 K (highWidth u) 1 1) (sm:Small b (row u+1))
    (front tail:List Code) (pc:Small b (front.length+33)):
    ∃D z V M,Run C I (front++saveOrigin++tail) (atPC σ H front.length)
       (.step (atPC σ D (front.length+34))) z ∧ z≤cashAt (highRows u) (highWidth u) (row u) ∧
       TripleTable D V M (row u+1) (highRows u) (highWidth u) K ∧
       Point D (row u) (span u) (shift (grand u)) ∧ D.main .gram=H.main .gram ∧
       Rows sc u (seed ok).x V M (row u+1):=by
  obtain ⟨_,⟨J,y,prog,scJ,uJ,eqJ,beg,md⟩,J',y',prog',M,V,_,uJ',_,_,h,prices⟩:=orig
  have sup:=h.supply
  have tb:=h.table
  have rd:=h.ready
  rw [uJ',←uJ] at sup rd tb
  have t:TripleTable H V M _ _ _ K:=
    (show TripleTable H V M (shift (grand J.u)+grand J.u+span J.u) (highRows J.u) (highWidth J.u) K from
      ⟨tb.br,tb.bw,tb.aux,tb.main,tb.norm,fun i=>(tb.size i).trans le⟩)
  have capsJ:∀j,(Launch.ext J.u L j).natAbs≤B:=by rw [uJ];exact caps
  have sJ:Small b (shift (grand J.u)+grand J.u+span J.u+1):=by rw [uJ];exact sm
  obtain ⟨D,z,run,cost,tb',pt,gr⟩:=advance (C:=C) (I:=I) (σ:=σ)
    front tail pc t md capsJ bound sup rd rfl (by rw [uJ];exact safe) sJ
  have term:weightsOK J.u J.sc L:=by rw [uJ,scJ];exact input
  have rpos:0<row u:=by unfold row start shift;omega
  let NewV:=Repack.Strip.blank (putAt V (row u) (decodeAt (grand u) (highWidth u) (aux J)))
  let NewM:=Repack.Strip.blank (putAt M (row u) (primary J L))
  have focal:=focused (w:=highWidth u) (M:=NewM) (V:=NewV) beg term (Nat.lt_succ_self (row u))
    (by simp [NewM,Repack.Strip.blank,putAt,Nat.ne_of_gt rpos])
    (by rw [uJ];simp [NewV,Repack.Strip.blank,putAt,Nat.ne_of_gt rpos])
  rw [eqJ,uJ,scJ] at focal
  unfold highWidth highRows at tb' cost
  rw [uJ] at tb' pt cost
  refine ⟨D,z,NewV,NewM,run,cost,tb',pt,gr,rfl,rfl,focal,?_,?_⟩
  · intro i hi
    obtain ⟨tag,s⟩:=prices i hi
    have pos:0<start u+i:=by unfold start shift;omega
    have lt:start u+i<row u:=s.live
    have p:M (start u+i)=NewM (start u+i):=by
      simp only [NewM,Repack.Strip.blank,ite_eq_right (Nat.ne_of_gt pos),before _ _ lt]
    have d:V (start u+i)=NewV (start u+i):=by
      simp only [NewV,Repack.Strip.blank,ite_eq_right (Nat.ne_of_gt pos),before _ _ lt]
    refine ⟨⟨by omega,?_,result J' i,tag,fun l=>?_,?_⟩,pos⟩
    · rw [←p];exact s.main
    · have:=resultSmall J' i l;omega
    rw [←d];exact funext s.dig
  intro i hi
  obtain ⟨tag,s⟩:=prices i hi
  have pos:0<start u+i:=by unfold start shift;omega
  have lt:start u+i<row u:=s.live
  refine ⟨result J' i,⟨tag,?_⟩,?_,?_⟩
  · simp only [NewM,Repack.Strip.blank,ite_eq_right (Nat.ne_of_gt pos),before _ _ lt]
    exact s.main
  · simp only [NewV,Repack.Strip.blank,ite_eq_right (Nat.ne_of_gt pos),before _ _ lt]
    exact funext s.dig
  intro l;have:=resultSmall J' i l;omega

#print axioms raw
end WordRAM.Native.Birth.Cold
