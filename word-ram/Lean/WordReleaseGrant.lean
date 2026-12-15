import WordReleaseLaw
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Relay
open Salary.Roster.Journal (Shield Placed Settings moduleCode issue)
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

namespace Grant
open WordAudit.Schur (FoldData)
open WordAudit.Schur.FoldData (post hotKey)
open Tint.Entry (Wired view assign)
open Tint (Reads iteE number)
variable {s:Nat}

structure Pins (ρ:Env b) (N s j:Nat) (g:Birth F P):Prop extends Const ρ where
  len:atReg ρ .terms N
  root:atReg ρ .blocks g.root
  mate:atReg ρ .width j
  mark:atReg ρ .ti s
  bud:atReg ρ .tj g.bud

theorem Pins.inner (a:Pins ρ N s j g) (i:Nat):Pins (bind ρ .inner i) N s j g:=
  ⟨⟨a.one,a.neg,a.space⟩,a.len,a.root,a.mate,a.mark,a.bud⟩

def ownerE:=Double.read 0 (.reg .width)
def setParent:=Double.putAt 4 ownerE (.reg .blocks)
def setGate:=Double.putAt 19 ownerE (.reg .tj)
def seat:=Cmd.both setParent setGate

theorem install (a:Pins ρ N s j g) (d:FoldData g N j) (v:Live h N g.desk.s)
    (tr:tracks h 0 N (block g)) :
    ∃z o,Exec h ρ seat o 126 ∧ Frame h z 8 4 ∧ Frame z o 8 19 ∧
      Live o N (post g).s ∧ (Wired h g.desk.s → Wired o (post g).s):=by
  let z:=putKey h (hotKey g) g.root
  let o:=put z .gram 8 19 (hotKey g) g.bud
  have sm:=a.space.down (show 8≤66 by decide)
  have f:Frame h z 8 4:=Frame.id.put _ _
  have f':Frame z o 8 19:=Frame.id.put _ _
  have u:Eval h ρ ownerE (hotKey g) 20:=(Double.load a.toConst (by decide) (var_read a.mate) (d.read tr)).1
  have u':Eval z ρ ownerE (hotKey g) 20:=(Double.load a.toConst (by decide) (var_read a.mate)
    (d.read (across a.toConst tr f (by decide) (by decide)))).1
  have fresh:Small b (hotKey g):=by rw [hotKey,d.leader];exact v.room _ d.sender
  have ok:∀i,(post g).s.g.role i=.plus→Small b ((post g).s.g.block i+1):=by
    intro i hi
    by_cases eq:(post g).s.g.block i=g.desk.s.tipKey g.fork
    · rw [eq];exact fresh
    have off:¬(i=g.tip ∨ i=g.bud):=fun h=>eq (ite_eq_left h)
    have away:¬g.desk.s.activeKey g.fork (g.desk.s.g.block i):=by
      intro m
      apply eq
      change (if _ then _ else g.fork.fuse g.desk.s.g.block i)=_
      unfold Book.activeKey at m
      rw [ite_eq_right off,Cutout.fuse,ite_eq_left m]; rfl
    have plus:g.desk.s.g.role i=.plus:=by
      simp only [post,Desk.clip,Book.fold,ite_eq_right off,ite_eq_right away] at hi
      exact hi
    unfold Book.activeKey at away
    simp only [post,Desk.clip,Book.fold,ite_eq_right off,Cutout.fuse,ite_eq_right away]
    exact v.room _ plus
  have l:Live z N (post g).s:=by
    obtain ⟨table,save⟩:=v.toTable.write (k:=hotKey g) sm a.root.small
    refine ⟨table,?_,ok⟩
    intro i hi
    have rel:=WordOrbit.Parent.folded (c:=g.fork) (t:=g.tip) (d:=g.bud) v.valid i hi
    unfold WordOrbit.Parent.fold line WordOrbit.Parent.set at rel
    rw [d.stem] at rel
    change key z ((post g).s.g.block i+1)=_
    rw [save _ (ok _ hi),hotKey]
    simp only [Nat.add_right_cancel_iff]
    exact rel
  refine ⟨z,o,.both (.store (a.literal _ (by decide)) (a.literal _ (by decide)) u (var_read a.root))
    (.store (a.literal _ (by decide)) (a.literal _ (by decide)) u' (var_read a.bud)),f,f',
    maintained l sm f' (by decide),?_⟩
  intro w i hi
  have w':Wired z g.desk.s:=by
    intro i m
    unfold view
    rw [f.gr _ sm _ (a.space.down (by decide)) (.inr (by decide))];exact w _ m
  have r:=Tint.Entry.fold (c:=g.fork) (t:=g.tip) (d:=g.bud) w' i hi
  unfold view o
  rw [read_put _ _ _ sm (a.space.down (by decide)) (ok _ hi) _ _ _ a.bud.fit,hotKey]
  simp only [Nat.add_right_cancel_iff]
  simp only [true_and]
  exact r
#print axioms install
def paidE:=Expr.load .gram (lit 7) (.reg .ti) (inc .inner)
def selectE:=iteE (Tint.eq (.reg .inner) (.reg .tj)) ownerE (iteE paidE ownerE (readAt 0))
def cell:=Double.putAt 0 (.reg .inner) selectE
def renew:=Cmd.loop .inner (.reg .terms) cell

theorem pick (a:Pins ρ N s j g) (d:FoldData g N j) (si:atReg ρ .inner i) (mi:i<N)
    (head:get h .gram 8 0 j=hotKey g) (here:get h .gram 8 0 i=block g i)
    (read:get h .gram 7 s (dir i)=bit (g.mask i)):
    Reads h ρ selectE (number (post g) i):=by
  have one:Reads h ρ ownerE (hotKey g):=.raw
    (Double.load a.toConst (by decide) (var_read a.mate) head).1 (by decide)
  have old:Reads h ρ (readAt 0) (block g i):=by rw [←here];exact Tint.read8 a.toConst si (by decide)
  have pay:Reads h ρ paidE (bit (g.mask i)):=by
    rw [←read]
    exact .raw (.load (a.literal _ (by decide)) (var_read a.mark)
      (Ingest.Const.incAt a.toConst _ si (a.len.small.down mi))) (by decide)
  rw [d.row]
  apply (Reads.equal a.toConst (.reg si) (.reg a.bud) si.small a.bud.small).ite
  · intro eq; rw [ite_eq_left (.inl (_root_.of_decide_eq_true eq))]; exact one
  intro ne
  apply pay.ite
  · intro eq;rw [ite_eq_left (.inr eq)];exact one
  intro eq;rw [ite_eq_right (by have:=_root_.of_decide_eq_false ne;grind)];exact old

def Scanned (h y:Mem b) (N j:Nat) (g:Birth F P) (t:Nat):Prop:=
  Frame h y 8 0 ∧ get y .gram 8 0 j=hotKey g ∧
  (∀i<N,t≤i→get y .gram 8 0 i=block g i) ∧ tracks y 0 t (number (post g))

theorem paint (a:Pins ρ N s j g) (d:FoldData g N j) (tr:tracks h 0 N (block g))
    (paid:∀i<N,get h .gram 7 s (dir i)=bit (g.mask i)):
    ∃z q,Exec h ρ renew z q ∧ q≤4+150*N ∧ Frame h z 8 0 ∧ tracks z 0 N (number (post g)):=by
  have way (t:Nat) (ht:t≤N):
      ∃y q,Steps h ρ .inner cell t y q ∧ q≤1+150*t ∧ Scanned h y N j g t:=by
    induction t with
    | zero=>exact ⟨_,_,.start,by decide,.id,d.read tr,fun i m _=>tr i m,fun _ m=>by omega⟩
    | succ i ih=>
      obtain ⟨y,q,run,le,f,head,prior,now⟩:=ih (by omega)
      have c:=a.inner i
      have sm:=a.len.small.down (show i≤N by omega)
      have si:atReg (bind ρ .inner i) .inner i:=one_bound sm
      have pay:get y .gram 7 s (dir i)=bit (g.mask i):=
        (f.gr 7 (a.space.down (by decide)) s a.mark.small (.inl (by decide)) _).trans (paid _ ht)
      obtain ⟨r,val,cost⟩:=pick c d si ht head (prior i ht (Nat.le_refl _)) pay
      have cap:r≤127:=Nat.le_trans cost (by decide)
      have size:Fits b (number (post g) i):=by
        rw [d.row]
        split
        · rw [←head]; exact Subtype.property _
        rw [←tr _ ht]; exact Subtype.property _
      let z:=put y .gram 8 0 i (number (post g) i)
      have see (l:Nat) (ml:l<N):get z .gram 8 0 l=
          if l=i then (number (post g) i:Int) else get y .gram 8 0 l:=by
        unfold z
        rw [read_put _ _ _ (a.space.down (by decide)) small_zero (a.len.small.down (by omega)) _ _ _ size]
        simp
      refine ⟨z,_,.step run sm (.store (c.literal _ (by decide)) (c.literal _ (by decide))
        (var_read si) val),by change q+(17+1+1+r+1)+3≤_;omega,f.put _ _,?_,?_,?_⟩
      · rw [see j d.room]
        split
        next eq=>
          rw [d.row];split
          · rfl
          rw [←prior i ht (Nat.le_refl _),←eq,head]
        exact head
      · intro l ml high;rw [see l ml,ite_eq_right (by omega),prior _ ml (by omega)]
      intro l lt
      rw [see l (by omega)]
      split
      next eq=>rw [eq]
      exact now _ (by omega)
  obtain ⟨z,q,r,fee,f,_,_,done⟩:=way N (Nat.le_refl _)
  exact ⟨_,_,.loop (var_read a.len) r,by omega,f,done⟩
#print axioms paint

open WordOrbit.Address (axes)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open Tint.Marker (Keys Stored)
variable {loss:Option Nat}

structure Base (h:Mem b) (N:Nat) (y:Sheet F P):Prop where
  roster:Placed h y
  idx:Index h N y.book
  present:Present h N (axes y)
  hist:History h y.book N

theorem Base.keys (v:Base h N y):Keys h y.book.cs:=⟨v.roster.count,v.roster.keys⟩

theorem Base.shift (v:Base h N y) (m:Frame h out 8 t) (ne:3≠t) (sm:Small b 66)
    (sn:Small b N):Base out N y:=by
  have get2 (i:Nat) (mi:i<N):=m.gr 2 (sm.down (by decide)) _ (sn.down (Nat.le_of_lt mi)) (.inl (by decide))
  exact ⟨Wing.shifted sm m v.roster,v.idx.keep m (fun j u=>v.keys.small u) (sm.down (by decide)) (by decide),
    fun _ mi=>(m.gr 8 (sm.down (by decide)) 3 (sm.down (by decide)) (.inr ne) _).trans (v.present _ mi),
    ⟨fun _ mi=>(get2 _ mi _).trans (v.hist.left _ mi),
      fun _ mi=>(get2 _ mi _).trans (v.hist.right _ mi),v.hist.bound⟩⟩

structure Decorated (h:Mem b) (N:Nat) (y:Sheet F P):Prop extends Base h N y where
  live:Live h N y.line.desk.s
  rows:tracks h 0 N (number y.line.desk)
  marks:Stored h y.line

structure Guard (h out:Mem b):Prop where
  gr:∀p,Small b p→∀j,Small b j→(p≠8 ∨ j≠4 ∧ j≠19 ∧ j≠0 ∧ j≠18)→
    ∀i,get out .gram p j i=get h .gram p j i
  other:∀a,a≠.gram → out a=h a

theorem Guard.byFrame (m:Frame h out 8 t) (ok:t=4 ∨ t=19 ∨ t=0 ∨ t=18):Guard h out:=
  ⟨fun _ a _ b l=>m.gr _ a _ b (by omega),m.other⟩
theorem Guard.next (v:Guard h old) (m:Frame old out 8 t) (ok:t=4 ∨ t=19 ∨ t=0 ∨ t=18):Guard h out:=
  ⟨fun _ a _ b l i=>((byFrame m ok).gr _ a _ b l i).trans (v.gr _ a _ b l i),
    fun _ n=>(m.other _ n).trans (v.other _ n)⟩
theorem Guard.all (v:Guard h out) (sp:Small b p) (ne:p≠8) (i j:Nat):
    get out .gram p i j=get h .gram p i j:=by
  have sm:Small b (idx b i).val:=(idx b i).isLt
  have r:=v.gr p sp _ sm (.inl ne) j
  have eq:idx b (idx b i).val=idx b i:=Fin.ext (idx_eq sm)
  unfold get at r;rw [eq] at r;exact r

theorem indexLabels (cn:Const ρ) (a:atReg ρ .terms N) (base:Base h N y)
    (live:Live h N y.line.desk.s) (rows:tracks h 0 N (number y.line.desk))
    (space:∀i∈axes y,i<N) (rd:Ready sc u y):
    ∃o,Exec h ρ Tint.Marker.mark o (4+N*79+(32+(1+y.book.cs.length*409)+2)) ∧
      Decorated o N y ∧ Frame h o 8 18 ∧ (Wired h y.line.desk.s → Wired o y.line.desk.s):=by
  have hp:=rd.state.mounted.st.escrow
  obtain ⟨o,r,f,m⟩:=Tint.Marker.all cn a ⟨rows,base.idx,base.keys,fun _ l=>(hp.axes l).1,space⟩ rd
  have ss:=cn.space.down (show 8≤66 by decide)
  refine ⟨o,r,⟨base.shift f (by decide) cn.space a.small,maintained live ss f (by decide),
    fun _ mi=>(f.gr 8 ss 0 small_zero (by decide) _).trans (rows _ mi),m⟩,f,?_⟩
  intro w i mi
  unfold view
  rw [f.gr 8 ss 19 (cn.space.down (by decide)) (by decide)]
  exact w i mi

def grant:=Cmd.both seat (.both renew Tint.Marker.mark)

theorem activate (a:Pins ρ N (slot w loss) j g) (d:FoldData g N j)
    (base:Base h N y) (v:Live h N g.desk.s) (tr:tracks h 0 N (block g))
    (p:Patch w y.book loss (some g)) (desk:y.line.desk=post g)
    (space:∀i∈axes y,i<N) (rd:Ready sc u y):
    ∃z q,Exec h ρ grant z q ∧ q≤169+229*N+409*y.book.cs.length ∧
      Decorated z N y ∧ Guard h z ∧ (Wired h g.desk.s → Wired z y.line.desk.s):=by
  obtain ⟨u₀,o,run,f,f',live,gate⟩:=install a d v tr
  have b₀:=((base.shift f (by decide) a.space a.len.small).shift f' (by decide) a.space a.len.small)
  have tr':tracks o 0 N (block g):=fun _ m=>(f'.gr 8 (a.space.down (by decide)) 0 small_zero (by decide) _).trans
    ((f.gr 8 (a.space.down (by decide)) 0 small_zero (by decide) _).trans (tr _ m))
  have pay:∀i<N,get o .gram 7 (slot w loss) (dir i)=bit (g.mask i):=by
    intro i mi
    rw [b₀.idx.bits _ p.new i mi]
    exact congrArg (fun fn=>bit (fn i)) (p.born _ rfl).1
  obtain ⟨r,q,write,fee,fl,rows⟩:=paint a d tr' pay
  have b₁:=b₀.shift fl (by decide) a.space a.len.small
  have postLive:=maintained live (a.space.down (by decide)) fl (by decide)
  rw [←desk] at rows postLive
  obtain ⟨z,endRun,dec,fm,wired⟩:=indexLabels a.toConst a.len b₁ postLive rows space rd
  refine ⟨z,_,.both run (.both write endRun),by omega,dec,
    (((Guard.byFrame f (by decide)).next f' (by decide)).next fl (by decide)).next fm (by decide),?_⟩
  intro h
  apply wired
  rw [desk]
  intro i mi
  unfold view
  rw [fl.gr 8 (a.space.down (by decide)) 19 (a.space.down (by decide)) (by decide)]
  exact gate h i mi

#print axioms activate
end Grant
end Relay
end WordRAM.Native.Low32.Chrono
