import WordGiftForge
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (Weak Light)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

open Pane (address key order)

theorem nested (s : Sheet F P) (i j r : Nat) (a : arc s.line i j=.fuse)
    (st : s.line.desk.s.before (cell s.line i j)=some r) :
    (∀y,live (s.line.joining i j) y ↔ live s.line y ∨ y=row s.line r ∨ y=col s.line r) ∧
    (∀y, y∈(s.line.joining i j).desk.shelf.rows ↔ y∈s.line.desk.shelf.rows ∨ y=row s.line r) ∧
    (∀y, (s.line.joining i j).desk.s.g.block y =
      if (y=row s.line r ∨ y=col s.line r) ∨ s.line.desk.s.g.block y∈keys (event s.line i j r)
      then aim s i j else s.line.desk.s.g.block y):=by
  obtain ⟨u,v⟩:=shapes a st
  refine ⟨?_,?_,?_⟩
  · intro y
    simp only [live,Shelf.axes]
    rw [u,v]
    simp only [List.mem_append,List.mem_cons,Shelf.cols,Shelf.rows]
    grind
  · intro y
    rw [u]
    simp only [Shelf.rows,List.mem_append,List.mem_cons]
    grind
  intro y
  rw [hosted a]
  let b:=s.line.desk
  let f:=cell s.line i j
  have eq : (y=row s.line r ∨ y=col s.line r) ↔
      y=b.vacant ∨ y=b.vacant+1:=by
    by_cases m:r∈b.shelf.rows
    · simp [row,col,b] at m ⊢;simp [m]
    simp only [row,col,ite_eq_right (show r∉s.line.desk.shelf.rows from m)]
    exact or_comm
  change (if y=b.vacant ∨ y=b.vacant+1 then aim s i j else
      (if b.s.g.block y∈keys (event s.line i j r) then aim s i j else b.s.g.block y))=_
  split
  next h=>exact (ite_eq_left (Or.inl (eq.mpr h))).symm
  next h=>simp only [ite_or,ite_eq_right (mt eq.mp h)];rfl

structure Engraving (X Z : Tape F) (s : Sheet F P) (i j r D N top : Nat) (name : Nat→Nat) : Prop where
  old : ∀y,live s.line y→
    let u:=address D N (name y)
    Z.ix u=(if Chrono.touched (event s.line i j r) y then aim s i j else X.ix u) ∧
    Z.ix (u+1)=X.ix (u+1) ∧ Z.ix (u+2)=X.ix (u+2) ∧ Z.ix (Pane.key D N y)=X.ix (Pane.key D N y)
  free : ∀z<N,z≠top→z≠top+1→¬Pane.live s.line name z→
    Z.ix (address D N z+2)=X.ix (address D N z+2)
  init : ∀z<2,
    let u:=address D N (top+z)
    Z.ix u=aim s i j ∧ Z.ix (u+1)=z ∧ Z.ix (u+2)=top+z
  rowKey : Z.ix (Pane.key D N (row s.line r))=address D N top
  colKey : Z.ix (Pane.key D N (col s.line r))=address D N (top+1)
  orderAt : ∀l y,(s.line.joining i j).desk.shelf.axes[l]?=some y→
    Z.ix (Pane.order D N l)=if y=row s.line r then address D N top
      else if y=col s.line r then address D N (top+1) else X.ix (Pane.key D N y)

theorem sheets (ch : Charge s i j r name top N D₁ E₅) (a : arc s.line i j=.fuse)
    (dir : Directory b n D N X s.line name) (patch : Engraving X Z s i j r D N top name) :
    Directory b n D N Z (s.line.joining i j) (next s i j name top):=by
  let u:=row s.line r
  let v:=col s.line r
  obtain ⟨ax,rows,block⟩:=nested s i j r a ch.stem
  have f : ¬live s.line u ∧ ¬live s.line v ∧ u≠v:=by
    have e:=s.line.desk.fresh (cell s.line i j)
    have l:=e.1
    have m:=e.2.1
    change s.line.desk.vacant∉s.line.desk.shelf.axes at l
    change s.line.desk.vacant+1∉s.line.desk.shelf.axes at m
    by_cases d:r∈s.line.desk.shelf.rows <;> simp [u,v,row,col,d,live,l,m]
  have nu:live (s.line.joining i j) u:=(ax _).mpr (.inr (.inl rfl))
  have nv:live (s.line.joining i j) v:=(ax _).mpr (.inr (.inr rfl))
  have lo:=dir.lo
  have hi:=dir.hi
  have st:=ch.space
  have fit (d:Nat) (l:d<N): address D N d+2≤n:=by unfold address;omega
  have neu (d:Nat) (l:d<N):27≤address D N d:=by unfold address;omega
  refine ⟨lo,hi,dir.cap,?_,?_,?_,?_⟩
  · intro y my
    rcases (ax y).mp my with m|rfl|rfl
    · rw [ch.agree.keep _ m my]
      have hn:=dir.hdr y m
      have e:=patch.old _ m
      have q:y≠u:=fun x=>f.1 (x ▸ m)
      have p:y≠v:=fun x=>f.2.1 (x ▸ m)
      refine ⟨hn.base,hn.endAt,hn.cap,?_,?_,e.2.2.1.trans (hn.label.trans (ch.agree.keep _ m my).symm),by rw [ch.agree.keep _ m my]; exact hn.limit⟩
      · rw [e.1,hn.block,block]
        have mm:y∈(event s.line i j r).desk.shelf.axes:=m
        simp only [Chrono.touched,mm,true_and,decide_eq_true_eq,ite_or,ite_eq_right (show ¬(y=row s.line r ∨ y=col s.line r) from not_or_intro q p)]
        rfl
      rw [e.2.1,hn.row,rows,or_iff_left q]
    · rw [ch.names.1]
      have row₀:=patch.init 0 (by decide)
      exact ⟨neu _ (by omega),fit _ (by omega),dir.cap.down (fit _ (by omega)),
        row₀.1.trans (by rw [block,ite_eq_left (.inl (.inl rfl))]),
        iff_of_true row₀.2.1 ((rows _).mpr (.inr rfl)),row₀.2.2.trans ch.names.1.symm,by rw [ch.names.1];omega⟩
    rw [ch.names.2]
    have col₀:=patch.init 1 (by decide)
    have miss : v∉s.line.desk.shelf.rows:=fun m=>f.2.1 (List.mem_append_left _ m)
    exact ⟨neu _ (by omega),fit _ (by omega),dir.cap.down (fit _ (by omega)),
      col₀.1.trans (by rw [block,ite_eq_left (.inl (.inr rfl))]),
      iff_of_false (by rw [col₀.2.1];decide)
        (fun m=>((rows _).mp m).elim miss f.2.2.symm),col₀.2.2.trans ch.names.2.symm,by rw [ch.names.2];omega⟩
  · intro z hz absence
    have q:¬Pane.live s.line name z:=by
      rintro ⟨l,w,k⟩
      have p:=(ax l).mpr (.inl w)
      exact absence ⟨l,p,(ch.agree.keep _ w p).trans k⟩
    have pu:z≠top:=fun m=>absence ⟨u,nu,ch.names.1.trans m.symm⟩
    have pv:z≠top+1:=fun m=>absence ⟨v,nv,ch.names.2.trans m.symm⟩
    exact (patch.free _ hz pu pv q).trans (dir.absent _ hz q)
  · intro y my
    rcases (ax y).mp my with m|rfl|rfl
    · rw [ch.agree.keep _ m my];exact (patch.old y m).2.2.2.trans (dir.ptr _ m)
    · rw [ch.names.1];exact patch.rowKey
    rw [ch.names.2];exact patch.colKey
  intro l y w
  have m:=(List.mem_of_getElem? w)
  rw [patch.orderAt l y w]
  split
  next e=>rw [e,ch.names.1]
  next q=>
    split
    next e=>rw [e,ch.names.2]
    next p=>
      have old:=((ax y).mp m).resolve_right (not_or_intro q p)
      rw [ch.agree.keep _ old m,dir.ptr _ old]
#print axioms sheets

/-- One forward carry through the slots from offset l to the old end inserts the new value. -/
structure Move (X Z : Tape F) (d m l x : Nat) : Prop where
  put : Z.ix (d+l)=x
  before : ∀q,q<l→Z.ix (d+q)=X.ix (d+q)
  after : ∀q,l≤q→q<m→Z.ix (d+(q+1))=X.ix (d+q)

def labels (X : Tape F) (d : Nat) (xs : List Nat) (f : Nat→Nat) :=
  ∀k x,xs[k]?=some x→X.ix (d+k)=f x

theorem Move.labelsAt {xs ys : List Nat} {x₀:Nat} {g : Nat→Nat}
    (p : Move X Z d (xs.length+ys.length) xs.length (g x₀))
    (e : labels X d (xs++ys) g) :
    labels Z d (xs++x₀::ys) g:=by
  intro k y at₀
  by_cases l:k<xs.length
  · rw [List.getElem?_append_left l] at at₀
    exact (p.before k l).trans (e k y (by rw [List.getElem?_append_left l,at₀]))
  rw [List.getElem?_append_right (by omega)] at at₀
  by_cases q:k=xs.length
  · subst k
    rw [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at at₀
    rw [←at₀,p.put]
  obtain ⟨i,hi⟩:=Nat.exists_eq_add_of_le (show xs.length+1≤k by omega)
  subst k
  rw [show xs.length+1+i-xs.length=i+1 by omega,List.getElem?_cons_succ] at at₀
  have sz : i<ys.length:=by
    by_cases h:i<ys.length
    · exact h
    rw [List.getElem?_eq_none (by omega)] at at₀
    contradiction
  rw [show xs.length+1+i=xs.length+i+1 by omega,p.after _ (by omega) (by omega)]
  apply e
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact at₀

#print axioms Move.labelsAt

namespace Slide
open StencilCode
open RollCode (setI)
variable {m₀ x₀ : Nat}

def carry:List Atom:=[.get 13 10,.save 10 12,.mov 12 13,.inc 10]
def routine:=Cmd.seq (.loop 10 11 (StencilCode.block carry)) (.atom (.save 10 12))
def apart (u:Nat):=u≠10 ∧ u≠12 ∧ u≠13

theorem moves (lo:14≤d) (src:X.ix 10=d) (stop:X.ix 11=d+l) (val:X.ix 12=x₀):
    ∃Z,Runs routine X Z (6*l+2) ∧ Z.mem=X.mem ∧ Z.ix d=x₀ ∧
      (∀j,d≤j→j<d+l→Z.ix (j+1)=X.ix j) ∧
      ∀j,apart j→(j<d∨d+l<j)→Z.ix j=X.ix j:=by
  induction l generalizing X d x₀ with
  | zero=>
    let Y:=act X (.save 10 12)
    have run : Runs (.loop 10 11 (StencilCode.block carry)) X X 1:=⟨_,.stop (by omega),Nat.le_refl _⟩
    refine ⟨Y,run.seq (.atom _ _),rfl,?_,fun j s t=>by omega,?_⟩
    · simp [Y,act,setI,ParityMachine.put,src,val]
    intro j _ out
    simp [Y,act,setI,ParityMachine.put,src,show j≠d by omega]
  | succ l ih=>
    let Y:=StencilCode.after X carry
    have neq (q:Nat) (b:q≤13):q≠d:=by omega
    have inc:Y.ix 10=d+1:=by simp [Y,carry,StencilCode.after,act,setI,ParityMachine.put,src,neq _ (by decide : 10≤13)]
    have last:Y.ix 11=d+1+l:=by
      simp [Y,carry,StencilCode.after,act,setI,ParityMachine.put,src,stop,neq _ (by decide : 11≤13)]
      omega
    have value:Y.ix 12=X.ix d:=by
      simp [Y,carry,StencilCode.after,act,setI,ParityMachine.put,src,neq _ (by decide : 13≤13)]
    have placed:Y.ix d=x₀:=by
      simp [Y,carry,StencilCode.after,act,setI,ParityMachine.put,src,val,
        show d≠10 by omega,show d≠12 by omega]
    have same (j:Nat)(a:apart j)(n:j≠d):Y.ix j=X.ix j:=by
      simp [Y,carry,StencilCode.after,act,setI,ParityMachine.put,src,n,a.1,a.2.1,a.2.2]
    obtain ⟨Z,⟨_,ev,sz⟩,field,w,push,keep⟩:=ih (by omega) inc last value
    refine ⟨Z,?_,field, (keep d (by unfold apart;omega) (.inl (by omega))).trans placed,?_,?_⟩
    · obtain ⟨m,moves,le⟩:=straight X carry
      change m≤4 at le
      cases ev with
      | seq a b=>exact ⟨_,.seq (.again (by omega) moves a) b,by omega⟩
    · intro j gj lj
      by_cases h:j=d
      · subst j;exact w
      exact (push j (by omega) (by omega)).trans (same j (by unfold apart;omega) h)
    intro j a e;exact (keep j a (by omega)).trans (same j a (by omega))

theorem insert (lo : 14≤d) (lg:l≤m) (pos:X.ix 10=d+l) (fin:X.ix 11=d+m) (val:X.ix 12=x₀):
    ∃Z,Runs routine X Z (6*(m-l)+2) ∧ Z.mem=X.mem ∧ Move X Z d m l x₀ ∧
      ∀j,apart j→(j<d∨d+m<j)→Z.ix j=X.ix j:=by
  obtain ⟨Z,run,ft,w,push,keep⟩:=moves (l:=m-l) (by omega) pos (by omega) val
  refine ⟨Z,run,ft,⟨w,?_,?_⟩,fun j a e=>keep j a (by omega)⟩
  · intro q u;exact keep _ (by unfold apart;omega) (by omega)
  intro q h e;exact push (d+q) (by omega) (by omega)
#print axioms insert
end Slide

def labeler (X:Tape F) (D N top:Nat) (src:Frontline F P) (r y:Nat):=
  if y=row src r then address D N top
  else if y=col src r then address D N (top+1)
  else X.ix (Pane.key D N y)

theorem twice (h : arc s.line i j=.fuse)
    (st : s.line.desk.s.before (cell s.line i j)=some r)
    (dir : Directory b n D N X s.line name)
    (Y:Tape F)
    (rowShift : Move X Y (D+15*N) s.line.desk.shelf.axes.length s.line.desk.shelf.B.length
      (address D N top))
    (colShift : Move Y Z (D+15*N) (s.line.desk.shelf.axes.length+1)
      (s.line.desk.shelf.rows.length+1+s.line.desk.shelf.N.length) (address D N (top+1))):
    labels Z (D+15*N) (s.line.joining i j).desk.shelf.axes (labeler X D N top s.line r):=by
  let A:=s.line.desk.shelf
  let u:=row s.line r
  let v:=col s.line r
  have a:=s.line.desk.fresh (cell s.line i j)
  have uv:u∉A.axes ∧ v∉A.axes ∧ u≠v:=by
    have x:s.line.desk.vacant∉A.axes:=a.1
    have y:s.line.desk.vacant+1∉A.axes:=a.2.1
    by_cases m:r∈s.line.desk.shelf.rows <;>simp [u,v,row,col,m,x,y]
  let f:=labeler X D N top s.line r
  have fu : f u=address D N top:=ite_eq_left rfl
  have fv : f v=address D N (top+1):=by
    unfold f labeler;rw [ite_eq_right uv.2.2.symm,ite_eq_left rfl]
  have old:labels X (D+15*N) A.axes f:=by
    intro k y hy
    have my:=List.mem_of_getElem? hy
    have ne₁ : y≠u:=fun q=>uv.1 (q ▸ my)
    have ne₂ : y≠v:=fun q=>uv.2.1 (q ▸ my)
    unfold f labeler
    rw [ite_eq_right ne₁,ite_eq_right ne₂,dir.ptr _ my]
    exact dir.list _ _ hy
  have first : labels Y (D+15*N) (A.B ++ u::(A.D ++ A.cols)) f:=by
    apply Move.labelsAt
    · rw [fu,←List.length_append,←List.append_assoc]
      exact rowShift
    rw [←List.append_assoc];exact old
  obtain ⟨p,q⟩:=shapes h st
  unfold Shelf.axes
  rw [p,q,←List.append_assoc]
  apply Move.labelsAt (X:=Y)
  · rw [show labeler X D N top s.line r (col s.line r)=_ from fv]
    simp only [List.length_append,List.length_cons]
    have len : s.line.desk.shelf.axes.length+1=
        s.line.desk.shelf.B.length+(s.line.desk.shelf.D.length+1)+s.line.desk.shelf.N.length+s.line.desk.shelf.E.length:=by
      simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append];omega
    rw [len,show s.line.desk.shelf.B.length+(s.line.desk.shelf.D.length+1)=s.line.desk.shelf.rows.length+1 by
      rw [Shelf.rows,List.length_append];omega] at colShift
    rw [show s.line.desk.shelf.B.length+(s.line.desk.shelf.D.length+1)=s.line.desk.shelf.rows.length+1 by
      rw [Shelf.rows,List.length_append];omega]
    exact colShift
  simpa only [A,f,u,Shelf.cols,List.append_assoc,List.cons_append] using first

#print axioms twice

end Fuse
end Flow
end WordRAM.Native.Consult.Track

