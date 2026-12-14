import BoardChronicleClassify
namespace PortUnary
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)

local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (Directory slot owner pointer)
open PortArm.Donor (Tagged bank)
open PortRoster.Stem (encode)
open ForestLine.Executable.Desk (Response)
open PortChart.Exit.Chronicle (send)
variable {o:Response} {mark:Nat→Option Nat} {z:Ctrl F P} {B C:Nat}
set_option linter.unusedSimpArgs false
open ForestLine.Executable (Book)
open PortArm (limit)
set_option linter.unusedSimpArgs false
variable {book:Book P}
variable {c₀:Nat}


def relayPick := equal 14 16 (block [.mov 14 17]) (block [])

def relayWrite : List Atom := [.save 13 14,.inc 13,.inc 13,.inc 13,.inc 13,.inc 15]

def relayBody := block [.get 14 13] ;;ₚ relayPick ;;ₚ block relayWrite

def relay := loop (.le 1 15) relayBody

structure Walker (x:Ctrl F P) (T N i a b:Nat) : Prop where
  count : x.index 15=i
  total : x.index 1=N
  fromOld : x.index 16=slot T a
  onto : x.index 17=slot T b
  ptr : x.index 13=owner T N i+1

theorem relayPickRun (sc:Scalars P) (u:Input F P) (h:Walker x T N i a b)
    (v:x.index 14=c₀) :
    ∃y,Runs sc u relayPick x y 3 ∧ Untouched x y 14 14 ∧
      y.index 14=(if c₀=slot T a then slot T b else c₀) := by
  by_cases e:c₀=slot T a
  · have p:Runs sc u (block [.mov 14 17]) x (after sc x [.mov 14 17]) 1:=straight sc u _ _
    refine ⟨_,Runs.eq (by rw [v,h.fromOld,e]) p _,⟨?_,rfl,rfl,rfl⟩,?_⟩
    · intro l m
      simp only [after,act];rw [set_ne _ _ (by omega)]
    simp [after,act,setI,put,e,h.onto]
  have p:Runs sc u (block []) x x 0:=straight sc u x []
  refine ⟨_,Runs.ne (by rw [v,h.fromOld];exact e) p _,⟨fun _ _=>rfl,rfl,rfl,rfl⟩,?_⟩
  exact v.trans (ite_eq_right e).symm

theorem Walker.still (h:Walker x T N i a b) (f:Untouched x y 14 14) :
    Walker y T N i a b :=
  ⟨(f.same _ (by decide)).trans h.count,(f.same _ (by decide)).trans h.total,
    (f.same _ (by decide)).trans h.fromOld,(f.same _ (by decide)).trans h.onto,
    (f.same _ (by decide)).trans h.ptr⟩

structure Stroke (x y:Ctrl F P) (T N i:Nat) : Prop where
  keep : ∀k,k<13 ∨ 15<k → k≠owner T N i+1 → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem relayStep (sc:Scalars P) (u:Input F P) (low:26<T) (h:Walker x T N i a b) :
    let c:=x.index (owner T N i+1)
    ∃y,Runs sc u relayBody x y 10 ∧ Walker y T N (i+1) a b ∧ Stroke x y T N i ∧
      y.index (owner T N i+1)=(if c=slot T a then slot T b else c) := by
  let v:=after sc x [.get 14 13]
  have p:Runs sc u (block [.get 14 13]) x v 1:=straight sc u _ _
  have f:Untouched x v 14 14:=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro l m
    simp only [v,after,act];rw [set_ne _ _ (by omega)]
  have rd:v.index 14=x.index (owner T N i+1):=by simp [v,after,act,setI,put,h.ptr]
  obtain ⟨z,pick,r,wr⟩:=relayPickRun sc u (h.still f) rd
  have a₀:=(h.still f).still r
  have lo:26<owner T N i+1:=by unfold owner;omega
  let y:=after sc z relayWrite
  have w:Runs sc u (block relayWrite) z y 6:=straight sc u z _
  refine ⟨y,p.seq (pick.seq w),⟨?_,?_,?_,?_,?_⟩,
    ⟨?_,r.field.trans f.field,r.val.trans f.val,r.res.trans f.res⟩,?_⟩
  · simp [y,relayWrite,after,act,setI,put,a₀.ptr,a₀.count,show 15≠owner T N i+1 by omega]
  · simp [y,relayWrite,after,act,setI,put,a₀.ptr,a₀.total,show 1≠owner T N i+1 by omega];omega
  · simp [y,relayWrite,after,act,setI,put,a₀.ptr,a₀.fromOld,show 16≠owner T N i+1 by omega]
  · simp [y,relayWrite,after,act,setI,put,a₀.ptr,a₀.onto,show 17≠owner T N i+1 by omega]
  · simp [y,relayWrite,after,act,setI,put,a₀.ptr,show 13≠owner T N i+1 by omega]
    unfold owner;omega
  · intro k m n
    simp only [y,relayWrite,after,act,a₀.ptr]
    repeat rw [set_ne _ _ (by omega)]
    exact (r.same _ (by omega)).trans (f.same _ (by omega))
  simp [y,relayWrite,after,act,setI,put,a₀.ptr,show owner T N i+1≠13 by omega,
    show owner T N i+1≠15 by omega,wr]


#print axioms relayStep

structure Trail (x y:Ctrl F P) (T N i a b:Nat) : Prop where
  here : Walker y T N i a b
  keep : ∀k,k<13 ∨ 15<k → (∀j,j<i→k≠owner T N j+1) → y.index k=x.index k
  past : ∀j,j<i→let c:=x.index (owner T N j+1)
    y.index (owner T N j+1)=(if c=slot T a then slot T b else c)
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem relayRun (sc:Scalars P) (u:Input F P) (low:26<T) (h:Walker x T N 0 a b) :
    ∃y,Runs sc u relay x y (N*12+1) ∧ Trail x y T N N a b := by
  let I:=fun i y=>Trail x y T N i a b
  have start:I 0 x:=⟨h,fun _ _ _=>rfl,fun _ n=>by omega,rfl,rfl,rfl⟩
  have step (i:Nat) (hi:i<N) (y:Ctrl F P) (st:I i y) :
      ¬test y (.le 1 15) ∧ ∃z,Runs sc u relayBody y z 10 ∧ I (i+1) z := by
    obtain ⟨z,r,w,keep,out⟩:=relayStep sc u low st.here
    refine ⟨by rw [test,st.here.total,st.here.count];omega,z,r,w,?_,?_,
      keep.field.trans st.field,keep.val.trans st.val,keep.res.trans st.res⟩
    · intro k m n
      exact (keep.keep _ m (n i (by omega))).trans (st.keep _ m (fun _ l=>n _ (by omega)))
    intro j hj
    have ge:15<owner T N j+1:=by unfold owner;omega
    by_cases eq:j=i
    · subst j
      rw [st.keep _ (.inr ge) (by intro l m;unfold owner;omega)] at out
      exact out
    rw [keep.keep _ (.inr ge) (by unfold owner;omega)]
    exact st.past _ (by omega)
  have stop (y:Ctrl F P) (st:I N y) : test y (.le 1 15) := by
    rw [test,st.here.total,st.here.count];omega
  exact iterate I start step stop

theorem relayPointer (low:26<T) (p:Option Nat) :
    (if pointer T p=slot T i then slot T (book.entry i) else pointer T p)=
      pointer T (p.map (book.redirect i)) := by
  cases p with
  | none => exact ite_eq_right (by simp only [pointer,slot];omega)
  | some j =>
    by_cases eq:j=i
    · subst j;simp [pointer,ForestLine.Executable.Book.redirect]
    simp [pointerEq low,ForestLine.Executable.Book.redirect,eq]

#print axioms relayRun
#print axioms relayPointer
end PortUnary
