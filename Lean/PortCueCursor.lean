import PortCueReceipt
import PortOuterExtend

/-! The open external receipt is where the sweep is charged. The
future stamp is a job-free sentinel. Relabeling the ledger when the
event completes does not change any job list. -/
namespace PortCue
open Lean.Grind ParityPrice FiveStore
open FiveAdaptive (Log)
open PortTrace (Schedule Search)
open PortLedger (Outside Record Valid)
open PortOuterExtend (stamp ins Growth)
open PortPrefix (Book)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4100000
set_option maxRecDepth 6500
variable {F Q O : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [DecidableLE Q] [DecidableEq Q]
  {g N : Nat} {l l' : Log F Q O} {e : PortLedger.Event} {d' : Record}

def FreeTail (h : Schedule g N l) :=
  (h.searches.drop h.record.out.length).flatMap Search.jobs=[]

structure Window (h : Schedule g N l) where
  pivot : Search Q
  receipt : Receipt h.searches pivot
  clean : pivot.jobs=[]
  where0 : receipt.past.length+1=h.record.out.length

def Window.stays {h : Schedule g N l} (old : Window h) (new : Schedule g N l')
    (s : new.searches=h.searches) (k : new.record.out.length=h.record.out.length) :
    Window new :=
  ⟨old.pivot,⟨old.receipt.past,old.receipt.future,s.trans old.receipt.split,old.receipt.empty⟩,
    old.clean,old.where0.trans k.symm⟩

theorem assignJobs (ss : List (Search Q)) (es : List PortLedger.Event)
    (eq : ss.length=es.length) :
    (PortBirth.assign ss es).map Search.jobs=ss.map Search.jobs := by
  induction ss generalizing es with
  | nil => rfl
  | cons a ss ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      have key := Nat.succ.inj eq
      change a.jobs::(PortBirth.assign ss es).map Search.jobs=_
      exact congrArg (List.cons a.jobs) (ih es key)

theorem assign_drop (ss : List (Search Q)) (es : List PortLedger.Event)
    (eq : ss.length=es.length) (k : Nat) :
    ((PortBirth.assign ss es).drop k).flatMap Search.jobs=(ss.drop k).flatMap Search.jobs := by
  have a := congrArg (List.drop k) (assignJobs ss es eq)
  rw [←List.map_drop,←List.map_drop] at a
  exact congrArg List.flatten a

theorem FreeTail.rebind {h : Schedule g N l} (v : FreeTail h) (valid : Valid g d')
    (st : d'.start=h.record.start) (more : PortLedger.created h.record≤PortLedger.created d')
    (grow : PortBirth.Grow h.record d') :
    FreeTail (PortBirth.rebind h valid st more grow) := by
  have eq : h.searches.length=(PortBirth.events d').length := by
    rw [←List.length_map (f:=Search.event),h.eventEq]
    simp only [PortBirth.events,List.length_append,List.length_map,grow.out,grow.inside]
  change ((PortBirth.assign h.searches (PortBirth.events d')).drop d'.out.length).flatMap Search.jobs=[]
  rw [←grow.out,assign_drop _ _ eq]
  exact v

def Window.rebind {h : Schedule g N l} (w : Window h) (valid : Valid g d')
    (st : d'.start=h.record.start) (more : PortLedger.created h.record≤PortLedger.created d')
    (grow : PortBirth.Grow h.record d') :
    Window (PortBirth.rebind h valid st more grow) := by
  let ns := PortBirth.events d'
  let p := w.receipt.past
  let f := w.receipt.future
  have whole : h.searches.length=ns.length := by
    rw [←List.length_map (f:=Search.event),h.eventEq]
    simp only [ns,PortBirth.events,List.length_append,List.length_map,grow.out,grow.inside]
  have sizes : ns.length=p.length+1+f.length := by
    rw [←whole,w.receipt.split,List.length_append,List.length_cons]
    change p.length+(f.length+1)=_
    omega
  cases rem : ns.drop p.length with
  | nil =>
    have z := congrArg List.length rem
    rw [List.length_drop,sizes] at z
    simp only [List.length_nil] at z
    omega
  | cons i is =>
    have aLen : (ns.take p.length).length=p.length := by rw [List.length_take,Nat.min_eq_left (by omega)]
    have bLen : is.length=f.length := by
      have e := congrArg List.length rem
      rw [List.length_drop,sizes,List.length_cons] at e
      omega
    have eq : ns=ns.take p.length++i::is := by
      have x := List.take_append_drop p.length ns
      rw [rem] at x
      exact x.symm
    let prior := PortBirth.assign p (ns.take p.length)
    let later := PortBirth.assign f is
    let head : Search Q := {w.pivot with event:=i}
    have split : (PortBirth.rebind h valid st more grow).searches=prior++head::later := by
      change PortBirth.assign h.searches ns=_
      calc
        _ = PortBirth.assign (p++w.pivot::f) ns := congrArg (fun s=>PortBirth.assign s ns) w.receipt.split
        _ = PortBirth.assign (p++w.pivot::f) (ns.take p.length++i::is) :=
          congrArg (PortBirth.assign (p++w.pivot::f)) eq
        _ = _ := by
          unfold PortBirth.assign prior later head
          exact List.zipWith_append aLen.symm
    have blank : later.flatMap Search.jobs=[] :=
      (assign_drop f is bLen.symm 0).trans w.receipt.empty
    refine ⟨head,⟨prior,later,split,blank⟩,w.clean,?_⟩
    change prior.length+1=d'.out.length
    have lp : prior.length=p.length := by simp [prior,PortBirth.assign,List.length_zipWith,aLen]
    rw [lp,←grow.out]
    exact w.where0

theorem take_stamp (ss : List (Search Q)) (k : Nat) (hk : k≤ss.length) (e : PortLedger.Event) :
    (ins ss k e).drop (k+1)=ss.drop k := by
  unfold ins
  rw [List.append_assoc]
  have m : (ss.take k).length=k := by simp [List.length_take,Nat.min_eq_left hk]
  have d := List.drop_length_add_append (l₁:=ss.take k) (l₂:=[stamp Q e]++ss.drop k) 1
  rw [m] at d
  exact d

theorem widthSearch (h : Schedule g N l) : h.record.out.length≤h.searches.length := by
  have m := congrArg List.length h.eventEq
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at m
  omega

def pushWindow {h : Schedule g N l} (tail : FreeTail h) (ext : Schedule g N l')
    (out : ext.record.out.length=h.record.out.length+1)
    (history : ext.searches=ins h.searches h.record.out.length e) : Window ext where
  pivot := stamp Q e
  receipt := ⟨h.searches.take h.record.out.length,h.searches.drop h.record.out.length,by simpa [ins,List.append_assoc] using history,tail⟩
  clean := rfl
  where0 := by rw [out,List.length_take,Nat.min_eq_left (widthSearch h)]

theorem pushFreeTail {h : Schedule g N l} (tail : FreeTail h) (ext : Schedule g N l')
    (out : ext.record.out.length=h.record.out.length+1)
    (history : ext.searches=ins h.searches h.record.out.length e) : FreeTail ext := by
  unfold FreeTail
  rw [out,history,take_stamp _ _ (widthSearch h)]
  exact tail

def lastBefore {ss : List (Search Q)} {e : Search Q} (a : Receipt ss e) :=
  a.past.length

theorem afterBook {h : Schedule g N l} (r : Window h) (bs : List FiveRoundsWork.Batch)
    (owner : Nat→Nat) (visits : FiveRoundsWork.Visits N owner [] (r.pivot.jobs++bs)) (safe) :
    FreeTail (schedule h r.receipt visits safe) := by
  change ((r.receipt.log bs owner).drop h.record.out.length).flatMap Search.jobs=[]
  rw [←r.where0,Receipt.log]
  rw [List.drop_length_add_append]
  exact r.receipt.empty

#print axioms FreeTail.rebind
#print axioms Window.rebind
#print axioms pushWindow
#print axioms afterBook
end PortCue
