import BoardChronicleTurn
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout ParitySenderTrack
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs
open PortLedger (Outside Valid Record UniqueIn)
open PortPulse (Calls pause active make)
open FiveScanOuter (Chain)
variable {o : PortLedger.Outside} {prior : Calls} {δ : Lex P} {new : Record}
open Station (forgetKey)
open BoardCalendar (Log)
variable {z : Frontline F P} {l₀:Log F P} {q:Pocket F P} {a₀:RoundState sc u s w routes storage}
open BoardCalendar (Sample Adjust)
open FiveStoreBudget (adds forced)
open PortOuterCalendar (tasks)
open PortPrefix (Extends size)
open PortBill (lines physical)
open PortBufferStart (blank)
open PortEpoch (Account)
variable {V W Z : PortPrefix.Book F P} {pts : List (Sample F P)} {clock : Sample F P}
  {rank rem : Nat} {d' : Record}

open FiveStore (Mat Store Op)
open PortPulseRetire (retired ops)
open PortClip (action released)
open PortCue (sweptBook opcode)
open Sweeper (deck order)
open FiveRoundsWork (Batch Visits)
open FiveBill (touches)
variable {es fs : List (Op F)} {ds : List Nat} {bs : List Batch} {N M J n k₀ : Nat}
  {owner : Nat→Nat} {old cur : Store F}

open Sweeper (Cue Match Realized)
open FiveStore (eval dense width)
open ForestLine (Touch)
open ParityProjection (perform turn)
open PortOwnership (Owned)
variable {a:Desk F P} {target donor root:Nat}

open PortPivotBook (held)
open Desk (Response)
variable {cmd:Response} {token : Cue}



def cue (a:Desk F P) (cmd:Response) : Cue :=
  match cmd with
  | .swing d r => send a d r (a.s.entry d)
  | .scrub i r => send a (a.s.entry i) r i
  | .fuse => ⟨false,0,0,0⟩

theorem scrubMark (h:Station sc u s w) (p:s.desk.Direct i r)
    (e:s.desk.route s.mark c=.scrub i r) :
    s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i) := by
  have face:=h.armed.ready.active _ _ p.plus p.parent
  unfold Desk.route at e
  split at e
  · cases a:s.mark (s.desk.s.g.block c.neck) with
    | none => simp [a] at e
    | some d =>
      rw [a] at e
      by_cases eq:d=c.neck
      · simp [eq] at e
      simp only [ite_eq_right eq,Response.scrub.injEq] at e
      rw [←e.1] at face ⊢
      rw [a] at face ⊢
      rw [face.2.resolve_right (fun q=>eq q.1)]
  contradiction

theorem unary (h:Station sc u s w)
    (ok:s.desk.Admissible sc c cmd) (route:s.desk.route s.mark c=cmd) (un:cmd≠.fuse)
    (base:Realized s old) (within:Sweeper.Within N s) (t b:Nat) :
    let op:=cue s.desk cmd
    op.Legal N ∧ ∃post,FiveStore.step old (op.code F)=some post ∧ width post=width old ∧
      Realized ⟨cmd.apply s.desk c t b,cmd.next s.desk c b s.mark,s.pool⟩ post := by
  have live:=h.armed.ready.live
  cases ok with
  | fuse => exact False.elim (un rfl)
  | swing t' edge _ =>
    have key:=Desk.swingRead route
    exact ⟨⟨within _ (live.live t'.sends),within _ (live.live (live.book.parent _ _ t'.sends t'.parent).1),
      within _ (live.bound _ t'.marked.1)⟩,swing h t' key edge base⟩
  | scrub p _ =>
    have key:=scrubMark h p route
    exact ⟨⟨within _ (h.escrow.marks _ _ key).1,
      within _ (live.live (live.book.parent _ _ p.plus p.parent).1),
      within _ (live.live p.plus)⟩,scrub h p key base⟩

abbrev command (s:Frontline F P) (i j:Nat) :=
  s.desk.route s.mark (s.desk.indexedFork i j)

theorem thin (h:Station sc u s w)
    (hit:s.desk.meet=some (i,j)) (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (un:command s i j≠.fuse) (base:Realized s old) (space:Sweeper.Within N s) (t b:Nat) :
    let op:=cue s.desk (command s i j)
    op.Legal N ∧ ∃post,FiveStore.step old (op.code F)=some post ∧ width post=width old ∧
      Realized (s.fuseAt i j t b) post :=
  let ready:=h.armed.ready
  unary h (ready.live.routed ready.active hit (ready.live.forkRead hit same)) rfl un base space t b

theorem sole (token:Cue) (bound:2≤N) : Patch 0 N [token.code F] := by
  cases token with
  | mk side d r y =>
    cases side <;> exact ⟨Nat.le_refl _,bound,rfl⟩

theorem cueTick (play:FiveStore.step old (token.code F)=some cur)
    (low:width old<FiveBound.width n) (len:width cur=width old) :
    FiveStoreBudget.tick (FiveBound.width n) old (token.code F)=some (cur,0) := by
  unfold FiveStoreBudget.tick
  rw [play,Option.map_some]
  have ok : ¬(0<FiveBound.width n ∧ FiveBound.width n≤width cur):=
    fun z=>Nat.not_le_of_lt low (len ▸ z.2)
  simp only [FiveStoreBudget.rotate,ite_eq_right ok]
  cases token with
  | mk side _ _ _ => cases side <;> rfl


#print axioms thin
#print axioms sole
#print axioms cueTick

def singleBook (V:PortPrefix.Book F P) (s:Frontline F P) (i j:Nat) :=
  PortClip.append V ((cue s.desk (command s i j)).code F) 0

theorem unpriced (un:command s i j≠.fuse) :
    w.fuse s i j t b = w := by
  let c:=s.desk.indexedFork i j
  change w.respond s.desk c t b (command s i j)=_
  cases e:command s i j with
  | fuse => exact False.elim (un e)
  | swing | scrub => rfl

theorem singleCharge (V:PortPrefix.Book F P) (legal:u.Legal)
    (fee:Priced s w (w.fuse s i j t b) d d')
    (un:command s i j≠.fuse) :
    Action u.n d d' V (singleBook V s i j) ∧ size V<size (singleBook V s i j) := by
  have room:2≤PortBill.physical u.n:=by
    obtain ⟨pos,space⟩:=PortBill.dimensions legal.1 legal.2.1
    omega
  have cost:=sole (F:=F) (cue s.desk (command s i j)) room
  rw [unpriced un] at fee
  unfold Priced at fee
  rw [ite_eq_left rfl] at fee
  exact ⟨cost.dispatch (by omega) rfl rfl rfl rfl rfl,(PortClip.grows _ _ _).2⟩

local notation "Outgoing" => s.fuseAt i j t b
local notation "Post" => singleBook V s i j

theorem Cash.single (prior:Cash u d rank V) (jrn:Journal sc u V pts) (decrease:rem<rank)
    (fee:Priced s w (w.fuse s i j t b) d d')
    (hit:s.desk.meet=some (i,j)) (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (un:command s i j≠.fuse) (post:Active u (Outgoing) (w.fuse s i j t b) d' label)
    (h:Station sc u s w) (legal:u.Legal)
    (store:held u.n V old) (low:width old<FiveBound.width u.n)
    (base:Realized s old) (space:Sweeper.Within (PortBill.physical u.n) s) :
    let op:=cue s.desk (command s i j)
    op.Legal (PortBill.physical u.n) ∧
    ∃ cur, FiveStore.step old (op.code F)=some cur ∧
      FiveStoreBudget.tick (FiveBound.width u.n) old (op.code F)=some (cur,0) ∧
      width cur=width old ∧ held u.n (Post) cur ∧ Realized (Outgoing) cur ∧
      Cash u d' rem (Post) ∧ Journal sc u (Post) pts ∧ Account u.n (Post) ∧
      Extends V (Post) ∧ size V<size (Post) ∧ adds (Post).log.edits≤111*lines u.m u.n+4 := by
  obtain ⟨pre,cur,run,len,res⟩:=thin h hit same un base space t b
  have actual:=cueTick run low len
  have save:held u.n (Post) cur:=(PortClip.receipt store actual).2
  obtain ⟨charge,strict⟩:=singleCharge V legal fee un
  have j':Journal sc u (Post) pts:=jrn.still rfl
  obtain ⟨paid,ok,ext,room⟩:=prior.step decrease charge post j' legal ⟨cur,save⟩
  exact ⟨pre,cur,run,actual,len,save,res,paid,j',ok,ext,strict,room⟩

#print axioms Cash.single
end PortChart.Exit.Chronicle
