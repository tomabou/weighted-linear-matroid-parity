import WordLowSeedEntry
import WordGaugeConnect
import WordGaugeCenters
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

open BoardCalendar ParityBud BoardWalk
variable {w v : Books P} {f g e : Frontline F P} {δ : Lex P}
  {c : Cutout} {d : Nat}

def cent (f : Frontline F P) (w : Books P) (i : Nat) :=
  ParityGuard.move (WordOrbit.raw f i) (w.p i) f.desk.s.origin

def saved (x : Sheet F P) (i : Nat) := cent x.line x.book i

def recoverP (x : Sheet F P) (i : Nat) :=
  ParityGuard.move (WordOrbit.raw x.line i) (saved x i) (-now x)

theorem decode (x : Sheet F P) (i : Nat) : recoverP x i = x.book.p i := by
  unfold recoverP saved cent now
  cases WordOrbit.raw x.line i <;> simp only [ParityGuard.move] <;> grind only

def parent (e : Frontline F P) (i : Nat) := Station.father e.desk i

def Issue (f e : Frontline F P) (w v : Books P) (i : Nat) : Prop :=
  if i∈f.desk.shelf.axes then v.p i=w.p i else
    f.desk.s.g.role (parent e i)=.plus ∧
    cent e v i = if WordOrbit.raw e i=.minus then -(f.desk.s.g.h (parent e i)-f.desk.s.origin)
      else f.desk.s.g.h (parent e i)-f.desk.s.origin+e.desk.s.origin

def Pay (u : Input F P) (f e : Frontline F P) (w v : Books P) : Prop :=
  ∀i∈ends (graph u) ++ ends v.ds, Issue f e w v i

theorem unchanged (z : ∀i∈ends (graph u) ++ ends v.ds,i∈f.desk.shelf.axes)
    (same : v.p=w.p) (e : Frontline F P) : Pay u f e w v := by
  intro i mi
  rw [Issue,ite_eq_left (z i mi),same]

theorem latchParent (g : Frontline F P) (t d : Nat) (stem : g.desk.s.before c=some r) :
    (latch g c t d).desk.s.prev ((latch g c t d).desk.s.g.block d)=some r := by
  change (g.desk.s.fold c t d).prev ((g.desk.s.fold c t d).g.block d)=some r
  simp [Book.fold,stem]

theorem foldPay
    (before : ∀i∈ends (graph u) ++ ends v.ds,i∈f.desk.shelf.axes)
    (absent : t∉f.desk.shelf.axes ∧ d∉f.desk.shelf.axes ∧ t≠d)
    (stem : g.desk.s.before c=some r)
    (plus : f.desk.s.g.role r=.plus)
    (eq : g.desk.s.g.h (g.desk.s.mouth c) + (f.desk.s.g.h r - f.desk.s.origin + g.desk.s.origin) = 0) :
    Pay u f (latch g c t d) v (v.folder g.desk c t d) := by
  have sub (i : Nat) (mi : i∈ends (graph u) ++ ends (v.folder g.desk c t d).ds)
      (nt : i≠t) (nd : i≠d) : i∈f.desk.shelf.axes := by
    apply before
    have free : Desk.spare v.cs∉v.cs := fun m => Nat.lt_irrefl _ (Desk.spareGt m)
    simp only [Books.folder,stem,Books.axesAt free,PortChart.Exit.joint] at mi
    split at mi <;> simpa [ends,nt,nd] using mi
  have pt : parent (latch g c t d) t=r := by
    change ((g.desk.s.fold c t d).prev ((g.desk.s.fold c t d).g.block t)).getD 0=r
    simp [Book.fold,stem]
  have pd : parent (latch g c t d) d=r := by
    unfold parent Station.father
    rw [latchParent _ _ _ stem]
    rfl
  have rt : WordOrbit.raw (latch g c t d) t=.idle := by
    simp [WordOrbit.raw,latch,Desk.clip,Book.fold,Desk.Response.next,absent.2.2,stem]
  have rd : WordOrbit.raw (latch g c t d) d=.minus := by
    simp [WordOrbit.raw,latch,Desk.clip,Book.fold,Desk.Response.next,stem]
  intro i mi
  by_cases tip : i=t
  · subst i
    rw [Issue,ite_eq_right absent.1,pt,cent,rt,WordSize.folder_value]
    refine ⟨plus,?_⟩
    change (if t=t then -g.desk.s.g.h (g.desk.s.mouth c) else _) =
      if Role.idle=Role.minus then _ else _+g.desk.s.origin
    simp only [ite_true,reduceCtorEq,ite_false]
    grind only
  by_cases bud : i=d
  · subst i
    rw [Issue,ite_eq_right absent.2.1,pd,cent,rd,WordSize.folder_value]
    refine ⟨plus,?_⟩
    simp only [ite_eq_right tip,ite_true,ParityGuard.move]
    change g.desk.s.g.h _ + g.desk.s.origin = _
    grind only
  rw [Issue,ite_eq_left (sub i mi tip bud),WordSize.folder_value,ite_eq_right tip,ite_eq_right bud]

theorem regular (st : Station sc u f w) (meet : f.desk.meet=some (i,j))
    (same : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (fr : f.desk.shelf.Fresh (f.desk.tag (f.desk.indexedFork i j) t d)) :
    Pay u f (f.fuseAt i j t d) w (w.fuse f i j t d) := by
  have live := st.armed.ready.live
  obtain ⟨r,stem⟩ := st.plain.indexed live meet same
  have plan := live.book.plan (b:=live.family) rfl rfl (live.forkRead meet same) (live.free fr)
  obtain ⟨plus,_,_,_,eq⟩ := plan.incoming r stem
  unfold Frontline.fuseAt Books.fuse
  dsimp only
  cases f.desk.route f.mark (f.desk.indexedFork i j) with
  | fuse => exact foldPay (fun _ m=>st.rowOrder.mem_iff.mpr m) fr stem plus (by grind only)
  | swing | scrub => exact unchanged (fun _ m=>st.rowOrder.mem_iff.mpr m) rfl _

theorem normal (st : Station sc u f w) (sel : f.next=some g) :
    Pay u f g w (w.next f) := by
  unfold Frontline.next at sel
  unfold Books.next
  cases yes : f.desk.meet with
  | none =>
    simp only [yes] at sel
    exact unchanged (fun _ m=>st.rowOrder.mem_iff.mpr m) rfl _
  | some pair =>
    obtain ⟨i,j⟩ := pair
    simp only [yes] at sel
    split at sel
    next same =>
      rw [←Option.some.inj sel]
      exact regular st yes same (f.desk.fresh _)
    contradiction

theorem fromLog {l : Log F P} {mark : Nat→Option Nat} {pool : Nat→Roster}
    {kids : List Nat} {xs : Legs} {p : Nat} {routes : Nat→List Nat}
    (spent : (Pocket.put l mark pool w kids xs r p t d routes).result.spent=true) :
    let e := (Pocket.put l mark pool w kids xs r p t d routes).result.front
    e.desk.s.prev (e.desk.s.g.block d)=some r := by
  unfold Pocket.put Settlement.done at spent ⊢
  dsimp only at spent ⊢
  split
  · exact latchParent (g:=⟨l.desk,mark,pool⟩) _ _ (Log.closedStem (z:=l) (xs:=xs))
  next no =>
    rw [ite_eq_right no] at spent
    contradiction

theorem released {l : Log F P} {q : Pocket F P}
    {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
    {base : RoundState sc u f w routes storage}
    (run : base.Release l δ t d k q) (evt : base.Trigger δ) (same : l.desk=f.desk)
    (fresh : q.result.spent=true→l.FreePair t d) :
    Pay u f q.result.front (w.tick f.desk f.mark δ) q.result.book := by
  have st := base.mounted.st
  have before (i : Nat) (m : i ∈ ends (graph u) ++
      ends (Station.forgetKey (w.tick f.desk f.mark δ) k).ds) : i∈f.desk.shelf.axes := by
    apply st.rowOrder.mem_iff.mpr
    exact List.mem_append.mpr ((List.mem_append.mp m).imp id (fun z=>
      Address.erase (w.tick f.desk f.mark δ) k z))
  obtain ⟨pre,r,p,xs,app,tree,_,_,_,_,cold,hot⟩:=run.split.detail
  cases spent : q.result.spent with
  | false =>
    rw [(cold spent).2.1]
    exact unchanged before rfl _
  | true =>
    obtain ⟨_,stem,fr,front,book,_⟩:=hot spent
    have found : q.result.front.desk.s.prev (q.result.front.desk.s.g.block d)=
        some (Station.father f.desk (RebuildMove.bud st.board.w k)) := by
      have take := run.cash
      simp only [Station.pull,run.selected,dite_eq_left run.mature.1,Option.some.injEq] at take
      rw [←take] at spent ⊢
      unfold Station.withPages at spent
      exact fromLog spent
    rw [front,latchParent _ _ _ stem] at found
    have plus : f.desk.s.g.role r=.plus := by
      rw [Option.some.inj found]
      exact (st.armed.ready.live.book.parent _ _
        (st.flag run.mature.1 run.mature.2.1).2 (st.returning run.mature.1 run.mature.2.1).1).1
    have moves := WordRelative.release run evt same fresh
    have ax := moves.origin
    have hr := moves.plus r plus
    rw [front] at ax hr
    have plan:=app.corner.book.plan (b:=app.corner.family) rfl rfl tree (app.corner.free fr)
    obtain ⟨send,_,_,_,eq⟩:=plan.incoming _ stem
    change (pre.desk.s.fold (conduit r xs) t d).g.h r=_ at hr
    rw [plan.oldHeight (app.corner.book.candidate send)] at hr
    change pre.desk.s.origin=_ at ax
    obtain ⟨nt,nd,ne,_,_⟩ := fresh spent
    rw [same] at nt nd
    rw [front,book]
    exact foldPay before ⟨nt,nd,ne⟩ stem plus (by grind only)

theorem ticket (p : Debit a D y E bill) :
    Pay u x.line y.line (shifted x.line x.book (now x-now y)) y.book := by
  have idle {y : Sheet F P} (ax : now y=now x) : now x-now y=0 := by grind only
  have act (δ : Lex P) {y : Sheet F P} (ax : now y=now x-δ) : now x-now y=δ := by grind only
  have same (δ : Lex P) (S : x.pre.line.desk.s=x.line.desk.s)
      (M : x.pre.line.mark=x.line.mark) :
      shifted x.line x.book δ=x.book.tick x.pre.line.desk x.pre.line.mark δ := by
    simp only [shifted,Books.tick,velocity,S,M]
  have st := a.state.mounted.st
  cases p.event with
  | edit step _ =>
    have eq := (WordRelative.edit st step).origin
    rw [idle (by simp only [now,Sheet.next];rw [eq];grind only),zeroTick]
    exact normal st step
  | @join i j t d _ hit anc fr _ =>
    have eq := (WordSize.observed (w:=x.book) fr (x.line.desk.route x.line.mark (x.line.desk.indexedFork i j))).1
    rw [idle (by exact eq),zeroTick]
    exact regular st hit anc fr
  | rise _ _ =>
    rw [idle (by rfl),zeroTick]
    exact unchanged (fun _ m=>st.rowOrder.mem_iff.mpr m) rfl _
  | @pulse δ _ trail _ _ =>
    obtain ⟨e,m,_⟩ := trail.structural
    rw [act δ (by change x.pre.line.desk.s.origin-δ=x.line.desk.s.origin-δ;rw [e]),same δ e m]
    exact unchanged (w:=(x.pre.shift δ).book) (v:=(x.pre.shift δ).book)
      (fun _ m=>st.rowOrder.mem_iff.mpr m) rfl _
  | @release δ l q t d k E closed trail clean eq names evt cap old paid =>
    obtain ⟨e,m,_,ax,_⟩ := trail.structural
    have rel := (WordRelative.release old evt eq names).origin
    rw [e] at rel
    rw [act δ (by exact rel),same δ e m]
    intro i mi
    have law := released old evt eq names i mi
    unfold Issue at law
    rw [ax,e] at law
    exact law

def amount (x y : Sheet F P) (i : Nat) : Lex P :=
  if i∈axes x then
    ParityGuard.move (WordOrbit.raw y.line i)
      (ParityGuard.move (WordOrbit.raw x.line i) (saved x i) (-now y)) (now y)
  else
    let z := Raw.offset x (parent y.line i)
    if WordOrbit.raw y.line i=.minus then -z else z+now y

theorem formula (p : Debit a D y E bill) (live : i∈axes y) :
    saved y i=amount x y i ∧
    (i∉axes x → parent y.line i ∈ Raw.plus x) := by
  have q := ticket p i (p.after.state.mounted.st.rowOrder.mem_iff.mp live)
  unfold Issue at q
  unfold amount
  by_cases old : i∈axes x
  · rw [ite_eq_left old] at q ⊢
    refine ⟨?_,fun h=>False.elim (h old)⟩
    rw [rawTick] at q
    unfold saved cent
    rw [q]
    change _ = ParityGuard.move _ (ParityGuard.move _
      (ParityGuard.move _ _ (now x)) _) _
    unfold now
    apply congrArg (fun b=>ParityGuard.move (WordOrbit.raw y.line i) b y.line.desk.s.origin)
    cases WordOrbit.raw x.line i <;> simp only [ParityGuard.move] <;> grind only
  rw [ite_eq_right old] at q ⊢
  exact ⟨q.2,fun _=>List.mem_filter.mpr ⟨a.state.mounted.st.armed.ready.live.live q.1,
    decide_eq_true q.1⟩⟩

theorem preserved (p : Debit a D y E bill) (live : i∈axes y)
    (off : i∉Raw.changed x y) : i∈axes x ∧ saved y i=saved x i := by
  have f : ¬(i∉axes x ∨ WordOrbit.raw y.line i≠WordOrbit.raw x.line i) :=
    fun h=>off (List.mem_filter.mpr ⟨live,decide_eq_true h⟩)
  have old := Classical.byContradiction (fun h=>f (.inl h))
  have eq := Classical.byContradiction (fun h=>f (.inr h))
  refine ⟨old,?_⟩
  rw [(formula p live).1,amount,ite_eq_left old,eq]
  cases WordOrbit.raw x.line i <;> simp only [ParityGuard.move] <;> grind only
#print axioms preserved
#print axioms formula
end Salary
end WordRAM.Native.Low32

