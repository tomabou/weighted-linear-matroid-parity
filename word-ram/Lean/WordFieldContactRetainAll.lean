import WordFieldContactSeedEnter
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem stampExact (sc : Scalars P) (u : Input F P) (h : State N M P₀ J E x xs)
    (c : Bare N M A E x p J) (sel : Selected p (a.src p.row) (m (a.src p.row)) xs)
    (i : x.index 14=a.src p.row) (j : x.index 16=m (a.src p.row)) :
    ∃ y, Runs sc u (block stamp) x y 10 ∧ Frame N M J (J+7) x y ∧
      State N M P₀ (J+7) E y xs ∧ Bare N M A E y p J ∧ Card N M A y a m p J ∧ y.index (J+3)=x.index (J+3) := by
  let y := after sc x stamp
  have lo := h.floor
  have mid := h.rest
  have high := h.high
  have room := c.room
  have keep (k : Nat) (l : k≠47) (d : k<J+4 ∨ J+7≤k) : y.index k=x.index k := by
    have a : k≠J+4 := by omega
    have b : k≠J+5 := by omega
    have c : k≠J+6 := by omega
    simp [y,stamp,after,act,setI,put,h.cursor,l,a,b,c,show 47≠J+4 by omega,
      show 47≠J+5 by omega,show 47≠J+6 by omega]
  have frame : Frame N M J (J+7) x y :=
    ⟨fun k a _ b=>keep k (by omega) (by omega),rfl,rfl,rfl⟩
  have next : y.index 47=J+7 := by
    simp [y,stamp,after,act,setI,put,h.cursor,show 47≠J+4 by omega,
      show 47≠J+5 by omega,show 47≠J+6 by omega]
  have v : Bare N M A E y p J := c.keep (fun k a b=>keep k (by omega) (by omega))
  refine ⟨y,straight sc u x stamp,frame,h.move frame (by omega) next
    ((keep _ (by decide) (by omega)).trans h.scratch),v,v.fill sel h.bounded ?_ ?_ ?_,keep _ (by omega) (.inl (by omega))⟩
  · simp [y,stamp,after,act,setI,put,h.cursor,show 47≠J+4 by omega,
      show 47≠J+5 by omega,show J+4≠47 by omega,i]
  · simp [y,stamp,after,act,setI,put,h.cursor,show 47≠J+4 by omega,
      show 47≠J+5 by omega,show J+5≠47 by omega,show 16≠J+4 by omega,j]
  · simp [y,stamp,after,act,setI,put,h.cursor,show 47≠J+4 by omega,
      show 47≠J+5 by omega,show J+6≠47 by omega,show 27≠J+4 by omega,show 27≠J+5 by omega,h.scratch]

theorem stepExact (sc : Scalars P) (u : Input F P) (h : State N M P₀ J E x xs)
    (c : Bare N M A E x p J) (sel : Selected p (a.src p.row) (m (a.src p.row)) xs)
    (short : xs.length≤N) :
    ∃ y, Runs sc u step x y (31*N+27) ∧ Frame N M J (J+7) x y ∧
      State N M P₀ (J+7) E y xs ∧ Bare N M A E y p J ∧ Card N M A y a m p J ∧ y.index (J+3)=x.index (J+3) := by
  have low := h.floor
  have mid := h.rest
  have high := h.high
  obtain ⟨v,e,f,q,i,j⟩ := inspectRun sc u h c sel short
  obtain ⟨y,r,w,d,bare,card,ptr⟩ := stampExact sc u q (c.keep (fun k a _=>f.keep k (by omega)
    (by omega) (by omega))) sel i j
  exact ⟨y,(e.seq r).mono (by omega),f.trans w (by omega) (by omega),d,bare,card,
    ptr.trans (f.keep _ (by omega) (by omega) (by omega))⟩


#print axioms stepExact
end Seed
end PortTwin
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem walkExact (sc : Scalars P) (u : Input F P) (h : State N M P₀ J E x xs)
    (c : blanks N M A E x J ps) (cho : Chosen a m ps xs) (short : xs.length≤N)
    (len : E=J+7*ps.length) :
    ∃ y, Runs sc u walk x y (cost N ps.length) ∧ Frame N M J E x y ∧
      State N M P₀ E E y xs ∧ cards N M A y a m J ps ∧
      (∀j<ps.length,y.index (J+7*j+3)=x.index (J+7*j+3)) := by
  induction ps generalizing J x with
  | nil =>
    simp at len
    subst E
    have stop : test x (.le 48 47) := by rw [test,h.cursor,h.stop];omega
    exact ⟨x,(Runs.stop sc u stop step).mono (by simp [cost]),Frame.refl _,h,trivial,by simp⟩
  | cons p ps ih =>
    rw [List.length_cons] at len
    have low := h.floor
    have mid := h.rest
    have high := h.high
    have go : ¬test x (.le 48 47) := by rw [test,h.cursor,h.stop];omega
    have sel := cho p List.mem_cons_self
    obtain ⟨z,e,f,v,b,t,same⟩ := stepExact sc u h c.1 sel short
    obtain ⟨y,o,a',last,d,prior⟩ := ih v (c.2.keep (fun k l=>f.keep k (by omega)
      (by omega) (by omega))) (fun q m=>cho q (List.mem_cons_of_mem _ m)) (by omega)
    have keep := a'.all (by omega) high
    have r : Bare N M A E y p J := b.keep (fun k l j=>keep k l (by omega))
    refine ⟨y,(Runs.again go e o).mono ?_,f.trans a' (by omega) (by omega),last,
      ⟨r.fill sel h.bounded ((keep _ (by omega) (by omega)).trans t.origin)
        ((keep _ (by omega) (by omega)).trans t.image)
        ((keep _ (by omega) (by omega)).trans t.scratch),d⟩,?_⟩
    · unfold cost
      rw [List.length_cons,Nat.succ_mul ps.length]
      omega
    intro i hi
    cases i with
    | zero => exact (keep _ (by omega) (by omega)).trans same
    | succ i =>
      have l:i<ps.length:=by simpa using hi
      rw [show J+7*(i+1)+3=J+7+7*i+3 by omega, prior _ l]
      exact f.keep _ (by omega) (by omega) (by omega)

#print axioms walkExact
end Seed
end PortTwin
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}

open PortGauge.Reroll (control)
variable {Z T U W : Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem buildExact (sc : Scalars P) (p : Plan t u P₀ M A J x ps) (live : Live t u s x)
    (a₀ : Saved t u x (P₀+3*xs.length) (P₀+5*xs.length))
    (data : words (tape x) (P₀+3*xs.length) xs)
    (bounded : ∀e∈xs,e.1<physical u.n ∧ e.2<physical u.n)
    (short : 2*xs.length≤physical u.n) (sel : Chosen a m ps xs)
    (free : Vacant (eval s) ps) :
    ∃ y, Runs sc u (command t) x y (total (physical u.n) xs.length ps.length) ∧
      Done t u P₀ M J x y ps xs ∧ InputState t u s M A J y a m ps ∧
      (∀j<ps.length,y.index (J+7*j+3)=x.index (J+7*j+3)) := by
  have bot := PortGauge.Deck.floor t u.n
  have lo := p.bot
  have bank := p.bank
  have rest := p.rest
  have hi := p.start
  obtain ⟨v,b,l,saved,h,vend,keep⟩ := readRun sc a₀ live.live.factors.dim p.control lo (by omega)
    bank hi data bounded
  obtain ⟨w,r,f,d,c,ptr⟩ := walkExact sc u h (p.raw.keep
    (fun k a=>l.keep k (by omega) (by omega) (by omega))) sel (by omega) rfl
  obtain ⟨y,z,g,raw⟩ := restoreRun sc u d
  have stamp (k : Nat) (a : k<11 ∨ 49≤k) (b : k<P₀ ∨ M+physical u.n≤k)
      (e : k<J ∨ J+7*ps.length≤k) : y.index k=v.index k := (g.keep _ (by omega) (by omega)).trans
        (f.keep _ (by omega) (by omega) e)
  have safe : Seal t u P₀ M J (J+7*ps.length) x y := by
    refine ⟨?_,g.field.trans (f.field.trans l.field),g.val.trans (f.val.trans l.val),
      g.res.trans (f.res.trans l.res)⟩
    intro k a b q w j
    refine (stamp k a q j).trans ?_
    by_cases e : k<P₀ ∨ control t u.n+14≤k
    · exact l.keep k a b e
    exact keep k (by omega) (by omega)
  have save : Saved t u y J (J+7*ps.length) :=
    ⟨(stamp _ (by omega) (by omega) (by omega)).trans saved.cursor,
      (stamp _ (by omega) (by omega) (by omega)).trans saved.stop⟩
  have cards' : cards (physical u.n) M A y a m J ps :=
    c.move ⟨fun k a _=>g.keep k (by omega) (by omega),g.val⟩
  refine ⟨y,(b.seq r).seq z,⟨safe,(safe.keep _ (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans p.sentinel,save,raw,
    (stamp _ (by omega) (by omega) (by omega)).trans vend⟩,safe.input p live save cards' free,?_⟩
  intro j jm
  have i : control t u.n+14≤J+7*j+3 := by omega
  have up : M+physical u.n≤J+7*j+3 := by omega
  exact (g.keep _ (by omega) (.inr (by omega))).trans ((ptr _ jm).trans (l.keep _ (by omega) (by omega) (.inr i)))


#print axioms buildExact
end Seed
end PortTwin
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}

open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortChart.Exit (Harvest)
open StencilClipSpec (agrees)
open PeelArray (Block)
open RollCode (Tape)
variable {R C L : List Nat} {h : Harvest F P} {Y : Tape F}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortPivot (Bid)
open PortRoster (Roster)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v : Book F P} {r₀ : Roster}
  {q₀ : Bid} {pool : List Nat}

theorem enterRetain (sc : Scalars P) (hm : 0<u.m) (le : u.m≤u.n)
    (form : Form t u A J x h.board.newGates) (sel : Chosen (h.board.tags h.board.matching) h.board.matching h.board.newGates xs)
    (limit : ∀e∈xs,e.1<physical u.n ∧ e.2<physical u.n)
    (short : 2*xs.length≤physical u.n) (order : (flat xs).Perm (h.board.X++h.board.Y))
    (o : PortPeelABI.Output t s (physical u.n) (width u.n) (directory t u.n) (queueBase t u)
      xs (tape x) Y) (pc : Nat) (free : Vacant (eval s) h.board.newGates) :
    ∃ y, Runs sc u (command t) (pack x Y pc) y
      (total (physical u.n) xs.length h.board.newGates.length) ∧ Arrival t u s A J x y h ∧
      (∀j<h.board.newGates.length,y.index (J+7*j+3)=x.index (J+7*j+3)) := by
  have p := form.peeled hm le o.guard pc
  have old : Saved t u (pack x Y pc) (queueBase t u+3*xs.length) (queueBase t u+5*xs.length) :=
    ⟨o.first,o.archive.endWord⟩
  obtain ⟨y,z,d,site,ptr⟩ := buildExact sc (p.plan hm le) o.buffer old o.archive.data limit
    short sel free
  have raw := d.raw (p.plan hm le) short
  have f₀ := peelFrame form hm le o.guard pc
  have f₁ := d.frame hm le form.start
  refine ⟨y,z,⟨f₀.trans f₁,site,d.window hm le p,
    ⟨_,raw.strip order hm le form.start⟩,?_,?_,d.val⟩,?_⟩
  · intro i lo hi a b c
    have low := PortGauge.Deck.floor t u.n
    have bot := bottom t u.n
    have stop := scratchStop t u
    exact (d.keep i (by omega) (by omega) (by omega) b c).trans
      (o.guard.fixed i (by rw [←bot] at lo;exact lo) (Nat.lt_of_lt_of_le hi form.bound) a)
  · intro i l r
    exact (congrFun d.field i).trans (o.guard.field i l (Nat.lt_of_lt_of_le r form.bound))
  intro j jm
  have step := ptr j jm
  have a := form.start
  obtain ⟨n0,n1,n2⟩ := space t u hm le
  have n:PortChart.positions t u≤control t u.n:=Nat.le_trans n0 (Nat.le_trans n1 n2)
  have bot : key t u.n+2=archive t u.n := bottom t u.n
  have pos : archive t u.n≤PortChart.positions t u := by unfold PortChart.positions queueBase PortChart.flags;omega
  have b : J+7*j+3<A:=by have := form.stop;omega
  have below : PortChart.positions t u≤J+7*j+3:=by omega
  have arch := Nat.le_trans pos below
  exact step.trans (o.guard.fixed _ (by rwa [←bot] at arch)
    (Nat.lt_of_lt_of_le b form.bound) (.inr below))


#print axioms enterRetain
end Seed
end PortTwin

namespace WordRAM.FieldCPU.ContactSeed
open WordRAM Ordinary Native ParityCode ParityRectRun Lean.Grind
open PortTwin.Seed
open PortChart.Exit (Harvest)
open PortBill (physical)
open PortChart (tape queueBase)
open RollCode (pack Tape)
open StencilPivotQueue (Pairs)
open FiveStore (eval)
open FiveBound (width)
open ChartNative (code)
set_option maxRecDepth 8500
set_option maxHeartbeats 840000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P}
  {S : FiveStore.Store F} {X : Ctrl F P} {Y : Tape F} {xs : Pairs}
  {t : TensorBlocks.Table} {A J b f n ret : Nat}

theorem seedRetain (C : Codec F f) (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (ok : h.Contact sc u)
    (form : Form t u A J X h.board.newGates)
    (peeled : PortPeelABI.Output t S (physical u.n) (width u.n) (StencilStartup.directory t u.n) (queueBase t u)
      xs (tape X) Y)
    (only : ParityNonzero.Only (eval S) h.board.X h.board.Y h.board.matching)
    (bounds : ∀i∈h.board.X++h.board.Y,i<physical u.n)
    (exactPairs : xs.Perm (h.board.X.map (fun i=>(i,h.board.matching i))))
    (slots : 5*h.board.X.length+1≤2*physical u.n)
    (free : PortTwin.Vacant (eval S) h.board.newGates)
    (pre : Start (code (command t) front ret back) u (pack X Y front.length) n)
    (retOk : ret≤n)
    (room : Small b (n+total (physical u.n) h.board.X.length h.board.newGates.length)) :
    ∃ y j,Run C ⟨Ordinary.image b C u,weights⟩ (code (command t) front ret back)
      (state C H (pack X Y front.length)) (.step (state C H (jump y ret))) j ∧
      j≤total (physical u.n) h.board.X.length h.board.newGates.length+1 ∧
      Arrival t u S A J X (jump y ret) h ∧
      (∀i<h.board.newGates.length,y.index (J+7*i+3)=X.index (J+7*i+3)) ∧
      Start (code (command t) front ret back) u (jump y ret) (n+total (physical u.n) h.board.X.length h.board.newGates.length) := by
  have len : xs.length=h.board.X.length:=exactPairs.length_eq.trans (List.length_map ..)
  obtain ⟨order,lim⟩:=restoredOld ok.exact.2.2.2.1 only bounds exactPairs
  obtain ⟨y,k,o,ptr⟩:=enterRetain sc legal.1 legal.2.1 form (PortTwin.allSelected ok exactPairs)
    lim (by omega) order peeled front.length free
  rw [len] at k
  obtain ⟨j,fee,last,run⟩:=ChartNative.run C H weights front back ret _ (commandClean t) k pre room
  have grow (v : Nat) (hi : v≤n+j) : v≤n+total (physical u.n) h.board.X.length h.board.newGates.length := by omega
  exact ⟨y,j+1,run,by omega,o.move _,ptr,⟨⟨by change ret≤_;omega,fun i=>grow _ (last.moves.2 i)⟩,
    grow _ last.prog,grow _ last.rows,grow _ last.pairs,grow _ last.columns⟩⟩

#print axioms seedRetain
end WordRAM.FieldCPU.ContactSeed
