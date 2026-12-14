import PortChartGaugePolishHalf
import PortTwinLoop

/-! Executable forward and reverse traversals, with exactly two charged rank edits per visited gate, including arbitrary automatic materializations. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Polish
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate Pivot useR useC coeffR coeffC)
open ParityInsertFlow (rows cols)
open FiveStoreBudget (tick)
open PortTwin (Cursor)
variable {g : Gate Nat} {gs : List (Gate Nat)} {col : Bool}

def list (N M A : Nat) (x : Ctrl F P) : Nat→List (Gate Nat)→Prop
  | _,[] => True
  | j,p::ps => Card N M A x p j ∧ list N M A x (j+7) ps

theorem list.move (c : list N M A x J gs) (h : Still (M+N) A x y) :
    list N M A y J gs := by
  induction gs generalizing J with
  | nil => trivial
  | cons p ps ih => exact ⟨c.1.keep h,ih c.2⟩

theorem list.append {ls : List (Gate Nat)}
    (f : list N M A x B gs) (r : list N M A x (B+7*gs.length) ls) :
    list N M A x B (gs++ls) := by
  induction gs generalizing B with
  | nil => simpa using r
  | cons p ps ih =>
    rw [List.length_cons,show B+7*(ps.length+1)=B+7+7*ps.length by omega] at r
    exact ⟨f.1,ih f.2 r⟩

theorem list.last (c : list N M A x B (gs++[g])) :
    list N M A x B gs ∧ Card N M A x g (B+7*gs.length) := by
  induction gs generalizing B with
  | nil => exact ⟨trivial,by simpa using c.1⟩
  | cons p ps ih =>
    obtain ⟨d,e⟩ := ih c.2
    exact ⟨⟨c.1,d⟩,by rw [List.length_cons,show B+7*(ps.length+1)=B+7+7*ps.length by omega];exact e⟩

theorem list.twin {tags : ParityInstall.Tags Nat} {m : Nat→Nat}
    (c : PortTwin.cards N M A x tags m J gs) : list N M A x J gs := by
  induction gs generalizing J with
  | nil => trivial
  | cons p ps ih => exact ⟨fromTwin c.1,ih c.2⟩

def decrease : List Atom := [.dec 41,.dec 41,.dec 41,.dec 41,.dec 41,.dec 41,.dec 41,.save 40 41]

def amount (a : Recipe .rect (2*l) (4*l+1)) (n count j : Nat) :=
  count*(2*halfFee a n 0+10)+PortTwin.expense a n j

def pair (a : Recipe .rect (2*l) (4*l+1)) := half a false ;;ₚ half a true
def fwd (a : Recipe .rect (2*l) (4*l+1)) := loop (.le 42 41) (pair a ;;ₚ block PortTwin.inc)
def revs (a : Recipe .rect (2*l) (4*l+1)) := loop (.le 41 42) (block decrease ;;ₚ pair a)

theorem amount_one (a : Recipe .rect (2*l) (4*l+1)) (n i j : Nat) :
    amount a n 1 (i+j)=halfFee a n i+halfFee a n j+8+2 := by
  unfold amount PortTwin.expense halfFee PortGauge.amount StencilEdit.fee
  rw [Nat.add_mul,Nat.one_mul,Nat.zero_mul]
  omega

theorem amount_add (a : Recipe .rect (2*l) (4*l+1)) (n l k i j : Nat) :
    amount a n (l+k) (i+j)=amount a n l i+amount a n k j := by
  unfold amount PortTwin.expense;rw [Nat.add_mul,Nat.add_mul];omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem back (sc : Scalars P) (h : Cursor t u s M A (J+7) E x) :
    ∃ y, Runs sc u (block decrease) x y 8 ∧ Guard t u M A x y ∧ Cursor t u s M A J E y := by
  let y := after sc x decrease
  have lo := Deck.floor t u.n
  have f : x.index 40=key t u.n := h.anchor.index
  have v : x.index 41=J+7 := h.anchor.cursor
  have step : y.index (key t u.n)=J := by
    simp [y,decrease,after,act,setI,put,f,v]
  have eq (i : Nat) (a : i≠key t u.n) (b : i≠41) : y.index i=x.index i := by
    simp [y,decrease,after,act,setI,put,f,a,b]
  have changes : Changes t u M x y := ⟨fun i l d _=>eq _ d (by omega),rfl,rfl,rfl⟩
  have pass := changes.guard h.gap
  refine ⟨y,straight sc u x decrease,pass,pass.gap h.gap,changes.buffer h.gap h.live,
    ⟨step,(eq _ (by omega) (by omega)).trans h.saved.stop⟩,
    (eq 40 (by omega) (by decide)).trans f,?_,(eq 42 (by omega) (by decide)).trans h.anchor.stop⟩
  simp [y,decrease,after,act,setI,put,f,v,show 41≠key t u.n by omega]

theorem forward (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (h : Cursor a.tab u s M A J (J+7*gs.length) x)
    (c : list (physical u.n) M A x J gs) (ok : ParityPeelPass.legal (eval s) gs) :
    ∃ y s₂ j,Runs sc u (fwd a) x y (amount a u.n gs.length j+1) ∧
      eval s₂=ParityPeelPass.run (eval s) gs ∧
      j*width u.n+FiveStore.width s₂≤FiveStore.width s+2*gs.length ∧
      Guard a.tab u M A x y ∧ Cursor a.tab u s₂ M A (J+7*gs.length) (J+7*gs.length) y := by
  induction gs generalizing s J x with
  | nil =>
    have stop : test x (.le 42 41) := by rw [test,h.anchor.stop,h.anchor.cursor];simp
    exact ⟨x,s,0,(Runs.stop sc u stop (pair a ;;ₚ block PortTwin.inc)).mono (by omega),
      rfl,by simp,Guard.refl _,by simpa using h⟩
  | cons p ps ih =>
    have start : ¬test x (.le 42 41) := by rw [test,h.anchor.stop,h.anchor.cursor,List.length_cons];omega
    obtain ⟨q,b,i,j,go,spec,bud,f,cur⟩ := pairRun a sc h c.1 ok.1
    obtain ⟨w,r,g,next⟩ := PortTwin.progress sc cur
    have pass := f.trans g
    have endAt : J+7*(p::ps).length=J+7+7*ps.length := by rw [List.length_cons];omega
    rw [endAt] at next
    obtain ⟨y,e,k,rest,matrix,spent,last,post⟩ :=
      ih next (list.move c.2 (pass.still h.gap)) (by rw [spec];exact ok.2)
    refine ⟨y,e,i+j+k,(Runs.again start (go.seq r) rest).mono ?_,?_,?_,pass.trans last,?_⟩
    · rw [List.length_cons,Nat.add_comm ps.length,amount_add,amount_one];omega
    · rw [matrix,spec];rfl
    · rw [Nat.add_mul,List.length_cons];omega
    rw [endAt];exact post

theorem backward (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (h : Cursor a.tab u s M A (B+7*gs.length) B x)
    (c : list (physical u.n) M A x B gs.reverse) (ok : ParityPeelPass.legal (eval s) gs) :
    ∃ y s₂ j,Runs sc u (revs a) x y (amount a u.n gs.length j+1) ∧
      eval s₂=ParityPeelPass.run (eval s) gs ∧
      j*width u.n+FiveStore.width s₂≤FiveStore.width s+2*gs.length ∧
      Guard a.tab u M A x y ∧ Cursor a.tab u s₂ M A B B y := by
  induction gs generalizing s x with
  | nil =>
    have stop : test x (.le 41 42) := by rw [test,h.anchor.stop,h.anchor.cursor];simp
    exact ⟨x,s,0,(Runs.stop sc u stop (block decrease ;;ₚ pair a)).mono (by omega),
      rfl,by simp,Guard.refl _,by simpa using h⟩
  | cons p ps ih =>
    have start : ¬test x (.le 41 42) := by rw [test,h.anchor.stop,h.anchor.cursor,List.length_cons];omega
    rw [List.reverse_cons] at c
    obtain ⟨rest,hp⟩ := list.last c
    rw [List.length_reverse] at hp
    rw [List.length_cons,show B+7*(ps.length+1)=B+7*ps.length+7 by omega] at h
    obtain ⟨w,r,f,next⟩ := back sc h
    obtain ⟨q,b,i,j,go,spec,bud,g,cur⟩ := pairRun a sc next (hp.keep (f.still h.gap)) ok.1
    have pass := f.trans g
    obtain ⟨y,e,k,run,matrix,spent,last,post⟩ :=
      ih cur (list.move rest (pass.still h.gap)) (by rw [spec];exact ok.2)
    refine ⟨y,e,i+j+k,(Runs.again start (r.seq go) run).mono ?_,?_,?_,pass.trans last,post⟩
    · rw [List.length_cons,Nat.add_comm ps.length,amount_add,amount_one];omega
    · rw [matrix,spec];rfl
    rw [Nat.add_mul,List.length_cons];omega

#print axioms forward
#print axioms backward
end Polish
end PortGauge
