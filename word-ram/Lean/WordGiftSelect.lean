import WordGiftAdjacent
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


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

def fetch8 (k : Nat) (e : Expr) : Expr := .load .gram (lit 8) (lit k) e
def moreE (r : Reg) := Expr.add (.reg r) (.reg .labels)
def check (key sender : Reg) := Tint.eq (fetch8 4 (moreE key)) (.reg sender)
def valE (key self : Reg) (s t : Nat) :=
  let z:=fetch8 18 (moreE key)
  Expr.test z .zero (iteE (Tint.eq z (moreE self)) (lit s) (lit t))
def which := iteE (check .inner .hit) (valE .inner .blk 1 2)
  (iteE (check .outer .blk) (valE .outer .hit 3 4) .zero)

theorem fetch8Read (c : Const ρ) (t : Reads Y ρ E n) (bound : k≤33) :
    Reads Y ρ (fetch8 k E) (get Y .gram 8 k n):=by
  obtain ⟨q,r,e⟩:=t
  refine ⟨_,.load (c.literal _ (by decide)) (c.literal _ (by omega)) r,?_⟩
  have h : ∀k:Nat,k≤33→1+2*(k:Int).natAbs=Tint.load (lit k):=by decide
  rw [fetch8,Tint.load,←h k bound]
  have j : Tint.load (lit 8)=17:=by decide
  rw [j];omega

theorem shifted (c : Const ρ) (r : atReg ρ B₀ n) (small : Small b (n+1)) :
    Reads Y ρ (moreE B₀) (n+1:Nat):=by
  rw [Int.natCast_add,Int.natCast_one]
  exact (Reads.reg r).added (Reads.reg c.one) (by unfold Fits;unfold Small at small;omega)

theorem equality (live : Relay.Live Y N A₀.s)
    (hi : A₀.s.g.role i=.plus) (c : Const ρ) (sr : atReg ρ B₀ (A₀.s.g.block i))
    (back : atReg ρ B₁ j) (lt : j<N) :
    Reads Y ρ (check B₀ B₁) (bit (decide (A₀.s.prev (A₀.s.g.block i)=some j))):=by
  have sp:=live.room _ hi
  have h:=fetch8Read (Y:=Y) c (shifted c sr sp) (k:=4) (by decide)
  have e:=live.toTable.read sp
  change get Y .gram 8 4 (A₀.s.g.block i+1)=(Relay.parent Y (A₀.s.g.block i):Int) at e
  rw [live.valid _ hi] at e
  have sm : Fits b ↑((A₀.s.prev (A₀.s.g.block i)).getD N):=by rw [←e];exact Subtype.property _
  rw [e] at h
  have u:=Reads.equal c h (.reg back) sm back.small
  cases y:A₀.s.prev (A₀.s.g.block i) with
  | none=>simpa [y,Nat.ne_of_gt lt,bit,check] using u
  | some d=>simpa [y,check] using u

def markAt (s : Frontline F P) (i L R : Nat) :=
  match s.mark (s.desk.s.g.block i) with
  | none=>0
  | some k=>if k=i then L else R

theorem picked (data : Marker.Stored Y s.line) (c : Const ρ) (mi : i∈s.line.desk.shelf.axes)
    (key : atReg ρ B₀ (s.line.desk.s.g.block i)) (self : atReg ρ B₁ i)
    (keyRoom : Small b (s.line.desk.s.g.block i+1)) (room : Small b (i+1))
    (l : I₀≤4) (r : J₀≤4) :
    Reads Y ρ (valE B₀ B₁ I₀ J₀) (markAt s.line i I₀ J₀):=by
  have h:=fetch8Read (Y:=Y) c (shifted c key keyRoom) (k:=18) (by decide)
  have e:=data _ mi
  unfold markAt valE
  rw [e] at h
  cases y:s.line.mark (s.line.desk.s.g.block i) with
  | none=>rw [y] at h;exact h.yes .zero
  | some k=>
    rw [y] at h e
    change get Y .gram 8 18 (s.line.desk.s.g.block i+1)=((k+1:Nat):Int) at e
    have sm : Fits b ↑(k+1:Nat):=by rw [←e];exact Subtype.property _
    change Reads Y ρ _ (k+1:Nat) at h
    dsimp only
    apply h.no (by omega)
    have t:=Reads.equal c h (shifted c self room) sm room
    have fee : ∀d:Nat,d≤4→1+2*(d:Int).natAbs≤Tint.load (lit d):=by decide
    apply t.ite
    · intro ok;have eq:=_root_.of_decide_eq_true ok;rw [ite_eq_left (by omega)]
      exact Reads.raw (c.literal _ (by omega)) (fee I₀ l)
    intro no;have ne:=_root_.of_decide_eq_false no;rw [ite_eq_right (by omega)]
    exact Reads.raw (c.literal _ (by omega)) (fee J₀ r)

def decideAt (s : Frontline F P) (i j : Nat) :=
  if s.desk.s.prev (s.desk.s.g.block i)=some j then markAt s i 1 2 else
  if s.desk.s.prev (s.desk.s.g.block j)=some i then markAt s j 3 4 else 0

theorem code (v : s.line.desk.LiveState sc) (meet : s.line.desk.meet=some (i,j))
    (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j) :
    let r:=s.line.desk.route s.line.mark (s.line.desk.indexedFork i j)
    let d:=decideAt s.line i j
    (d=0 ∧ r=.fuse) ∨ (d=1 ∧ r=.swing i j) ∨ (d=2 ∧ r=.scrub i j) ∨
    (d=3 ∧ r=.swing j i) ∨ (d=4 ∧ r=.scrub j i):=by
  rw [responds v meet same]
  unfold decideAt decision
  split
  · cases e:s.line.mark (s.line.desk.s.g.block i) <;> simp only [markAt,e,action] <;> simp
    split <;> simp <;> exact Classical.em _
  split
  · cases e:s.line.mark (s.line.desk.s.g.block j) <;> simp only [markAt,e,action] <;> simp
    split <;> simp <;> exact Classical.em _
  exact .inl ⟨rfl,rfl⟩


theorem evaluate (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (meet : s.line.desk.meet=some (i,j))
    (mark : Marker.Stored H.main s.line) (c : Const ρ)
    (a : atReg ρ .inner (s.line.desk.s.g.block i)) (l : atReg ρ .blk i)
    (b₀ : atReg ρ .outer (s.line.desk.s.g.block j)) (t : atReg ρ .hit j) :
    ∃p,Eval H.main ρ which (decideAt s.line i j) p ∧ p≤400:=by
  have v:=r.en.reached.authorized.1.state.mounted.st.armed.ready.live
  obtain ⟨_,x₀,y₀⟩:=(v.found meet).1
  have room:=(WordOrbit.Packed.high r.en.legal r.en.reached).2
  have si:=room i (v.live x₀)
  have sj:=room j (v.live y₀)
  have hi:=r.dir.hi
  have jn : Reads H.main ρ which (decideAt s.line i j):=by
    unfold which decideAt
    apply (equality r.live x₀ c a t sj).ite
    · intro yes; rw [ite_eq_left (_root_.of_decide_eq_true yes)]
      exact picked mark c (v.live x₀) a l (r.live.room _ x₀) (r.dir.cap.down (by omega)) (by decide) (by decide)
    intro no;rw [ite_eq_right (_root_.of_decide_eq_false no)]
    apply (equality r.live y₀ c b₀ l si).ite
    · intro yes;rw [ite_eq_left (_root_.of_decide_eq_true yes)]
      exact picked mark c (v.live y₀) b₀ t (r.live.room _ y₀) (r.dir.cap.down (by omega)) (by decide) (by decide)
    intro no';rw [ite_eq_right (_root_.of_decide_eq_false no')]
    exact .zero
  obtain ⟨p,e,fee⟩:=jn
  exact ⟨p,e,fee.trans (by decide)⟩

#print axioms picked
#print axioms code
#print axioms evaluate
end WordRAM.Native.Consult.Track
