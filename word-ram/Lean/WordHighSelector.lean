import WordHighAlias
import WordGaugeStation
import WordGaugeMarkerPass
namespace WordRAM.Native.Virtual.Feed
open Ordinary WordGram Lean.Grind
open WordRAM.Alias (Registry)
open WordWide (lit)
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open Low32 (Const)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1600000
variable {b f r w m i j n K s p N t l q : Nat} {ρ : Env b} {h g : Mem b}
  {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {H D J : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {L R : Nat→Nat} {V:Store} {M:Nat→Int}


open Low32.Chrono Low32.Chrono.Tint
open Low32.Ingest (bit dir)
open ParityCode ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit.Address (axes)
open WordClockMin (role)
open WordOrbit.Raw.Affine (boss)
open Centers (addressPair)
variable {P:Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:Sheet F P} {sc:Scalars P} {u:Input F P} {z:Nat→Nat} {base:Nat}
  {e e':Expr} {a:Bool} {b₁ b₂:Int}

structure Map where
  name:Nat→Nat
  tag:Nat→Nat
  center:Nat→Nat
  half:Nat→Nat
  full:Nat→Nat
  base:Nat
  origin:Nat

variable {A:Map}

def entry (x:Sheet F P) (A:Map) (i:Nat):Nat×Nat:=
  if role x i=.plus then (A.half i,0) else
    if role x i=.idle then addressPair x A.base A.tag A.center i else (0,0)

def second (x:Sheet F P) (A:Map) (i:Nat):Nat:=
  if role x i=.plus then A.full i else 0

structure Slots (h:Mem b) (N m:Nat) (x:Sheet F P) (A:Map):Prop where
  fixed:get h .gram 13 0 3=A.base
  origin:get h .gram 13 0 1=A.origin
  active:Present h N (axes x)
  bound:∀i∈axes x,i<N ∧ A.name i<N
  fwd:∀i∈axes x,get h .gram 8 13 i=A.name i
  inv:∀i∈axes x,get h .gram 8 12 (A.name i)=i
  plus:∀i∈axes x,get h .gram 8 15 i=bit (decide (role x i=.plus))
  idle:∀i∈axes x,get h .gram 8 16 i=bit (decide (role x i=.idle))
  block:∀i∈axes x,get h .gram 8 0 i=(x.line.desk.s.g.block i+1:Nat)
  marks:Marker.Stored h x.line
  send:∀i∈axes x,role x i=.plus →
    get h .gram 13 (i+1) 2=A.half i ∧ get h .gram 13 (i+1) 1=A.full i
  raw:∀i∈axes x,role x i=.idle → i=boss x i → get h .gram 13 (i+1) 0=A.tag i
  affine:∀i∈axes x,role x i=.idle → i≠boss x i →
    get h .gram 13 (boss x i+1) 3=A.center (boss x i)
  valid:∀i∈axes x,(entry x A i).1<m ∧ (entry x A i).2<m ∧ second x A i<m
  value:A.origin<m

def keep (h g:Mem b) := ∀p,Small b p→p≠26→∀i j,get g .gram p i j=get h .gram p i j
theorem Slots.move (s:Slots h N m x A) (fr:keep h g) (sm:Small b 66):
    Slots g N m x A:=by
  have a:=fr 8 (sm.down (by decide)) (by decide)
  have b:=fr 13 (sm.down (by decide)) (by decide)
  exact ⟨(b 0 3).trans s.fixed,(b 0 1).trans s.origin,fun i hi=>(a 3 i).trans (s.active i hi),s.bound,
    fun i hi=>(a _ _).trans (s.fwd _ hi),fun i hi=>(a _ _).trans (s.inv _ hi),
    fun i hi=>(a _ _).trans (s.plus _ hi),fun i hi=>(a _ _).trans (s.idle _ hi),
    fun i hi=>(a _ _).trans (s.block _ hi),fun i hi=>(a _ _).trans (s.marks _ hi),
    fun i hi pl=>⟨(b _ _).trans (s.send _ hi pl).1,(b _ _).trans (s.send _ hi pl).2⟩,
    fun i hi it eq=>(b _ _).trans (s.raw _ hi it eq),
    fun i hi it ne=>(b _ _).trans (s.affine _ hi it ne),s.valid,s.value⟩

def peek (n:Nat) (e:Expr):Expr:=.load .gram (lit 13) e (lit n)
def direct:Expr:=.add (.reg .inner) (.reg .labels)
def root:Expr:=Double.read 18 (readAt 0)
def key:Expr:=.test root direct root
def separate:Expr:=.add direct (.mul (.reg .scale) key)
def body:Expr:=.add (peek 3 .zero) (.reg .inner)
def leftE:Expr:=.test (readAt 15) (.test (readAt 16) .zero (.test separate .zero body)) (peek 2 direct)
def rightE:Expr:=.test (readAt 16) .zero (.test separate (peek 0 direct) (peek 3 key))
def fullE:Expr:=.test (readAt 15) .zero (peek 1 direct)

theorem readPrice (c:Const ρ) (n:Nat) (hn:n≤4) (d:Reads h ρ e i):
    Reads h ρ (peek n e) (get h .gram 13 i n):=by
  obtain ⟨_,ex,le⟩:=d
  have litN:load (lit n)=1+2*n:=by revert n;decide
  refine .raw (.load (c.literal _ (by decide)) ex (c.literal _ (by omega))) ?_
  rw [peek,load,litN,show load (lit 13)=27 by decide];omega

theorem who (s:Slots h N m x A) (c:Const ρ) (si:atReg ρ .inner i) (mi:i∈axes x)
    (sz:Small b N) (rd:Ready sc u x):
    Reads h ρ direct (i+1:Nat) ∧ Reads h ρ key (boss x i+1:Nat) ∧
    Reads h ρ separate (((i+1:Nat):Int)-(boss x i+1:Nat)):=by
  have di:Small b (i+1):=sz.down (s.bound i mi).1
  have a:Reads h ρ direct (i+1:Nat):=by rw [Int.natCast_add];exact (Reads.reg si).added (.reg c.one) di
  have v:=read8 (h:=h) c si (p:=0) (by decide)
  rw [s.block _ mi] at v
  have w:=Station.access c (j:=18) (by decide) v
  rw [s.marks _ mi] at w
  have next:Reads h ρ key (boss x i+1:Nat) ∧ Small b (boss x i+1):=by
    unfold boss
    cases e:x.line.mark (x.line.desk.s.g.block i) with
    | none=>rw [e] at w;exact ⟨w.yes a,di⟩
    | some d=>
      rw [e] at w
      have sn:Small b (d+1):=sz.down (s.bound d (rd.state.mounted.st.escrow.marks _ _ e).1).1
      change Reads h ρ root (d+1:Nat) at w
      exact ⟨w.no (by omega) w,sn⟩
  exact ⟨a,next.1,Reads.diff c a next.1 di next.2⟩

theorem rowRead (s:Slots h N m x A) (c:Const ρ) (si:atReg ρ .inner i) (mi:i∈axes x)
    (sz:Small b N) (sm:Small b m) (rd:Ready sc u x):
    Reads h ρ leftE (entry x A i).1 ∧ Reads h ρ rightE (entry x A i).2 ∧
    Reads h ρ fullE (second x A i):=by
  obtain ⟨d,k,y⟩:=who s c si mi sz rd
  have pl:=read8 (h:=h) c si (p:=15) (by decide)
  have it:=read8 (h:=h) c si (p:=16) (by decide)
  rw [s.plus _ mi] at pl
  rw [s.idle _ mi] at it
  have e:=s.valid i mi
  cases q:role x i with
  | plus=>
    simp [q,bit,entry,second] at pl it ⊢
    obtain ⟨u,v⟩:=s.send i mi q
    rw [←u,←v]
    exact ⟨pl.no (by decide) (readPrice c _ (by decide) d),it.yes .zero,pl.no (by decide) (readPrice c _ (by decide) d)⟩
  | minus=>
    simp [q,bit,entry,second] at pl it ⊢
    exact ⟨pl.yes (it.yes .zero),it.yes .zero,pl.yes .zero⟩
  | idle=>
    simp [q,bit,entry,second] at pl it e ⊢
    by_cases eq:i=boss x i
    · rw [show ((i+1:Nat):Int)-(boss x i+1:Nat)=0 by omega] at y
      rw [addressPair,ite_eq_left eq]
      have a:=s.raw _ mi q eq
      rw [←a]
      exact ⟨pl.yes (it.no (by decide) (y.yes .zero)),it.no (by decide) (y.yes (readPrice c _ (by decide) d)),pl.yes .zero⟩
    have ne:((i+1:Nat):Int)-(boss x i+1:Nat)≠0:=by omega
    rw [addressPair,ite_eq_right eq] at e ⊢
    have v:=readPrice (h:=h) c 3 (by decide) (show Reads h ρ .zero (0:Nat) from .zero)
    rw [s.fixed] at v
    have w:Reads h ρ body (A.base+i:Nat):=by
      rw [Int.natCast_add];exact v.added (.reg si) (sm.down (Nat.le_of_lt e.1))
    have z:=readPrice c 3 (by decide) k
    rw [s.affine _ mi q eq] at z
    exact ⟨pl.yes (it.no (by decide) (y.no ne w)),it.no (by decide) (y.no ne z),pl.yes .zero⟩

#print axioms rowRead
end WordRAM.Native.Virtual.Feed
