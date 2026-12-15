import WordClockAgenda
import WordCPUFork
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

structure Program (b start stop pc:Nat) (prog:List Code) : Prop where
  read:Lines b start (reader stop pc) prog
  loop:Lines b pc (Merge.code pc start) prog
  finish:Small b stop

def job (p q a l:Nat) := [p,p+a,q,p+a,p+l]

def agenda : Nat→Nat→Nat→Nat→List Nat
  | 0,_,_,_=>[]
  | d+1,p,q,n=>
    let a:=n/2
    agenda d q p a ++ agenda d (q+a) (p+a) (n-a) ++ job p q a n

def seed : Nat→Nat→Nat→Nat
  | 0,_,q=>q
  | d+1,p,q=>seed d q p

theorem seed_shift (d p q a:Nat) : seed d (p+a) (q+a)=seed d p q+a:=by
  induction d generalizing p q with
  | zero=>rfl
  | succ d ih=>exact ih q p

theorem agenda_size (d p q n:Nat) : (agenda d p q n).length+5=5*(2^d):=by
  induction d generalizing p q n with
  | zero=>rfl
  | succ d ih=>
    rw [agenda,Nat.pow_succ]
    simp only [List.length_append,show ∀p q a n,(job p q a n).length=5 from fun _ _ _ _=>rfl]
    have:=ih q p (n/2)
    have:=ih (q+n/2) (p+n/2) (n-n/2)
    omega

def Steps (C:Codec F f) (I:InputROM b f) (prog:List Code)
    (σ:State b f) (H:File b) (τ:State b f) (Y:File b) (k:Nat) :=
  (σ=τ ∧ H=Y ∧ k=0) ∨ Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) k

variable {Y Z:File b} {υ:State b f} {h t:Nat}
theorem Steps.append (s:Steps C I prog σ H τ Y h) (z:Steps C I prog τ Y υ Z t) :
    Steps C I prog σ H υ Z (h+t):=by
  rcases s with ⟨rfl,rfl,rfl⟩|s
  · rw [Nat.zero_add];exact z
  rcases z with ⟨rfl,rfl,rfl⟩|z
  · exact .inr s
  exact .inr (s.append z)

structure Tape (σ:State b f) (start base:Nat) (ns:List Nat) : Prop extends Raw σ base ns where
  pc:σ.pc.val=start
  limit:index σ 12=base+ns.length

structure Area (b bound p q n:Nat) : Prop where
  left:bound≤p
  right:bound≤q
  lo:Small b (p+n)
  hi:Small b (q+n)
  split:p+n≤q ∨ q+n≤p

structure Frame (σ τ:State b f) (p q n:Nat) : Prop where
  keep:∀i,Small b i→(i<6 ∨ 11<i)→(i<p ∨ p+n≤i)→(i<q ∨ q+n≤i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

variable {ns:List Nat} {p:Nat}

theorem scheduled (L:Program b start stop pc prog)
    (ready:Tape σ start base (job p q xs.length n++ns))
    (region:Area b (base+(job p q xs.length n++ns).length) p q n)
    (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (bids:ReadyClock sc u x)
    (len:xs.length+ys.length=n)
    (ax:Loaded σ p name xs) (ay:Loaded σ (p+xs.length) name ys)
    (hx:xs⊆raw x lane sideBit) (hy:ys⊆raw x lane sideBit) :
    ∃τ Y cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) cost ∧ Tape τ start (base+5) ns ∧
      Loaded τ q name (xs.merge ys (compareBy (bankKey x lane))) ∧
      Equipped x lane sideBit Y name mapping m r w (grand u) K V M sc ∧
      Frame σ τ p q n ∧ cost≤12+mergeFee r w n := by
  have low:=ready.lo
  have lim:=ready.limit
  have atL:=region.left
  have atR:=region.right
  have cap:=region.lo
  have out:=region.hi
  have gap:=region.split
  simp only [List.length_append,show (job p q xs.length n).length=5 by rfl] at lim atL atR
  have more:index σ 11<index σ 12:=by rw [ready.head];omega
  have pcOK:Small b pc:=L.loop.cap.down (Nat.le_add_right _ _)
  obtain ⟨s,e,a,fresh⟩:=read_run (C:=C) (I:=I) (H:=H) L.read ready.pc pcOK more
    (show Raw σ base (p::(p+xs.length)::q::(p+xs.length)::(p+n)::ns) from ready.toRaw)
  have left:Deck s 6 name xs n:=by
    refine ⟨by rw [a.left];omega,by rw [a.left,show 6+3=9 by decide,a.half],
      by rw [a.left,a.target];omega,?_⟩
    rw [a.left]
    intro d i hit
    have lt:d<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [a.keep _ (cap.down (by omega)) (by omega)]
    exact ax d i hit
  have right:Deck s 7 name ys n:=by
    refine ⟨by rw [a.right];omega,by rw [a.right,show 7+3=10 by decide,a.finish];omega,
      by rw [a.right,a.target];omega,?_⟩
    rw [a.right]
    intro d i hit
    have lt:d<ys.length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [a.keep _ (cap.down (by omega)) (by omega)]
    exact ay d i hit
  obtain ⟨τ,Y,t,run,result,after,bill⟩:=merge_run (C:=C) (I:=I) L.loop
    (L.read.cap.down (Nat.le_add_right _ _)) bids a.atPc
    (by rw [a.target];omega) (by rw [a.target];exact out) eq len left right hx hy
  have endDst:=a.target
  have small:Small b (base+5+ns.length):=fresh.hi
  refine ⟨τ,Y,_,e.append run,⟨⟨fresh.lo,fresh.hi,?_,?_⟩,result.endPC,?_⟩,
    by rw [←a.target];exact result.output,after,⟨?_,result.matrix.trans a.data,
      result.result.trans a.out⟩,Nat.add_le_add_left bill 12⟩
  · rw [result.keep 11 (small.down (by omega)) (by decide) (by decide) (by decide) (by omega)]
    exact fresh.head
  · intro d i hit
    have step:d<ns.length:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [result.keep _ (small.down (by omega)) (by omega) (by omega) (by omega) (by omega)]
    exact fresh.cells _ _ hit
  · rw [result.keep 12 (small.down (by omega)) (by decide) (by decide) (by decide) (by omega),
      a.keep 12 (small.down (by omega)) (by decide)]
    omega
  intro i si scratch _ disj
  rw [result.keep _ si (by omega) (by omega) (by omega) (by omega)]
  exact a.keep i si scratch

#print axioms scheduled
end Clock.Agenda
end WordAudit

