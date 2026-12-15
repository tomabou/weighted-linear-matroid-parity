import WordGaugeLeg
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Trail
open WordOrbit.Parent Double BoardCalendar BoardWalk
open Relay (key parent Table putKey)
variable {q₀ : Tiles} {t₀ v e z : Nat} {G : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}


inductive Chain (q : Tiles) : Nat→Nat→Legs→Prop
  | last {i j : Nat} : Chain q i j [(i,j)]
  | next {i j p : Nat} {xs : Legs} (neq : j≠p) (z : Chain q (q.mate j) p xs) : Chain q i p ((i,j)::xs)

theorem terminal (h : Route (Driven q₀ pool) (q₀.Join G) e p xs) : q₀.key p∈BoardWalk.keys q₀.key xs := by
  induction h with
  | one v=>simp [BoardWalk.keys,v.1.1]
  | step _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem chain (h : Route (Driven q₀ pool) (q₀.Join G) e p xs)
    (d : (BoardWalk.keys q₀.key xs).Nodup) : Chain q₀ e p xs := by
  induction h with
  | one=>exact .last
  | @step i j y z xs v w h ih=>
    have eq : q₀.mate j=y:=w.2.2.2.2.2.2.1
    have nd:=List.nodup_cons.mp (show (q₀.key i::BoardWalk.keys q₀.key xs).Nodup from d)
    have ne : j≠z:=by
      intro e;apply nd.1;rw [←v.1.1,e];exact terminal h
    rw [←eq] at ih
    exact .next ne (ih nd.2)

def Same (b : Nat) (f a : Nat→Nat) := ∀j,Small b (j+1)→f j=a j
theorem Same.same (f : Nat→Nat) : Same b f f:=fun _ _=>rfl
theorem Same.more (m : Same b f a) :
    Same b (WordOrbit.Parent.set f i r) (WordOrbit.Parent.set a i r):=by
  intro j sj;unfold WordOrbit.Parent.set;rw [m _ sj]

theorem iterate (a : Const ρ) (end_ : atReg ρ .width p)
    (ch : Chain q₀ i p xs) (m : Map h q₀ f xs p) (s : Slot h i r)
    (tbl : Relay.Table h) (old : Nat→Nat) (same : Same b (parent h) old)
    (tape : Steps out ρ .inner step k h (1+k*582)) (len : xs.length≤n) (cap : Small b (k+n)) :
    ∃z,Steps out ρ .inner step (k+n) z (1+(k+n)*582) ∧ Delta h z ∧ Relay.Table z ∧
      Same b (parent z) (update old (script f r xs)) := by
  induction n generalizing h i k r xs old with
  | zero=>cases ch <;> simp at len
  | succ n ih=>
    have cc : Const (bind ρ .inner k):=⟨a.one,a.neg,a.space⟩
    have ee : atReg (bind ρ .inner k) .width p:=end_
    have gl : Small b (k+1+n):=cap.down (by omega)
    have one {z : Mem b} (u : Exec h (bind ρ .inner k) step z 579) :
        Steps out ρ .inner step (k+1) z (1+(k+1)*582):=by
      rw [show 1+(k+1)*582=1+k*582+579+3 by omega]
      exact .step tape (cap.down (by omega)) u
    rw [show k+(n+1)=k+1+n by omega]
    cases ch with
    | @last i j=>
      obtain ⟨o,run,fr,to,mo,slot,eq⟩:=turn cc ee m (List.mem_cons_self ..) s tbl
      have now : Same b (parent o) (WordOrbit.Parent.set old (f i) r):=by
        intro j sj;rw [eq _ sj];exact same.more _ sj
      have hslot : Slot o i r:=by simpa [forward,back] using slot
      cases n with
      | zero=>exact ⟨o,one run,fr,to,now⟩
      | succ n=>
        have sz : [(i,p)].length≤n+1:=Nat.succ_le_succ (Nat.zero_le _)
        obtain ⟨z,op,delta,tz,w⟩:=ih .last mo hslot to _ now (one run) sz gl
        refine ⟨z,op,fr.trans delta,tz,?_⟩
        intro c sm
        rw [w _ sm];simp [script,update,WordOrbit.Parent.set];grind
    | @next i j p xs ne h=>
      obtain ⟨o,run,fr,to,mo,slot,eq⟩:=turn cc ee m (List.mem_cons_self ..) s tbl
      have now : Same b (parent o) (WordOrbit.Parent.set old (f i) r):=by
        intro j sj;rw [eq _ sj];exact same.more _ sj
      have hslot : Slot o (q₀.mate j) j:=by simpa [forward,back,ne] using slot
      have rest : Map o q₀ f xs p:=⟨fun _ _ t=>mo.data _ _ (List.mem_cons_of_mem _ t),
        fun _ _ t=>mo.next _ _ (List.mem_cons_of_mem _ t)⟩
      obtain ⟨z,op,delta,tz,w⟩:=ih h rest hslot to _ now (one run) (Nat.le_of_succ_le_succ len) gl
      exact ⟨z,op,fr.trans delta,tz,w⟩

#print axioms iterate
end Trail
end WordRAM.Native.Low32.Chrono
