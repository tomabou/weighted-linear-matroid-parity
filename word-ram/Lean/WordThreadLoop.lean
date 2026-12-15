import WordThreadStep
import WordThreadCursor

/-! Full first-success Desk.probe loop. Each high partner record holds
precisely three addresses (the partner header and the two Gram labels).
No branch bits or pair addresses are stored. All dynamic fields, including
cursor increments, sender lookups and the nonzero test, are executed. -/
namespace WordRAM.Native.Consult
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}



variable {Y Z : Tape F} {l gatePc exit stage : Nat} {js : List Nat}

/-- The roster cursor at 27 may move. Every other high word is frozen. -/
def Same (X Y : Tape F) := ∀ t≥28, Y.ix t=X.ix t

theorem Header.move (p : Header b n X s.line name i l) (lo : 28≤l)
    (hi : n≤stage) (same : Same X Y) : Header b stage Y s.line name i l := by
  refine ⟨p.base,Nat.le_trans p.endAt hi,p.cap,(same l lo).trans p.block,?_,
    (same (l+2) (by omega)).trans p.label,Nat.le_trans p.limit hi⟩
  rw [same (l+1) (by omega)];exact p.row

/-- Static loading criterion for the sender tree. It quantifies only
over the contents of the unused low scratch registers. -/
def LoadedTree (X : Tape F) (b f base m : Nat) (tree : Tree) :=
  ∀ ρ : State b f, (∀ l, 28≤l → Small b l → index ρ l = X.ix l) →
    Wired ρ base m (X.ix 28) tree

structure Listing (h : Enabled T sc inp s) (X : Tape F)
    (role : Role) (o : Nat→Int) (xs : List Cell) (owner : Cell→Nat)
    (dec : Coord→Option Nat) (R w : Nat) (M : Nat→Int) (V : Store)
    (name : Nat→Nat) (b n m : Nat) (l j : Nat) : Prop where
  mem : j ∈ s.line.desk.shelf.axes
  lo : 28≤l
  endAt : l+3≤n
  partner : Header b n X s.line name j (X.ix l)
  beyond : 28≤X.ix l
  left : X.ix (l+1)<m
  right : X.ix (l+2)<m
  view : ∃ vv, View h role j o vv xs owner dec R w M V (X.ix (l+1)) (X.ix (l+2))

def ListOK (entry : Nat → Nat → Prop) (X : Tape F) (n : Nat) : Nat → List Nat → Prop
  | l, [] => 28≤l ∧ l≤n ∧ X.ix l=0
  | l, j::js => entry l j ∧ ListOK entry X n (l+3) js

structure Sequence (a : RollKernel.Recipe .rect (2*k) (4*k+1))
    (b gatePc pc hit emptyPc ret exit : Nat) (prog : List Code) : Prop where
  full : Layout a b pc hit (emptyPc+5) ret emptyPc prog
  load : Lines b gatePc (lead pc exit) prog
  again : Lines b emptyPc save prog
  inc : Lines b (emptyPc+5) (repeatAt gatePc) prog
  room : Small b 28
  endRoom : Small b exit

def skips (s : Sheet F P) : List Nat → Nat
  | [] => 0
  | j::js => if (choose s j).isSome then 0 else skips s js+1

def result (s : Sheet F P) (js : List Nat) :=
  (js.filterMap s.line.desk.pick).find? s.line.desk.test

theorem firstResult (s : Sheet F P) (j : Nat) (js : List Nat) :
    result s (j::js) = (choose s j).or (result s js) := by
  unfold result choose
  cases e : s.line.desk.pick j with
  | none => simp [e]
  | some ij =>
    cases t : s.line.desk.test ij <;> simp [e,Option.filter,t]

def Stops (C : Codec F f) (x : Ctrl F P) (Y : Tape F)
    (r : Option (Nat × Nat)) (n ret exit : Nat) (τ : State b f) :=
  match r with
  | none => τ.pc.val=exit ∧ Saved C x Y τ n 2
  | some _ => τ.pc.val=ret+1 ∧ Display C x Y τ n

def rate (a : RollKernel.Recipe .rect (2*k) (4*k+1)) (inp : Input F P) (d R w : Nat) :=
  d*Exact.charge R w + 36 + bump a inp

theorem sweep (h : Enabled T sc inp s)
    (weights : Ix b → Word b) (L : Sequence a b gatePc pc hit emptyPc ret exit prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, Header b n X s.line name (owner z) z.1 ∧ 28≤z.1)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (entries : ListOK (Listing h X role o xs owner dec R w M V name b n m) X n l js)
    (cur : Y.ix 27=l) (same : Same X Y)
    (small : n≤stage) (pos : σ.pc.val=gatePc)
    (bank : Banks H m R w u A M V)
    (saved : Saved C x Y σ stage 2)
    (start : Start prog inp (pack x Y (hit+19)) stage)
    (space : Small b (stage+js.length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D Y) :
    ∃ τ J Z t z, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ js.length*rate a inp d R w + 3 ∧
      z ≤ stage+js.length*bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Same X Z ∧ Z.ix 27=l+3*skips s js ∧
      Start prog inp (pack x Z (hit+19)) z ∧
      Stops C x Z (result s js) z ret exit τ := by
  induction js generalizing σ H l Y stage with
  | nil =>
    obtain ⟨lo,le,endList⟩ := entries
    have endY := (same _ lo).trans endList
    obtain ⟨τ,run,a',last,_⟩ := check (I:=env C inp weights) (H:=H) L.load L.room saved pos cur (by omega)
      (space.down (by omega))
    rw [ite_eq_left endY,idx_eq L.endRoom] at last
    exact ⟨τ,H,Y,3,stage,run,by simp,by simp,bank,buf,same,by simpa [skips] using cur,start,last,a'⟩
  | cons j js ih =>
    obtain ⟨item,tail⟩ := entries
    have lo := item.lo
    have range := item.endAt
    have beyond := item.beyond
    have cap : Small b (stage+bump a inp) := by
      rw [List.length_cons,Nat.succ_mul] at space
      exact space.down (by omega)
    have le : Small b (l+3) := cap.down (by omega)
    have high := same l lo
    have good : X.ix l≤stage := by have := item.partner.endAt;omega
    obtain ⟨ρ,init,saf,pρ,z,r,e₅,e₆⟩ := enter (I:=env C inp weights) (H:=H) L.load L.room
      saved pos cur (by omega) (le.down (by omega)) (by omega) (by omega) (L.full.search.room.down (by omega))
    rw [high] at r
    rw [same _ (by omega)] at e₅ e₆
    rw [same _ (by omega)] at pρ
    have wired := mem ρ (fun t h₁ st => (saf.high _ (by omega) st).trans (same _ h₁))
    obtain ⟨vv,view⟩ := item.view
    rw [←e₅,←e₆] at view
    have partner := item.partner.move item.beyond small same
    rw [←r] at partner
    obtain ⟨τ,J,W,t,body,cost,panel,v,keep,pre,done⟩ := attempt h view weights L.full pρ L.again
      size wired z bank (e₅.symm ▸ item.left) (e₆.symm ▸ item.right) saf partner
      (fun z mz => (headers z mz).1.move (headers z mz).2 small same)
      start cap buf model fit item.mem
    have frozen : Same X W := fun t ht => (keep t (by omega)).trans (same t ht)
    have cursor := (keep 27 (by decide)).trans cur
    have run := init.append body
    rw [firstResult,List.length_cons,Nat.succ_mul,Nat.succ_mul,skips]
    unfold Stay at done
    cases e : choose s j with
    | some ij =>
      rw [e] at done
      refine ⟨τ,J,W,_,_,run,?_,by omega,panel,v,frozen,?_,pre,done⟩
      · unfold rate;omega
      simp [cursor]
    | none =>
      rw [e] at done
      obtain ⟨η,repeatRun,d',p'⟩ := resume (I:=env C inp weights) (H:=J) L.inc L.room
        done.2 done.1 cursor le (L.load.cap.down (Nat.le_add_right ..))
      have next : Same X (advance W (l+3)) := fun t ht =>
        (advance_keep _ _ _ (by omega)).trans (frozen t ht)
      obtain ⟨ξ,K,Z,q,g,rest,cq,cg,fin,bc,fm,ptr,pr,last⟩ :=
        ih tail (Y:=advance W (l+3)) rfl next (by omega) p' panel d'
          (advanceStart pre (by omega)) (space.down (by rw [List.length_cons,Nat.succ_mul];omega))
          (advanceBuffer v _)
      refine ⟨ξ,K,Z,_,g,(run.append repeatRun).append rest,?_,by omega,fin,bc,fm,?_,pr,last⟩
      · unfold rate at cq ⊢;omega
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false];omega

theorem probe (h : Enabled T sc inp s)
    (weights : Ix b → Word b) (L : Sequence a b (gatePc+5) pc hit emptyPc ret exit prog)
    (beginLoop : Lines b gatePc save prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, Header b n X s.line name (owner z) z.1 ∧ 28≤z.1)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (entries : ListOK (Listing h X role o xs owner dec R w M V name b n m) X n l (s.line.desk.domain role))
    (cur : X.ix 27=l) (pos : σ.pc.val=gatePc)
    (bank : Banks H m R w u A M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X (hit+19)) n)
    (space : Small b (n+(s.line.desk.domain role).length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X) :
    ∃ τ J Z t z, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ (s.line.desk.domain role).length*rate a inp d R w + 8 ∧
      z ≤ n+(s.line.desk.domain role).length*bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Same X Z ∧ Z.ix 27=l+3*skips s (s.line.desk.domain role) ∧
      Start prog inp (pack x Z (hit+19)) z ∧
      Stops C x Z (s.line.desk.probe role) z ret exit τ := by
  obtain ⟨ρ,first,next,d₀,_⟩ := stash (H:=H) (I:=env C inp weights)
    beginLoop L.full.low saved pos
  obtain ⟨τ,J,Z,t,z,run,bound,post⟩ := sweep h weights L size mem headers model fit entries
    cur (fun _ _ => rfl) (Nat.le_refl _) next bank d₀ start space buf
  exact ⟨τ,J,Z,5+t,z,first.append run,by omega,post⟩

theorem offset (s : Sheet F P) (js : List Nat) :
    (js[skips s js]?).bind (choose s) = result s js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [firstResult,skips]
    cases e : choose s j with
    | none => simpa only [Option.isSome_none,Bool.false_eq_true,ite_false,
        List.getElem?_cons_succ,Option.or] using ih
    | some z => simp [e]

#print axioms sweep
#print axioms probe
#print axioms offset
end WordRAM.Native.Consult
