import WordGiftAlias

/-! Exactly one load on sender hit: current-table label IDs need not
be the stable physical metadata addresses of their live axes. -/
namespace WordRAM.Native.Consult.Cross
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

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




open WordRAM.Native.Consult.Alias (AliasHeader readHeader fetchHeader)
open WordBootGate (captureAt ownEnv captured)
open WordBootAuxCPU (atPC)
variable {Y Z : Tape F} {l gatePc exit stage : Nat} {js : List Nat}
structure Sequence (a : RollKernel.Recipe .rect (2*k) (4*k+1))
    (b gatePc pc hit emptyPc ret exit : Nat) (prog : List Code) : Prop where
  full : Layout a b pc hit (emptyPc+5) ret emptyPc prog
  load : Lines b gatePc (lead pc exit) prog
  again : Lines b emptyPc save prog
  inc : Lines b (emptyPc+5) (repeatAt gatePc) prog
  room : Small b 28
  endRoom : Small b exit

def rate (a : RollKernel.Recipe .rect (2*k) (4*k+1)) (inp : Input F P) (d R w : Nat) :=
  d*Exact.charge R w + 43 + bump a inp

theorem sweep (h : Enabled T sc inp s)
    (weights : Ix b → Word b) (L : Sequence a b gatePc pc hit emptyPc ret exit prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (entries : ListOK (Listing h X role o xs owner dec R w M V name b n m) X n l js)
    (cur : Y.ix 27=l) (same : Same X Y)
    (small : n≤stage) (pos : σ.pc.val=gatePc)
    (bank : Banks H m R w u A M V)
    (saved : Saved C x Y σ stage 2)
    (start : Start prog inp (pack x Y (hit+22)) stage)
    (space : Small b (stage+js.length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D Y) :
    ∃ τ J Z t z, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ js.length*rate a inp d R w + 3 ∧
      z ≤ stage+js.length*bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Same X Z ∧ Z.ix 27=l+3*skips s js ∧
      Start prog inp (pack x Z (hit+22)) z ∧
      Stops C x Z (result s js) z ret exit τ ∧ J.main .gram=H.main .gram ∧ Roots J s (result s js) := by
  induction js generalizing σ H l Y stage with
  | nil =>
    obtain ⟨lo,le,endList⟩ := entries
    have endY := (same _ lo).trans endList
    obtain ⟨τ,run,a',last,_⟩ := check (I:=env C inp weights) (H:=H) L.load L.room saved pos cur (by omega)
      (space.down (by omega))
    rw [ite_eq_left endY,idx_eq L.endRoom] at last
    exact ⟨τ,H,Y,3,stage,run,by simp,by simp,bank,buf,same,by simpa [skips] using cur,start,⟨last,a'⟩,rfl,fun _ _ h=>nomatch h⟩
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
    obtain ⟨τ,J,W,t,body,cost,panel,v,keep,pre,done,gr,roots⟩ := attempt h view weights L.full pρ L.again
      size wired z bank (e₅.symm ▸ item.left) (e₆.symm ▸ item.right) saf partner
      (fun z mz => (headers z mz).move small same)
      start cap buf model fit item.mem
    have frozen : Same X W := fun t ht => (keep t (by omega)).trans (same t ht)
    have cursor := (keep 27 (by decide)).trans cur
    have run := init.append body
    rw [firstResult,List.length_cons,Nat.succ_mul,Nat.succ_mul,skips]
    unfold Stay at done
    cases e : choose s j with
    | some ij =>
      rw [e] at done roots
      refine ⟨τ,J,W,_,_,run,?_,by omega,panel,v,frozen,?_,pre,done,gr,roots⟩
      · unfold rate;omega
      simp [cursor]
    | none =>
      rw [e] at done
      obtain ⟨η,repeatRun,d',p'⟩ := resume (I:=env C inp weights) (H:=J) L.inc L.room
        done.2 done.1 cursor le (L.load.cap.down (Nat.le_add_right ..))
      have next : Same X (advance W (l+3)) := fun t ht =>
        (advance_keep _ _ _ (by omega)).trans (frozen t ht)
      obtain ⟨ξ,K,Z,q,g,rest,cq,cg,fin,bc,fm,ptr,pr,last,bg,savedRoots⟩ :=
        ih tail (Y:=advance W (l+3)) rfl next (by omega) p' panel d'
          (advanceStart pre (by omega)) (space.down (by rw [List.length_cons,Nat.succ_mul];omega))
          (advanceBuffer v _)
      refine ⟨ξ,K,Z,_,g,(run.append repeatRun).append rest,?_,by omega,fin,bc,fm,?_,pr,last,bg.trans gr,savedRoots⟩
      · unfold rate at cq ⊢;omega
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false];omega

theorem probe (h : Enabled T sc inp s)
    (weights : Ix b → Word b) (L : Sequence a b (gatePc+5) pc hit emptyPc ret exit prog)
    (beginLoop : Lines b gatePc save prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (entries : ListOK (Listing h X role o xs owner dec R w M V name b n m) X n l (s.line.desk.domain role))
    (cur : X.ix 27=l) (pos : σ.pc.val=gatePc)
    (bank : Banks H m R w u A M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X (hit+22)) n)
    (space : Small b (n+(s.line.desk.domain role).length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X) :
    ∃ τ J Z t z, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ (s.line.desk.domain role).length*rate a inp d R w + 8 ∧
      z ≤ n+(s.line.desk.domain role).length*bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Same X Z ∧ Z.ix 27=l+3*skips s (s.line.desk.domain role) ∧
      Start prog inp (pack x Z (hit+22)) z ∧
      Stops C x Z (s.line.desk.probe role) z ret exit τ ∧ J.main .gram=H.main .gram ∧ Roots J s (s.line.desk.probe role) := by
  obtain ⟨ρ,first,next,d₀,_⟩ := stash (H:=H) (I:=env C inp weights)
    beginLoop L.full.low saved pos
  obtain ⟨τ,J,Z,t,z,run,bound,post⟩ := sweep h weights L size mem headers model fit entries
    cur (fun _ _ => rfl) (Nat.le_refl _) next bank d₀ start space buf
  exact ⟨τ,J,Z,5+t,z,first.append run,by omega,post⟩


#print axioms probe
end WordRAM.Native.Consult.Cross
