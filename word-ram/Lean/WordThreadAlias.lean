import WordThreadRoster
import WordGaugeDirectory

/-! Exactly one load on sender hit: current-table label IDs need not
be the stable physical metadata addresses of their live axes. -/
namespace WordRAM.Native.Consult.Alias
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



def readHeader := Code.ordinary (.mov (.reg 4) (.ptr 4))

structure Layout (a : RollKernel.Recipe .rect (2*k) (4*k+1)) (b pc hit miss ret emptyPc : Nat)
    (prog : List Code) : Prop where
  search : Exact.Placed b pc miss hit prog
  alias : Lines b hit [readHeader] prog
  reject : Lines b (hit+1) (gate (hit+1) miss) prog
  order : Lines b (hit+4) (stepTo (hit+4)) prog
  copy : Lines b (hit+15) restore prog
  site : Site prog (StencilRawRead.cmd a.tab) (hit+20) ret
  test : Lines b ret [.ordinary (.iszero (.reg 1) emptyPc)] prog
  low : Small b 26
  fail : Small b emptyPc


structure AliasHeader (b n : Nat) (X : Tape F) (s : Frontline F P)
    (name : Nat → Nat) (i t : Nat) : Prop where
  lo : 28≤t
  cap : Small b t
  body : Header b n X s name i (X.ix t)
  high : 28≤X.ix t

theorem AliasHeader.move {stage t : Nat} {Y : Tape F}
    (a : AliasHeader b n X s.line name i t) (le : n≤stage) (eq : Same X Y) :
    AliasHeader b stage Y s.line name i t := by
  refine ⟨a.lo,a.cap,?_,?_⟩
  · rw [eq _ a.lo];exact a.body.move a.high le eq
  rw [eq _ a.lo];exact a.high

theorem fetchHeader {t v : Nat} (I : InputROM b f) (H : File b)
    (line : Lines b hit [readHeader] prog) (small : Small b 26)
    (data : AliasHeader b n X s.line name i t)
    (cur : Cursor C x X σ n t v) (pos : σ.pc.val=hit) :
    ∃ τ, Tick C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 1 ∧ Cursor C x X τ n (X.ix t) v ∧
      τ.pc.val=hit+1 := by
  have room : Small b (X.ix t) := data.body.cap.down (by omega)
  have lt := data.lo
  refine ⟨Probe.set σ 4 (X.ix t),
    line.issue (i:=0) (by simp) pos (op:=.mov (.reg 4) (.ptr 4)) rfl ?_,
    ⟨cur.keep.scratch small (by decide) (by omega),?_,set_ok room,?_⟩,
    setpc pos line.cap⟩
  · change Next.step (Probe.set σ 4 (labelAt σ (.ptr 4))) = _
    rw [ptrRead cur.keep cur.left (by omega) data.cap]
  · rw [set_index (small.down (by omega)) (small.down (by omega)) (by decide),cur.zero]
  rw [set_index (small.down (by omega)) (small.down (by omega)) (by decide),cur.right]

theorem attempt (h : Enabled T sc inp s)
    (view : View h role j o vv xs owner dec R w M V (index σ 5) (index σ 6))
    (weights : Ix b → Word b) (L : Layout a b pc hit (emptyPc+5) ret emptyPc prog) (pos : At σ pc addr)
    (saveAgain : Lines b emptyPc save prog)
    (size : xs.length < 2^d)
    (mem : Threaded.Wired σ base m addr (grow d 0 xs)) (z : index σ 2=0)
    (p : Banks H m R w u A M V) (hu : index σ 5<m) (hv : index σ 6<m)
    (saved : Saved C x X σ n 2) (partner : Header b n X s.line name j (index σ 7))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (start : Start prog inp (pack x X (hit+20)) n)
    (space : Small b (n+StencilRawRead.cost a.tab (width inp.n)))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (mj : j ∈ s.line.desk.shelf.axes) :
    ∃ τ J Y t, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ d*Exact.charge R w + 24 + bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Y ∧ (∀ l≥27, Y.ix l=X.ix l) ∧
      Start prog inp (pack x Y (hit+20)) (n+bump a inp) ∧
      Stay C x Y s j (n+bump a inp) (emptyPc+5) ret τ := by
  obtain ⟨ρ,J,t,run,bound,keep,panel,notFound,found⟩ :=
    Exact.returned view C (env C inp weights) L.search pos size mem z p hu hv
  have safe := saved.kept L.low keep
  cases eq : s.line.desk.sender j with
  | none =>
    have skip : s.line.desk.pick j=none := by simp [Desk.pick,eq]
    refine ⟨ρ,J,X,t,run,by omega,panel,buf,fun _ _ => rfl,more start _,?_⟩
    simp only [Stay,choose,skip,Option.filter_none]
    exact ⟨notFound eq,safe.relax _⟩
  | some i =>
    obtain ⟨pcρ,r,mr,addr,own⟩ := found i eq
    have mi := h.reached.authorized.1.state.mounted.st.armed.ready.live.live (view.active _ mr)
    rw [own] at mi
    have head := headers r mr
    rw [addr,own] at head
    have cur : Cursor C x X ρ n (index ρ 4) (index σ 7) :=
      ⟨safe,(keep.cells _ (L.low.down (by decide)) (by decide) (by decide)).trans z,rfl,
       keep.cells _ (L.low.down (by decide)) (by decide) (by decide)⟩
    obtain ⟨μ,readHeaderStep,cur',pμ⟩ := fetchHeader (I:=env C inp weights) (H:=J) L.alias L.low head cur pcρ
    have gateRun := blocked (env C inp weights) J L.reject cur' head.body partner pμ
    have run' := run.append (.one readHeaderStep)
    dsimp only at gateRun
    by_cases e : s.line.desk.s.g.block i=s.line.desk.s.g.block j
    · have skip : s.line.desk.pick j=none := by simp [Desk.pick,eq,e]
      rw [ite_eq_left e] at gateRun
      refine ⟨go μ (emptyPc+5),J,X,_,run'.append gateRun,by omega,panel,buf,
        fun _ _ => rfl,more start _,?_⟩
      simp only [Stay,choose,skip,Option.filter_none]
      exact ⟨idx_eq L.search.exit,(cur'.jump (emptyPc+5)).keep.relax _⟩
    have use : s.line.desk.pick j=some (i,j) := by simp [Desk.pick,eq,e]
    rw [ite_eq_right e] at gateRun
    obtain ⟨ζ,l,order,d₁,y,pζ,ri,rj⟩ := names (I:=env C inp weights) (H:=J)
      L.order L.low (cur'.jump (hit+4)) head.body partner (idx_eq L.reject.cap)
    obtain ⟨ξ,reset,pξ,d₂,e₁,e₂⟩ := back (I:=env C inp weights) (H:=J) L.copy L.low y pζ
    obtain ⟨Y,g,d₃,v,held,st,out,read⟩ := extended sc J weights d₂ L.low pξ start space buf
      L.site L.test model fit mi mj (e₁.trans ri) (e₂.trans rj)
    have part := (((run'.append gateRun).append order).append reset).append read
    have showState := lowerDisplay (dest:=exitPC s.line i j ret emptyPc) C st space
    by_cases nz : s.line.desk.test (i,j)=true
    · refine ⟨_,J,Y,_,part,?_,panel,v,held,st,?_⟩
      · unfold bump;omega
      simp only [Stay,choose,use,Option.filter_some,nz,ite_true]
      have eqPC : Small b (ret+1) := L.test.cap
      refine ⟨?_,showState⟩
      change (idx b (exitPC s.line i j ret emptyPc)).val=ret+1
      rw [exitPC,ite_eq_left nz,idx_eq eqPC]
    have atPC : (lower b C (pack x Y (exitPC s.line i j ret emptyPc))).pc.val=emptyPc := by
      change (idx b (exitPC s.line i j ret emptyPc)).val=_
      rw [exitPC,ite_eq_right nz,idx_eq L.fail]
    obtain ⟨τ,r₅,endPC,saf,_⟩ := stash (I:=env C inp weights) (H:=J) saveAgain L.low showState atPC
    refine ⟨τ,J,Y,_,part.append r₅,?_,panel,v,held,st,?_⟩
    · unfold bump;omega
    simp only [Stay,choose,use,Option.filter_some,ite_eq_right nz]
    exact ⟨endPC,saf⟩


theorem direct {Q : Roster.Slots} {N : Nat}
    (g : Roster.Sorted s Q owner xs) (p : Roster.Common h Q role dec R w m M V o owner)
    (dir : Pane.Directory b n D N X s.line name)
    (links : ∀ i, s.line.desk.s.g.role i=.plus →
      28≤Q.sender i ∧ Small b (Q.sender i) ∧ X.ix (Q.sender i)=Pane.address D N (name i)) :
    ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1 := by
  intro z hz
  obtain ⟨hi,eq⟩ := g.active p z hz
  have m := h.reached.authorized.1.state.mounted.st.armed.ready.live.live hi
  obtain ⟨lo,cap,body⟩ := links _ hi
  have addr : Q.sender (owner z)=z.1 := congrArg Prod.fst eq
  rw [←addr]
  refine ⟨lo,cap,?_,?_⟩
  · rw [body];exact dir.hdr _ m
  rw [body];have := dir.lo;unfold Pane.address;omega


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
  d*Exact.charge R w + 37 + bump a inp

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
    (start : Start prog inp (pack x Y (hit+20)) stage)
    (space : Small b (stage+js.length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D Y) :
    ∃ τ J Z t z, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ js.length*rate a inp d R w + 3 ∧
      z ≤ stage+js.length*bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Same X Z ∧ Z.ix 27=l+3*skips s js ∧
      Start prog inp (pack x Z (hit+20)) z ∧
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
      (fun z mz => (headers z mz).move small same)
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
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (entries : ListOK (Listing h X role o xs owner dec R w M V name b n m) X n l (s.line.desk.domain role))
    (cur : X.ix 27=l) (pos : σ.pc.val=gatePc)
    (bank : Banks H m R w u A M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X (hit+20)) n)
    (space : Small b (n+(s.line.desk.domain role).length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X) :
    ∃ τ J Z t z, Run C (env C inp weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) t ∧
      t ≤ (s.line.desk.domain role).length*rate a inp d R w + 8 ∧
      z ≤ n+(s.line.desk.domain role).length*bump a inp ∧
      Banks J m R w u A M V ∧
      Buffer a.tab S (physical inp.n) (width inp.n) D Z ∧ Same X Z ∧ Z.ix 27=l+3*skips s (s.line.desk.domain role) ∧
      Start prog inp (pack x Z (hit+20)) z ∧
      Stops C x Z (s.line.desk.probe role) z ret exit τ := by
  obtain ⟨ρ,first,next,d₀,_⟩ := stash (H:=H) (I:=env C inp weights)
    beginLoop L.full.low saved pos
  obtain ⟨τ,J,Z,t,z,run,bound,post⟩ := sweep h weights L size mem headers model fit entries
    cur (fun _ _ => rfl) (Nat.le_refl _) next bank d₀ start space buf
  exact ⟨τ,J,Z,5+t,z,first.append run,by omega,post⟩


#print axioms attempt
#print axioms direct
#print axioms probe
end WordRAM.Native.Consult.Alias
