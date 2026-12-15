import WordFieldContactRebaseLive
import WordBasisLaunch

/-! Copy the two physical contact bitmaps once to a signed-only bank,
normalizing any nonzero field-side marker to 1. Future per-cut scans
can read this bank without repeating the native Trail membership test. -/
namespace WordRAM.FieldCPU.ContactSeed.FlagBank
open Lean.Grind WordRAM Ordinary Native ParityCode
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
open WordBootAuxCPU (atPC leAt jumpAt)
open WordBootGate (save captureAt sameEnv ownEnv)
open WordBootCursor (bump bump_read bump_other addAt)
open WordRAM.FieldCPU.DonorScan.Deck (read)
set_option maxRecDepth 9500
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

def bit (x : Bool) : Int := if x then 1 else 0

def normalize (r : Reg) := Expr.test (.reg r) .zero (.reg .labels)
def storeFlags := Cmd.both
  (.store .gram (lit 31) .zero (.reg .inner) (normalize .ti))
  (.store .gram (lit 31) (.reg .labels) (.reg .inner) (normalize .tj))

def pass (pc : Nat) : List Code :=
  [.ordinary (.le (.reg 36) (.reg 29) (pc+9)),.capture .inner (.reg 29),
   .capture .ti (.ptr 27),.capture .tj (.ptr 30),.execute false storeFlags,
   .ordinary (.inc (.reg 27) (.reg 27)),.ordinary (.inc (.reg 30) (.reg 30)),
   .ordinary (.inc (.reg 29) (.reg 29)),.ordinary (.jump pc)]

def cells (σ : State b f) (p N i : Nat) (R C : List Nat) :=
  (read σ (p+i)≠0↔i∈R) ∧ (read σ (p+N+i)≠0↔i∈C)

def Input (σ : State b f) (p N i : Nat) :=
  read σ 27=p+i ∧ read σ 30=p+N+i ∧ read σ 29=i ∧ read σ 36=N

def Signed (H : Mem b) (R C : List Nat) (i : Nat) :=
  get H .gram 31 0 i=bit (decide (i∈R)) ∧ get H .gram 31 1 i=bit (decide (i∈C))

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f p N i pc : Nat}
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {prog : List Code} {R K : List Nat} {x y : Nat} {r : Reg}

theorem normRun (cfg : Const H.env) (val : atReg H.env r x) :
    Eval H.main H.env (normalize r) (bit (decide (x≠0))) 3 := by
  by_cases z:x=0
  · have val' : atReg H.env r 0 := by simpa [z] using val
    simpa [normalize,bit,z] using (Eval.yes (var_read (h:=H.main) val') zero_read
      (z:=Expr.reg .labels))
  have ev:=Eval.no (y:=Expr.zero) (var_read (h:=H.main) val) (show (x:Int)≠0 by omega) (var_read cfg.one)
  simpa [normalize,bit,z] using ev

theorem signedStore (cfg : Const H.env) (addr : atReg H.env .inner i)
    (row : atReg H.env .ti x) (col : atReg H.env .tj y) :
    let U:=put H.main .gram 31 0 i (bit (decide (x≠0)))
    let V:=put U .gram 31 1 i (bit (decide (y≠0)))
    Exec H.main H.env storeFlags V 138 := by
  intro U V
  have c' : Eval U H.env (normalize .tj) (bit (decide (y≠0))) 3 := normRun (H:=H.save false U) cfg col
  have a:=Exec.store (a:=.gram) (cfg.literal (h:=H.main) (31:Nat) (by decide))
    zero_read (var_read addr) (normRun cfg row)
  have d:=Exec.store (a:=.gram) (cfg.literal (h:=U) (31:Nat) (by decide))
    (var_read cfg.one) (var_read addr) c'
  exact .both a d

theorem lap (cfg : Const H.env) (loc : DonorScan.Deck.Site prog b pc (pass pc))
    (focus : Input σ p N i) (tag : cells σ p N i R K) (lt : i<N)
    (lo : 37≤p) (fit : Small b (p+2*N)) :
    ∃τ B,Run C I prog (atPC σ H pc) (.step (atPC τ B pc)) 153 ∧
      Input τ p N (i+1) ∧ Signed B.main R K i ∧
      (∀j,Small b j→j≠i→∀e,get B.main .gram 31 e j=get H.main .gram 31 e j) ∧
      (∀q,Small b q→q≠31→∀e j,get B.main .gram q e j=get H.main .gram q e j) ∧
      (∀bank,bank≠.gram→B.main bank=H.main bank) ∧ B.aux=H.aux ∧
      (∀r,r∉([.inner,.ti,.tj] : List Reg)→B.env r=H.env r) ∧
      (∀a,Small b a→a≠27→a≠30→a ≠ 29 → read τ a=read σ a) ∧ τ.data=σ.data ∧ τ.out=σ.out := by
  have pcFit (j : Nat) (h : j<9) : Small b (pc+j) := loc.cap.down (by change pc+j≤pc+9;omega)
  have event (j : Nat) (h : j<9) := loc.line j h
  let x:=read σ (p+i)
  let y:=read σ (p+N+i)
  let J:=save H .inner i
  let U:=save J .ti x
  let V:=save U .tj y
  let T:=put V.main .gram 31 0 i (bit (decide (x≠0)))
  let B:=V.save false (put T .gram 31 1 i (bit (decide (y≠0))))
  let σ₁:=bump σ 27
  let σ₂:=bump σ₁ 30
  let τ:=bump σ₂ 29
  have ar : labelAt σ (.ptr 27)=x := by
    unfold labelAt socket
    have sm := fit.down (show p+i≤p+2*N by omega)
    have addr : σ.ix (idx b 27)=idx b (p+i) := Fin.ext (focus.1.trans (idx_eq sm).symm)
    change (σ.ix (σ.ix (idx b 27))).val=x
    rw [addr];rfl
  have ac : labelAt σ (.ptr 30)=y := by
    unfold labelAt socket
    have sm := fit.down (show p+N+i≤p+2*N by omega)
    have addr : σ.ix (idx b 30)=idx b (p+N+i) := Fin.ext (focus.2.1.trans (idx_eq sm).symm)
    change (σ.ix (σ.ix (idx b 30))).val=y
    rw [addr];rfl
  have ai : labelAt σ (.reg 29)=i:=focus.2.2.1
  have f0:=leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=36) (c:=29) (dest:=pc+9)
    (pcFit 0 (by decide)) (event 0 (by decide))
  rw [show labelAt σ (.reg 36)=N from focus.2.2.2,ai,ite_eq_right (by omega)] at f0
  have f1:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=.reg 29) (dst:=.inner)
    (pcFit 1 (by decide)) (event 1 (by decide))
  have f2:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=J) (a:=.ptr 27) (dst:=.ti)
    (pcFit 2 (by decide)) (event 2 (by decide))
  have f3:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=U) (a:=.ptr 30) (dst:=.tj)
    (pcFit 3 (by decide)) (event 3 (by decide))
  rw [ai] at f1;rw [ar] at f2;rw [ac] at f3
  have va : atReg V.env .inner i := ownEnv H .inner (nat_fits (fit.down (by omega)))
  have vb : atReg V.env .ti x := ownEnv J .ti (ar ▸ WordBootGate.captured σ (.ptr 27))
  have vc : atReg V.env .tj y := ownEnv U .tj (ac ▸ WordBootGate.captured σ (.ptr 30))
  have cfg' : Const V.env := ⟨cfg.one,cfg.neg,cfg.space⟩
  have st := signedStore cfg' va vb vc
  have f4 : Tick C I prog (atPC σ V (pc+4)) (.step (atPC σ B (pc+5))) 139 :=
    WordRAM.Native.Launch.executeAt (pcFit 4 (by decide)) (event 4 (by decide)) st
  have f5:=addAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=27) (pcFit 5 (by decide)) (event 5 (by decide))
  have f6:=addAt (C:=C) (I:=I) (σ:=σ₁) (H:=B) (r:=30) (pcFit 6 (by decide)) (event 6 (by decide))
  have f7:=addAt (C:=C) (I:=I) (σ:=σ₂) (H:=B) (r:=29) (pcFit 7 (by decide)) (event 7 (by decide))
  have f8:=jumpAt (C:=C) (I:=I) (σ:=τ) (H:=B) (dest:=pc) (pcFit 8 (by decide)) (event 8 (by decide))
  have keep (a : Nat) (sm : Small b a) (u : a≠27) (v : a≠30) (w : a≠29) :
      read τ a=read σ a :=
    (bump_other _ (cfg.space.down (by decide)) sm w).trans
      ((bump_other _ (cfg.space.down (by decide)) sm v).trans
        (bump_other _ (cfg.space.down (by decide)) sm u))
  have next : Input τ p N (i+1) := by
    have init : labelAt σ (.reg 27)=p+i := focus.1
    have e1:read σ₁ 27=p+i+1 := (bump_read _ _ (fit.down (by rw [init];omega))).trans (by rw [init])
    have e2:read σ₁ 30=p+N+i := (bump_other _ (cfg.space.down (by decide)) (cfg.space.down (by decide))
      (by decide : (30:Nat)≠27)).trans focus.2.1
    have e3:read σ₂ 29=i := (bump_other _ (cfg.space.down (by decide)) (cfg.space.down (by decide))
      (by decide : (29:Nat)≠30)).trans ((bump_other _ (cfg.space.down (by decide)) (cfg.space.down (by decide))
      (by decide : (29:Nat)≠27)).trans focus.2.2.1)
    have e2' : labelAt σ₁ (.reg 30)=p+N+i := e2
    have e3' : labelAt σ₂ (.reg 29)=i := e3
    refine ⟨?_,?_,?_,(keep 36 (cfg.space.down (by decide)) (by decide) (by decide) (by decide)).trans focus.2.2.2⟩
    · exact (bump_other _ (cfg.space.down (by decide)) (cfg.space.down (by decide)) (by decide : (27:Nat)≠29)).trans
        ((bump_other _ (cfg.space.down (by decide)) (cfg.space.down (by decide)) (by decide : (27:Nat)≠30)).trans
        (e1.trans (by omega)))
    · exact (bump_other _ (cfg.space.down (by decide)) (cfg.space.down (by decide)) (by decide : (30:Nat)≠29)).trans
        ((bump_read _ _ (fit.down (by rw [e2'];omega))).trans (by rw [e2'];omega))
    · exact (bump_read _ _ (fit.down (by rw [e3'];omega))).trans (by rw [e3'])
  have si := fit.down (show i≤p+2*N by omega)
  have two : ∀q e j, get B.main .gram q e j=
      (if (idx b q).val=31 ∧ (idx b e).val=1 ∧ (idx b j).val=i then bit (decide (y≠0))
       else if (idx b q).val=31 ∧ (idx b e).val=0 ∧ (idx b j).val=i then bit (decide (x≠0))
       else get H.main .gram q e j) := by
    intro q e j
    unfold B T V U J File.save save get WordRAM.put
    simp only [Bool.false_eq_true,ite_false]
    have fx : Fits b (bit (decide (x≠0))) := cfg.fits (by by_cases h:x=0 <;> simp [bit,h])
    have fy : Fits b (bit (decide (y≠0))) := cfg.fits (by by_cases h:y=0 <;> simp [bit,h])
    change (if True ∧ (idx b q).val=31 ∧ (idx b e).val=1 ∧ (idx b j).val=i
      then word b (bit (decide (y≠0))) else
        if True ∧ (idx b q).val=31 ∧ (idx b e).val=0 ∧ (idx b j).val=i
        then word b (bit (decide (x≠0))) else H.main .gram (idx b q) (idx b e) (idx b j)).val = _
    simp only [true_and]
    by_cases hh:(idx b q).val=31 ∧ (idx b e).val=1 ∧ (idx b j).val=i
    · rw [ite_eq_left hh,ite_eq_left hh,WordRAM.decode fy]
    by_cases hh':(idx b q).val=31 ∧ (idx b e).val=0 ∧ (idx b j).val=i
    · rw [ite_eq_right hh,ite_eq_right hh,ite_eq_left hh',ite_eq_left hh',WordRAM.decode fx]
    rw [ite_eq_right hh,ite_eq_right hh,ite_eq_right hh',ite_eq_right hh']
  have sg : Signed B.main R K i := by
    constructor
    · rw [two];simp [idx_eq (cfg.space.down (by decide : 31≤66)),idx_eq (show Small b 0 from small_zero),
        idx_eq si,show (x≠0 ↔ i∈R) from tag.1]
    rw [two];simp [idx_eq (cfg.space.down (by decide : 31≤66)),idx_eq (cfg.space.down (by decide : 1≤66)),
      idx_eq si,show (y≠0 ↔ i∈K) from tag.2]
  refine ⟨τ,B,?_,next,sg,?_,?_,?_,rfl,?_,keep,rfl,rfl⟩
  · simpa only [Nat.add_assoc,Nat.zero_add,Nat.add_zero] using
      (Run.more f0 (.more f1 (.more f2 (.more f3 (.more f4 (.more f5 (.more f6 (.more f7 (.one f8)))))))))
  · intro j small ne e
    rw [two];simp [idx_eq small,ne]
  · intro q small ne e j
    rw [two];simp [idx_eq small,ne]
  · intro a ne
    unfold B T V U J File.save save WordRAM.put
    funext _ _ _
    simp [ne]
  intro r mr
  unfold B V U J File.save save bind
  simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at mr
  simp [mr.1,mr.2.1,mr.2.2]

theorem ready (i : Nat) (σ : State b f) (H : File b) (cfg : Const H.env) (loc : DonorScan.Deck.Site prog b pc (pass pc))
    (focus : Input σ p N i) (tags : ∀ j, j<N → cells σ p N j R K)
    (lo : 37≤p) (fit : Small b (p+2*N)) (hi : i≤N) :
    ∃ τ B, Run C I prog (atPC σ H pc) (.step (atPC τ B (pc+9))) (153*(N-i)+1) ∧
      Input τ p N N ∧ (∀ j, i≤j → j<N → Signed B.main R K j) ∧
      (∀ j, Small b j → (j<i ∨ N≤j) → ∀e, get B.main .gram 31 e j=get H.main .gram 31 e j) ∧
      (∀q, Small b q → q≠31 → ∀e j, get B.main .gram q e j=get H.main .gram q e j) ∧
      (∀bank,bank≠.gram→B.main bank=H.main bank) ∧ B.aux=H.aux ∧
      (∀r,r∉([.inner,.ti,.tj] : List Reg)→B.env r=H.env r) ∧
      (∀a, Small b a → a≠27 → a≠30 → a≠29 → read τ a=read σ a) ∧ τ.data=σ.data ∧ τ.out=σ.out := by
  by_cases eq : i=N
  · subst i
    have tick := leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=36) (c:=29) (dest:=pc+9)
      (loc.cap.down (by change pc≤pc+9;omega)) (loc.line 0 (show 0<9 by decide))
    rw [show labelAt σ (.reg 36)=N from focus.2.2.2,
      show labelAt σ (.reg 29)=N from focus.2.2.1,ite_eq_left (Nat.le_refl _)] at tick
    exact ⟨σ,H,by simpa using Run.one tick,focus,by omega,
      fun _ _ _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl,rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,rfl,rfl⟩
  have it : i<N := by omega
  obtain ⟨σ₁,H₁,step,focus₁,signed,bank31,bankG,bankAll,aux,env,ix,data,out⟩ :=
    lap (C:=C) (I:=I) cfg loc focus (tags _ it) it lo fit
  have tags₁ (j : Nat) (hj : j<N) : cells σ₁ p N j R K := by
    unfold cells
    rw [ix (p+j) (fit.down (by omega)) (by omega) (by omega) (by omega),
      ix (p+N+j) (fit.down (by omega)) (by omega) (by omega) (by omega)]
    exact tags _ hj
  have cfg₁ : Const H₁.env := ⟨by simpa only [atReg,env .labels (by decide)] using cfg.one,
    by simpa only [atReg,env .scale (by decide)] using cfg.neg,cfg.space⟩
  obtain ⟨τ,B,tail,done,yes,same31,sameG,sameB,sameAux,sameEnv,sameIx,d,o⟩ :=
    ready (i+1) σ₁ H₁ cfg₁ loc focus₁ tags₁ lo fit (show i+1≤N by omega)
  refine ⟨τ,B,?_,done,?_,?_,?_,?_,sameAux.trans aux,?_,?_,d.trans data,o.trans out⟩
  · have fees : 153+(153*(N-(i+1))+1)=153*(N-i)+1 := by omega
    rw [←fees]
    exact Run.append step tail
  · intro j left right
    by_cases ji:j=i
    · subst j
      unfold Signed at signed ⊢
      have sz := fit.down (show i≤p+2*N by omega)
      rw [same31 i sz (by omega) 0,same31 i sz (by omega) 1]
      exact signed
    exact yes j (by omega) right
  · exact fun j sj oj e=>(same31 j sj (by omega) e).trans (bank31 j sj (by omega) e)
  · exact fun q sq neq e j=>(sameG q sq neq e j).trans (bankG q sq neq e j)
  · exact fun bank ne=>(sameB bank ne).trans (bankAll bank ne)
  · exact fun r ne=>(sameEnv r ne).trans (env r ne)
  · exact fun a sa q r t=>(sameIx a sa q r t).trans (ix a sa q r t)
termination_by N-i
decreasing_by omega

#print axioms ready
#print axioms lap
end WordRAM.FieldCPU.ContactSeed.FlagBank
