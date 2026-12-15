import WordWidthGrand
import WordBootWeightRun
import WordBasisInit
import WordBootWeightSpec
import WordLowSeed
/-! Add the launch primary weights, before initializing the unit
Gram bank, using the already-computed first padding weight. -/
namespace WordRAM.Native.Launch
open Lean.Grind Ordinary ParityCode WordSize PortController WordBootWeightSpec
open ParityPriceDigits (count)
open Basis (advance Placed)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {b f r w m i j n K s : Nat} {ρ : Env b} {h g : Mem b}
  {H : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}

def launch (u : Input F P) (L : Nat→Int) := -(2*(mass u L : Int)+2)
def ext (u : Input F P) (L : Nat→Int) (i : Nat) :=
  if i<count u then line u L i else launch u L

theorem pair (input : weightsOK u sc L) (stamp : Written sc u x (grand u)) (ok : i<grand u) :
    (mainAxis sc).R (PortEvent.pairPrice x i) (ext u L i) := by
  unfold ext
  split
  · exact main_exact input stamp (by assumption)
  rename_i extra
  have rad := radius_exact input
  have unit : (Axis.scalar sc).R sc.unitW (1+1) := by
    change sc.unitW+sc.unitW = ((1:Int)+1) • sc.unitW
    rw [IntModule.add_zsmul,IntModule.one_zsmul]
  have price := (Axis.scalar sc).neg ((Axis.scalar sc).add rad unit)
  change (Axis.scalar sc).R (x.value (slot i)) _
  rw [(stamp i ok).1,quote,ite_eq_right (by unfold count at extra;omega),ite_eq_right extra]
  apply (Axis.scalar sc).half
  rw [sc.halves,show -(SinglePortStart.height u sc+SinglePortStart.height u sc)=
    -SinglePortStart.height u sc+ -SinglePortStart.height u sc by grind only]
  have height : (Axis.scalar sc).R (-SinglePortStart.height u sc) (launch u L) := by
    unfold launch
    rw [show 2*(mass u L : Int)+2=(mass u L : Int)+mass u L+(1+1) by omega]
    exact price
  exact (Axis.scalar sc).add height height

def amount := Expr.add (.mul (.reg .scale) (.load .digit (.reg .outer) .zero .zero)) (.reg .scale)
def cell := Cmd.store .digit (.add (.reg .labels) (.reg .old)) .zero .zero amount
def append := Cmd.loop .old (.reg .terms) cell

structure Prefix (u : Input F P) (L : Nat→Int) (h g : Mem b) (n : Nat) : Prop where
  keep : ∀(bank : Bank) (p i j : Nat), Small b p → Small b i → Small b j →
    (bank≠.digit ∨ p<count u ∨ count u+n≤p ∨ i≠0 ∨ j≠0) →
    get g bank p i j=get h bank p i j
  data : ∀j<count u+n,get g .digit j 0 0=ext u L j

theorem write (limit : 4≤u.m) (room : Small b (grand u))
    (stored : ∀j<count u,get h .digit j 0 0=line u L j)
    (fit : Fits b (launch u L))
    (a : atReg ρ .terms u.m) (n : atReg ρ .labels (count u))
    (d : atReg ρ .outer u.g) (z : atReg ρ .scale (-1)) :
    ∃g,Exec h ρ append g (4+u.m*17) ∧ Prefix u L h g u.m := by
  refine Basis.loop (k:=14) (fun j y=>Prefix u L h y j) a ⟨fun _ _ _ _ _ _ _ _=>rfl,?_⟩ ?_
  · intro j hj;rw [ext,ite_eq_left (show j<count u from hj)];exact stored _ hj
  intro i hi y prior
  have lt : u.g<count u := by unfold count;omega
  have old := prior.data _ (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _))
  rw [ext,ite_eq_left lt,line,ite_eq_right (Nat.lt_irrefl _)] at old
  have si := a.small.down (Nat.le_of_lt hi)
  have index := one_bound (ρ:=ρ) (i:=.old) si
  have pos : Small b (count u+i) := room.down (by unfold grand;omega)
  have whereAt : Eval y (bind ρ .old i) (.add (.reg .labels) (.reg .old)) ((count u+i:Nat):Int) 3 := by
    rw [Int.natCast_add];exact .add (var_read (one_saved n (by decide))) (var_read index)
      (by rw [←Int.natCast_add];exact nat_fits pos)
  have pad : Eval y (bind ρ .old i) (.load .digit (.reg .outer) .zero .zero)
      (2*(mass u L : Int)+1) 4 := by
    rw [←old]
    exact .load (var_read (one_saved d (by decide))) zero_read zero_read
  have nz := var_read (h:=y) (one_saved (j:=.old) (k:=i) z (by decide))
  have term : Eval y (bind ρ .old i) amount (launch u L) 8 := by
    have eq : launch u L = -1*(2*(mass u L : Int)+1)+ -1 := by unfold launch;omega
    rw [eq] at fit ⊢
    exact .add (.mul nz pad (by unfold Fits at *;omega)) nz fit
  refine ⟨_,.store whereAt zero_read zero_read term,?_,?_⟩
  · intro c p q j sp sq sj ne
    rw [read_put _ _ _ sp sq sj _ _ _ fit,ite_eq_right (by grind)]
    exact prior.keep _ _ _ _ sp sq sj (by grind)
  intro j hj
  by_cases eq : j=count u+i
  · subst j;rw [ext,ite_eq_right (by omega)]
    exact written pos small_zero small_zero fit
  rw [read_put _ _ _ (pos.down (by omega)) small_zero small_zero _ _ _ fit,ite_eq_right (by omega)]
  exact prior.data _ (by omega)

open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt sameEnv ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open WordAudit (blockCount blockWidth)

theorem executeAt {pc fee : Nat} {l : Bool} {c : Cmd}
    (room : Small b pc) (entry : code.getD pc (.ordinary .abort)=.execute l c)
    (e : Exec (H.bank l) H.env c g fee) :
    Tick C I code (atPC σ H pc) (.step (atPC σ (H.save l g) (pc+1))) (fee+1) := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) H (code.getD (idx b pc).val _) _ _
  rw [idx_eq room,entry]
  have eq : onward (go σ pc) (H.save l g) = .step ⟨go σ (pc+1),H.save l g⟩ := by
    simp only [onward,next,go,idx_eq room]
  rw [←eq]
  exact .execute e

def setup : List Code :=
  [.capture .outer (.reg 1),.capture .terms (.reg 0),
   .capture .labels (.reg 4),.execute false append]

structure Ready (u : Input F P) (L : Nat→Int) (A D : File b) (r w : Nat) : Prop where
  rows : atReg D.env .blocks r
  wide : atReg D.env .width w
  full : atReg D.env .seen (r*w : Nat)
  neg : atReg D.env .scale (-1)
  num : atReg D.env .terms u.m
  pad : atReg D.env .labels (count u)
  extData : Prefix u L A.main D.main u.m
  exactAux : D.aux=A.aux

theorem run (front tail : List Code) (pc : Small b (front.length+3))
    (big : 4≤u.m) (room : Small b (grand u)) (fit : Fits b (launch u L))
    (ms : labelAt σ (.reg 0)=u.m) (gs : labelAt σ (.reg 1)=u.g)
    (cs : labelAt σ (.reg 4)=count u)
    (stored : ∀j<count u,get H.main .digit j 0 0=line u L j)
    (dims : WordWidthCount.Ready H (grand u) r) :
    ∃D,Run C I (front++setup++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+4))) (14+u.m*17) ∧ Ready u L H D r (blockWidth (grand u)) := by
  let A := save H .outer u.g
  let B := save A .terms u.m
  let D := save B .labels (count u)
  have ent (i : Nat) (hi : i<4) := WordBootCell.embedded front setup tail i hi
  have ok (i : Nat) (hi : i<4) := pc.down (show front.length+i≤front.length+3 by omega)
  have t0 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.outer) (a:=.reg 1)
    (ok 0 (by decide)) (ent 0 (by decide))
  have t1 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.terms) (a:=.reg 0)
    (ok 1 (by decide)) (ent 1 (by decide))
  have t2 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.labels) (a:=.reg 4)
    (ok 2 (by decide)) (ent 2 (by decide))
  rw [gs] at t0
  rw [ms] at t1
  rw [cs] at t2
  have free (q : Reg) (a : q≠.labels) (b : q≠.terms) (c : q≠.outer) :
      (D.env q).val=(H.env q).val := (sameEnv B a _).trans
    ((sameEnv A b _).trans (sameEnv H c _))
  have n : atReg D.env .terms u.m := (sameEnv B (by decide : Reg.terms ≠ .labels) _).trans
    (ownEnv A .terms (nat_fits (room.down (by unfold grand;omega))))
  have d : atReg D.env .labels (count u) :=
    ownEnv B .labels (nat_fits (room.down (by unfold grand;omega)))
  have x : atReg D.env .outer u.g := (sameEnv B (by decide : Reg.outer ≠ .labels) _).trans
    ((sameEnv A (by decide : Reg.outer ≠ .terms) _).trans
      (ownEnv H .outer (nat_fits (room.down (by unfold grand count;omega)))))
  have z : atReg D.env .scale (-1) := (free _ (by decide) (by decide) (by decide)).trans dims.neg
  obtain ⟨g,e,p⟩ := write big room stored fit n d x z
  have t3 := executeAt (C:=C) (I:=I) (σ:=σ) (H:=D) (l:=false) (c:=append)
    pc (ent 3 (by decide)) e
  rw [show 14+u.m*17=3+(3+(3+(4+u.m*17+1))) by omega]
  refine ⟨_,.more t0 (.more t1 (.more t2 (.one t3))),?_,?_,?_,z,n,d,p,rfl⟩
  · exact (free .blocks (by decide) (by decide) (by decide)).trans dims.blocks
  · exact (free .width (by decide) (by decide) (by decide)).trans dims.wide
  exact (free .seen (by decide) (by decide) (by decide)).trans dims.cover

theorem weightBound {W : Nat} (bounded : ∀ j<u.g,(L j).natAbs≤W)
    (space : Small b (2*(u.g*W)+2)) (pos : 0<u.g) :
    Fits b (launch u L) ∧ ∀j,(ext u L j).natAbs≤2*(u.g*W)+2 := by
  have up : mass u L ≤ u.g*W := WordBootWeightRun.sum_bound bounded _ (Nat.le_refl _)
  have top : W≤u.g*W := Nat.le_mul_of_pos_left _ pos
  unfold launch ext line
  constructor
  · apply space.down;omega
  intro j
  unfold launch
  split
  · split
    · have := bounded j (by assumption);omega
    omega
  omega

#print axioms run
#print axioms pair
end WordRAM.Native.Launch
