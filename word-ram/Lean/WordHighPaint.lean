import WordHighScratch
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

variable {A:Map}

def rows (p N:Nat):=p+2*N+1
def firstKey (p:Nat) (A:Map) (i:Nat):=p+A.name i
def highKey (p N:Nat) (A:Map) (i:Nat):=p+N+A.name i
def halfSlot:=Expr.add (.reg .tj) (readAt 13)
def fullSlot:=Expr.add (.add (.reg .tj) (.reg .ti)) (readAt 13)
def pay:=Cmd.both (store halfSlot leftE rightE) (store fullSlot fullE .zero)

structure Window (ρ:Env b) (p N:Nat) : Prop extends Const ρ where
  num:atReg ρ .ti N
  base:atReg ρ .tj p
  total:atReg ρ .terms (rows p N)

theorem halfRead (c:Window ρ p N) (s:Slots h N m x A) (si:atReg ρ .inner i) (mi:i∈axes x):
    Reads h ρ halfSlot (firstKey p A i) ∧ Reads h ρ fullSlot (highKey p N A i):=by
  have v:=read8 (h:=h) c.toConst si (p:=13) (by decide)
  rw [s.fwd _ mi] at v
  have e:Small b (p+2*N+1):=c.total.small
  have le:=(s.bound i mi).2
  have add:Reads h ρ (.add (.reg .tj) (.reg .ti)) (p+N:Nat):=by
    rw [Int.natCast_add];exact (Reads.reg c.base).added (.reg c.num) (e.down (by omega))
  unfold firstKey highKey
  rw [Int.natCast_add,Int.natCast_add]
  exact ⟨(Reads.reg c.base).added v (e.down (by omega)),add.added v (e.down (by omega))⟩

def paid (h:Mem b) (p N:Nat) (x:Sheet F P) (A:Map) (i:Nat):=
  writePair (writePair h (firstKey p A i) (entry x A i)) (highKey p N A i) (second x A i,0)

theorem payStep (rd:Ready sc u x) (s:Slots h N m x A) (c:Window ρ p N)
    (sm:Small b m) (si:atReg ρ .inner i) (mi:i∈axes x) :
    ∃d,Exec h ρ pay (paid h p N x A i) d ∧ d≤2200:=by
  obtain ⟨_,one,u⟩:=moved s c.toConst sm si mi c.num.small rd halfSlot
    (fun _ f=>(halfRead c (s.move f.kept c.space) si mi).1)
  let H:=writePair h (firstKey p A i) (entry x A i)
  have next:Slots H N m x A:=s.move (pairSafe _ _ _).kept c.space
  obtain ⟨_,two,v⟩:=storeAt (v:=(second x A i,0)) (h:=H) (dest:=fullSlot) (right:=.zero) c.toConst
    (fun _ f=>(halfRead c (next.move f.kept c.space) si mi).2)
    (rowRead next c.toConst si mi c.num.small sm rd).2.2 (fun _ _=>.zero)
  have b:110+2*load halfSlot+load leftE+load rightE+
      (110+2*load fullSlot+load fullE+load .zero)≤2200:=by decide
  exact ⟨_,.both one two,Nat.le_trans (Nat.add_le_add u v) b⟩

structure Docket (h:Mem b) (p N m:Nat) (x:Sheet F P) (A:Map) (n:Nat):Prop where
  valid:Valid h m (rows p N)
  ready:∀i<n,i∈axes x → At h (firstKey p A i) (entry x A i) ∧
    At h (highKey p N A i) (second x A i,0)

theorem Docket.take (q:Docket h p N m x A i) (s:Slots h N m x A)
    (sm:Small b m) (room:Small b 66) (cap:Small b (rows p N)) (mi:i∈axes x):
    Docket (paid h p N x A i) p N m x A (i+1):=by
  have room₁ (j:Nat) (mj:j∈axes x):firstKey p A j<p+N:=by unfold firstKey;have:=(s.bound _ mj).2;omega
  have room₂ (j:Nat) (mj:j∈axes x):highKey p N A j<rows p N:=by
    unfold highKey rows;have:=(s.bound _ mj).2;omega
  have room₃ (j:Nat) (mj:j∈axes x):firstKey p A j<rows p N:=by
    unfold rows;have:=room₁ j mj;omega
  have keys (j:Nat) (mj:j∈axes x):firstKey p A j<highKey p N A i ∧ firstKey p A i<highKey p N A j:=
    by unfold highKey;have:=room₁ j mj;have:=room₁ i mi;omega
  obtain ⟨hl,hr,fl⟩:=s.valid _ mi
  have mv:=q.valid.write cap room sm (room₃ _ mi) hl hr
  have pos:0<m:=Nat.zero_lt_of_lt s.value
  refine ⟨mv.write (v:=(second x A i,0)) cap room sm (room₂ _ mi) fl pos,?_⟩
  intro j hj mj
  have sa:=cap.down (Nat.le_of_lt (room₃ _ mj))
  have sb:=cap.down (Nat.le_of_lt (room₂ _ mj))
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
  · have ne:A.name j≠A.name i:=by
      intro e;have v:=s.inv _ mj;rw [e,s.inv _ mi] at v;omega
    obtain ⟨a,b⟩:=q.ready _ lt mj
    exact ⟨(a.keep sa (show firstKey p A j≠firstKey p A i by unfold firstKey;omega) _).keep sa
        (Nat.ne_of_lt (keys j mj).1) _,
      (b.keep sb (Nat.ne_of_gt (keys j mj).2) _).keep sb
        (show highKey p N A j≠highKey p N A i by unfold highKey;omega) _⟩
  subst j
  exact ⟨(atPair (v:=entry x A i) room sa (sm.down (Nat.le_of_lt hl))
      (sm.down (Nat.le_of_lt hr)) h).keep sa (Nat.ne_of_lt (keys i mi).1) _,
    atPair (v:=(second x A i,0)) room sb (sm.down (Nat.le_of_lt fl)) small_zero _⟩

def batch:=Cmd.loop .inner (.reg .ti) (.loop .blk (readAt 3) pay)
theorem paint (rd:Ready sc u x) (c:Window ρ p N) (s:Slots h N m x A) (sm:Small b m)
    (valid:Valid h m (rows p N)):
    ∃g d,Exec h ρ batch g d ∧ d≤4+2300*N ∧ Safe h g ∧ Docket g p N m x A N:=by
  have step (i:Nat)(le:i≤N):
      ∃g d,Steps h ρ .inner (.loop .blk (readAt 3) pay) i g d ∧
        d≤1+2300*i ∧ Safe h g ∧ Docket g p N m x A i:=by
    induction i with
    | zero=>exact ⟨h,_,.start,by omega,Safe.refl _,valid,fun _ h=>by omega⟩
    | succ i ih=>
      obtain ⟨g,d,e,q,safe,v⟩:=ih (by omega)
      have sn:Small b i:=c.num.small.down (by omega)
      have sit:atReg (bind ρ .inner i) .inner i:=by simp [atReg,bind,decode (nat_fits sn)]
      have inWin:Window (bind (bind ρ .inner i) .blk 0) p N:=
        ⟨⟨c.one,c.neg,c.space⟩,c.num,c.base,c.total⟩
      have co:Const (bind ρ .inner i):=⟨c.one,c.neg,c.space⟩
      have tab:=s.move safe.kept c.space
      have seen:=read8 (h:=g) co sit (p:=3) (by decide)
      rw [tab.active _ le] at seen
      obtain ⟨_,look,l⟩:=seen
      change _≤26 at l
      by_cases yes:i∈axes x
      · rw [ite_eq_left yes] at look
        obtain ⟨_,f,y⟩:=payStep rd tab inWin sm (i:=i) sit yes
        refine ⟨_,_,.step e sn (.loop look (.step .start small_zero f)),by omega,
          safe.trans ((pairSafe _ _ _).trans (pairSafe _ _ _)),v.take tab sm c.space c.total.small yes⟩
      rw [ite_eq_right yes] at look
      refine ⟨_,_,.step e sn (.loop look .start),by omega,safe,v.valid,?_⟩
      intro j hj mj
      exact v.ready j (by grind) mj
  obtain ⟨g,d,run,le,q,v⟩:=step N (Nat.le_refl _)
  exact ⟨g,_,.loop (var_read c.num) run,by omega,q,v⟩

#print axioms paint
end WordRAM.Native.Virtual.Feed
