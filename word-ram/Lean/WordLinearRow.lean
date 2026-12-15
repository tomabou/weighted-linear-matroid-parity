import WordCPUAppend
/-! General short signed combinations. The same address template
supports different primary and auxiliary denominators. No output
coordinate, Gram diagonal or division remainder is supplied. -/
namespace WordRAM.Native.Linear
open WordGram Ordinary ParityCode Lean.Grind
open Stitch (putAt before storeMain)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {b f m r w n i j k t a K : Nat} {ρ : Env b} {h g : Mem b}
    {p q z : Int} {v : Coord→Int}
    {H : File b} {V : Store} {M : Nat→Int} {xs : Terms Nat}
    {F : Type} [Field F] [DecidableEq F] {σ : State b f} {C : Codec F f} {I : InputROM b f}
    {code : List Code}

def Avoid (bank : Bank) : Cmd → Prop
  | .store b _ _ _ _ => b≠bank
  | .both a b => Avoid bank a ∧ Avoid bank b
  | .loop _ _ a => Avoid bank a

theorem untouched (bank : Bank) {c : Cmd} (e : Exec h ρ c g k) :
    Avoid bank c → g bank=h bank := by
  induction e using Exec.rec (motive_2:=fun u _ _ d _ v _ _=>Avoid bank d→v bank=u bank) with
  | @store _ _ a =>
    intro ne
    change a≠bank at ne
    funext i j l;simp [put,Ne.symm ne]
  | both _ _ u v => exact fun h=>(v h.2).trans (u h.1)
  | loop _ _ use => exact use
  | start => rfl
  | step _ _ _ u v => rename_i h;exact (v h).trans (u h)

structure Rule (V : Store) (M : Nat→Int) (m K a : Nat) (xs : Terms Nat)
    (p q z : Int) (v : Coord→Int) : Prop where
  legal : ∀ e∈xs, e.1<m ∧ e.2.natAbs≤a
  main : (WordGram.row M xs).1 = p*z
  digit : ∀c, combination V xs c=q*v c
  mainOK : z.natAbs≤K
  digitOK : ∀c,(v c).natAbs≤16
  exactMain : p≠0
  exactAux : q≠0

structure RoomFor (b n a K w : Nat) (p q : Int) : Prop where
  terms : Small b n
  coef : Small b a
  scalar : Fits b p
  divisor : Fits b q
  square : Fits b (q*q)
  primary : Small b (n*(a*K))
  slot : Small b K
  digit : Small b 16
  bulk : Small b (gramMax w 16)
  sums : Room b n a 16 w

theorem lift (table : TripleTable H V M m r w K) (rule : Rule V M m K a xs p q z v) :
    TripleTable H (putAt V m v) (putAt M m z) m r w K := by
  refine ⟨table.br,table.bw,⟨?_,?_⟩,?_,?_,?_⟩
  · intro t mt k mk l ml;rw [before _ _ mk];exact table.aux.digits t mt k mk l ml
  · intro t mt k mk l ml
    rw [table.aux.matrix t mt k mk l ml,gram,gram,before _ _ mk,before _ _ ml]
  · intro k mk;rw [before _ _ mk];exact table.main _ mk
  · intro k t
    unfold putAt;split
    · exact rule.digitOK _
    exact table.norm _ _
  intro k
  unfold putAt;split
  · exact rule.mainOK
  exact table.size _

theorem previous (legal : ∀e∈xs,e.1<m ∧ e.2.natAbs≤a) (c : Coord) :
    combination (putAt V m v) xs c=combination V xs c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨l,_⟩,rest⟩ := List.forall_mem_cons.mp legal
    rw [combination,combination,before _ _ l,ih rest]

def primFee (n : Nat) := 3+(4+n*17+1+1)+1
def raised (H : File b) (q : Int) := {H with env:=bind H.env .scale q}

theorem issue (table : TripleTable H V M m r w K)
    (rule : Rule V M m K a xs p q z v) (room : RoomFor b xs.length a K w p q)
    (sm : atReg H.env .labels m) (sd : atReg H.env .scale p)
    (args : Call H.env xs.length r w) (bl : atReg H.env .blk 0) (dg : atReg H.env .dig 0)
    (pm : Packed H.main m a xs) (pa : Packed H.aux m a xs) :
    ∃g, Exec H.main H.env storeMain (put H.main .digit 0 m 0 z) (primFee xs.length) ∧
      Exec H.aux (raised H q).env register g (insertCost r w m xs.length) ∧
      TripleTable ⟨put H.main .digit 0 m 0 z,g,(raised H q).env⟩
        (putAt V m v) (putAt M m z) (m+1) r w K := by
  have old := lift table rule
  have div (c : Coord) : combination (putAt V m v) xs c=q*(putAt V m v m c) := by
    rw [previous rule.legal,rule.digit,show putAt V m v m=v from ite_eq_left rfl]
  have den : atReg (raised H q).env .scale q := decode room.divisor
  have ins : Insert H.aux (raised H q).env (putAt V m v) xs m r w a 16 q :=
    ⟨⟨args.terms,args.blocks,args.width⟩,sm,den,pa,old.aux,old.norm,div,rule.exactAux,
      room.sums,room.digit,room.bulk,room.square⟩
  obtain ⟨g,e,_,tab⟩ := register_ok ins
  have ev := digit_eval (r:=0) (d:=0) args.terms bl dg pm table.size room.primary table.main
  have good : Fits b z := room.slot.down rule.mainOK
  have primary : Exec H.main H.env storeMain (put H.main .digit 0 m 0 z) (primFee xs.length) :=
    .store zero_read (var_read sm) zero_read (.quot ev (var_read sd) rule.exactMain rule.main good)
  refine ⟨g,primary,e,table.br,table.bw,tab,?_,old.norm,old.size⟩
  intro l ml
  change get (put H.main .digit 0 m 0 z) .digit 0 l 0=_
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ml) with lt|rfl
  · rw [read_put _ _ _ small_zero (sm.small.down (Nat.le_of_lt lt)) small_zero _ _ _ good,
      ite_eq_right (by omega)]
    exact old.main _ lt
  rw [show putAt M l z l=z from ite_eq_left rfl]
  exact written small_zero sm.small small_zero good

theorem stage_free (σ : State b f) (h : Mem b) (args : Args)
    (bank : Bank) (x y z : Nat) (safe : y≠0 ∨ z≠0) (sy : Small b y) (sz : Small b z) :
    get (stage σ h args) bank x y z=get h bank x y z := by
  induction args with
  | nil => rfl
  | cons _ _ ih =>
    unfold get at *
    simp only [stage,place,put,idx_eq sy,idx_eq sz]
    split <;> try omega
    split <;> try omega

structure Saved (A B : File b) : Prop where
  primary : B.main .gram=A.main .gram
  aux : ∀bank, bank=.label ∨ bank=.coeff → ∀x y z, (y≠0 ∨ z≠0) → Small b y → Small b z →
    get B.aux bank x y z=get A.aux bank x y z
  main : ∀bank, bank=.label ∨ bank=.coeff → ∀x y z, (y≠0 ∨ z≠0) → Small b y → Small b z →
    get B.main bank x y z=get A.main bank x y z

theorem frame (args : Args) {A : File b}
    (pm : Exec (stage σ H.main args) A.env storeMain h k)
    (pa : Exec (stage σ H.aux args) (raised A q).env register g t) :
    Saved H ⟨h,g,(raised A q).env⟩ := by
  have raw (h : Mem b) (args : Args) : (stage σ h args) .gram=h .gram := by
    induction args with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine ⟨(untouched _ pm (by simp [Avoid,storeMain])).trans (raw _ _),?_,?_⟩
  · intro bank yes x y z out sy sz
    have eq := untouched bank pa (by
      rcases yes with rfl|rfl <;> simp [Avoid,register,layer,copyDigits,copyOff,
        saveDigit,saveOff,saveDiag])
    exact (show get g bank x y z=get (stage σ H.aux args) bank x y z from
      by unfold get;rw [eq]).trans (stage_free _ _ _ _ _ _ _ out sy sz)
  intro bank yes x y z out sy sz
  have eq := untouched bank pm (by rcases yes with rfl|rfl <;> simp [Avoid,storeMain])
  exact (show get h bank x y z=get (stage σ H.main args) bank x y z from
    by unfold get;rw [eq]).trans (stage_free _ _ _ _ _ _ _ out sy sz)

#print axioms issue
#print axioms frame
end WordRAM.Native.Linear
