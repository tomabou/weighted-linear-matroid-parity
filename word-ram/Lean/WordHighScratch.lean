import WordHighSelector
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

variable {v z':Nat×Nat} {left right dest:Expr} {a₀:Mem b}

def store (dest left right:Expr):Cmd:=
  .both (.store .gram (lit 26) dest .zero left)
    (.store .gram (lit 26) dest (.reg .labels) right)
def writeOne (h:Mem b) (i k v:Nat):=put h .gram 26 i k v
def writePair (h:Mem b) (i:Nat) (v:Nat×Nat):=writeOne (writeOne h i 0 v.1) i 1 v.2
def At (h:Mem b) (i:Nat) (v:Nat×Nat):Prop:=
  get h .gram 26 i 0=v.1 ∧ get h .gram 26 i 1=v.2

structure Safe (h g:Mem b):Prop where
  kept:keep h g
  other:∀a,a≠.gram→g a=h a
theorem Safe.refl (h:Mem b):Safe h h:=⟨fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
theorem Safe.trans (s:Safe h g) (d:Safe g a₀):Safe h a₀:=
  ⟨fun i e f j k=>(d.kept i e f j k).trans (s.kept i e f j k),
   fun _ e=>(d.other _ e).trans (s.other _ e)⟩

theorem oneway (h:Mem b) (i j k:Nat):Safe h (writeOne h i j k):=by
  constructor
  · intro p m ne a b;simp [writeOne,get,put,idx_eq m,ne]
  intro a ne;funext u v w;simp [writeOne,put,ne]
theorem pairSafe (h:Mem b) (i:Nat) (v:Nat×Nat):Safe h (writePair h i v):=
  (oneway h i 0 v.1).trans (oneway _ i 1 v.2)

theorem storeAt (c:Const ρ)
    (whereAt:∀g,Safe h g→Reads g ρ dest i)
    (first:Reads h ρ left v.1)
    (last:∀g,Safe h g→Reads g ρ right v.2):
    ∃d,Exec h ρ (store dest left right) (writePair h i v) d ∧
      d≤110+2*load dest+load left+load right:=by
  have s:=oneway h i 0 v.1
  obtain ⟨_,a,la⟩:=whereAt h (Safe.refl h)
  obtain ⟨_,d,ld⟩:=whereAt _ s
  obtain ⟨_,l,ll⟩:=first
  obtain ⟨_,r,lr⟩:=last _ s
  exact ⟨_,.both (.store (c.literal 26 (by decide)) a zero_read l)
    (.store (c.literal 26 (by decide)) d (var_read c.one) r),by omega⟩

theorem atPair (room:Small b 66) (si:Small b i) (sl:Small b v.1) (sr:Small b v.2) (h:Mem b):
    At (writePair h i v) i v:=by
  have p:=room.down (show 26≤66 by decide)
  have q:=room.down (show 1≤66 by decide)
  simp [At,writePair,writeOne,get,put,idx_eq p,idx_eq si,idx_eq q,idx_eq small_zero,
    decode (nat_fits sl),decode (nat_fits sr)]

theorem At.keep (a:At h i v) (si:Small b i) (ne:i≠j) (v':Nat×Nat):
    At (writePair h j v') i v:=by
  simpa [At,writePair,writeOne,get,put,idx_eq si,ne] using a

theorem moved (s:Slots h N m x A) (c:Const ρ) (s₀:Small b m)
    (si:atReg ρ .inner i) (mi:i∈axes x) (sz:Small b N) (rd:Ready sc u x)
    (dest:Expr) (whereAt:∀g,Safe h g→Reads g ρ dest j):
    ∃d,Exec h ρ (store dest leftE rightE) (writePair h j (entry x A i)) d ∧
      d≤110+2*load dest+load leftE+load rightE:=
  storeAt c whereAt (rowRead s c si mi sz s₀ rd).1
    (fun _ f=>(rowRead (s.move f.kept c.space) c si mi sz s₀ rd).2.1)

def Valid (h:Mem b) (m t:Nat):Prop:=
  ∀j<t,∃v,At h j v ∧ v.1<m ∧ v.2<m

theorem Valid.write (a:Valid h m t) (size:Small b t) (room:Small b 66)
    (small:Small b m) (idx:i<t) (l:v.1<m) (r:v.2<m):Valid (writePair h i v) m t:=by
  intro j hj
  by_cases eq:j=i
  · subst j
    exact ⟨v,atPair room (size.down (Nat.le_of_lt idx)) (small.down (Nat.le_of_lt l)) (small.down (Nat.le_of_lt r)) h,l,r⟩
  obtain ⟨y,u,v,w⟩:=a j hj
  exact ⟨y,u.keep (size.down (Nat.le_of_lt hj)) eq _,v,w⟩

def clear:Cmd:=.loop .inner (.reg .terms) (store (.reg .inner) .zero .zero)
theorem clean (h:Mem b) (c:Const ρ) (num:atReg ρ .terms t) (pos:0<m):
    ∃g d,Exec h ρ clear g d ∧ d≤4+117*t ∧ Safe h g ∧ Valid g m t:=by
  have step (n:Nat)(le:n≤t):
      ∃g d,Steps h ρ .inner (store (.reg .inner) .zero .zero) n g d ∧ d≤1+117*n ∧
        Safe h g ∧ Valid g m n:=by
    induction n with
    | zero=>exact ⟨h,_,.start,by omega,Safe.refl _,fun _ h=>by omega⟩
    | succ n ih=>
      obtain ⟨g,d,e,q,s,v⟩:=ih (by omega)
      have sn:Small b n:=num.small.down (by omega)
      have c':Const (bind ρ .inner n):=⟨c.one,c.neg,c.space⟩
      have k:atReg (bind ρ .inner n) .inner n:=by simp [atReg,bind,decode (nat_fits sn)]
      obtain ⟨_,f,l⟩:=storeAt (v:=(0,0)) (h:=g) (left:=.zero) (right:=.zero) c'
        (fun _ _=>Reads.reg k) .zero (fun _ _=>.zero)
      refine ⟨_,_,.step e sn f,?_,s.trans (pairSafe _ _ _),?_⟩
      · change _≤110+2*1+1+1 at l;omega
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · obtain ⟨z,a,va,vb⟩:=v j lt
        exact ⟨z,a.keep (sn.down (Nat.le_of_lt lt)) (Nat.ne_of_lt lt) _,va,vb⟩
      exact ⟨(0,0),atPair c.space sn small_zero small_zero g,pos,pos⟩
  obtain ⟨g,d,e,q,s,v⟩:=step t (Nat.le_refl _)
  exact ⟨g,_,.loop (var_read num) e,by omega,s,v⟩

#print axioms moved
#print axioms clean
end WordRAM.Native.Virtual.Feed
