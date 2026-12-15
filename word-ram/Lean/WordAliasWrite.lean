import WordAliasQuote
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}

variable {K : Nat} {ls : List Nat} {X Y Z : Lex P} {α β γ η : Nat→Int}

namespace Virtual
open WordRAM.Alias (Registry expand)
variable {N:Nat} {L R:Nat→Nat}


def bindRow (h:Mem b) (i l r:Nat) :=
  put (put h .label 0 i 0 l) .coeff 0 i 0 r

def assign (f:Nat→Nat) (i j:Nat) := fun z=>if z=i then j else f z

theorem push {h:Mem b} {l t:Nat} (p:Registry h L R N m)
    (lo:0<N) (cap:Small b (N+1)) (mfit:Small b m) (left:l<m) (right:t<m) :
    Registry (bindRow h N l t) (assign L N l) (assign R N t) (N+1) m := by
  have fl:=nat_fits (mfit.down (Nat.le_of_lt left))
  have fr:=nat_fits (mfit.down (Nat.le_of_lt right))
  refine ⟨cap,?_,?_,?_⟩
  · intro j p0 p8
    have h: (idx b 0).val≠N:=by rw [idx_eq small_zero];omega
    simpa only [bindRow,get,put,h,false_and,and_false,ite_false] using p.flags _ p0 p8
  · intro j jl jn
    unfold bindRow assign
    rw [read_put _ _ _ small_zero (cap.down (by omega)) small_zero _ _ _ fr,
        read_put _ _ _ small_zero (cap.down (by omega)) small_zero _ _ _ fl]
    by_cases eq:j=N
    · simp [eq,left]
    simpa [eq] using p.left j jl (by omega)
  intro j jl jn
  unfold bindRow assign
  rw [read_put _ _ _ small_zero (cap.down (by omega)) small_zero _ _ _ fr,
      read_put _ _ _ small_zero (cap.down (by omega)) small_zero _ _ _ fl]
  by_cases eq:j=N
  · simp [eq,right]
  simpa [eq] using p.right j jl (by omega)

def write : Cmd :=
  .both (.store .label .zero (.reg .old) .zero (.reg .outer))
    (.store .coeff .zero (.reg .old) .zero (.reg .inner))

theorem installs {ρ:Env b} (h:Mem b) {l t:Nat}
    (n:atReg ρ .old N) (a:atReg ρ .outer l) (d:atReg ρ .inner t) :
    Exec h ρ write (bindRow h N l t) 10 :=
  .both (.store zero_read (var_read n) zero_read (var_read a))
    (.store zero_read (var_read n) zero_read (var_read d))

structure StateOf (H:File b) (V:Store) (M:Nat→Int) (m r w K:Nat)
    (L R:Nat→Nat) (N:Nat) : Prop where
  store:TripleTable H V M m r w K
  tags:Registry H.main L R N m
  aux:Registry H.aux L R N m

theorem StateOf.table (p:StateOf H V M m r w K L R N) :
    Table H (vector V L R) (prices M L R) N r w K :=
  ⟨_,_,_,_,_,rfl,rfl,p.store,p.tags,p.aux⟩

theorem StateOf.extend (p:StateOf H V M m r w K L R N)
    (lo:0<N) (cap:Small b (N+1)) (mfit:Small b m)
    (l n t:Adr) (left:labelAt σ l<m) (atN:labelAt σ n=N) (right:labelAt σ t<m)
    (a₀:fetch code σ=.capture .old n)
    (a₁:fetch code (next σ)=.capture .outer l)
    (a₂:fetch code (next (next σ))=.capture .inner t)
    (a₃:fetch code (next (next (next σ)))=.execute false write)
    (a₄:fetch code (next (next (next (next σ))))=.execute true write) :
    ∃Y,Run C I code ⟨σ,H⟩ (.step ⟨next (next (next (next (next σ)))),Y⟩) 31 ∧
      StateOf Y V M m r w K (assign L N (labelAt σ l)) (assign R N (labelAt σ t)) (N+1) := by
  let i:=labelAt σ l
  let j:=labelAt σ t
  let A:File b:={H with env:=bind H.env .old N}
  let B:File b:={A with env:=bind A.env .outer i}
  let D:File b:={B with env:=bind B.env .inner j}
  let E:File b:={D with main:=bindRow H.main N i j}
  let Y:File b:={E with aux:=bindRow H.aux N i j}
  have n0:atReg D.env .old N:=by simp [D,B,A,atReg,bind,decode (nat_fits p.tags.slots)]
  have i0:atReg D.env .outer i:=by simp [D,B,atReg,bind,decode (nat_fits (mfit.down (Nat.le_of_lt left))),i]
  have j0:atReg D.env .inner j:=by simp [D,atReg,bind,decode (nat_fits (mfit.down (Nat.le_of_lt right))),j]
  refine ⟨Y,?_,?_,push p.tags lo cap mfit left right,push p.aux lo cap mfit left right⟩
  · refine .more (s':=⟨next σ,A⟩) (p:=3) ?_
      (.more (s':=⟨next (next σ),B⟩) (p:=3) ?_
      (.more (s':=⟨next (next (next σ)),D⟩) (p:=3) ?_
      (.more (s':=⟨next (next (next (next σ))),E⟩) (p:=11) ?_ (.one (p:=11) ?_))))
    · unfold Tick;simp only [a₀]
      have e:=Do.capture (C:=C) (I:=I) (σ:=σ) (H:=H) .old n
      rw [atN] at e;exact e
    · unfold Tick;simp only [a₁];exact .capture .outer l
    · unfold Tick;simp only [a₂];exact .capture .inner t
    · unfold Tick;simp only [a₃];exact .execute (installs _ n0 i0 j0)
    unfold Tick;simp only [a₄];exact .execute (installs _ n0 i0 j0)
  have q:=p.store
  refine ⟨?_,?_,⟨?_,?_⟩,?_,q.norm,q.size⟩
  · simpa [Y,E,D,B,A,atReg,bind] using q.br
  · simpa [Y,E,D,B,A,atReg,bind] using q.bw
  · intro t ht l hl d hd;simpa [Y,bindRow,get,put] using q.aux.digits t ht l hl d hd
  · intro t ht l hl d hd;simpa [Y,bindRow,get,put] using q.aux.matrix t ht l hl d hd
  intro l hl;simpa [Y,E,bindRow,get,put] using q.main l hl

#print axioms StateOf.extend
end Virtual
end WordRAM.Native
