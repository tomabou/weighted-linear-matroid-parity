import WordAliasWrite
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


def stencil:Cmd:=
  let e:Expr:=.add (.reg .ti) (.reg .ti)
  .both (.store .label .zero .zero e (.reg .old))
    (.store .label .zero .zero (.add e (.reg .old)) .zero)
def flagger:Cmd:=.loop .ti (.reg .terms) stencil

def flags (h:Mem b):Nat→Mem b
  | 0=>h
  | n+1=>put (put (flags h n) .label 0 0 (n+n) 1) .label 0 0 (n+n+1) 0

theorem flagRun {ρ:Env b} (h:Mem b) (room:Small b 8)
    (one:atReg ρ .old 1) (four:atReg ρ .terms 4) :
    Exec h ρ flagger (flags h 4) 80 := by
  have aux (n:Nat) (size:n≤4) :
      Steps h ρ .ti stencil n (flags h n) (1+n*19):=by
    induction n with
    | zero=>exact .start
    | succ n ih=>
      have inc:=ih (by omega)
      have fit:Small b n:=room.down (by omega)
      have c:atReg (bind ρ .ti n) .ti n:=by simp [atReg,bind,decode (nat_fits fit)]
      have j:atReg (bind ρ .ti n) .old 1:=by simpa [atReg,bind] using one
      have even (g:Mem b): Eval g (bind ρ .ti n) (.add (.reg .ti) (.reg .ti)) (↑(n+n):Int) 3:=by
        rw [Int.natCast_add]
        exact .add (var_read c) (var_read c) (by rw [←Int.natCast_add];exact nat_fits (room.down (by omega)))
      have odd (g:Mem b):Eval g (bind ρ .ti n) (.add (.add (.reg .ti) (.reg .ti)) (.reg .old))
          (↑(n+n+1):Int) 5:=by
        rw [Int.natCast_add,Int.natCast_one]
        exact .add (even _) (var_read j) (by rw [←Int.natCast_one,←Int.natCast_add];exact nat_fits (room.down (by omega)))
      rw [show 1+(n+1)*19=1+n*19+(7+9)+3 by omega]
      refine .step inc fit (.both (.store zero_read zero_read (even _) (var_read j))
        (.store zero_read zero_read (odd _) .zero))
  exact .loop (var_read four) (aux 4 (by decide))

theorem flags_ok (h:Mem b) (room:Small b 8) : Registry (flags h 4) L R 1 m := by
  have fact (n:Nat) (hi:n≤4) (t:Nat) (lt:t<2*n) :
      get (flags h n) .label 0 0 t=0 ↔ t%2=1:=by
    induction n with
    | zero=>omega
    | succ n ih=>
      have small:=room.down (show t≤8 by omega)
      rw [flags,read_put _ _ _ small_zero small_zero small _ _ _ fits_zero,
        read_put _ _ _ small_zero small_zero small _ _ _ (show Fits b 1 from room.down (by decide))]
      simp only [true_and]
      split
      · omega
      split
      · omega
      exact ih (by omega) (by omega)
  exact ⟨room.down (by decide),fun t _ ht=>fact 4 (by decide) t ht,
    fun i lo hi=>by omega,fun i lo hi=>by omega⟩

theorem flagPreserve (h:Mem b) (q:Nat) (bank:Bank) (ne:bank≠.label)
    (i j k:Nat) : get (flags h q) bank i j k=get h bank i j k:=by
  induction q with
  | zero=>rfl
  | succ q ih=>simpa [flags,get,put,ne] using ih

theorem beginTable (p:TripleTable H V M m r w K) (room:Small b 8)
    (a₀:fetch code σ=.lit .old 1)
    (a₁:fetch code (next σ)=.lit .terms 4)
    (a₂:fetch code (next (next σ))=.execute false flagger)
    (a₃:fetch code (next (next (next σ)))=.execute true flagger) :
    ∃Y,Run C I code ⟨σ,H⟩ (.step ⟨next (next (next (next σ))),Y⟩) 164 ∧
      StateOf Y V M m r w K L R 1 := by
  let A:File b:={H with env:=bind H.env .old 1}
  let B:File b:={A with env:=bind A.env .terms 4}
  let E:File b:={B with main:=flags H.main 4}
  let Y:File b:={E with aux:=flags H.aux 4}
  have f1:Fits b 1:=room.down (by decide)
  have f4:Fits b 4:=room.down (by decide)
  have u1:atReg B.env .old 1:=by simp [B,A,bind,atReg,decode f1]
  have u4:atReg B.env .terms 4:=by simp [B,bind,atReg,decode f4]
  refine ⟨Y,?_,?_,flags_ok _ room,flags_ok _ room⟩
  · refine .more (s':=⟨next σ,A⟩) (p:=1) ?_
      (.more (s':=⟨next (next σ),B⟩) (p:=1) ?_
      (.more (s':=⟨next (next (next σ)),E⟩) (p:=81) ?_ (.one (p:=81) ?_)))
    · unfold Tick;simp only [a₀];exact .lit _ f1
    · unfold Tick;simp only [a₁];exact .lit _ f4
    · unfold Tick;simp only [a₂];exact .execute (flagRun _ room u1 u4)
    unfold Tick;simp only [a₃];exact .execute (flagRun _ room u1 u4)
  refine ⟨?_,?_,⟨?_,?_⟩,?_,p.norm,p.size⟩
  · simpa [Y,E,B,A,atReg,bind] using p.br
  · simpa [Y,E,B,A,atReg,bind] using p.bw
  · intro t ht l hl d hd;exact (flagPreserve H.aux 4 .digit (by decide) _ _ _).trans (p.aux.digits t ht l hl d hd)
  · intro t ht l hl d hd;exact (flagPreserve H.aux 4 .gram (by decide) _ _ _).trans (p.aux.matrix t ht l hl d hd)
  intro i hi;exact (flagPreserve H.main 4 .digit (by decide) _ _ _).trans (p.main i hi)

#print axioms beginTable
end Virtual
end WordRAM.Native

