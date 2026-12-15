import WordBiasSource
import WordClockCapOffer
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


namespace Origin
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
variable {K n d : Nat} {X Y : ParityPrice.Lex P} {α β : Nat→Int}
    {z t : Int} {v : Coord→Int} {D : File b}

open Bias (Focused)
open Virtual (StateOf vector prices)
open WordAudit.Clock.Cap (Offer)
open WordBootGate (captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
variable {L R : Nat→Nat} {N : Nat} {left right : Adr}


def debt (L R : Nat→Nat) (i j : Nat) : Terms Nat :=
  [(L i,-1),(R i,-1),(L j,-1),(R j,-1)]

structure Chosen (sc:Scalars P) (u:Input F P) (a:Sheet F P) (V:Store) (M:Nat→Int)
    (dec:Coord→Option Nat) (L R:Nat→Nat) (N i j:Nat) (X:ParityPrice.Lex P) : Prop where
  content : ∃ Z W, Alarm.Quote sc u a X Z W ∧
    Label sc (Ground u) (vector V L R) (prices M L R) dec N i Z ∧
    Label sc (Ground u) (vector V L R) (prices M L R) dec N j W

theorem actual (p : Offer sc u a σ dec N (vector V L R) (prices M L R) i j X) :
    Chosen sc u a V M dec L R N (labelAt σ (.reg i)) (labelAt σ (.reg j)) X := ⟨p.content⟩

theorem actualIndirect (p : Offer sc u a σ dec N (vector V L R) (prices M L R)
    (Probe.index σ i) (Probe.index σ j) X) :
    Chosen sc u a V M dec L R N (labelAt σ (.ptr i)) (labelAt σ (.ptr j)) X := by
  refine ⟨?_⟩
  have eq (i : Nat) : labelAt σ (.ptr i)=Probe.index σ (Probe.index σ i) := by
    have e : socket σ (.ptr i) = idx b (Probe.index σ i) := by
      apply Fin.ext
      exact (idx_eq (σ.ix (idx b i)).isLt).symm
    rw [labelAt,e];rfl
  rw [eq,eq]
  exact p.content

theorem rule {post : Sheet F P}
    (p : Chosen sc u a V M dec L R N i j X) (st : StateOf H V M m r w K L R N)
    (cover : ∀c l,dec c=some l→l∈Ground u)
    (oo : WordClockMin.o post= -X) (bb : post.line.desk.shelf.B=a.line.desk.shelf.B)
    (small : (mainAxis sc).Small K (WordClockMin.o post)) :
    ∃ z v, Rule V M m K 1 (debt L R i j) 1 1 z v ∧
      Focused sc u post (putAt V m v) (putAt M m z) dec (m+1) m ∧
      Resident sc (Ground u) (putAt V m v) (putAt M m z) dec (m+1) m (WordClockMin.o post) := by
  obtain ⟨Z,W,⟨eq,α,β,h,g,norm⟩,l,r⟩:=p.content
  obtain ⟨li,_⟩:=st.tags.left _ l.pos l.live
  obtain ⟨lj,_⟩:=st.tags.left _ r.pos r.live
  obtain ⟨ri,_⟩:=st.tags.right _ l.pos l.live
  obtain ⟨rj,_⟩:=st.tags.right _ r.pos r.live
  have vi:=l.toResident.exactAux h cover
  have vj:=r.toResident.exactAux g cover
  have first : Piece sc (Ground u) Z (prices M L R i) α:=⟨h.1,l.main⟩
  have second : Piece sc (Ground u) W (prices M L R j) β:=⟨g.1,r.main⟩
  have yy:=(first.add second).neg
  rw [eq,←oo] at yy
  let γ := fun j=> -(α j+β j)
  let z := -(prices M L R i+prices M L R j)
  have hot (t : Nat) : -14≤γ t+mid post.line.desk.shelf.B t ∧
      γ t+mid post.line.desk.shelf.B t≤14 := by rw [bb];have:=norm t;unfold γ;omega
  have guard (t : Nat) : -16≤γ t ∧ γ t≤16 := by
    have := hot t;have:=center post.line.desk.shelf.B t;omega
  have y' : Piece sc (Ground u) (WordClockMin.o post) (putAt M m z m) γ := by
    rw [show putAt M m z m=z by simp [putAt]]
    exact yy
  have v' : putAt V m (fill dec γ) m=fill dec γ := by simp [putAt]
  refine ⟨z,fill dec γ,⟨?_,?_,?_,small.bound yy.main,?_,by decide,by decide⟩,
    ⟨by omega,γ,y',v',hot⟩,⟨by omega,y'.main,γ,y'.aux,guard,v'⟩⟩
  · simp [debt,li,lj,ri,rj]
  · simp [debt,WordGram.row,z,Virtual.prices];omega
  · intro c
    have h:=congrFun vi c;have g:=congrFun vj c
    unfold vector at h g
    cases e:dec c <;> simp [fill,e,γ,debt,combination] at h g ⊢ <;> omega
  intro c;cases e:dec c with
  | none => simp [fill,e]
  | some l => have:=guard l;simp [fill,e];omega

#print axioms rule
end Origin
end WordRAM.Native
