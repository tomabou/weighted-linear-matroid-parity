import WordHighRaw
import WordBiasAtom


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



namespace Bias.Pay
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}


open WordRelative.Signed (rawSource)
open Low32.Salary (amount cent formula)
variable {a₁:Sheet F P}



variable {z:ParityPrice.Lex P} {neg:Bool}

def inputs (negative:Bool) (i j:Nat) : Terms Nat := [(i,Centers.sign negative),(j,Centers.sign negative)]

theorem rule (h:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (basis:post'.line.desk.shelf.B=a.line.desk.shelf.B)
    (sender:role a d=.plus) (eq:z=pay neg (Raw.offset a d+WordClockMin.o post'))
    (row:Label sc (Ground u) V M dec m i (Raw.offset a d))
    (o:Focused sc u post' V M dec m j)
    (cover:WordRoll.Covers dec (grand u)) (small:(mainAxis sc).Small K z) :
    ∃q v, Rule V M m K 1 (inputs neg i j) 1 1 q v ∧ 0<m ∧
      Label sc (Ground u) (putAt V m v) (putAt M m q) dec (m+1) m z := by
  let s:a.line.desk.s.Sender:=⟨d,sender⟩
  obtain ⟨_,_,p,nearby,tiny⟩:=Alarm.split h input s
  have both:=p.add p
  rw [halves] at both
  have A:Piece sc (Ground u) (bias a s) (M i) (twice (halfTag h s)):=⟨both.aux,row.main⟩
  have av:=row.toResident.exactAux (α:=twice (halfTag h s))
    ⟨both.aux,fun l=>by have:=tiny l;unfold twice;omega⟩
    (fun c l e=>List.mem_range.mpr (cover _ _ e))
  obtain ⟨β,B,bv,hot⟩:=o.value
  have t:=A.add B
  change z=pay neg (bias a s+WordClockMin.o post') at eq

  let γ:=fun l=>twice (halfTag h s) l+β l
  have win (l:Nat): -16≤γ l ∧ γ l≤16:=by
    have n:=nearby l
    have q:=hot l
    rw [basis] at q
    unfold γ twice near at *
    omega
  let D:=fun l=>Centers.sign neg * γ l
  let P₀:=Centers.sign neg * (M i+M j)
  have zz:Piece sc (Ground u) z P₀ D:=by
    rw [eq]
    cases neg
    · simpa [pay,P₀,D,γ,Centers.sign] using t
    simpa [pay,P₀,D,γ,Centers.sign] using t.neg
  have lim(l:Nat):-16≤D l ∧ D l≤16:=by have:=win l;cases neg <;>simp [Centers.sign,D] <;>omega
  have pos:=row.live
  refine ⟨P₀,fill dec D,⟨?_,?_,?_,small.bound zz.main,?_,by decide,by decide⟩,by omega,?_⟩
  · cases neg <;>simp [inputs,row.live,o.live,Centers.sign]
  · cases neg <;>simp [inputs,WordGram.row,P₀,Centers.sign];omega
  · intro c
    rw [show combination V (inputs neg i j) c=Centers.sign neg*(V i c+V j c) by
      cases neg <;>simp [inputs,combination,Centers.sign];omega,av,bv]
    cases e:dec c <;>simp [fill,e,γ,D]
  · intro c
    cases e:dec c with
    | none => simp [fill,e]
    | some l => have :=lim l;simp only [fill,e,Option.map_some,Option.getD_some];omega
  exact ⟨⟨by omega,by simp only [putAt,ite_true];exact zz.main,D,zz.aux,lim,by simp [putAt]⟩,by omega⟩

def operands : List (Expr×Expr):=
  [(Bias.source (.reg .outer),.reg .inner),(Bias.source .zero,.reg .inner)]
def reprice:=edit 0 operands 1 1

theorem atom (h:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (basis:post'.line.desk.shelf.B=a.line.desk.shelf.B)
    (sender:role a d=.plus) (eq:z=pay neg (Raw.offset a d+WordClockMin.o post'))
    (row:Label sc (Ground u) V M dec m i (Raw.offset a d))
    (o:Focused sc u post' V M dec m j)
    (cover:WordRoll.Covers dec (grand u)) (small:(mainAxis sc).Small K z)
    (front tail:List Code) (pc:Small b (front.length+18))
    (tab:TripleTable H V M m r w K) (cfg:Published H n m)
    (src:atReg H.env .outer (d+1:Nat)) (sg:atReg H.env .inner (Centers.sign neg))
    (loc:get H.main .gram 13 (d+1) 1=i)
    (org:get H.main .gram 13 0 1=j)
    (room:RoomFor b 2 1 K w 1 1) (sm:Small b (m+1)) :
    ∃D q V' M',Run C I (front++reprice++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+19))) q ∧ q≤birthFee r w m ∧
      TripleTable D V' M' (m+1) r w K ∧ Published D n (m+1) ∧
      TipFrame H D n m ∧ 0<m ∧
      Label sc (Ground u) V' M' dec (m+1) m z ∧
      Centers.Intact V M m V' M' := by
  obtain ⟨out,v,e,pos,f⟩:=rule h input basis sender eq row o cover small
  have cf:=cfg.fixed
  have coeff:=readReg sg (by decide) (by decide)
  have fd:Dynamic.Feed H operands (inputs neg i j):=
    .cons (readSource cf loc (fun D s=>var_read (r:=.outer)
      ((s.env .outer (by decide) (by decide)).trans src))) coeff
      (.cons (readSource cf org (fun _ _=>zero_read)) coeff .nil)
  obtain ⟨D,q,go,cost,s,u,e⟩:=mutate (es:=operands) (C:=C) (I:=I) (σ:=σ) front tail pc tab
    (d':=0) (by decide) cfg e room sm (by simp [inputs]) fd
  exact ⟨D,q,_,_,go,cost,s,u,.kept cfg e,pos,f,
    fun l lt=>⟨before _ _ lt,before _ _ lt⟩⟩

#print axioms rule
#print axioms atom
end Bias.Pay
end WordRAM.Native
