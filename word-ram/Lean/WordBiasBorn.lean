import WordBiasKeep
import WordBiasSource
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



namespace Bias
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

theorem tipSource (tr : Debit ok G post' E bill) (mk:k∈post'.book.cs)
    (fresh:tip post'.book k∉axes a) :
    let i:=tip post'.book k
    let p:=parent post'.line i
    role a p=.plus ∧ post'.book.p i=(hgt a p-WordClockMin.o a)+WordClockMin.o post' := by
  have p:=Low32.Salary.formula tr (tipIdle tr.after mk).1
  have e:=p.1
  rw [tipSaved tr.after mk,Low32.Salary.amount,ite_eq_right fresh,(tipIdle tr.after mk).2] at e
  exact ⟨(Raw.membership ok).mp (p.2 fresh),e⟩

def duo (i j:Nat) : Terms Nat := [(i,1),(j,1)]

theorem newborn (h:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (tr:Debit ok G post' E bill) (step:ok.step=some post') (mk:k∈post'.book.cs)
    (fresh:tip post'.book k∉axes a)
    (row:Label sc (Ground u) V M dec m i (Raw.offset a (parent post'.line (tip post'.book k))))
    (o:Focused sc u post' V M dec m j)
    (cover:WordRoll.Covers dec (grand u)) (big:maxPrice u W≤K) :
    ∃z v, Rule V M m K 1 (duo i j) 1 1 z v ∧ 0<m ∧
      Label sc (Ground u) (putAt V m v) (putAt M m z) dec (m+1) m (post'.book.p (tip post'.book k)) := by
  obtain ⟨sender,eq⟩:=tipSource tr mk fresh
  let s:a.line.desk.s.Sender:=⟨parent post'.line (tip post'.book k),sender⟩
  obtain ⟨_,_,p,nearby,tiny⟩:=Alarm.split h input s
  have both:=p.add p
  rw [halves] at both
  have A:Piece sc (Ground u) (bias a s) (M i) (twice (halfTag h s)):=⟨both.aux,row.main⟩
  have av:=row.toResident.exactAux (α:=twice (halfTag h s))
    ⟨both.aux,fun l=>by have:=tiny l;unfold twice;omega⟩
    (fun c l e=>List.mem_range.mpr (cover _ _ e))
  obtain ⟨β,B,bv,hot⟩:=o.value
  have t:=A.add B
  change post'.book.p (tip post'.book k)=bias a s+WordClockMin.o post' at eq
  rw [←eq] at t
  let γ:=fun l=>twice (halfTag h s) l+β l
  have win (l:Nat): -16≤γ l ∧ γ l≤16:=by
    have n:=nearby l
    have q:=hot l
    rw [tr.basis] at q
    unfold γ twice near at *
    omega
  have safe:=(WordSize.localBound h.big h.even h.legal input (h.move step).reached).1
  have price:=(safe.raw _ (tipIdle tr.after mk).1).mono big
  have sm:=price.bound t.main
  have pos:=row.live
  refine ⟨M i+M j,fill dec γ,⟨?_,?_,?_,sm,?_,by decide,by decide⟩,by omega,?_⟩
  · simp [duo,row.live,o.live]
  · simp [duo,WordGram.row]
  · intro c
    rw [show combination V (duo i j) c=V i c+V j c by simp [duo,combination],av,bv]
    cases e:dec c <;> simp [fill,e,γ]
  · intro c
    cases e:dec c with
    | none => simp [fill,e]
    | some l => have :=win l;simp only [fill,e,Option.map_some,Option.getD_some];omega
  exact ⟨⟨by omega,by simpa [putAt] using t.main,γ,t.aux,win,by simp [putAt]⟩,by omega⟩

#print axioms newborn
end Bias
end WordRAM.Native
