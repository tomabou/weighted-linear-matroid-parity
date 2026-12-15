import WordRepackActive
import WordSalaryWarm
namespace WordRAM.Native.Repack.Active
open Ordinary WordGram ParityCode
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
open Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Low32.Ingest (plane Grid)
open WordRelative.Source (Good boot seed)

open PortController (span grand)
open WordOrbit.Packed (previous priorAxis)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {b m r w i j n a k f : Nat} {h g y : Mem b} {ρ : Env b} {c : Bank}
  {S : Nat→Nat} {H D : File b} {V : Store} {M : Nat→Int} {K : Nat}
  {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}
  {u : Input F P} {sc : Scalars P} {A : Harvest F P} {routes : Nat→List Nat}


variable {s : Nat} {T : TensorBlocks.Table} {L : Nat→Int} {xs : List Nat} {X : ParityPrice.Lex P}

structure Directory (h : Mem b) (S : Nat→Nat) (xs : List Nat) (m : Nat) : Prop where
  zero : 0<m
  addr : ∀i∈xs,Small b (i+1)
  row : ∀i∈xs,get h .gram 13 (i+1) 0=S i
  bound : ∀i∈xs,S i<m

theorem Directory.live (p : Directory h S A.front.desk.shelf.axes m) : Live A h S m :=
  ⟨p.zero,p.row,p.bound⟩

def firstKey := Expr.add (.add (.reg .hit) (.mul (.reg .scale) (.reg .old))) (.reg .outer)
def firstCode := Low32.Ingest.plane 13 0 .old .labels firstKey

theorem seedMap (a : Birth.Live H n s i) (pos : 0<s) :
    ∃h,Exec H.main H.env firstCode h (4+(i+1)*49) ∧ Low32.Ingest.Same H.main h 13 0 1 ∧
    Grid h 13 0 (i+1) 1 (fun j _=>(s+n-1+j:Nat)) := by
  have q := Low32.Ingest.load (p:=13) (d:=0) (e:=firstKey) (t:=7)
    (old:=H.main) (f:=fun j _=>(s+n-1+j:Nat)) (I:=.labels) (n:=1) a.fixed
    (by decide) (by decide) a.ix a.fixed.one (by decide) (a.fixed.space.down (by decide))
  have fee : Low32.Ingest.cost 13 0 (i+1) 1 7=4+(i+1)*49 := by unfold Low32.Ingest.cost;ring
  rw [fee] at q
  apply q
  intro j mj k _ g _
  let ρ := bind (bind H.env .outer j) .inner k
  have k₀ : atReg ρ .hit (s+n+i:Nat) := a.next
  have k₁ : atReg ρ .scale (-1) := a.fixed.neg
  have k₂ : atReg ρ .old (i+1:Nat) := a.ix
  have k₃ : atReg ρ .outer j := decode (nat_fits (a.ix.small.down (by omega)))
  have neg := Eval.mul (h:=g) (var_read k₁) (var_read k₂) (a.ix.small.down (by omega))
  have t := Eval.add (var_read k₀) neg (a.next.small.down (by omega))
  have fit := a.next.small.down (show s+n-1+j≤s+n+i by omega)
  refine ⟨?_,nat_fits fit⟩
  rw [show ((s+n-1+j:Nat):Int)=(s+n+i:Nat)+(-1:Int)*(i+1:Nat)+j by omega]
  exact .add t (var_read k₃) (fit.down (by omega))

theorem frame (a : Low32.Ingest.Same h g 13 0 1) (p : Nat) (small : Small b p) (ne : p≠13) (i j : Nat) :
    get g .gram p i j=get h .gram p i j := by
  have t := a.gr p small i (idx b j).val (idx b j).isLt (.inl ne)
  simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] using t

theorem has (a : Low32.Ingest.Same h g 13 0 1) (p : Low32.Has sc h n i X) : Low32.Has sc g n i X := by
  obtain ⟨v,r,d⟩ := p.present
  exact ⟨v,⟨r.addr,fun t ht=>(frame a 0 (by unfold Small;exact Nat.two_pow_pos _) (by decide) _ _).trans (r.read _ ht),r.bound⟩,d⟩

theorem first (front tail : List Code) (pc : Small b front.length)
    (ok : Good T sc u (boot T sc u)) (ready : Birth.First ok L K H)
    (cash : Low32.Salary.Cash.Live sc H.main (grand u) j (seed ok).x S) :
    ∃ B, Run C I (front++[.execute false firstCode]++tail) (atPC σ H front.length)
      (.step (atPC σ B (front.length+1))) (5+(span u+1)*49) ∧
      Birth.First ok L K B ∧ Low32.Salary.Cash.Live sc B.main (grand u) j (seed ok).x S ∧
      Directory B.main (fun i=>Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
        (Birth.shift (grand u)+grand u+span u) ∧ Low32.Ingest.Same H.main B.main 13 0 1 ∧ B.aux=H.aux ∧ B.env=H.env := by
  obtain ⟨low,rich,J,y,prog,M,V,scJ,uJ,ini,started,build,slots⟩ := ready
  have pos : 0<Birth.shift (grand u) := Nat.zero_lt_succ _
  obtain ⟨h,e,r,t⟩ := seedMap build.ready pos
  let D := H.save false h
  have inst := WordBootCell.embedded front [.execute false firstCode] tail 0 (by decide)
  rw [Nat.add_zero] at inst
  have ex := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=H) (l:=false) (c:=firstCode) pc inst e
  have sr : Small b 66 := build.ready.fixed.space
  have r5 := frame r 5 (sr.down (by decide)) (by decide)
  have r6 := frame r 6 (sr.down (by decide)) (by decide)
  have r10 := frame r 10 (sr.down (by decide)) (by decide)
  have bound (i : Nat) (hi : i∈(seed ok).x.line.desk.shelf.axes) : i<span u := by
    have := (low.base i hi).1; omega
  have dig : h .digit=H.main .digit := r.other _ (by decide)
  rw [show 5+(span u+1)*49=4+(span u+1)*49+1 by omega]
  refine ⟨D,.one ex,⟨⟨fun i hi=>⟨(low.base _ hi).1,has r (low.base _ hi).2⟩,
    low.zero.1,has r low.zero.2⟩,?_,J,y,prog,M,V,scJ,uJ,ini,started,?_,slots⟩,
    ⟨⟨fun i hi=>⟨(cash.ready.1 i hi).1,has r (cash.ready.1 i hi).2⟩,
      cash.ready.2.1,has r cash.ready.2.2⟩,
      fun i hi=>(r10 i 0).trans (cash.alias _ hi)⟩,
    ⟨by omega,fun i hi=>build.ready.ix.small.down (by have := bound i hi;omega),
      ?_,fun i hi=>(slots _ hi).2.live⟩,r,rfl,rfl⟩
  · obtain ⟨J',v,c,o₁,o₂,o₃,o₄,md⟩:=rich
    refine ⟨J',v,c,o₁,o₂,o₃,o₄,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> change get h _ _ _ _=_
    · rw [r5];apply md.coord;assumption
    · rw [r5];apply md.buddy;assumption
    · rw [r5];apply md.direct;assumption
    · rw [r5];apply md.indirect;assumption
    · rw [r5];apply md.swing;assumption
    · rw [r6];exact md.line
    · rw [r6];exact md.top
    · rw [r6];exact md.mate
  · refine ⟨⟨build.table.br,build.table.bw,build.table.aux,?_,build.table.norm,build.table.size⟩,
      build.supply,⟨⟨build.ready.grand,build.ready.shift,build.ready.next,build.ready.ix,
        build.ready.blk,build.ready.dig⟩,build.ready.num,build.ready.fixed⟩,build.rows⟩
    intro i hi;change get h _ _ _ _=_;unfold get;rw [dig];exact build.table.main _ hi
  intro i hi
  have := t (i+1) (by have := bound i hi;omega) 0 (by decide)
  rw [uJ] at this
  change get h .gram 13 (i+1) 0=_
  rw [this];dsimp;omega

#print axioms first
end WordRAM.Native.Repack.Active
