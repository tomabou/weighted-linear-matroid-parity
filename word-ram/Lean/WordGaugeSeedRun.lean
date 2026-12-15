import WordGaugeSeedPlus
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}

namespace Start
open PortChart (Job)
open SinglePortStart PortPivot
open ParityPriceDigits (count)
variable {J : Job F P} {Y : Ctrl F P} {program : PortChart.Cmd}
def op := Cmd.both compile form.op
theorem transfer (a : Seed.Metadata J h) (room : Small b 66) (len : Small b (span J.u))
    (same : ∀p,Small b p→∀j,Small b j→p≠8→∀k,get out .gram p j k=get h .gram p j k) :
    Seed.Metadata J out := by
  have d (i : Nat) (mi : i<span J.u):=
    same 5 (room.down (by decide)) (i+1) (len.down mi) (by decide)
  have l:=same 6 (room.down (by decide)) 0 small_zero (by decide)
  exact ⟨fun _ m=>(d _ m _).trans (a.coord _ m),fun _ m=>(d _ m _).trans (a.buddy _ m),
    fun _ m=>(d _ m _).trans (a.direct _ m),fun _ m=>(d _ m _).trans (a.indirect _ m),
    fun _ m=>(d _ m _).trans (a.swing _ m),(l _).trans a.line,(l _).trans a.top,(l _).trans a.mate⟩

theorem supply (a : Const ρ) (len : atReg ρ .terms N) (st : atReg ρ .old (span J.u))
    (md : Seed.Metadata J h) (ps : Present h N (List.range (span J.u))) :
    Supplied form h ρ N (color J) := by
  intro i mi y f
  have c:Const (bind ρ .inner i):=⟨a.one,a.neg,a.space⟩
  have si:atReg (bind ρ .inner i) .inner i:=one_bound (len.small.down (by omega))
  have part (z : Mem b) (fr : UpTo h z (i+1)) :
      Reads z (bind ρ .inner i) select (bit (color J i).plus):=by
    have dt:=transfer md a.space st.small (out:=z) (fun _ sp _ sj ne k=>fr.gr _ sp _ sj k (.inl ne))
    have ct : Present z N (List.range (span J.u)) := fun j mj=>
      (fr.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) _ (.inr (.inl (by decide)))).trans
        (ps _ mj)
    exact readColor c si (len.small.down mi) dt ct mi
  have u:=f.incl (Nat.le_succ _)
  have t : UpTo h (First y i (color J i)) (i+1):=u.put (by decide) (by decide) _ 
  have v : UpTo h (Second y i (color J i)) (i+1):=t.put (by decide) (by decide) _
  exact ⟨part _ u,part _ t,(part _ v).neg c⟩

theorem native (v : PortWeighted.Started T program J Y)
    (a : Const file.env) (len : atReg file.env .terms N)
    (st : atReg file.env .old (span J.u)) (md : Seed.Metadata J file.main)
    (code : Native.fetch prog σ=.execute false op) :
    let x:=initialSheet T J.sc J.u Y
    ∃q z n,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩) n ∧
      n≤13+30*span J.u+(30+form.rate)*N ∧ Frame file.main q 8 3 ∧ UpTo q z N ∧
      Present z N x.line.desk.shelf.axes ∧ Model z N x.line.desk ∧ Seed.Metadata J z := by
  obtain ⟨q,ex,f,ps⟩:=writePresent a len st file.main
  have md':=transfer md a.space st.small (out:=q) (fun _ sp _ sj ne=>f.gr _ sp _ sj (.inl ne))
  obtain ⟨z,⟨n,e,l⟩,t,r⟩:=change a len (supply a len st md' ps)
  have dt:=transfer md' a.space st.small (out:=z) (fun _ sp _ sj ne k=>t.gr _ sp _ sj k (.inl ne))
  let x:=initialSheet T J.sc J.u Y
  have live : Present z N x.line.desk.shelf.axes:=by
    have perm:=WordOrbit.Stamp.full (WordRelative.Source.initialReady v).1
    intro i mi
    rw [t.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) _ (.inr (.inl (by decide))),
      ps i mi]
    have ext : i∈x.line.desk.shelf.axes ↔ i∈List.range (span J.u):=by
      apply perm.mem_iff.trans
      change i∈ParityBud.ends (graph J.u) ++ (@List.nil Nat) ↔ _
      simp [graph,PortController.fullLabels J.u J.even]
    simp only [ext]
  refine ⟨q,z,4+N*30+(4+span J.u*30)+n+1,.one ?_,?_,f,t,live,⟨_,r,source v⟩,dt⟩
  · unfold Tick;rw [code];exact .execute (.both ex e)
  rw [Nat.add_mul,Nat.mul_comm form.rate];omega

#print axioms native
end Start

end Tint
end WordRAM.Native.Low32.Chrono
