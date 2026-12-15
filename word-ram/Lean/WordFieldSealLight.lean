import WordFieldSealRun
/-! Physical ABI for the two-word archive. -/
namespace WordRAM.FieldCPU.Seal
open Lean.Grind StencilCode
open RollCode (Tape setI)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilPort (header)
open StencilStartup (directory)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {X Y Z : Tape F} {d p n k m N i j D a : Nat} {T : TensorBlocks.Table}
  {u : ParityCode.Input F P}

open Native.Pane (Directory)
open WordRelative.Source (boot Good seed)
open ParityCode (Scalars Ctrl)
open Ordinary (Codec)
open Native (Code File)
open StencilRelink (Buffer)
open RollCode (pack)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f ret : Nat} {sc : Scalars P} {z : Ctrl F P} {s : ForestLine.Executable.Frontline F P}
  {front back : List Code} {K : FiveStore.Store F} {w : Nat}


open PortChart (fromResume fullStart Job)
open WordRelative WordRelative.Source
open PortChart.Exit.Chronicle
theorem lightRun (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (launch : Gauss.Result T u z b n (seed ok).x.line X) :
    ∃ Y, Runs (save T) X Y (fee u.n) ∧ Frame (directory T u.n) (physical u.n) X Y ∧
      kept (directory T u.n) (physical u.n) u Y ∧ Gauss.Result T u z b n (seed ok).x.line Y := by
  obtain ⟨v,g,r,m⟩:=launch
  obtain ⟨pre,g0,y,j,tr,rem,pc,fresh⟩ :=
    fullStart T PortChart.PriceBank.program 4 [] sc legal even big PortChart.PriceBank.uniform
  rw [List.append_nil] at tr
  have eq : boot T sc u=y := atEnd tr (stopAt sc u pc) rem
  let J:=fromResume T g0 legal even
  have h : PortWeighted.Started T PortChart.PriceBank.program J y :=PortWeighted.started pc fresh
  have e : J.u=u:=rfl
  have data : (seed ok).x=initialSheet T J.sc J.u (Source.clean J.u y):=by
    change initialSheet T sc u (Source.clean u (boot T sc u))=_
    rw [eq];rfl
  have existsAxes : (∀i,i∈(seed ok).x.line.desk.shelf.axes ↔ i<PortController.span u) ∧
      (seed ok).x.line.desk.shelf.axes.length=PortController.span u:=by
    rw [data,←e]
    exact (Gauss.faces h).2.2.2
  have pos : 2≤physical u.n :=by have:=legal.2.1;unfold physical;omega
  have lo : header T≤directory T u.n:=by unfold directory;omega
  have wide : PortController.span u<physical u.n:=by have:=legal.2.1;unfold PortController.span physical;omega
  have l:=marks v existsAxes.1 wide
  obtain ⟨Y,run,f,k⟩:=saveRun legal even g.live.dim l
  refine ⟨_,run,f,k,f.pane v existsAxes.1 existsAxes.2 wide,f.buffer g r pos lo,?_,m⟩
  rw [f.2 _ (by unfold header;omega) (by unfold slot directory;omega)
    (by unfold slot directory;omega)]
  exact r

theorem lightPhysical (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (launch : Gauss.Result T u z b n (seed ok).x.line X)
    (pre : Start (link front (save T) ret back) u (pack z X front.length) n)
    (retAt : ret≤n)
    (space : Small b (n+fee u.n)) :
    ∃ Y j, Native.Run C (env C u weights) (link front (save T) ret back)
       (state C H (pack z X front.length)) (.step (state C H (pack z Y ret))) j ∧
      j≤fee u.n+1 ∧ Frame (directory T u.n) (physical u.n) X Y ∧
      kept (directory T u.n) (physical u.n) u Y ∧ Gauss.Result T u z b n (seed ok).x.line Y ∧
      Start (link front (save T) ret back) u (pack z Y ret) (n+fee u.n) := by
  obtain ⟨Y,r,l,h,g⟩:=lightRun big even legal ok launch
  obtain ⟨j,sm,t,q⟩:=FieldCPU.run sc C H weights front back ret r pre space
  have e : n+j≤n+fee u.n:=Nat.add_le_add_left sm n
  exact ⟨Y,_,q,Nat.succ_le_succ sm,l,h,g,
    ⟨⟨Nat.le_trans retAt (Nat.le_add_right _ _),fun i=>Nat.le_trans (t.moves.2 i) e⟩,
      Nat.le_trans t.prog e,Nat.le_trans t.rows e,Nat.le_trans t.pairs e,Nat.le_trans t.columns e⟩⟩

#print axioms lightPhysical
end WordRAM.FieldCPU.Seal
