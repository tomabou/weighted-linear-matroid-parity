import PortLaunchDecode

/-! Install the physical decoder directly after the weighted startup
inside the single front-plus-dispatcher body, with no relocation of any
startup, small-case, or dispatch instruction. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
open TensorBlocks (Table)
open RollKernel (Recipe)

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret : Nat} {rest back : Program}

def lead (t : Table) (price : Cmd) := (decoder t).emit (addr (readyBody t price))
def entryPC (t : Table) (price : Cmd) := addr (readyBody t price) + (decoder t).size

theorem located (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (rest back : Program) :
    ∃ suffix, body a price reject ret (lead a.tab price ++ rest) back =
        readyBody a.tab price ++ lead a.tab price ++ suffix := by
  simp only [body,PortDispatchLedger.body,PortStencilPortal.wrap,front,PortPivotProducer.front,
    PortPivotGuard.extend,PortPivotGuard.test,pre,List.append_assoc]
  exact ⟨_,rfl⟩

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {x y : Ctrl F P} {t : Table}

theorem recovered (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest back : Program) (h : Started a.tab price D x) :
    ∃ z i, Segment (PortController.step
        (body a price reject ret (lead a.tab price ++ rest) back) D.sc D.u) x z i ∧
      i ≤ 640*D.u.n ∧ z.pc = entryPC a.tab price ∧ Decoded a.tab D z := by
  obtain ⟨suffix,e⟩ := located a price reject ret rest back
  let pre := PortController.program (readyBody a.tab price)
  have len : pre.length = addr (readyBody a.tab price) := by
    unfold pre
    rw [progEq,List.length_append];rfl
  have low : jump x pre.length = x := by rw [len,←h.pc];rfl
  obtain ⟨y,g,data⟩ := decodeRun h.fresh
  obtain ⟨i,lim,p⟩ := g pre suffix
  rw [low,len] at p
  have prog : PortController.program (body a price reject ret (lead a.tab price ++ rest) back) =
      pre ++ lead a.tab price ++ suffix := by
    rw [e,progEq]
    unfold pre
    rw [progEq (readyBody a.tab price)]
    simp only [List.append_assoc]
  refine ⟨jump y (entryPC a.tab price),i,?_,lim,rfl,data.jump _⟩
  rw [PortController.step,prog]
  exact p

structure Opened (t : Table) (price : Cmd) (D : Job F P) (z : Ctrl F P) : Prop where
  pc : z.pc = entryPC t price
  codes : Decoded t D z
  buffer : StencilRelink.Buffer t (FiveStore.initial (PortPivot.phase2 D.u D.d).M)
    (PortBill.physical D.u.n) (FiveBound.width D.u.n) (StencilStartup.directory t D.u.n) (tape z)
  defect : ParityDefect.defect (desk D.u D.sc t z).shelf.B
    (SinglePortStart.ordinary D.u ++ SinglePortStart.units D.u) + 2 = D.u.m
  valid : (desk D.u D.sc t z).LiveState D.sc
  calm : (desk D.u D.sc t z).s.Calm (desk D.u D.sc t z).shelf.M
  exact : (desk D.u D.sc t z).shelf.M = (PortPivot.phase2 D.u D.d).M

theorem opened (pc : y.pc = entryPC t price) (e : Decoded t D y) : Opened t price D y := by
  let z := jump y (addr (readyBody t price))
  have b := started (price:=price) (y:=z) (D:=D) (t:=t) rfl (e.jump _).fresh
  have mat := matrixRead b
  have v := live b
  have s := calm b
  refine ⟨pc,e,b.buffer,?_,v,s,mat⟩
  change ParityDefect.defect (desk D.u D.sc t z).shelf.B _ + 2 = _
  rw [shelfRead b]
  exact b.defect

#print axioms located
#print axioms recovered
#print axioms opened

end PortLaunch
