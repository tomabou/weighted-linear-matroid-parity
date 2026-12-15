import WordGaugeFlowSeal
import WordFieldContactPeel
import WordFieldChartNative

namespace WordRAM.Native.Flow
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart (Check)
open StencilCode (emit)
set_option maxRecDepth 9000
set_option maxHeartbeats 1150000
set_option linter.unusedSectionVars false

def silent (op:Inst):Bool := prints (.ordinary op)

def DryRaw (p : Program) := ∀ i∈p,silent i=false
theorem DryRaw.cat {p t : Program} (g : DryRaw p) (h : DryRaw t) : DryRaw (p++t) :=
  fun i m=>(List.mem_append.mp m).elim (g i) (h i)

theorem DryRaw.one {op : Inst} (h : silent op=false) : DryRaw [op] :=
  fun _ m=>by rw [List.mem_singleton.mp m];exact h

theorem DryRaw.loop {p : Program} (h : DryRaw p) (i j k l : Nat) :
    DryRaw (RollCode.branch i j k::(p++[.jump l])) :=
  (DryRaw.one (op:=RollCode.branch i j k) rfl).cat (h.cat (DryRaw.one rfl))

theorem tensor (n : Nat) (gs : List TensorTape.Gate) : DryRaw (TensorTape.emit n gs) := by
  induction gs generalizing n with
  | nil => exact fun _ m=>False.elim (List.not_mem_nil m)
  | cons g gs ih =>
    have ok : silent (TensorTape.instr n g)=false := by cases g <;> rfl
    exact (DryRaw.one ok).cat (ih _)

theorem roll (c : RollCode.Cmd) (pc : Nat) : DryRaw (RollCode.emit c pc) := by
  induction c generalizing pc with
  | skip => exact fun _ m=>False.elim (List.not_mem_nil m)
  | atom a => exact DryRaw.one (by cases a <;> rfl)
  | gates => exact tensor _ _
  | seq l r ih jh => exact (ih _).cat (jh _)
  | loop i j c ih => exact (ih _).loop _ _ _ _

theorem stencil (c : StencilCode.Cmd) (pc : Nat) : DryRaw (emit c pc) := by
  induction c generalizing pc with
  | skip => exact fun _ m=>False.elim (List.not_mem_nil m)
  | atom a => exact DryRaw.one (by cases a <;> rfl)
  | part p => exact roll _ _
  | seq l r ih jh => exact (ih _).cat (jh _)
  | loop i j c ih => exact (ih _).loop _ _ _ _

theorem peelDry (t : TensorBlocks.Table) (c : PeelCode.Cmd) (pc : Nat) : DryRaw (PeelMachine.emit t c pc) := by
  induction c generalizing pc with
  | atom op => exact DryRaw.one (by cases op <;> rfl)
  | probe up d =>
    exact (stencil (PeelProbe.sense t) pc).cat ((DryRaw.one rfl).cat (DryRaw.one (by cases up <;>rfl)))
  | seq a b ha hb => exact (ha _).cat (hb _)
  | loop i j c h => exact (h _).loop _ _ _ _

theorem codeDry (t : TensorBlocks.Table) (pc : Nat) : DryRaw (PortPeelLead.code t pc) :=
  (peelDry t PeelSolve.cmd pc).cat (stencil _ _)

def DryCmd (c : PortChart.Cmd) := ∀ pc,DryRaw (c.emit pc)

theorem DryCmd.skip : DryCmd PortChart.skip := fun _ _ h => False.elim (List.not_mem_nil h)
theorem DryCmd.lift (c : StencilCode.Cmd) : DryCmd (PortScanArena.lift c) := stencil c

theorem DryCmd.fork {d : Check} {yes no : PortChart.Cmd}
    (a : ∀ i,silent (d.op i)=false) (y : DryCmd yes) (n : DryCmd no) : DryCmd (PortChart.fork d yes no) :=
  fun _=>(((DryRaw.one (a _)).cat (n _)).cat (DryRaw.one rfl)).cat (y _)

theorem DryCmd.seq {a b : PortChart.Cmd} (x : DryCmd a) (y : DryCmd b) : DryCmd (PortChart.seq a b) :=
  fun _=>(x _).cat (y _)

theorem DryCmd.loop {d : Check} {c : PortChart.Cmd}
    (a : ∀ i,silent (d.op i)=false) (h : DryCmd c) : DryCmd (PortChart.loop d c) :=
  fun _=>((DryRaw.one (a _)).cat (h _)).cat (DryRaw.one rfl)

theorem DryRaw.map {p:Program} (h:DryRaw p):Dry (p.map Code.ordinary):=by
  intro v m
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp m
  exact h _ mi

theorem DryCmd.body {c:PortChart.Cmd} (h:DryCmd c) (pc:Nat):Dry (FieldCPU.ChartNative.body c pc):=
  (h pc).map

theorem DryCmd.block (p : List PortChart.Atom) : DryCmd (PortChart.block p) := by
  induction p with
  | nil => exact DryCmd.skip
  | cons a p ih =>
    rw [PortChart.block]
    exact .seq (fun _=>DryRaw.one (by cases a <;> rfl)) ih

theorem DryCmd.choose (d:Check) {yes no:PortChart.Cmd} (y:DryCmd yes) (n:DryCmd no):
    DryCmd (PortChart.fork d yes no):=
  .fork (fun i=>by cases d <;> rfl) y n

theorem DryCmd.whileLoop (d:Check) {c:PortChart.Cmd} (a:DryCmd c):
    DryCmd (PortChart.loop d c):=
  .loop (fun i=>by cases d <;> rfl) a

variable {xs ys:List Code} {l:Code}
@[simp] theorem nilDry:Dry []:=fun _ m=>False.elim (List.not_mem_nil m)
@[simp] theorem Dry.cons_iff:Dry (l::xs) ↔ prints l=false ∧ Dry xs:=by simp [Dry]
@[simp] theorem Dry.cat_iff:Dry (xs++ys) ↔ Dry xs ∧ Dry ys:=by
  constructor
  · exact fun h=>⟨fun _ m=>h _ (List.mem_append_left _ m),fun _ m=>h _ (List.mem_append_right _ m)⟩
  exact fun h i m=>(List.mem_append.mp m).elim (h.1 i) (h.2 i)
theorem Dry.cat (a:Dry xs) (b:Dry ys):Dry (xs++ys):=cat_iff.mpr ⟨a,b⟩

@[simp] theorem Dry.stencil (c:StencilCode.Cmd) (p:Nat):
    Dry ((StencilCode.emit c p).map Code.ordinary):=(Flow.stencil c p).map
@[simp] theorem Dry.roll (c:RollCode.Cmd) (p:Nat):
    Dry ((RollCode.emit c p).map Code.ordinary):=(Flow.roll c p).map
@[simp] theorem Dry.peel (t:TensorBlocks.Table) (p:Nat):
    Dry ((PortPeelLead.code t p).map Code.ordinary):=(codeDry t p).map
@[simp] theorem Dry.place (c:StencilCode.Cmd) (p r:Nat):
    Dry (FieldCPU.place c p r):= by simp [FieldCPU.place,prints]

#print axioms Dry.stencil
#print axioms Dry.peel
#print axioms DryCmd.block
end WordRAM.Native.Flow
