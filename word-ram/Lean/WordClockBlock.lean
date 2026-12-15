import WordClockIssue
namespace WordRAM.FieldCPU.Repair.Reseat
open Native Native.Probe Ordinary Native.Consult WordAudit.Clock
open RollKernel (Recipe)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {b pc n m ret done d i j k offset:Nat}
  {text plan prog front back:List Code}
  {a:Recipe .rect (2*k) (4*k+1)} {c:StencilCode.Cmd}

def At (pc:Nat) (text prog:List Code) :=
  ∃front back:List Code, pc=front.length ∧ prog=front++(text++back)

theorem At.split (h:At pc (text++plan) prog) (hl:text.length=n) :
    At pc text prog ∧ At (pc+n) plan prog := by
  obtain ⟨front,back,rfl,rfl⟩:=h
  exact ⟨⟨front,plan++back,rfl,by rw [List.append_assoc text]⟩,
    ⟨front++text,back,by rw [List.length_append,hl],by simp only [List.append_assoc]⟩⟩

theorem At.site (h:At pc (place c pc ret) prog) : Site prog c pc ret:=by
  obtain ⟨front,back,rfl,rfl⟩:=h
  exact ⟨front,back,by simp [link],rfl⟩

theorem At.lines (h:At pc text prog) (len:text.length=n) (cap:Small b (pc+n)) :
    Lines b pc text prog:=by
  obtain ⟨front,back,rfl,rfl⟩:=h
  refine ⟨by rw [len];exact cap,?_⟩
  intro i hi
  simp [List.getD,List.getElem?_append_right,List.getElem?_append_left,hi]

def sizeOfRead (a:Recipe .rect (2*k) (4*k+1)):=StencilCode.size (StencilRawRead.cmd a.tab)
def returnPc (a:Recipe .rect (2*k) (4*k+1)) (offset:Nat):=offset+125+(sizeOfRead a+1)

/-- R27 carries the physical heap root. The caller enters at offset,
returns at returnPc+1 on a real hit or at done on exhaustion. -/
def image (a:Recipe .rect (2*k) (4*k+1)) (offset done:Nat) :List Code:=
  let p:=offset
  Heap.read (p+8) ++
  Heap.duel (p+8) (p+21) (p+15) ++
  Heap.patch (p+15) ++
  Heap.Seed.write p (p+98) ++
  Heap.read (p+34) ++
  Heap.duel (p+34) (p+47) (p+41) ++
  Heap.patch (p+41) ++
  Heap.write (p+26) (p+98) ++
  live (p+26) ++
  dead (p+26) ++
  Cycle.code (p+60) (p+51) (p+57) ++
  place code (p+73) (p+60) ++
  focus done (p+109) ++
  stepTo (p+109) ++
  restore ++
  place (StencilRawRead.cmd a.tab) (p+125) (returnPc a p) ++
  [.ordinary (.iszero (.reg 1) (p+73))]

theorem placeLen (c:StencilCode.Cmd) (pc ret:Nat) :
    (place c pc ret).length=StencilCode.size c+1 := by
  simp [place,StencilCode.length]

structure Block (b:Nat) (a:Recipe .rect (2*k) (4*k+1))
    (p done:Nat) (prog:List Code) :Prop where
  seed:Heap.Seed.Route b p (p+8) (p+15) (p+98) prog
  climb:Heap.Route b (p+26) (p+34) (p+41) (p+98) prog
  point:PointAt a b (p+98) (p+109) done (returnPc a p) (p+73) prog
  turn:CodeAt b (p+73) (p+60) (p+51) (p+57) (p+26) prog

theorem located (h:At offset (image a offset done) prog)
    (small:Small b (returnPc a offset+1)) (exit:Small b done):
    Block b a offset done prog:=by
  have high:Small b (offset+125):=small.down (by unfold returnPc;omega)
  have down (n:Nat) (hn:n≤125):Small b (offset+n):=high.down (Nat.add_le_add_left hn _)
  have reg:Small b 26:=high.down (by omega)
  unfold image at h
  simp only [List.append_assoc] at h
  have s0:=h.split (n:=8) rfl
  have s1:=s0.2.split (n:=7) rfl
  have s2:=s1.2.split (n:=6) rfl
  have s3:=s2.2.split (n:=5) rfl
  have s4:=s3.2.split (n:=8) rfl
  have s5:=s4.2.split (n:=7) rfl
  have s6:=s5.2.split (n:=6) rfl
  have s7:=s6.2.split (n:=4) rfl
  have s8:=s7.2.split (n:=6) rfl
  have s9:=s8.2.split (n:=3) rfl
  have s10:=s9.2.split (n:=13) rfl
  have s11:=s10.2.split (n:=25) (placeLen _ _ _)
  have s12:=s11.2.split (n:=11) rfl
  have s13:=s12.2.split (n:=11) rfl
  have s14:=s13.2.split (n:=5) rfl
  have s15:=s14.2.split (n:=sizeOfRead a+1) (placeLen _ _ _)
  refine ⟨⟨s0.1.lines (n:=8) rfl (down 8 (by decide)),⟨s1.1.lines (n:=7) rfl (down 15 (by decide)),s2.1.lines (n:=6) rfl (down 21 (by decide))⟩,s3.1.lines (n:=5) rfl (down 26 (by decide)),down 98 (by decide)⟩,
    ⟨s4.1.lines (n:=8) rfl (down 34 (by decide)),⟨s5.1.lines (n:=7) rfl (down 41 (by decide)),s6.1.lines (n:=6) rfl (down 47 (by decide))⟩,s7.1.lines (n:=4) rfl (down 51 (by decide)),down 98 (by decide)⟩,
    ⟨⟨s12.1.lines (n:=11) rfl (down 109 (by decide)),s13.1.lines (n:=11) rfl (down 120 (by decide)),s14.1.lines (n:=5) rfl (down 125 (by decide)),reg,exit⟩,
      s15.1.site,s15.2.lines (n:=1) rfl small,down 73 (by decide)⟩,
    ⟨s11.1.site,s10.1.lines (n:=13) rfl (down 73 (by decide)),s8.1.lines (n:=6) rfl (down 57 (by decide)),s9.1.lines (n:=3) rfl (down 60 (by decide)),down 26 (by decide)⟩⟩


#print axioms located
end WordRAM.FieldCPU.Repair.Reseat
