import PortEpochTwinWire

/-! Append a fixed dormant dispatcher directly after the second pivot loop.
The literal resume address depends only on prefix lengths, never on the
dispatcher or on the numeric values of its own jump addresses. -/
namespace PortEpoch.Physical.Fixed
open Lean.Grind ParityCode
open PortChart (addr commit Cmd)
open PortTracked (body front back)
open RollKernel (Recipe)
open PortReplayAt (place Installed)
open PortEpoch.Census (Together gate branch)
open PortGauge.Trim (postedEntry)
open PortEpoch (setup)
open PortEpoch.Physical.Reader (prepare)

set_option maxHeartbeats 82000
set_option maxRecDepth 6800
set_option linter.unusedSimpArgs false

variable {K : Nat}

def appendShape (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret : Nat) (middle gap : Program) (copy : Bool) (p : Program)
    (r : Nat) (extra : Program) : Program :=
  let g := gate a.tab p r
  let o := PortGauge.Trim.Yard.Ink.Marked.opening a copy
    (Census.branch a.tab g (PortEpoch.endPC a price reject ret middle gap) (addr p)) (addr g)
  let post := postedEntry a o (addr g)
  let in' := PortCopyWalk.after (PortCopyWalk.make a) (PortTwin.Masks.boundary a.tab post)
  let pin := PortRosterLead.anchor a (PortRosterPath.start a in') (addr o)
  PortPivotLoop.body a reject (PortStencilNext.addr pin)
    (PortPeelLead.front a.tab (PortBitmapSite.ready a pin (addr o))) extra

theorem appendShape_eq {a : Recipe .rect (2*K) (4*K+1)} {price : Cmd}
    {reject ret r : Nat} {middle gap tail p more : Program} {copy : Bool}
    (site : Together a price reject ret middle gap tail copy p more r) :
    body a price reject ret middle gap tail =
      appendShape a price reject ret middle gap copy p r more := by
  have s := site.site.site.bitmap.solver
  unfold PortPeelRoute.Site at s
  unfold body appendShape
  exact s

theorem appendShape_append (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret : Nat) (middle gap : Program) (copy : Bool) (p : Program)
    (r : Nat) (suffix : Program) :
    appendShape a price reject ret middle gap copy p r suffix =
      appendShape a price reject ret middle gap copy p r [] ++ suffix := by
  simp [appendShape,PortPivotLoop.body,PortPivotProducer.body,PortDispatchLedger.body,
    PortStencilPortal.wrap,List.append_assoc]

theorem appendShape_addr (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret : Nat) (middle gap : Program) (copy : Bool)
    (p q : Program) (r s : Nat) (h : addr p=addr q) :
    addr (appendShape a price reject ret middle gap copy p r []) =
      addr (appendShape a price reject ret middle gap copy q s []) := by
  simp only [addr] at h
  simp only [appendShape,PortPivotLoop.body,PortPivotProducer.body,PortPivotProducer.front,
    PortDispatchLedger.body,PortStencilPortal.wrap,PortStencilPortal.site,PortPivotGate.pre,
    PortPivotGate.screen,PortPivotGate.testAt,PortPivotGuard.extend,PortPivotGuard.test,
    PortPeelLead.front,PortPeelLead.length,PortBitmapSite.ready,PortBitmapLead.front,
    PortRosterLead.anchor,PortRosterPath.start,PortTransaction.entry,PortCopyWalk.after,
    PortTwin.Masks.boundary,PortTwin.Masks.cutIn,postedEntry,
    PortGauge.Trim.Yard.Ink.Marked.opening,Census.branch,Census.gate,PortReplayAt.place,
    PortSplitPC.chunk,addr,List.length_append,List.length_cons,List.length_nil,
    PortChart.Cmd.length,StencilCode.length,h]
  rw [Nat.add_left_cancel h]

def firstPin (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret r : Nat) (e m : Program) : Program :=
  place (prepare a.tab) e
    (addr (PortEpoch.Later.transaction a price reject ret m [] (place (prepare a.tab) e 0) r))

theorem firstPin_addr (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret r s : Nat) (e m : Program) :
    addr (firstPin a price reject ret r e m)=addr (firstPin a price reject ret s e m) := by
  simp only [firstPin,place,addr,List.length_append,List.length_cons,List.length_nil,
    PortChart.Cmd.length]

theorem firstPin_laid (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret r : Nat) :
    let e := landing a price reject ret [] [] []
    let m := assembled a price e []
    let pin := firstPin a price reject ret r e m
    ∃ tail, Together a price reject ret m [] tail false pin [] r ∧
        Wired a price reject ret e [] [] tail pin r := by
  intro e m pin
  let dest := addr (PortEpoch.Later.transaction a price reject ret m [] (place (prepare a.tab) e 0) r)
  let suffix := (prepare a.tab).emit (addr e) ++ [Inst.jump dest]
  obtain ⟨tail,site⟩ := Census.joint a price reject ret m [] suffix false [] r
  have shape : PortPeelSite.pre a ret (front a price reject m) [] suffix=pin := by
    have eq : e=PortPeelSite.pre a ret (front a price reject m) [] [] :=
      landingEq a price reject ret [] [] []
    change _=place (prepare a.tab) e dest
    have append : PortPeelSite.pre a ret (front a price reject m) [] suffix=e++suffix := by
      rw [eq]
      simp only [PortPeelSite.pre,commit,List.append_nil,List.append_assoc]
    rw [append]
    simp only [suffix,PortReplayAt.place,List.append_assoc]
  rw [shape] at site
  refine ⟨tail,site,?_⟩
  change PortReplayAt.Installed (body a price reject ret m [] tail) (prepare a.tab) e
    (addr (PortEpoch.Later.transaction a price reject ret m [] pin r))
  have retPC : addr (PortEpoch.Later.transaction a price reject ret m [] pin r)=dest := by
    exact destination dest
  rw [retPC]
  obtain ⟨rest,w⟩ := site.ready
  change PortReplayAt.Installed (body a price reject ret m [] tail) (prepare a.tab) e dest
  refine ⟨(setup a.tab).emit (addr pin) ++ [Inst.jump r] ++ rest,?_⟩
  rw [w]
  simp only [pin,firstPin,place,dest,List.append_assoc,List.cons_append,List.nil_append]

private theorem retainInstalled {base longer extra₀ entry : Program} {op : Cmd} {jumpPC : Nat}
    (old : PortReplayAt.Installed base op entry jumpPC) (expr : longer=base++extra₀) :
    PortReplayAt.Installed longer op entry jumpPC := by
  obtain ⟨rest,h⟩:=old
  exact ⟨rest++extra₀,by rw [expr,h,List.append_assoc]⟩

private theorem retainFirst {a : Recipe .rect (2*K) (4*K+1)} {price : Cmd}
    {reject ret r : Nat} {middle gap tail next p more extra₀ : Program}
    (expr : body a price reject ret middle gap next=body a price reject ret middle gap tail++extra₀)
    (old : Together a price reject ret middle gap tail false p more r) :
    Together a price reject ret middle gap next false p (more++extra₀) r := by
  have b := old.site.site.bitmap
  refine ⟨⟨⟨⟨?_,retainInstalled b.replay expr⟩,retainInstalled old.site.site.installed expr⟩⟩⟩
  have solver:=b.solver
  unfold PortPeelRoute.Site at solver ⊢
  rw [show PortDispatchLedger.body a ret (front a price reject middle)
    (back a price reject ret middle gap next)=_ from expr,body,solver]
  simp only [PortPivotLoop.body,PortPivotProducer.body,PortDispatchLedger.body,
    PortStencilPortal.wrap,List.append_assoc]

theorem twinsAppend (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret : Nat) :
    let e := landing a price reject ret [] [] []
    let m := assembled a price e []
    ∃ (p₁ base : Program), let resume := addr base
      ∀ after : Program, ∃ (tail p₀ more : Program),
        Together a price reject ret m [] tail false p₀ more resume ∧
        Together a price reject ret m [] tail true p₁ after resume ∧
        Wired a price reject ret e [] [] tail p₀ resume ∧
        body a price reject ret m [] tail=base++after := by
  intro e m
  let first (r : Nat) := appendShape a price reject ret m [] false (firstPin a price reject ret r e m) r []
  let second (r : Nat) := appendShape a price reject ret m [] true (first r) r []
  let bounce := addr (second 0)
  let pin := firstPin a price reject ret bounce e m
  let base := second bounce
  have fix : addr base=bounce := by
    have u : addr (first bounce)=addr (first 0) :=
      appendShape_addr a price reject ret m [] false _ _ _ _
        (firstPin_addr a price reject ret bounce 0 e m)
    exact appendShape_addr a price reject ret m [] true _ _ _ _ u
  refine ⟨first bounce,base,?_⟩
  dsimp only
  rw [fix]
  intro suffix
  obtain ⟨firstTail,placed,wire⟩ := firstPin_laid a price reject ret bounce
  have firstShape : body a price reject ret m [] firstTail=first bounce := appendShape_eq placed
  obtain ⟨tail,site⟩ := Census.joint a price reject ret m [] firstTail true suffix bounce
  have p : PortPeelSite.pre a ret (front a price reject m) [] firstTail=first bounce :=
    (PortRelease.installed a ret (front a price reject m) [] firstTail).symm.trans firstShape
  rw [p] at site
  obtain ⟨rest,replay⟩ := site.ready
  have whole : body a price reject ret m [] tail=base++suffix :=
    (appendShape_eq site).trans (appendShape_append a price reject ret m [] true _ _ _)
  let extra₀ := (setup a.tab).emit (addr (first bounce)) ++ Inst.jump bounce :: rest
  have physical : body a price reject ret m [] tail=body a price reject ret m [] firstTail++extra₀ := by
    rw [firstShape,replay]
    simp only [extra₀,PortReplayAt.place,List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨tail,pin,[]++extra₀,retainFirst physical placed,site,retainInstalled wire physical,whole⟩

#print axioms twinsAppend
end PortEpoch.Physical.Fixed
