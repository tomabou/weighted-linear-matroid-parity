import WordBootComputedHigh
import WordCPUColdStatic
import WordCPUColdOrdinary

namespace WordBootComputedArm
open Lean.Grind WordRAM Native Ordinary ParityCode PortChart.Exit.RoundState.Rotor
open WordRAM.FieldCPU
open WordRAM.FieldCPU.Cold (ordinary)
open WordRelative.Source (Good boot seed)
open StencilStartup (directory)
open StencilPort (header)
open PortBill (physical)
open RollKernel (Recipe)
open RollCode (Tape pack)
open Arena (liftTape)
open Gauss (Base high)
set_option maxRecDepth 11500
set_option maxHeartbeats 1500000

def compatibleBits {k : Nat} (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits)
    (resume stop:Nat) (back:List Code) (d n padding:Nat) :=
  bits a ex resume stop [] d n+(bits a ex resume stop back d n+padding)

theorem protectedBoot {k : Nat} (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits)
    (resume stop:Nat) (back:List Code) (d m g padding:Nat)
    {F : Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (A : Nat→Nat→F) (w : Nat→Int)
    (legal : (integerInput m g A w).Legal) (even : m%2=0) (large : 4≤m)
    (bounded : ∀i<g,(w i).natAbs≤(2*g+2)^d) :
    let u:=integerInput m g A w
    let b:=compatibleBits a ex resume stop back d u.n padding
    let C:=finiteCodec F
    let I:=rom b C u w
    let prog:=WordBootComputed.program a ex resume stop back
    let base:=WordBootBoardAt.summaryBound a.tab (WordBootComputed.first a.tab)
      (WordBootComputedBudget.top a ex resume stop [] u) (physical u.n)+WordAudit.Foreign.Weave.firstCost u
    ∀ n, base≤n → WordBootComputedBudget.top a ex resume stop [] u≤n → resume≤n →
      Address.static (erase prog)≤n → Small b n → Small b 8 →
    ∃ (ok:Good a.tab rational u (boot a.tab rational u)) (J:PortChart.Job F ℚ)
      (x:Ctrl F ℚ) (H:File b) (Y:Tape F) (j:Nat),
      Run C I prog (cold C I) (.step (state C H (pack x Y resume))) j ∧
      j≤15100000*(m*u.n*u.n*WordAudit.blockWidth (PortController.grand u)) ∧
      Birth.First ok w (WordBootWarmBudget.K g ((2*g+2)^d)) H ∧
      Low32.Salary.Cash.Live rational H.main (PortController.grand u)
        (Low32.Salary.Opening.free u) (seed ok).x (Low32.Salary.Opening.dirAt u) ∧
      Repack.Active.Directory H.main (fun i=>Birth.shift (PortController.grand u)+PortController.grand u+i)
        (seed ok).x.line.desk.shelf.axes (Birth.shift (PortController.grand u)+PortController.grand u+PortController.span u) ∧
      Low32.Chrono.Relay.Table H.main ∧ x.result=[] ∧
      Start prog u (pack x Y resume) n ∧
      StencilRelink.Buffer a.tab (Base u x) (physical u.n) (FiveBound.width u.n) (directory a.tab u.n) Y ∧
      Pane.Directory b n (directory a.tab u.n) (physical u.n) Y (seed ok).x.line id ∧
      Seal.kept (directory a.tab u.n) (physical u.n) u Y ∧
      Y.ix (header a.tab+1)=high J ∧ directory a.tab u.n+physical u.n*physical u.n≤Y.ix (header a.tab+1) ∧
      WordField.Model (seed ok).x.line id (PortController.span u) (Base u x) := by
  intro u b C I prog base n roomA roomB pc static room const
  let extra:=bits a ex resume stop back d u.n+padding
  obtain ⟨ok,J,x,H,X,σ,j,ju,run,spent,first,cash,aliases,gauss,sealKeep,blank,pos,safe,shown,on,arc,start,hdr,res,hi⟩:=
    nativeHigh a ex resume stop [] d m g extra A w legal even large bounded
  have rel := ColdPlane.coldTable run (ColdPlane.safeBoot a ex resume stop) const
  have inOld : WordBootSealRoster.loadCap a.tab
      (WordBootComputedBudget.back0 a ex resume stop []) u+55≤n := by
    unfold WordBootComputedBudget.top at roomB
    omega
  have before : ∃q,Start prog u (pack x X q) n := by
    refine ⟨WordBootComputed.first a.tab,⟨?_,static,?_,?_,?_⟩⟩
    · exact ⟨start.moves.1.trans roomB,fun i=>(start.moves.2 i).trans roomB⟩
    · exact start.rows.trans roomB
    · exact start.pairs.trans roomB
    exact start.columns.trans roomB
  obtain ⟨eq,st,buff,dir,newSeal,top,more,model⟩:=
    ordinary (prog:=prog) legal even ju hdr gauss hi shown arc on before pos inOld roomA
      (Nat.le_refl _) pc room
  have run' := ColdPlane.run_append run back
  have code : WordBootComputed.program a ex resume stop []++back=prog:=by
    unfold prog
    rw [←WordBootWiredImage.computed_append,List.nil_append]
  rw [code] at run'
  have empty : x.result=[] := by
    have eql:=shown.out
    rw [blank] at eql
    cases h : x.result with
    | nil=>rfl
    | cons p xs => simp [h] at eql
  have stateEq : state (finiteCodec F) H (pack x (liftTape X σ) resume)=⟨σ,H⟩ :=
    congrArg (fun s=>Machine.mk s H) eq
  have native : Run (finiteCodec F) (rom _ (finiteCodec F) (integerInput m g A w) w) prog
      (cold (finiteCodec F) (rom _ (finiteCodec F) (integerInput m g A w) w))
      (.step (state (finiteCodec F) H (pack x (liftTape X σ) resume))) j :=
    stateEq.symm ▸ run'
  exact ⟨ok,J,x,H,liftTape X σ,j,native,
    spent,first,cash,aliases,rel,empty,st,buff,dir,newSeal,top,more,model⟩

#print axioms protectedBoot
end WordBootComputedArm
