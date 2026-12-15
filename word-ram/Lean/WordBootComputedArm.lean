import WordBootComputedBudget
import WordBootArmedTariff
import WordGlobalWidth

/-! Concrete fixed finite-field cold boot on logarithmic words. The
theorem ends at the physical search entry; it is not the recurring search
or the general optimum theorem. -/
namespace WordBootComputedArm
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU (Start)
open WordRAM.FieldCPU.Gauss (Result)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Seal (kept)
open WordRAM.Native.Repack.Active (Directory)
open WordRAM.Native.Low32.Salary.Opening (free dirAt)
open WordRelative.Source (Good boot seed)
open WordBootComputedBudget (back0 top)
open WordBootComputed (first)
open WordBootSealRoster (loadCap)
open WordBootBoardAt (summaryBound Archived)
open WordAudit.Foreign.Weave (SafeAt OnHeader firstCost)
open StencilStartup (directory)
open PortBill (physical)
open PortController (grand span)
open RollCode (Tape pack)
open RollKernel (Recipe)
open PortChart (Job)
open WordAudit (blockWidth)
open WordBootComputedBudget (extra)
open WordBootWarmBudget (K)

set_option maxRecDepth 9500
set_option maxHeartbeats 1800000

def bits {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (d n : Nat) :=
  WordGlobalWidth.bits (WordBootComputedBudget.bits a o resume stop back d n) d n

theorem native {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (d m g : Nat)
    {F : Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (A : Nat→Nat→F) (w : Nat→Int)
    (legal : (integerInput m g A w).Legal) (even : m%2=0) (large : 4≤m)
    (bounded : ∀ i<g,(w i).natAbs≤(2*g+2)^d) :
    let u := integerInput m g A w
    let b := bits a o resume stop back d u.n
    let C := finiteCodec F
    let I := rom b C u w
    let prog := WordBootComputed.program a o resume stop back
    let room := summaryBound a.tab (first a.tab) (top a o resume stop back u) (physical u.n)+firstCost u
    ∃ (ok : Good a.tab rational u (boot a.tab rational u)) (J : Job F ℚ) (x : Ctrl F ℚ)
      (H : File b) (Y : Tape F) (τ : State b (fieldBits F)) (z : Nat),
      J.u=u ∧ Run C I prog (cold C I) (.step ⟨τ,H⟩) z ∧
      z≤15100000*(m*u.n*u.n*blockWidth (grand u)) ∧ Birth.First ok w (K g ((2*g+2)^d)) H ∧
      Low32.Salary.Cash.Live rational H.main (grand u) (free u) (seed ok).x (dirAt u) ∧
      Directory H.main (fun i=>Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
        (Birth.shift (grand u)+grand u+span u) ∧
      Result a.tab u x b (loadCap a.tab (back0 a o resume stop back) u+55) (seed ok).x.line Y ∧
      kept (directory a.tab u.n) (physical u.n) u Y ∧ τ.out=[] ∧ τ.pc.val=resume ∧ SafeAt a.tab J τ ∧
      Shown C x a.tab (physical u.n) (directory a.tab u.n) Y τ room ∧
      OnHeader τ Y (directory a.tab u.n) (physical u.n) ∧ Archived τ u (directory a.tab u.n) (physical u.n) ∧
      Start prog u (pack x Y (first a.tab)) (top a o resume stop back u) := by
  let u := integerInput m g A w
  let W := (2*g+2)^d
  let t := WordBootSealLink.tail a.tab (WordBootRosterAt.slot::back0 a o resume stop back)
  have wBound : W≤(u.n+2)^d := Nat.le_refl _
  obtain ⟨_,ok⟩ := WordRelative.Source.bootPath a.tab rational (u:=u) legal even large
  let old := WordBootComputedBudget.bits a o resume stop back d u.n
  let b := bits a o resume stop back d u.n
  have enlarge : old≤b := by unfold b bits WordGlobalWidth.bits; omega
  have up {v : Nat} (h : Small old v) : Small b v := WordGlobalWidth.small_up h enlarge
  obtain ⟨s,p,f,c,aFit,e,le,r,_⟩ := WordBootExtendedBudget.all a.tab t legal even (extra a resume stop) wBound
  obtain ⟨room,lines,jump,exitAt,head⟩ := WordBootComputedBudget.room a o resume stop back d legal
  have lp : Small b (WordBootPrimeAt.next a.tab (first a.tab)) :=
    (up room).down (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _))
  have line0 := WordBootComputed.load_line a o resume stop back lp
  have line1 := WordBootComputed.board_line a o resume stop back (up lines) (up exitAt)
  obtain ⟨J,x,H,Y,τ,z,h,run,q,high,low,aliases,data,arch,clear,pc,armed,shown,header,archPhys,start⟩ :=
    WordBootGenericArm.bootArm (C:=finiteCodec F) a.tab (WordBootComputed.program a o resume stop back)
      (back0 a o resume stop back) resume (WordBootComputed.install a o resume stop back) line0 line1
      legal even large ok bounded (integerWeights m g A w) (up s) (up p) (up f) (up c) (up aFit) (up e)
      le (WordGlobalWidth.room_up r enlarge) (up room) (up jump) (up head)
  exact ⟨ok,J,x,H,Y,τ,z,h,run,Nat.le_trans q (WordBootArmedTariff.total legal even),high,low,
    aliases,data,arch,clear,pc,armed,shown,header,archPhys,start⟩


theorem nativeWide {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (d m g extraBits : Nat)
    {F : Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (A : Nat→Nat→F) (w : Nat→Int)
    (legal : (integerInput m g A w).Legal) (even : m%2=0) (large : 4≤m)
    (bounded : ∀ i<g,(w i).natAbs≤(2*g+2)^d) :
    let u := integerInput m g A w
    let b := bits a o resume stop back d u.n+extraBits
    let C := finiteCodec F
    let I := rom b C u w
    let prog := WordBootComputed.program a o resume stop back
    let room := summaryBound a.tab (first a.tab) (top a o resume stop back u) (physical u.n)+firstCost u
    ∃ (ok : Good a.tab rational u (boot a.tab rational u)) (J : Job F ℚ) (x : Ctrl F ℚ)
      (H : File b) (Y : Tape F) (τ : State b (fieldBits F)) (z : Nat),
      J.u=u ∧ Run C I prog (cold C I) (.step ⟨τ,H⟩) z ∧
      z≤15100000*(m*u.n*u.n*blockWidth (grand u)) ∧ Birth.First ok w (K g ((2*g+2)^d)) H ∧
      Low32.Salary.Cash.Live rational H.main (grand u) (free u) (seed ok).x (dirAt u) ∧
      Directory H.main (fun i=>Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
        (Birth.shift (grand u)+grand u+span u) ∧
      Result a.tab u x b (loadCap a.tab (back0 a o resume stop back) u+55) (seed ok).x.line Y ∧
      kept (directory a.tab u.n) (physical u.n) u Y ∧ τ.out=[] ∧ τ.pc.val=resume ∧ SafeAt a.tab J τ ∧
      Shown C x a.tab (physical u.n) (directory a.tab u.n) Y τ room ∧
      OnHeader τ Y (directory a.tab u.n) (physical u.n) ∧ Archived τ u (directory a.tab u.n) (physical u.n) ∧
      Start prog u (pack x Y (first a.tab)) (top a o resume stop back u) := by
  let u := integerInput m g A w
  let W := (2*g+2)^d
  let t := WordBootSealLink.tail a.tab (WordBootRosterAt.slot::back0 a o resume stop back)
  have wBound : W≤(u.n+2)^d := Nat.le_refl _
  obtain ⟨_,ok⟩ := WordRelative.Source.bootPath a.tab rational (u:=u) legal even large
  let old := WordBootComputedBudget.bits a o resume stop back d u.n
  let b := bits a o resume stop back d u.n+extraBits
  have enlarge : old≤b := by unfold b bits WordGlobalWidth.bits; omega
  have up {v : Nat} (h : Small old v) : Small b v := WordGlobalWidth.small_up h enlarge
  obtain ⟨s,p,f,c,aFit,e,le,r,_⟩ := WordBootExtendedBudget.all a.tab t legal even (extra a resume stop) wBound
  obtain ⟨room,lines,jump,exitAt,head⟩ := WordBootComputedBudget.room a o resume stop back d legal
  have lp : Small b (WordBootPrimeAt.next a.tab (first a.tab)) :=
    (up room).down (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _))
  have line0 := WordBootComputed.load_line a o resume stop back lp
  have line1 := WordBootComputed.board_line a o resume stop back (up lines) (up exitAt)
  obtain ⟨J,x,H,Y,τ,z,h,run,q,high,low,aliases,data,arch,clear,pc,armed,shown,header,archPhys,start⟩ :=
    WordBootGenericArm.bootArm (C:=finiteCodec F) a.tab (WordBootComputed.program a o resume stop back)
      (back0 a o resume stop back) resume (WordBootComputed.install a o resume stop back) line0 line1
      legal even large ok bounded (integerWeights m g A w) (up s) (up p) (up f) (up c) (up aFit) (up e)
      le (WordGlobalWidth.room_up r enlarge) (up room) (up jump) (up head)
  exact ⟨ok,J,x,H,Y,τ,z,h,run,Nat.le_trans q (WordBootArmedTariff.total legal even),high,low,
    aliases,data,arch,clear,pc,armed,shown,header,archPhys,start⟩


#print axioms nativeWide

#print axioms native
end WordBootComputedArm
