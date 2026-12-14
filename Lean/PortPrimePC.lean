import PortRolePrime

/-! The physical second four-bank panel on the same fixed controller.
The insert point follows the first wake immediately. The initial arena
and family provenance are retained, even when the chosen time was 0. -/
namespace PortPrimePC
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortBill (physical)
open ParityPrice (Lex)
open PortRole (Primed prime primeRun)
open PortDiscoveryWake (Lit front land motion)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}

structure Landed (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (y : Ctrl F P)
    (i j : Nat) (trees : Trees) : Prop extends Primed prior δ y i j trees where
  origin : ∃ x,Lit prior δ x i j ∧
    ∀ l,z.index 2+24*D.N≤l → l<z.index 2+280*D.N ∨ z.index 2+281*D.N≤l → y.index l=x.index l

theorem Landed.relocate (a : Landed prior δ y i j trees) (done : Nat) :
    Landed prior δ (jump y done) i j trees := by
  obtain ⟨x,p,g⟩ := a.origin
  exact ⟨a.toPrimed.relocate done,x,p,fun l h e=>g l h e⟩

def suffix (a : Recipe .rect (2*k) (4*k+1)) (price c : Cmd) (done : Nat)
    (right : Program) :=
  PortNativePC.codeSite (land a price (motion a.tab)) (prime a.tab ;;ₚ c) done ++ right

def rest (a : Recipe .rect (2*k) (4*k+1)) (price c : Cmd) (done : Nat)
    (right : Program) :=
  front a price (motion a.tab) ++ suffix a price c done right

def fee (prior : PortRosterBootPC.Ready t price D z) (K : Nat) :=
  PortDiscoveryFee.allowance prior + ((38+K)*D.N*packet t D.u.n+1)

theorem run (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab)
    (reject ret done : Nat) (c : Cmd) (right gap tail : Program) (pc : x.pc=cursor a price)
    {Q : Ctrl F P → Prop} (next : ∀ {v δ i j bs}, Landed prior δ v i j bs →
      ∃ w, Runs D.sc D.u c v w (K*D.N*packet a.tab D.u.n) ∧ Q (jump w done)) :
    ∃ y n, Segment (step (body a price reject ret (middle a price
      (rest a price c done right)) gap tail) D.sc D.u) x y n ∧ n≤fee prior K ∧ Q y := by
  obtain ⟨u,n,old,lim,cursor',δ,i,j,l⟩ := PortDiscoveryWake.run a h wide reject ret
    (suffix a price c done right) gap tail pc
  obtain ⟨v,bs,r,p,g⟩ := primeRun l wide
  obtain ⟨w,s,o⟩ := next (v:=v) (bs:=bs) (δ:=δ) (i:=i) (j:=j) ⟨p,u,l,g⟩
  obtain ⟨d,b,f⟩ := PortLaneColdPC.segment a price reject ret done
    (front a price (motion a.tab)) right gap tail (r.seq s)
    (cursor'.trans (PortDiscoveryWake.address a price (motion a.tab)).symm)
  have actual : Segment (step (body a price reject ret (middle a price
      (rest a price c done right)) gap tail) D.sc D.u) u (jump w done) d := by
    simpa only [rest,suffix,PortDiscoveryWake.address,List.append_assoc] using! b
  refine ⟨jump w done,_,join old actual,?_,o⟩
  unfold fee
  rw [Nat.add_mul 38,Nat.add_mul]
  omega

#print axioms Landed.relocate
#print axioms run

end PortPrimePC
