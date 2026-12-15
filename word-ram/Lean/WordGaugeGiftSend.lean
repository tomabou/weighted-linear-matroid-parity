import WordGaugeGiftHit
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Signals

def signal:=Expr.test active .zero
  (.add (.add (.mul (lit 2) oldE) (.mul (lit 2) oldId)) (.reg .labels))
def flag:=Cmd.store .gram (lit 15) oldId .zero signal
def send:=Cmd.loop .outer (.reg .tj) flag
def time (N m:Nat):=190+265*m+68*N

theorem single (a:Const ρ) (pre:Feed h c) (len:atReg ρ .terms (physical u.n))
    (g:atReg ρ .inner (grand u)) (num:atReg ρ .tj (totalC c))
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (idx:atReg ρ .outer j) (lt:j<totalC c):
    let k:=fromCut c j
    let U:=src c
    ∃t,Exec h ρ flag (put h .gram 15 k 0 (hint U k)) t ∧ t+3≤time (physical u.n) (span u) ∧
      Small b k ∧ Small b (hint U k):=by
  intro k U
  have rr:=(WordRelative.Source.cycle c).1.restart
  have mk:k∈(contactAt c).x.book.cs:=back rr lt
  have lim:2*U.front.desk.vacant+2*k+1<physical u.n:=WordOrbit.Stamp.vacancy legal re mk
  have sm:Small b k:=len.small.down (by omega)
  have val:=idAt pre a idx num lt
  have cap:span u≤physical u.n:=by
    have:=WordAudit.sizes legal
    rw [←PortController.totalColumns u rr.present.even]
    omega
  obtain ⟨_,v,m⟩:=obtainHit pre a idx num lt g rr.present.even cap len.small
  have sz:Small b (hint U k):=len.small.down (by unfold hint;split <;> omega)
  have ev:∃l,Eval h ρ signal (hint U k) l ∧ l≤80+265*span u+68*physical u.n:=by
    change Eval h ρ active (bit (hits U k)) _ at v
    by_cases o:hits U k=true
    case neg=>
      rw [hint,ite_eq_right o]
      rw [bit,ite_eq_right o] at v
      exact ⟨_,.yes v zero_read,by omega⟩
    rw [bit,ite_eq_left o] at v
    rw [hint,ite_eq_left o,Int.natCast_add,Int.natCast_add,Int.natCast_mul,Int.natCast_mul]
    obtain ⟨_,u',f'⟩:=oldVacant a len pre.axes (WordOrbit.Packed.high legal re).2
    have sp:=len.small
    have two:=a.literal (h:=h) 2 (by decide)
    unfold Desk.vacant at *
    exact ⟨_,.no v (by decide) (.add (.add (.mul two u' (by unfold Fits;unfold Small at sp;omega))
      (.mul two val (by unfold Fits;unfold Small at sp;omega))
      (by unfold Fits;unfold Small at sp;omega)) (var_read a.one)
      (by unfold Fits;unfold Small at sp;omega)),by omega⟩
  obtain ⟨l,t,lm⟩:=ev
  exact ⟨_,.store (a.literal _ (by decide)) val zero_read t,by unfold time;omega,sm,sz⟩



theorem sendAll (a:Const file.env) (pre:Feed file.main c) (len:atReg file.env .terms (physical u.n))
    (g:atReg file.env .inner (grand u)) (num:atReg file.env .tj (totalC c))
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (code:Native.fetch prog σ=.execute false send):
    ∃z n,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩) n ∧
      n≤5+time (physical u.n) (span u)*totalC c ∧ Same file.main z 15 0 1 ∧ Hints z (src c):=by
  have aux (j:Nat) (le:j≤totalC c):
      ∃y t,Steps file.main file.env .outer flag j y t ∧ t≤1+time (physical u.n) (span u)*j ∧
        Same file.main y 15 0 1 ∧ ∀i<j,get y .gram 15 (fromCut c i) 0=hint (src c) (fromCut c i):=by
    induction j with
    | zero=>exact ⟨_,_,.start,by omega,.id,fun _ m=>by omega⟩
    | succ j ih=>
      obtain ⟨y,t,st,fee,s,prev⟩:=ih (by omega)
      have sm:=num.small.down (show j≤totalC c by omega)
      have prior:=pre.move s a.space
      have cn:Const (bind file.env .outer j):=
        ⟨one_saved a.one (by decide),one_saved a.neg (by decide),a.space⟩
      obtain ⟨_,ev,lim,sk,sv⟩:=single cn prior (one_saved len (by decide)) (one_saved g (by decide))
        (one_saved num (by decide)) legal re (one_bound sm) le
      refine ⟨_,_,.step st sm ev,by rw [Nat.mul_succ];omega,s.add (i:=0) (by decide) _,?_⟩
      intro i mi
      rw [read_put _ _ _ (a.space.down (by decide))
        (show Small b (fromCut c i) from by
          have fit : Fits b (get y .gram 5 (i+1) 5):=(y _ _ _ _).property
          rw [prior.labels _ (by omega)] at fit;exact fit)
        small_zero _ _ _ (nat_fits sv)]
      split
      next eq=>rw [eq.2.2.1]
      next ne=>exact prev _ (by have : i≠j:=fun eq=>ne (by rw [eq];exact ⟨rfl,rfl,rfl,rfl⟩);omega)
  obtain ⟨z,q,ev,lim,s,p⟩:=aux _ (Nat.le_refl _)
  refine ⟨z,1+q+2+1,.one ?_,by omega,s,?_⟩
  · unfold Tick;rw [code];exact .execute (.loop (var_read num) ev)
  intro k mk
  obtain ⟨i,mi,rfl⟩:=allCuts c mk
  exact p _ mi
#print axioms sendAll

end Signals
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
