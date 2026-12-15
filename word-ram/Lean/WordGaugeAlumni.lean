import WordGaugeVacancy
import WordGaugeLocateScan
import WordOriginCharged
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

def markE:=Expr.test (.load .gram (lit 8) (lit 3) (.reg .seen)) (.reg .hit) (inc .seen)
def vacantE:=Expr.fold .seen .hit (.reg .terms) markE

theorem vacant (a:Const ρ) (len:atReg ρ .terms N) (v:Present h N xs)
    (cover:∀i∈xs,i<N) :
    ∃q,Eval h ρ vacantE (Desk.spare xs) q ∧ q≤4+34*N:=by
  have aux (n:Nat) (ln:n≤N) :
      ∃q j:Nat,Iter h ρ .seen .hit markE n j q ∧ q≤1+34*n ∧ j≤n ∧
        (∀i∈xs,i<n→i<j) ∧ (j=0 ∨ ∃i∈xs,j=i+1):=by
    induction n with
    | zero=>exact ⟨_,0,.start,by omega,by omega,fun _ _ l=>by omega,.inl rfl⟩
    | succ n ih=>
      obtain ⟨q,j,p,f,s,m,d⟩:=ih (by omega)
      let e:=bind2 ρ .seen .hit n j
      have sn:=len.small.down (Nat.le_of_lt ln)
      have sj:=sn.down s
      have cn:Const e:=⟨saved a.one (by decide) (by decide),saved a.neg (by decide) (by decide),a.space⟩
      have atN:atReg e .seen n:=counter sn (by decide)
      have atJ:atReg e .hit j:=accumulator (nat_fits sj)
      have ev:=Eval.load (a:=.gram) (cn.literal (h:=h) (8:Nat) (by decide))
        (cn.literal (3:Nat) (by decide)) (var_read atN)
      rw [v n ln] at ev
      by_cases on:n∈xs
      · rw [ite_eq_left on] at ev
        refine ⟨_,n+1,.step p sn (nat_fits sj) (.no ev (by decide)
          (Ingest.Const.incAt cn _ atN (len.small.down ln))),?_,Nat.le_refl _,fun _ _ l=>l,.inr ⟨n,on,rfl⟩⟩
        omega
      rw [ite_eq_right on] at ev
      refine ⟨_,j,.step p sn (nat_fits sj) (.yes ev (var_read atJ)),?_,by omega,?_,d⟩
      · omega
      intro i mi l
      exact m _ mi (by have : i≠n:=fun eq=>on (eq ▸ mi);omega)
  obtain ⟨q,j,p,f,_,m,d⟩:=aux _ (Nat.le_refl _)
  have bound:=WordOrbit.Packed.spare (fun _ mi=>m _ mi (cover _ mi))
  have eq:j=Desk.spare xs:=by
    rcases d with rfl|⟨i,mi,rfl⟩
    · omega
    have:=Desk.spareGt mi;omega
  rw [eq] at p
  exact ⟨_,.fold (var_read len) p,by omega⟩


def hint (U:Harvest F P) (k:Nat) :=
  if hits U k then 2*U.front.desk.vacant+2*k+1 else 0
def Hints (h:Mem b) (U:Harvest F P):=
  ∀k∈U.ledger.cs,get h .gram 15 k 0=hint U k
def axisE := Salary.Roster.label 2 .outer
def hintE := Expr.test (totalAt axisE) .zero
  (.add (.add (.mul (lit 2) vacantE) (.mul (lit 2) axisE)) (.reg .labels))
def hintCell := Cmd.store .gram (lit 15) axisE .zero hintE
def launch:=Cmd.loop .outer (.reg .inner) hintCell

theorem srcKeep (src: SourceAt old U u N) (room:Small b 66) (s:Same old h 15 0 1) :
    SourceAt h U u N:=by
  have other (p:Nat) (m:Small b p) (ne:p≠15) (i j:Nat) : get h .gram p i j=get old .gram p i j:=by
    simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)]
      using s.gr p m i (idx b j).val (idx b j).isLt (.inl ne)
  refine ⟨?_,?_,?_,src.high,⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · intro j mj;rw [other _ (room.down (by decide)) (by decide),src.rows j mj]
  · intro j mj;rw [other _ (room.down (by decide)) (by decide),src.cols j mj]
  · intro j mj;rw [other _ (room.down (by decide)) (by decide),src.keys j mj]
  · intro j mj;rw [other _ (room.down (by decide)) (by decide),src.live.first j mj]
  · intro j mj;rw [other _ (room.down (by decide)) (by decide),src.live.last j mj]
  · intro j mj i mi;rw [other _ (room.down (by decide)) (by decide),src.live.bits j mj i mi]
  · intro j mj;rw [other _ (room.down (by decide)) (by decide),src.dues.flip j mj]
  intro j mj;rw [other _ (room.down (by decide)) (by decide),src.dues.signed j mj]

structure Layout (h:Mem b) (U:Harvest F P) (u:Input F P) (N:Nat) : Prop where
  src:SourceAt h U u N
  v:Present h N U.front.desk.shelf.axes
  bound:∀k∈U.ledger.cs, 2*U.front.desk.vacant+2*k+1<N

theorem Layout.keep (a:Layout old U u N) (s:Same old h 15 0 1) (z:Small b 66) (cap:Small b N) :
    Layout h U u N:=
  ⟨srcKeep a.src z s,fun i mi=>(s.gr _ (z.down (by decide)) _ _ 
    (cap.down (by omega)) (.inl (by decide))).trans
      (a.v _ mi),a.bound⟩

def rate (N m:Nat):=190+265*m+68*N
theorem one (a:Salary.Roster.Registers ρ U u) (pre:Layout h U u N) (len:atReg ρ .terms N)
    (ct:U.Contact sc u) (idx:atReg ρ .outer j) (lt:j<U.ledger.cs.length) :
    let k:=atAxis U.ledger.cs j
    ∃t,Exec h ρ hintCell (put h .gram 15 k 0 (hint U k)) t ∧ t+3≤rate N (span u) ∧
      Small b k ∧ Small b (hint U k):=by
  intro k
  have loc : Salary.Roster.Locate h j k axisE:=by
    intro ξ ok t
    exact ⟨_,Salary.Roster.lookup (d:=0) ok t pre.src.keys (by decide) lt Same.id,by decide⟩
  have mk:k∈U.ledger.cs:=Flat.axis_mem lt
  have sm:Small b k:=by
    have eq:=pre.src.keys j lt
    have fit : Fits b (get h .gram 14 2 j):=(h _ _ _ _).property
    rw [eq] at fit;exact fit
  obtain ⟨n,⟨t,v,m⟩,eq⟩:=weight a pre.src ct loc idx mk
  obtain ⟨q,val,f⟩:=loc _ a.toConst idx
  have lim:=pre.bound k mk
  have sz:Small b (hint U k):=len.small.down (by unfold hint;split <;> omega)
  have ev:∃l,Eval h ρ hintE (hint U k) l ∧ l≤80+265*span u+68*N:=by
    by_cases z:n=0
    · rw [hint,ite_eq_right (fun u=>eq.mpr u z)]
      subst n;exact ⟨_,.yes v zero_read,by omega⟩
    rw [hint,ite_eq_left (eq.mp z),Int.natCast_add,Int.natCast_add,Int.natCast_mul,Int.natCast_mul]
    obtain ⟨_,u',f'⟩:=vacant a.toConst len pre.v pre.src.high
    have sp:=len.small
    have two:=a.literal (h:=h) 2 (by decide)
    unfold Desk.vacant at *
    exact ⟨_,.no v (by omega) (.add (.add (.mul two u' (by unfold Fits;unfold Small at sp;omega))
      (.mul two val (by unfold Fits;unfold Small at sp;omega))
      (by unfold Fits;unfold Small at sp;omega)) (var_read a.one)
      (by unfold Fits;unfold Small at sp;omega)),by omega⟩
  obtain ⟨l,t,lm⟩:=ev
  exact ⟨_,.store (a.literal _ (by decide)) val zero_read t,by unfold rate;omega,sm,sz⟩


theorem native (a:Salary.Roster.Registers file.env U u) (pre:Layout file.main U u N)
    (len:atReg file.env .terms N) (ct:U.Contact sc u)
    (code:Native.fetch prog σ=.execute false launch):
    ∃z n,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩) n ∧
      n≤5+rate N (span u)*U.ledger.cs.length ∧ Same file.main z 15 0 1 ∧
      Hints z U ∧ Layout z U u N:=by
  have aux (j:Nat) (le:j≤U.ledger.cs.length):
      ∃y t,Steps file.main file.env .outer hintCell j y t ∧ t≤1+rate N (span u)*j ∧
        Same file.main y 15 0 1 ∧ ∀i<j,get y .gram 15 (atAxis U.ledger.cs i) 0=hint U (atAxis U.ledger.cs i):=by
    induction j with
    | zero=>exact ⟨_,_,.start,by omega,.id,fun _ m=>by omega⟩
    | succ j ih=>
      obtain ⟨y,t,st,fee,s,prev⟩:=ih (by omega)
      have sm:=a.keys.small.down (show j≤U.ledger.cs.length by omega)
      have prior:=pre.keep s a.space len.small
      obtain ⟨_,ev,lim,sk,sv⟩:=one (regNext a j) prior len ct (one_bound sm) le
      refine ⟨_,_,.step st sm ev,by rw [Nat.mul_succ];omega,s.add (i:=0) (by decide) _,?_⟩
      intro i mi
      rw [read_put _ _ _ (a.space.down (by decide))
        (show Small b (atAxis U.ledger.cs i) from by
          have fit : Fits b (get y .gram 14 2 i):=(y _ _ _ _).property
          rw [prior.src.keys _ (by omega)] at fit;exact fit)
        small_zero _ _ _ (nat_fits sv)]
      split
      next eq=>rw [eq.2.2.1]
      next ne=>exact prev _ (by have : i≠j:=fun eq=>ne (by rw [eq];exact ⟨rfl,rfl,rfl,rfl⟩);omega)
  obtain ⟨z,q,ev,lim,s,p⟩:=aux _ (Nat.le_refl _)
  refine ⟨z,1+q+2+1,.one ?_,by omega,s,?_,pre.keep s a.space len.small⟩
  · unfold Tick;rw [code];exact .execute (.loop (var_read a.keys) ev)
  intro k mk
  obtain ⟨i,mi,rfl⟩:=List.getElem_of_mem mk
  simpa [atAxis,List.getElem?_eq_getElem mi] using p i mi

theorem ready (legal:u.Legal) (re:Reach T sc u x)
    (src: SourceAt h x.harvest u (physical u.n))
    (v:Present h (physical u.n) x.line.desk.shelf.axes) :
    Layout h x.harvest u (physical u.n):=
  ⟨src,v,fun _ m=>WordOrbit.Stamp.vacancy legal re m⟩
#print axioms native
#print axioms ready
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
