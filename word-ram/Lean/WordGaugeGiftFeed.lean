import WordGaugeGiftVisit
import WordGaugeAlumniMap
import WordGiftSizes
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

def markOld:=Expr.test (.load .gram (lit 8) (lit 0) (.reg .seen)) (.reg .hit) (inc .seen)
def oldE:=Expr.fold .seen .hit (.reg .terms) markOld

theorem oldVacant {A:Desk F P} (a:Const ρ) (len:atReg ρ .terms N) (v:tracks h 0 N (number A))
    (cover:∀i∈A.shelf.axes,i<N) :
    ∃q,Eval h ρ oldE (Desk.spare A.shelf.axes) q ∧ q≤4+34*N:=by
  have aux (n:Nat) (ln:n≤N) :
      ∃q j:Nat,Iter h ρ .seen .hit markOld n j q ∧ q≤1+34*n ∧ j≤n ∧
        (∀i∈A.shelf.axes,i<n→i<j) ∧ (j=0 ∨ ∃i∈A.shelf.axes,j=i+1):=by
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
        (cn.literal (0:Nat) (by decide)) (var_read atN)
      rw [v n ln,number] at ev
      by_cases on:n∈A.shelf.axes
      · rw [ite_eq_left on] at ev
        refine ⟨_,n+1,.step p sn (nat_fits sj) (.no ev (by omega)
          (Ingest.Const.incAt cn _ atN (len.small.down ln))),?_,Nat.le_refl _,fun _ _ l=>l,.inr ⟨n,on,rfl⟩⟩
        omega
      rw [ite_eq_right on] at ev
      refine ⟨_,j,.step p sn (nat_fits sj) (.yes ev (var_read atJ)),?_,by omega,?_,d⟩
      · omega
      intro i mi l
      exact m _ mi (by have : i≠n:=fun eq=>on (eq ▸ mi);omega)
  obtain ⟨q,j,p,f,_,m,d⟩:=aux _ (Nat.le_refl _)
  have bound:=WordOrbit.Packed.spare (fun _ mi=>m _ mi (cover _ mi))
  have eq:j=Desk.spare A.shelf.axes:=by
    rcases d with rfl|⟨i,mi,rfl⟩
    · omega
    have:=Desk.spareGt mi;omega
  rw [eq] at p
  exact ⟨_,.fold (var_read len) p,by omega⟩



structure Feed (h:Mem b) (c:Cursor sc u):Prop where
  axes : tracks h 0 (physical u.n) (number (src c).front.desk)
  flip : ∀i<span u,get h .gram 11 i 0=bit (turns (src c) i)
  bits : ∀ k∈(src c).ledger.cs,∀i<physical u.n,get h .gram 7 k (dir i)=bit ((src c).ledger.sets k i)
  labels : ∀j<totalC c,get h .gram 5 (j+1) 5=fromCut c j

theorem Feed.make (w:Charged c H B L₀ R₀ w₀ K) (e:Trail c H B)
    (a:tracks H.main 0 (physical u.n) (number (contactAt c).x.line.desk))
    (z:Chrono.Index H.main (physical u.n) (contactAt c).x.book):Feed B.main c:=
  ⟨fun i hi=>(e.live 0 i).trans (a i hi),e.runs,fun k mk i mi=>
    (w.history _ (.inl rfl) k (dir i)).trans (z.bits k mk i mi),w.labels⟩

theorem other (s:Same old h 15 0 1) (space:Small b 66) (p:Nat) (m:p≤14) (i j:Nat) :
    get h .gram p i j=get old .gram p i j:=by
  simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)]
    using s.gr p (space.down (by omega)) i (idx b j).val (idx b j).isLt (.inl (by omega))

theorem Feed.move (f:Feed old c) (s:Same old h 15 0 1) (sp:Small b 66):Feed h c:=
  ⟨fun _ mi=>(other s sp _ (by decide) _ _).trans (f.axes _ mi),
    fun _ mi=>(other s sp _ (by decide) _ _).trans (f.flip _ mi),
    fun _ mk _ mi=>(other s sp _ (by decide) _ _).trans (f.bits _ mk _ mi),
    fun _ mj=>(other s sp _ (by decide) _ _).trans (f.labels _ mj)⟩

theorem hit (c:Cursor sc u) (k:Nat):
    hits (src c) k=true ↔ ∃ i<span u,turns (src c) i=true ∧ (src c).ledger.sets k i=true:=by
  simp only [hits,List.any_eq_true,turns,decide_eq_true_eq]
  constructor
  · rintro ⟨i,m,hi⟩
    refine ⟨i,?_,m,hi⟩
    have p:(src c).Contact sc u:=(WordRelative.Source.cycle c).1.restart.contact
    have g:=listAt p
    rcases List.mem_append.mp m with x|x
    · exact g.2.1 i (List.mem_filter.mp x).1
    exact g.2.2 i (List.mem_filter.mp x).1
  rintro ⟨i,_,m,hi⟩;exact ⟨i,m,hi⟩

theorem allCuts (c:Cursor sc u) (m:k∈(src c).ledger.cs):∃j<totalC c,fromCut c j=k:=by
  have a:(src c).Restart sc u (contactAt c).x.routes:=(WordRelative.Source.cycle c).1.restart
  have own:k∈(reserve (src c).board).cs:=by
    rw [Salary.Roster.partition a,List.mem_append,Salary.Roster.touched,Salary.Roster.stable,List.mem_filter,List.mem_filter]
    cases eq:hits (src c) k
    · exact .inr ⟨m,rfl⟩
    exact .inl ⟨m,rfl⟩
  have ix:=Compact.Indexed.station a.present.base a.present.even
  refine ⟨(Compact.cut (reserve (src c).board)).put k,?_,(Compact.cut (reserve (src c).board)).decode k⟩
  exact ix.cutSmall.mpr own

#print axioms allCuts

end Signals
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
