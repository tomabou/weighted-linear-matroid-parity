import WordGaugeProjectBase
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

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

theorem Found.same (p:Found h c) (fr:Frame h out 8 27) (s:Small b 66) : Found out c:=by
  have other (p:Nat) (m:Small b p) (ne:p≠8) (i j:Nat) : get out .gram p i j=get h .gram p i j:=by
    simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)]
      using fr.gr p m (idx b i).val (idx b i).isLt (.inl ne) j
  exact ⟨fun i mi=>(other _ (s.down (by decide)) (by decide) _ _).trans (p.anchors i mi),
    fun i mi=>(other _ (s.down (by decide)) (by decide) _ _).trans (p.key i mi),
    fun i mi=>(other _ (s.down (by decide)) (by decide) _ _).trans (p.turn i mi),
    fun i mi=>(other _ (s.down (by decide)) (by decide) _ _).trans (p.copy i mi),
    fun i mi=>(other _ (s.down (by decide)) (by decide) _ _).trans (p.roster i mi)⟩

theorem advance (m:mapped h c i) (si:Small b (i+1)) (sv:Small b (dir (fromAxis c i))) (z:Small b 66):
    mapped (put h .gram 8 27 (dir i) (dir (fromAxis c i))) c (i+1):=by
  intro j lt
  have sj:Small b (dir j):=si.down lt
  rw [read_put _ _ _ (z.down (by decide)) (z.down (by decide)) sj _ _ _ (nat_fits sv)]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
  · rw [ite_eq_right (by simp [dir,Nat.ne_of_lt l])]
    exact m j l
  simp

theorem item (p:Plan ρ c) (idx:atReg ρ .outer j) (mj:j<totalC c)
    (found:Found h c) (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (r:Bool)
    (pre:mapped h c (side c j r)):
    ∃y t,Exec h ρ (entry r) y t ∧ t≤370 ∧ Frame h y 8 27 ∧ mapped y c (side c j r+1):=by
  obtain ⟨k,a,l⟩:=p.place (h:=h) idx mj r
  obtain ⟨j₀,t,d⟩:=p.link idx mj found legal re r
  have e:span u+2*totalC c=totalT c:=rfl
  have small:r.toNat+1≤2:=by cases r <;>decide
  have room:side c j r<totalT c:=by unfold side;omega
  have sm:Small b (dir (fromAxis c (side c j r))):=p.wide.down (high legal re room)
  refine ⟨_,_,.store (p.literal _ (by decide)) (p.literal _ (by decide)) a t,?_,Frame.id.put _ _,
    advance pre (p.size.small.down room) sm p.space⟩
  have : 17+55+load (startE r)+load (aliasE r)+1≤370:=by cases r <;>decide
  change 17+55+k+j₀+1≤370;omega

theorem projected (p:Plan file.env c) (f:Found file.main c) (legal:u.Legal)
    (re:Reach T sc u (contactAt c).x) (code:Native.fetch prog σ=.execute false project):
    ∃z n,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩) n ∧
      n≤20+82*span u+743*totalC c ∧ Frame file.main z 8 27 ∧
      mapped z c (totalT c) ∧ Found z c:=by
  have e:span u+2*totalC c=totalT c:=rfl
  have real (j:Nat) (le:j≤span u):
      ∃y t,Steps file.main file.env .outer realCmd j y t ∧ t≤1+82*j ∧
        Frame file.main y 8 27 ∧ mapped y c j:=by
    induction j with
    | zero=>exact ⟨_,_,.start,by omega,.id,fun _ m=>by omega⟩
    | succ j ih=>
      obtain ⟨y,t,st,fee,s,prev⟩:=ih (by omega)
      have sm:=p.size.small.down (show j≤totalT c by omega)
      have sj:=p.size.small.down (show j+1≤totalT c by omega)
      have a:Const (bind file.env .outer j):=⟨p.one,p.neg,p.space⟩
      have val:=Ingest.Const.incAt (h:=y) a .outer (one_bound sm) sj
      have out:=advance prev sj (p.wide.down (high legal re (by omega))) p.space
      rw [low le] at out
      exact ⟨_,_,.step st sm (.store (a.literal _ (by decide)) (a.literal _ (by decide)) val val),
        by omega,s.put _ _,out⟩
  obtain ⟨y,t,st,fee,s,prev⟩:=real _ (Nat.le_refl _)
  have aux (j:Nat) (le:j≤totalC c):
      ∃z q,Steps y file.env .outer body j z q ∧ q≤1+743*j ∧
        Frame file.main z 8 27 ∧ mapped z c (span u+2*j):=by
    induction j with
    | zero=>exact ⟨_,_,.start,by omega,s,prev⟩
    | succ j ih=>
      obtain ⟨z,q,run,bill,fr,m⟩:=ih (by omega)
      have sm:=p.cuts.small.down (show j≤totalC c by omega)
      have a:Plan (bind file.env .outer j) c:=⟨⟨p.one,p.neg,p.space⟩,p.size,p.cuts,p.wide⟩
      obtain ⟨y',k,ev,l,g,o⟩:=item a (one_bound sm) le (f.same fr p.space) legal re false m
      obtain ⟨z',k',ev',l',g',o'⟩:=item a (one_bound sm) le (f.same (fr.trans g) p.space) legal re true o
      rw [show side c j true+1=span u+2*(j+1) by simp [side];omega] at o'
      exact ⟨_,_,.step run sm (.both ev ev'),by omega,(fr.trans g).trans g',o'⟩
  obtain ⟨z,q,ev,lim,fr,m⟩:=aux _ (Nat.le_refl _)
  rw [e] at m
  refine ⟨z,(11+t+2)+(1+q+2)+1,.one ?_,by omega,fr,m,f.same fr p.space⟩
  unfold Tick;rw [code]
  exact .execute (.both (.loop p.real st) (.loop (var_read p.cuts) ev))

#print axioms projected
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
