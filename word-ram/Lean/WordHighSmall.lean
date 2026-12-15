import WordHighAnchor
namespace WordRAM.Native.Centers
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A B G : File b} {L : Nat→Nat→Int}


open Reopen
open Reopen.Gauge (Docket)
open Reopen.Gauge.Spine (depths)
open Low32.Flat (top key_mem paid pay prior)
open WordOrbit.Address (axes)
open WordOrbit.Raw (relPrice)
open WordOrbit.Raw.Affine (charge)
open WordRelative.Signed (Tiny)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative (Tagged)
variable {i j p q t : Nat} {W : Books P} {x : Sheet F P}



open Alarm (Label Ground)
open Stitch (Resident putAt before)
open Linear (Rule RoomFor)
open WordSize (mainAxis maxPrice)
open WordOrbit.Address (axes)
open ParityPrice
variable {X Y Z U:ParityPrice.Lex P} {dec:Coord→Option Nat} {a:Bool} {n:Nat}


abbrev tipRow (W:Books P) (j:Nat) := chargeBook W (tip W j)-W.p (tip W j)

theorem dk (rd:Ready sc u x) : Docket x.book :=
  let a:=rd.state.mounted.st.escrow
  ⟨rd.state.mounted.stock.cab.top,a.unique,a.own,a.due⟩

theorem tinyTip (rd:Ready sc u x) (mj:j∈x.book.cs):
    Tiny sc u 4 (chargeBook x.book (tip x.book j)) := by
  have d:=dk rd
  obtain ⟨l,ml,le,ro⟩:=Gauge.Word.common d.shape mj
  rw [chargeBook,ro _ (d.both mj).1]
  obtain ⟨f,h,_,v⟩:=ascend rd mj (atChild rd mj (Or.inl rfl)) ml le
  exact ⟨_,WordRelative.joined v v,fun i=>by have e:=h i;omega⟩

theorem tinyPrice (rd:Ready sc u x) (mj:j∈x.book.cs) :
    Tiny sc u 4 (x.book.p (tip x.book j)) := by
  obtain ⟨_,p⟩:=rd.state.folios.indexed j mj
  exact WordRelative.Signed.tipTag p.fact

theorem tinyRow (rd:Ready sc u x) (mj:j∈x.book.cs) :
    Tiny sc u 8 (tipRow x.book j) := by
  unfold tipRow
  rw [show ∀a b:ParityPrice.Lex P,a-b=a+ -b by intros;grind]
  exact (tinyTip rd mj).add (tinyPrice rd mj).neg

theorem priceBound (en:Enabled T sc u x) (wgt:WordSize.Axis.Integers sc u n)
    (mj:j∈x.book.cs) (on:x.book.sets j i=true) :
    (mainAxis sc).Small (2*maxPrice u n) (chargeBook x.book i) := by
  have rd:=en.reached.authorized.1
  have d:=dk rd
  have win:=(WordSize.localBound en.big en.even en.legal wgt en.reached).2.2
  have scope:=rd.state.mounted.st.escrow.toNetwork.loc.scope
  obtain ⟨l,ml,_,ro⟩:=Gauge.Word.common d.shape mj
  rw [chargeBook,ro _ on,Nat.two_mul]
  exact (win _ (scope _ mj _ on)).sub (win _ (scope _ ml _ (d.both ml).1))

theorem rowBound (en:Enabled T sc u x) (wgt:WordSize.Axis.Integers sc u n)
    (mj:j∈x.book.cs) :
    (mainAxis sc).Small (3*maxPrice u n) (tipRow x.book j) := by
  have rd:=en.reached.authorized.1
  have d:=dk rd
  have e:=(d.both mj).1
  have y:=(WordSize.localBound en.big en.even en.legal wgt en.reached).1.raw _
    (rd.state.mounted.st.escrow.toNetwork.loc.scope _ mj _ e)
  exact ((priceBound en wgt mj e).sub y).mono (by omega)

theorem childData (rd:Ready sc u x) (hj:j<x.book.cs.length) (r:Nat) :
    let W:=x.book
    let k:=Low32.Flat.key W j
    (top r W (tip W k) j=0 ∧ tipRow W k= -W.p (tip W k)) ∨
    ∃l<j,let parent:=Low32.Flat.key W l
         top r W (tip W k) j=r+2*l+1 ∧ Tiny sc u 4 (W.p (bud W k)) ∧
           tipRow W k=tipRow W parent - W.p (bud W k) - W.p (tip W k) := by
  let st:=rd.state.mounted.st
  have d:=dk rd
  intro W k
  rcases tipShift d hj r with ⟨e,off⟩|⟨l,ll,e,on,eq⟩
  · exact .inl ⟨e,by unfold tipRow;change chargeBook x.book (tip x.book (Low32.Flat.key x.book j))-_=_;rw [off];grind⟩
  right;refine ⟨l,ll,e,?_,?_⟩
  · have lt:l<x.book.cs.length:=by omega
    have ne:Low32.Flat.key W l≠k:=by
      have order:W.cs.Pairwise (fun a b=>¬ParityConnectGate.Below W.sets a b):=
        List.pairwise_reverse.mp d.shape.order
      have no:¬ParityConnectGate.Below W.sets (Low32.Flat.key W l) k:=by
        unfold k W Low32.Flat.key
        rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hj]
        exact List.pairwise_iff_getElem.mp order l j lt hj ll
      exact fun h=>no (by rw [h];exact fun _ y=>y)
    have member:W.sets (Low32.Flat.key W l) (bud W k)=true:=by
      have same:=d.door (key_mem hj) (key_mem lt)
      exact (not_not.mp (fun bad=>ne (same.mp bad))).trans on
    exact WordRelative.Signed.interiorTag rd.state.toRoundInvariant
      (st.escrow.toNetwork.loc.scope _ (key_mem lt) _ member)
      ⟨_,key_mem lt,member⟩
  dsimp only [W,k,tipRow]
  rw [eq]

#print axioms childData
end WordRAM.Native.Centers
