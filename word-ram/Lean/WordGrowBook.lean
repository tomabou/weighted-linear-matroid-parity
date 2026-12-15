import WordGrowLabel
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

namespace Merge
open WordRAM.Native.Consult.Track.Flow (Flags liftRole)
theorem updatedActive (a:Program ρ N g) (s:g.desk.s.before g.fork=some g.root)
    (key:atReg ρ .outer (stamp g)) (prev:atReg ρ .hit g.root) (slot:atReg ρ .old k)
    (valid:g.desk.LiveState sc) (fresh:g.desk.shelf.Fresh (g.desk.tag g.fork g.tip g.bud))
    (mask:∀i<N,get h .gram 7 k (dir i)=bit (g.mask i)) (prior:Flags h N g.desk)
    (forest:Double.Forest h N g):
    ∃o,Fees h ρ update o (growth N) ∧ Flags o N (page g) ∧
      (∀i,get o .gram 8 3 i=get h .gram 8 3 i) ∧
      (∀a,a≠.gram→ o a=h a) ∧ ∀p,Small b p→p≠8→∀j z,get o .gram p j z=get h .gram p j z:=by
  obtain ⟨t,v,ok⟩:=prior.role
  obtain ⟨y,⟨c₀,e₀,l₀⟩,u,data⟩:=Tint.change a.toConst a.len (setup a v forest)
  have ss:=a.space.down (show 8≤66 by decide)
  have intact (p:Nat) (hp:p≤19) (ne:p<15 ∨ 17<p) (j:Nat):
      get y .gram 8 p j=get h .gram 8 p j:=
    u.gr 8 ss p (a.space.down (by omega)) j (by omega)
  have role:Model y N (page g):=⟨_,data,folded valid fresh ok⟩
  have rows:tracks y 0 N (number g.desk):=fun i m=>(intact 0 (by decide) (by decide) _).trans (prior.rows i m)
  obtain ⟨p,⟨c₁,e₁,l₁⟩,f,rows'⟩:=paintLoop a s key slot (fun i m=>
    (u.gr 7 (ss.down (by decide)) _ slot.small _ (.inl (by decide))).trans (mask i m)) rows
  have keep (r:Nat) (hr:r≤19) (ne:r=4 ∨ r=19) (i:Nat):get p .gram 8 r i=get h .gram 8 r i:=
    (f.gr 8 ss _ (a.space.down (by omega)) (by omega) i).trans (intact _ hr (by omega) _)
  have live:Relay.Live p N g.desk.s:=by
    refine ⟨fun i m=>?_,?_,prior.active.room⟩
    · rw [keep _ (by decide) (by decide)];exact prior.active.toTable i m
    intro i mi;unfold Relay.parent Relay.key;rw [keep _ (by decide) (by decide)];exact prior.active.valid i mi
  have gate:Entry.Wired p g.desk.s:=by
    intro i m;unfold Entry.view;rw [keep _ (by decide) (by decide)];exact prior.gate i m
  obtain ⟨z,o,e₂,f₂,f₃,w,g'⟩:=posted a s key prev live gate
  have hold (r:Nat) (hr:r≤17) (ne:r≠4) (i:Nat):get o .gram 8 r i=get p .gram 8 r i:=by
    have sr:Small b r:=a.space.down (by omega)
    rw [f₃.gr 8 ss _ sr (by omega),f₂.gr 8 ss _ sr (by omega)]
  refine ⟨o,⟨_,.both e₀ (.both e₁ e₂),by unfold growth;omega⟩,
    ⟨fun i m=>(hold _ (by decide) (by decide) _).trans (rows' _ m),w,g',liftRole role ?_⟩,?_,?_,?_⟩
  · intro l hl lu i
    rw [hold l lu (by omega),f.gr 8 ss _ (a.space.down (by omega)) (by omega)]
  · intro i;rw [hold 3 (by decide) (by decide),f.gr 8 ss 3 (ss.down (by decide)) (by decide),
      intact 3 (by decide) (by decide)]
  · intro j ne;rw [f₃.other _ ne,f₂.other _ ne,f.other _ ne,u.other _ ne]
  intro l sl ne j k
  have sj:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
  have r: get o .gram l (WordRAM.idx b j).val k=get h .gram l (WordRAM.idx b j).val k:=by
    rw [f₃.gr _ sl _ sj (.inl ne),f₂.gr _ sl _ sj (.inl ne),f.gr _ sl _ sj (.inl ne),u.gr _ sl _ sj k (.inl ne)]
  unfold get at r
  rw [show WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j from Fin.ext (idx_eq sj)] at r
  exact r
#print axioms updatedActive

open WordOrbit.Address (axes)
open Salary.Roster.Journal (Placed)
open PortBill (physical)
def mount := Cmd.both update Marker.mark
def fee (N keys:Nat):=growth N+(4+N*79+(32+(1+keys*409)+2))

structure Tagged (h out:Mem b) (N:Nat) (y:Sheet F P):Prop where
  flags:Flags out N y.line.desk
  present:Present out N (axes y)
  marker:Marker.Stored out y.line
  idx:Index out N y.book
  other:∀a,a≠.gram→ out a=h a
  keep:∀p,Small b p→p≠8→∀j z,get out .gram p j z=get h .gram p j z

theorem mounted (a:Program ρ N g) (s:g.desk.s.before g.fork=some g.root)
    (key:atReg ρ .outer (stamp g)) (prev:atReg ρ .hit g.root) (slot:atReg ρ .old k)
    (valid:g.desk.LiveState sc) (fresh:g.desk.shelf.Fresh (g.desk.tag g.fork g.tip g.bud))
    (prior:Flags h N g.desk) (forest:Double.Forest h N g)
    (done:Ready sc u y) (eq:y.line.desk=page g)
    (bound:∀i∈axes y,i<N) (pos:k∈y.book.cs) (made:y.book.sets k=g.mask)
    (ix:Index h N y.book) (prs:Present h N (axes y)) (pl:Placed h y):
    ∃o,Fees h ρ mount o (fee N y.book.cs.length) ∧ Tagged h o N y:=by
  have ss:=a.space.down (show 8≤66 by decide)
  have pat:∀i<N,get h .gram 7 k (dir i)=bit (g.mask i):=by
    intro i mi;rw [←made];exact ix.bits k pos i mi
  obtain ⟨z,⟨d,e,l⟩,fl,pr,ot,fr⟩:=updatedActive a s key prev slot valid fresh pat prior forest
  rw [←eq] at fl
  have iz:Index z N y.book:=by
    have f:=fr 2 (ss.down (by decide)) (by decide)
    have r:=fr 7 (ss.down (by decide)) (by decide)
    exact ⟨fun _ m=>(f _ _).trans (ix.first _ m),fun _ m=>(f _ _).trans (ix.last _ m),
      fun _ m _ mi=>(r _ _).trans (ix.bits _ m _ mi)⟩
  have kz:Marker.Keys z y.book.cs:=
    ⟨(fr 5 (ss.down (by decide)) (by decide) _ _).trans pl.count,
      fun _ mi=>(fr 14 (a.space.down (by decide)) (by decide) _ _).trans (pl.keys _ mi)⟩
  have hp:=done.state.mounted.st.escrow
  obtain ⟨o,r,f,t⟩:=Marker.all a.toConst a.len ⟨fl.rows,iz,kz,fun _ m=>(hp.axes m).1,bound⟩ done
  have w (j:Nat) (h₁:j≤19) (h₂:j≠18):=f.gr 8 ss j (a.space.down (by omega)) (.inr h₂)
  have live:=Relay.maintained fl.active ss f (by decide)
  have gate:Entry.Wired o y.line.desk.s:=by
    intro i hi;unfold Entry.view;rw [w _ (by decide) (by decide)];exact fl.gate _ hi
  refine ⟨o,⟨_,.both e r,by unfold fee;omega⟩,
    ⟨fun i m=>(w 0 (by decide) (by decide) i).trans (fl.rows _ m),live,gate,
     liftRole fl.role (fun j l v=>w _ (by omega) (by omega))⟩,
    fun i m=>(w 3 (by decide) (by decide) i).trans ((pr i).trans (prs i m)),t,
    iz.keep f (fun _ m=>kz.small m) ss (by decide),
    fun _ ne=>(f.other _ ne).trans (ot _ ne),?_⟩
  intro p sp ne j q
  refine Eq.trans ?_ (fr p sp ne j q)
  have sj:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
  have q₁:=f.gr _ sp _ sj (.inl ne) q
  unfold get at q₁
  rw [show WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j from Fin.ext (idx_eq sj)] at q₁
  exact q₁
#print axioms mounted
end Merge
end Tint

namespace Record
open Ordinary WordRelative.Source WordOrbit.Stamp.Snapshot
variable {rd : Ready sc u x} {D E : PortLedger.Record}
theorem edited (p : Debit rd D y E .edit) (prior : Data h N x)
    (idx : Index h N y.book) (mk : k∈y.book.cs) (notOld : k∉x.book.cs)
    (pl : Plus h N y k) (c : Const ρ) (len : atReg ρ .terms N) (ck : atReg ρ .ti k) :
    ∃out,Exec h ρ cmd out (4+N*110) ∧ Frame h out 15 k ∧ Data out N y :=by
  have st:=Snapshot.change p
  have away:k∉saved x .edit:=notOld
  obtain ⟨e,which⟩:=st.new k mk away
  obtain ⟨z,exec,fr,made⟩:=row c len ck idx mk pl which
  refine ⟨z,exec,fr,?_⟩
  intro j m i mi
  by_cases hj:j∈saved x .edit
  · have l : j<k:=by rw [e];exact Desk.spareGt hj
    unfold Cell
    rw [fr.gr _ (c.space.down (by decide)) _ (ck.small.down (by omega)) (.inr (by omega)),st.keep j hj]
    exact prior _ (sub _ _ hj) _ mi
  have eq: j=k:=(st.new j m hj).1.trans e.symm
  subst j
  exact made i mi
#print axioms edited
end Record
end WordRAM.Native.Low32.Chrono
