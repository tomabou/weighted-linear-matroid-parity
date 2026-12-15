import WordGaugeTransferMap
/-! A single instruction compiles the reentry index from membership
records on *old live axes only*, plus linear metadata. -/
namespace WordRAM.Native.Low32.Ingest
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open Reopen
open WordOrbit.Packed WordOrbit.Address WordRelative.Source
open Flat (key atAxis)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w : Books P}
  {R : Reg} {f : Nat→Nat→Int} {e : Expr} {xs : List Nat}

open WordOrbit.Packed (previous)
variable {a : Harvest F P} {routes : Nat→List Nat}
  {c : Cursor sc u} {C : TensorBlocks.Table} {f₀ : Nat}
  {codec : Ordinary.Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
  {file : File b} {prog : List Code}

structure Incoming (h : Mem b) (a : Harvest F P) (xs : List Nat) : Prop extends Legacy h a where
  roster : ∀j<xs.length,get h .gram 5 (j+1) 6=dir (atAxis xs j)
  masks : ∀k∈a.ledger.cs,∀i∈a.front.desk.shelf.axes,get h .gram 7 k (i+1)=bit (a.ledger.sets k i)

theorem arranged (r : a.Restart sc u routes) (s : Incoming h a xs)
    (c : Config ρ (span u) (reserve a.board).cs.length xs.length)
    (frame : Same h out 5 0 1) (maps : previousAt a u out xs.length) :
    Source out (Compact.accounts (span u) (reserve a.board)) xs := by
  have idx := Compact.Indexed.station r.present.base r.present.even
  have dense := packed idx
  have len : (Compact.accounts (span u) (reserve a.board)).cs.length=(reserve a.board).cs.length :=
    List.length_map _
  have s₅ : Small b 5 := c.space.down (by decide)
  constructor
  · intro j mj
    rw [frame.gr 5 s₅ _ _ (c.space.down (by decide)) (by omega),s.roster j mj]
  intro j mj i mi
  have ke : Flat.key (Compact.accounts (span u) (reserve a.board)) j=j := by
    unfold Flat.key
    rw [dense.1,List.getElem?_eq_getElem (by simpa using mj),List.getElem_range];rfl
  have mk := back r (show j<(reserve a.board).cs.length by omega)
  have k:=s.labels j (by omega)
  have pb:=priorAxis r (show i<span u+2*(reserve a.board).cs.length by rw [c.full];exact mi)
  have prev:=maps i mi
  have sv : Small b (previous a u i+1) :=
    (show atReg (fun _=>out .gram (WordRAM.idx b 5) (WordRAM.idx b (i+1)) (WordRAM.idx b 0))
      .labels (dir (previous a u i)) from prev).small
  refine ⟨_,_,(frame.gr 5 s₅ _ _ s₅ (by omega)).trans k,prev,?_⟩
  rw [dir,frame.gr 7 (c.space.down (by decide)) _ _ sv (.inl (by decide)),
    s.masks _ mk _ pb,mesh,ke,maskBack r (by rw [c.full];exact mi)]

theorem Keep.retain (k : Keep h out) (maps : previousAt a u h t) (sm : Small b 5) :
    previousAt a u out t :=
  fun i mi=>(k.gr 5 sm (by decide) (by decide) (by decide) _ _).trans (maps i mi)

def charge (n m t : Nat) := 8+22*n+173*m+fee m t+1
def reentry : Cmd := .both emit install

theorem connect (s : Incoming file.main (contactAt c).x.harvest (axes (after c)))
    (r : Config file.env (span u) (after c).book.cs.length (axes (after c)).length)
    (reach : Reach C sc u (after c)) (legal : u.Legal)
    (code : Native.fetch prog σ=.execute false reentry) :
    ∃ h,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=h}⟩)
      (charge (span u) (after c).book.cs.length (axes (after c)).length) ∧
      Flat.Index h (after c).book (axes (after c)) dir (PortBill.physical u.n+1) ∧
      previousAt (contactAt c).x.harvest u h (axes (after c)).length ∧
      h .digit=file.main .digit ∧
      (∀ j k,get h .gram 0 j k=get file.main .gram 0 j k) := by
  let a:=(contactAt c).x.harvest
  let z:=after c
  have ok:= (WordRelative.Source.cycle c).1.restart
  have len : z.book.cs.length=(reserve a.board).cs.length:=List.length_map _
  have reg : Config file.env (span u) (reserve a.board).cs.length (axes z).length := by
    rw [←len];exact r
  obtain ⟨g,ex,p,m⟩:=aliases ok s.toLegacy reg
  have input := arranged ok s reg p m
  obtain ⟨ready,_,_,_,_,act⟩:=reach.authorized
  have small:(axes z).length≤6*grand u:=(ready.state.bounded act).2
  have limit := (WordAudit.sizes legal).2.1
  obtain ⟨y,e,k,t⟩:=assemble r (renew c) input (fun i mi=>bound (renew c) ready mi)
    (N:=PortBill.physical u.n) (Nat.le_trans small (by omega))
  refine ⟨y,.one ?_,t,k.retain m (r.space.down (by decide)),?_,?_⟩
  · unfold Tick;rw [code]
    unfold charge
    rw [show (after c).book.cs.length=(reserve a.board).cs.length from len] at e ⊢
    exact .execute (.both ex e)
  · rw [k.other _ (by decide),p.other _ (by decide)]
  intro j i
  have z₁:=k.gr 0 small_zero (by decide) (by decide) (by decide) j i
  have z₂:=p.gr 0 small_zero j (idx b i).val (idx b i).isLt (.inl (by decide))
  rw [z₁]
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using z₂

#print axioms connect
end WordRAM.Native.Low32.Ingest
