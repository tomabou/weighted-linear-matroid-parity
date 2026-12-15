import WordGaugeConnect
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

variable {a : Harvest F P} {routes : Nat→List Nat}
  {c : Cursor sc u} {C : TensorBlocks.Table} {f₀ : Nat}
  {codec : Ordinary.Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
  {file : File b} {prog : List Code}

theorem retain13 (s : Incoming file.main (contactAt c).x.harvest (axes (after c)))
    (r : Config file.env (span u) (after c).book.cs.length (axes (after c)).length)
    (reach : Reach C sc u (after c)) (legal : u.Legal)
    (code : Native.fetch prog σ=.execute false reentry) :
    ∃ h,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=h}⟩)
      (charge (span u) (after c).book.cs.length (axes (after c)).length) ∧
      Flat.Index h (after c).book (axes (after c)) dir (PortBill.physical u.n+1) ∧
      previousAt (contactAt c).x.harvest u h (axes (after c)).length ∧
      h .digit=file.main .digit ∧
      (∀ p, Small b p → (p=0 ∨ 6≤p) → ∀ j k,get h .gram p j k=get file.main .gram p j k) := by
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
  intro d sd m₀ j i
  have z₁:=k.gr d sd (by omega) (by omega) (by omega) j i
  have z₂:=p.gr d sd j (idx b i).val (idx b i).isLt (.inl (by omega))
  rw [z₁]
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using z₂

#print axioms retain13
end WordRAM.Native.Low32.Ingest

