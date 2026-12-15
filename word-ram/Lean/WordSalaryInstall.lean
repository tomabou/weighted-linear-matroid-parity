import WordSalaryRenew
import WordGaugeRetain
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)


namespace Carry
open WordOrbit.Packed (previous back priorAxis maskBack onReal)
open Signed (Tiny tipTag)
open ParityBud (ends)
open Reopen.Gauge.Heritage
open Reopen.Gauge.Word (pad delta lowCode)
variable {H : Harvest F P} {routes : Nat→List Nat}
    {l d : Nat} {c : Cursor sc u}

open Source (contactAt)
open Ingest (Incoming Config aliases arranged assemble)
open WordOrbit.Packed (renew bound)
open RenewWrite
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p : Nat}
    {out : Mem b}

theorem names (dense : WordOrbit.Packed.Dense (span u) x.book)
    (ok : Ready sc u x) (mi : i<(axes x).length) : i∈axes x := by
  apply Classical.byContradiction
  intro no
  have nd : (i::axes x).Nodup := List.nodup_cons.mpr
    ⟨no,ok.state.mounted.st.armed.ready.live.sparse.1⟩
  have sub : i::axes x ⊆List.range (axes x).length := by
    intro j mj
    apply List.mem_range.mpr
    rcases List.mem_cons.mp mj with e|m
    · exact e.symm ▸ mi
    exact bound dense ok m
  have fee:=ParityForecast.distinct_cost nd sub
  simp only [List.length_cons,List.length_range] at fee;omega

theorem lane (source : Source.Reach T sc u (Source.after c))
    (legal : u.Legal) (s : Incoming old (contactAt c).x.harvest (axes (Source.after c)))
    (p : Config ρ (span u) (Source.after c).book.cs.length (axes (Source.after c)).length) :
    ∃h fee,Exec old ρ Ingest.reentry h fee ∧
      fee+1=Ingest.charge (span u) (Source.after c).book.cs.length (axes (Source.after c)).length ∧
      Flat.Index h (Source.after c).book (axes (Source.after c)) Ingest.dir (PortBill.physical u.n+1) ∧
      Ingest.previousAt (contactAt c).x.harvest u h (axes (Source.after c)).length ∧
      h .digit=old .digit ∧
      (∀p,Small b p→(p=0∨p=6∨p=10)→∀j k,get h .gram p j k=get old .gram p j k) := by
  let a:=(contactAt c).x.harvest
  let z:=Source.after c
  have ok:= (WordRelative.Source.cycle c).1.restart
  have len : z.book.cs.length=(reserve a.board).cs.length:=List.length_map _
  have reg : Config ρ (span u) (reserve a.board).cs.length (axes z).length := by
    rw [←len];exact p
  obtain ⟨g,ex,p,m⟩:=aliases ok s.toLegacy reg
  have input := arranged ok s reg p m
  obtain ⟨ready,_,_,_,_,act⟩:=source.authorized
  have small:(axes z).length≤6*grand u:=(ready.state.bounded act).2
  have limit := (WordAudit.sizes legal).2.1
  have pp : Config ρ (span u) z.book.cs.length (axes z).length := by rw [len];exact reg
  obtain ⟨y,e,k,t⟩:=assemble pp (renew c) input (fun i mi=>bound (renew c) ready mi)
    (N:=PortBill.physical u.n) (Nat.le_trans small (by omega))
  refine ⟨y,_,.both ex e,?_,t,k.retain m (reg.space.down (by decide)),?_,?_⟩
  · unfold Ingest.charge
    rw [show (Source.after c).book.cs.length=(reserve a.board).cs.length from len]
  · rw [k.other _ (by decide),p.other _ (by decide)]
  intro d sd m₀ j i
  have z₁:=k.gr d sd (by omega) (by omega) (by omega) j i
  have z₂:=p.gr d sd j (idx b i).val (idx b i).isLt (.inl (by omega))
  rw [z₁]
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using z₂

theorem lengths (c : Cursor sc u) :
    remaining (contactAt c).x.harvest u=(axes (Source.after c)).length := by
  have ok :=(Source.cycle c).2.2.2.2.1
  have eq:=(RoundState.countAxes ok.state.mounted.st ok.state.even)
  have len : (Source.after c).book.cs.length=(reserve (contactAt c).x.harvest.board).cs.length:=
    List.length_map _
  change (axes (Source.after c)).length=2*(grand u+(Source.after c).book.cs.length) at eq
  unfold remaining
  rw [←totalColumns _ ok.state.even];omega

theorem read_mask
    (index : Flat.Index h (Source.after c).book (axes (Source.after c)) Ingest.dir (PortBill.physical u.n+1))
    (mj : j<(reserve (contactAt c).x.harvest.board).cs.length)
    (mi : i<remaining (contactAt c).x.harvest u) :
    get h .gram 4 j (i+1)=if mem (contactAt c).x.harvest u j i then 1 else 0 := by
  have ok : Ready sc u (Source.after c):=(Source.cycle c).2.2.2.2.1
  have jj : j<(Source.after c).book.cs.length := by
    change j<((reserve (contactAt c).x.harvest.board).cs.map _).length
    rw [List.length_map];exact mj
  have a:=names (renew c) ok (by rw [←lengths];exact mi)
  have eq:=index.mask j jj i a
  rw [Flat.key,(renew c).1,List.getElem?_eq_getElem (by simpa using jj),List.getElem_range] at eq
  exact eq

def refresh := Cmd.both Ingest.reentry (draw value)

def fee (u : Input F P) (m t : Nat) :=
  Ingest.charge (span u) m t+4+(7+196*(grand u+1))*(t+1)

theorem install (en : Enabled T sc u (contactAt c).x)
    (source : Source.Reach T sc u (Source.after c))
    (s : Incoming file.main (contactAt c).x.harvest (axes (Source.after c)))
    (p : Config file.env (span u) (Source.after c).book.cs.length (axes (Source.after c)).length)
    (hdr : Header file.env (grand u) (axes (Source.after c)).length)
    (ctrl : Controls file.main (contactAt c).x.harvest u)
    (dir0 : Cash.Dir file.main (axes (contactAt c).x) dir)
    (high : ∀i∈axes (contactAt c).x,(axes (Source.after c)).length<dir i)
    (raw : InputAt sc (grand u) (contactAt c).x file.main dir r 0)
    (inst : fetch prog σ=.execute false refresh) :
    ∃h cost,Run C I prog ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩) cost ∧
      Flat.Index h (Source.after c).book (axes (Source.after c)) Ingest.dir (PortBill.physical u.n+1) ∧
      InputAt sc (grand u) (Source.after c) h Ingest.dir (PortBill.physical u.n+1) 0 ∧
      h .digit=file.main .digit ∧ cost≤fee u (Source.after c).book.cs.length (axes (Source.after c)).length := by
  let a := (contactAt c).x.harvest
  let z := Source.after c
  have ok : Ready sc u z:=(Source.cycle c).2.2.2.2.1
  have restart := (Source.cycle c).1.restart
  have len : remaining a u=(axes z).length := lengths c
  obtain ⟨g,n,e,q,idx,prev,dg,ret⟩:=lane source en.legal s p
  have saved :=ret 6 (p.space.down (by decide)) (.inr (.inl rfl))
  have v : Viewer g a u dir := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,fun _ mj _ mi=>read_mask idx mj mi,?_⟩
    · intro i mi;rw [saved,ctrl.mark _ mi]
    · intro i mi;rw [saved,ctrl.turn _ mi]
    · intro l ml;rw [saved,ctrl.shift _ ml]
    · rw [len];exact prev
    · intro i mi;rw [ret 10 (p.space.down (by decide)) (.inr (.inr rfl)),dir0 _ mi]
    · rw [len];exact high
    rw [totalColumns _ en.even]
    exact p.room.down (by have := p.full;omega)
  have carry (i : Nat) (X : Lex P) (w : Has sc file.main (grand u) i X) :
      Has sc g (grand u) i X := by
    obtain ⟨f,z,sh⟩:=w.present
    exact ⟨f,⟨z.addr,fun k mk=>(ret 0 small_zero (.inl rfl) i k).trans (z.read _ mk),z.bound⟩,sh⟩
  have input : InputAt sc (grand u) (contactAt c).x g dir r 0 :=
    ⟨fun i mi=>⟨(raw.base i mi).1,carry _ _ (raw.base i mi).2⟩,
      raw.zero.1,carry _ _ raw.zero.2⟩
  have header : Header file.env (grand u) (remaining a u) := by rw [len];exact hdr
  obtain ⟨out,m,e',stable,got,le⟩:=(exactAt en restart input v).execute header
  have ext : Flat.Freeze.Saved g out:=fun i sm ne j k=>(stable.plane _ sm ne j k).symm
  refine ⟨out,n+m+1,.one ?_,ext.data p.space idx,
    ⟨?_,Nat.zero_lt_succ _,⟨_,got 0 (Nat.zero_le _),Word.Shadow.zero _ _⟩⟩,
    stable.main.trans dg,?_⟩
  · unfold Tick;rw [inst];exact .execute (.both e e')
  · intro i mi
    have lt : i<remaining a u := by rw [len];exact bound (renew c) ok mi
    exact ⟨idx.dim i mi,⟨_,got (i+1) lt,(digits en restart input lt).1⟩⟩
  rw [len] at le
  unfold fee;dsimp only [z] at le;rw [show 189+7=196 from rfl] at le;omega

#print axioms install
end Carry
end Salary
end WordRAM.Native.Low32

