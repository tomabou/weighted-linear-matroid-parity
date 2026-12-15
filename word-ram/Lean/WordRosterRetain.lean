import WordRosterStage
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

theorem laneMore (source : Source.Reach T sc u (Source.after c))
    (legal : u.Legal) (s : Incoming old (contactAt c).x.harvest (axes (Source.after c)))
    (p : Config ρ (span u) (Source.after c).book.cs.length (axes (Source.after c)).length) :
    ∃h fee,Exec old ρ Ingest.reentry h fee ∧
      fee+1=Ingest.charge (span u) (Source.after c).book.cs.length (axes (Source.after c)).length ∧
      Flat.Index h (Source.after c).book (axes (Source.after c)) Ingest.dir (PortBill.physical u.n+1) ∧
      Ingest.previousAt (contactAt c).x.harvest u h (axes (Source.after c)).length ∧
      h .digit=old .digit ∧
      (∀p,Small b p→(p=0∨6≤p)→∀j k,get h .gram p j k=get old .gram p j k) ∧ 
      (∀j k,Small b k→0<k→get h .gram 5 j k=get old .gram 5 j k) := by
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
  refine ⟨y,_,.both ex e,?_,t,k.retain m (reg.space.down (by decide)),?_,?_,?_⟩
  · unfold Ingest.charge
    rw [show (Source.after c).book.cs.length=(reserve a.board).cs.length from len]
  · rw [k.other _ (by decide),p.other _ (by decide)]
  case refine_4 =>
    intro j i si pos
    have sm:=reg.space.down (show 5≤66 by decide)
    exact (k.gr 5 sm (by decide) (by decide) (by decide) j i).trans (p.gr 5 sm j i si (.inr (.inr pos)))
  intro d sd m₀ j i
  have z₁:=k.gr d sd (by omega) (by omega) (by omega) j i
  have z₂:=p.gr d sd j (idx b i).val (idx b i).isLt (.inl (by omega))
  rw [z₁]
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using z₂


theorem Viewer.pass (v : Viewer old H u dir) (s : RenewWrite.Stable old h m) (q : Const ρ) :
    Viewer h H u dir := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,v.high,?_,v.room⟩
  · intro i mi;rw [s.plane _ (q.space.down (by decide)) (by decide),v.mark _ mi]
  · intro i mi;rw [s.plane _ (q.space.down (by decide)) (by decide),v.turn _ mi]
  · intro i mi;rw [s.plane _ (q.space.down (by decide)) (by decide),v.shift _ mi]
  · intro i mi;rw [s.plane _ (q.space.down (by decide)) (by decide),v.prev _ mi]
  · intro i mi;rw [s.plane _ (q.space.down (by decide)) (by decide),v.live _ mi]
  intro j mj i mi;rw [s.plane _ (q.space.down (by decide)) (by decide),v.mask _ mj _ mi]

structure Reserved (old h : Mem b) : Prop where
  pages : ∀p,Small b p→7≤p→∀j k,get h .gram p j k=get old .gram p j k
  cells : ∀j k,Small b k→0<k→get h .gram 5 j k=get old .gram 5 j k

theorem installMore (en : Enabled T sc u (contactAt c).x)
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
      h .digit=file.main .digit ∧ Viewer h (contactAt c).x.harvest u dir ∧ Reserved file.main h ∧ cost≤fee u (Source.after c).book.cs.length (axes (Source.after c)).length := by
  let a := (contactAt c).x.harvest
  let z := Source.after c
  have ok : Ready sc u z:=(Source.cycle c).2.2.2.2.1
  have restart := (Source.cycle c).1.restart
  have len : remaining a u=(axes z).length := lengths c
  obtain ⟨g,n,e,q,idx,prev,dg,ret,cells⟩:=laneMore source en.legal s p
  have saved :=ret 6 (p.space.down (by decide)) (.inr (by decide))
  have v : Viewer g a u dir := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,fun _ mj _ mi=>read_mask idx mj mi,?_⟩
    · intro i mi;rw [saved,ctrl.mark _ mi]
    · intro i mi;rw [saved,ctrl.turn _ mi]
    · intro l ml;rw [saved,ctrl.shift _ ml]
    · rw [len];exact prev
    · intro i mi;rw [ret 10 (p.space.down (by decide)) (.inr (by decide)),dir0 _ mi]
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
    stable.main.trans dg,v.pass stable p.toConst,⟨?_,?_⟩,?_⟩
  · unfold Tick;rw [inst];exact .execute (.both e e')
  · intro i mi
    have lt : i<remaining a u := by rw [len];exact bound (renew c) ok mi
    exact ⟨idx.dim i mi,⟨_,got (i+1) lt,(digits en restart input lt).1⟩⟩
  · intro d sd large i j
    exact (stable.plane d sd (by omega) i j).trans (ret d sd (.inr (by omega)) _ _)
  · intro i j sj pos
    exact (stable.plane 5 (p.space.down (by decide)) (by decide) i j).trans (cells i j sj pos)
  rw [len] at le
  unfold fee;dsimp only [z] at le;rw [show 189+7=196 from rfl] at le;omega

#print axioms installMore
end Carry
end Salary
end WordRAM.Native.Low32


