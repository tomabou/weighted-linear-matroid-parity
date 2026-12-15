import WordGaugePhoto
import WordFieldRosterIssue
import WordFieldReturnStale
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

namespace Relay
open Salary.Roster.Journal (Shield Placed Settings moduleCode issue)
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

open Ordinary
open WordOrbit.Address (axes)
variable {loss : Option Nat} {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}

open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open WordRelative.Source WordOrbit.Stamp.Color
open Tint.Return.Inactive (preserve)
variable {rd:Ready sc u x} {bill:Bill} {D E:PortLedger.Record}

theorem detachAt (a:Ready sc u x) (cn:Const file.env) (sk:atReg file.env .ti k)
    (idx:Index file.main N x.book) (pr:Present file.main N (axes x)) (m:k∈x.book.cs)
    (li:∀j∈x.book.cs,Small b j) (sn:Small b N)
    (his:History file.main x.book N) (op:Native.fetch prog σ=.execute false (Chrono.set 0)) :
    ∃out, Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩) 75 ∧
      History out x.book N ∧ Index out N x.book ∧ Frame file.main out 8 3 ∧
      Present out N (domain u x.book (WordOrbit.Stamp.rest x.book.cs (some k))) := by
  obtain ⟨out,e,f,z⟩:=Chrono.release a cn sk idx pr m sn
  have read (i:Nat) (mi:i<N):=f.gr 2 (cn.space.down (by decide)) i (sn.down (by omega)) (.inl (by decide))
  refine ⟨out,.one ?_,⟨fun _ mi=>(read _ mi _).trans (his.left _ mi),
    fun _ mi=>(read _ mi _).trans (his.right _ mi),his.bound⟩,idx.keep f li (cn.space.down (by decide)) (by decide),f,z⟩
  unfold Tick;rw [op];exact .execute e

theorem snapAll (a : Ready sc u y) (p : Patch w y.book loss (some g))
    (s : Double.Boot ρ N (slot w loss) g) (m : tracks h 0 N (block g)) (v : Live h N g.desk.s)
    (prior : Index h N w) (labels : ∀j∈w.cs,Small b j)
    (xs : Present h N (domain u w (WordOrbit.Stamp.rest w.cs loss))) :
    ∃z,Exec h ρ capture z (649*N+235) ∧ Index z N y.book ∧ Present z N (axes y) ∧
      Live z N g.desk.s ∧
      (∀i<N,i≠slot w loss→∀p,get z .gram 2 i p=get h .gram 2 i p) ∧
      (∀p,Small b p→p≠2→p≠7→p≠8→∀j l,get z .gram p j l=get h .gram p j l) ∧
      ∀a,a≠.gram→z a=h a := by
  have ss : Small b 8:=s.space.down (by decide)
  obtain ⟨r,z,run,f,t,edges,lv⟩:=close s m v
  have base:=((prior.keep f labels ss (by decide)).keep t labels ss (by decide))
  obtain ⟨q,e,fr,idx⟩:=Double.renew base p s edges
  have keep:=fr.gr 8 ss 3 (ss.down (by decide)) (by decide) (.inl (by decide))
  have alive : Present q N (domain u w (WordOrbit.Stamp.rest w.cs loss)):=by
    intro i l
    rw [keep,t.gr _ ss _ (ss.down (by decide)) (.inr (by decide)),
      f.gr _ ss _ (ss.down (by decide)) (.inr (by decide)),xs i l]
  obtain ⟨o,done,delta,new⟩:=attach a s.toConst p s.cut idx alive s.wide.small
  have labels' : ∀j∈y.book.cs,Small b j:=by
    intro j mj;rw [p.order] at mj
    have l : j=slot w loss ∨ j∈WordOrbit.Stamp.rest w.cs loss:=List.mem_cons.mp mj
    rcases l with rfl|old
    · exact s.cut.small
    exact labels _ (WordOrbit.Stamp.sub _ _ old)
  have live : Live q N g.desk.s:=by
    have eq:=fr.gr 8 ss 4 (ss.down (by decide)) (by decide) (.inl (by decide))
    refine ⟨fun k sk=>by rw [eq];exact lv.toTable k sk,?_,lv.room⟩
    intro i mi;unfold parent key;rw [eq];exact lv.valid i mi
  rw [Double.charge] at e
  have eq : 649*N+235=21+29+(649*N+107+78):=by omega
  rw [eq]
  refine ⟨o,.both run (.both e done),idx.keep delta labels' ss (by decide),new,
    maintained live ss delta (by decide),?_,?_,?_⟩
  · intro i hi ne p
    have sm:=s.space.down (show 2≤66 by decide)
    have si:=s.room.down (show i≤N+1 by omega)
    rw [delta.gr _ sm _ si (.inl (by decide)),fr.gr _ sm _ si (.inl (by decide)) (.inr ne),
      t.gr _ sm _ si (.inl (by decide)),f.gr _ sm _ si (.inl (by decide))]
  · intro p sp two seven eight j l
    have v (i:Nat) (si:Small b i): get o .gram p i l=get h .gram p i l:=by
      rw [delta.gr _ sp _ si (.inl eight),fr.gr _ sp _ si (.inl eight) (.inl ⟨seven,two⟩),
        t.gr _ sp _ si (.inl eight),f.gr _ sp _ si (.inl eight)]
    have t₀:=v _ (WordRAM.idx b j).isLt
    have z:WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j:=Fin.ext (idx_eq (WordRAM.idx b j).isLt)
    unfold get at t₀;rw [z] at t₀;exact t₀
  intro b eb
  rw [delta.other _ eb,fr.other _ eb,t.other _ eb,f.other _ eb]

theorem issuedAll (debit:Debit rd D y E bill) (his:History file.main x.book N) (lim:∀i∈axes y,i<N) (p : Patch x.book y.book loss (some g))
    (s : Double.Boot file.env N (slot x.book loss) g) (m : tracks file.main 0 N (block g))
    (v : Live file.main N g.desk.s)
    (prior : Index file.main N x.book) (labels : ∀j∈x.book.cs,Small b j)
    (xs : Present file.main N (domain u x.book (WordOrbit.Stamp.rest x.book.cs loss)))
    (atCmd : Native.fetch prog σ=.execute false capture) :
    ∃out,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩) (649*N+236) ∧
      Index out N y.book ∧ Present out N (axes y) ∧ Live out N g.desk.s ∧
      History out y.book N ∧ ∀a,a≠.gram→ out a=file.main a := by
  obtain ⟨out,e,r,h,t,keep,_,f⟩:=snapAll debit.after p s m v prior labels xs
  refine ⟨out,.one ?_,r,h,t,preserve debit his lim r ?_,f⟩
  · unfold Tick;rw [atCmd];exact .execute e
  intro i hi no
  apply keep _ hi
  intro em;subst i;exact no p.new


#print axioms detachAt
#print axioms issuedAll
end Relay
end WordRAM.Native.Low32.Chrono
