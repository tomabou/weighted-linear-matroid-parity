import WordAuditFacade
import WordGaugeChild
namespace WordAudit.Pairs
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

structure Realized (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k:Nat)
    (t:WordAudit.Tick F P):Prop where
  pre:Ready sc u x.pre
  sites:Doorway.Sites pre.state k
  unit:t.units=(qtile u x k).units
  children:t.children=x.book.cs.reverse.filter (asks x.book k)

theorem realize (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (key:t.key=some (k,δ)):Realized sc u x k t:=by
  rcases issue.origin with ⟨rfl,_⟩|⟨l,d,rfl,_,won,_,_⟩
  · contradiction
  cases Option.some.inj key
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    exact ⟨a.before closed,sites,rfl,rfl⟩
  | _=>contradiction

theorem Realized.small (r:Realized sc u x k t) (lo:d<grand u) (m:d∈(Q).units):
    (Q).base d=2*d ∧ (Q).port d=2*d+1:=
  Chrono.Trail.small (a₀:=r.pre) r.sites m lo

def free (M:Mem b) (name:Nat→Nat) (x:Sheet F P) (k d:Nat):Bool:=
  decide (get M .digit (name (entry x k)) d 0≠get M .digit (name (x.book.tip k)) d 0)
    && !Nest.shield x.book k x.book.cs (2*d)

theorem flat (r:Realized sc u x k t) (p:Anchor.Witness sc u x k M name) (lo:d<grand u):
    free M name x k d=true ↔ d∈(Q).units:=by
  have pre:=r.pre
  have dock:=Slice.docket pre.state.mounted.st pre.state.mounted.stock.cab
  have bits:=doorBits r.pre.state.toRoundInvariant r.sites.mem r.sites.pay
  have real:=r.sites.real (i:=2*d) (by omega)
  have nt:2*d≠x.book.tip k:=by
    intro eq
    exact Slice.noMark pre.state.mounted.st r.sites.mem real
      (Or.imp (fun z=>eq.trans z) (fun z=>eq.trans z) (Slice.innerTip (w:=x.book) (j:=k)))
  rw [free,Bool.and_eq_true,decide_eq_true_eq,←p.unit d lo (2*d) (.inl rfl),Bool.not_eq_true']
  erw [bits.plain]
  constructor
  · rintro ⟨⟨mem,_⟩,none⟩
    have active:=r.sites.lay.covered _ mem nt
    rcases r.sites.classify mem nt with ⟨_,id⟩|⟨j,c,bit,_⟩
    · rw [id,show 2*d/2=d by omega] at active
      exact active
    have on: x.book.sets j (2*d)=true:=by
      rcases Reopen.cabin_iff.mp bit with b|b
      · exact b
      exact False.elim (Slice.noMark pre.state.mounted.st c.key real
        (Or.imp (fun z=>b.trans z) (fun z=>b.trans z) (PortOwnerView.direction x.book j)))
    have hit:Nest.shield x.book k x.book.cs (2*d)=true:=
      (Nest.covered dock r.sites.mem (List.Subset.refl _)).mpr ⟨_,c.key,c.ne,c.below,on⟩
    rw [none] at hit
    contradiction
  intro m
  obtain ⟨mem,_,id⟩:=r.sites.lay.anchor _ m
  have eq:= (r.small lo m).1
  change (Q).base d∈(Q).cells at mem
  change (Q).key ((Q).base d)=d at id
  rw [eq] at mem id
  refine ⟨⟨mem,by omega⟩,Bool.eq_false_iff.mpr ?_⟩
  intro hit
  obtain ⟨j,mj,ne,_,on⟩:=(Nest.covered dock r.sites.mem (List.Subset.refl _)).mp hit
  rcases r.sites.classify mem nt with ⟨plain,_⟩|⟨_,_,_,high⟩
  · have away:=plain.bare j (pre.state.mounted.st.escrow.unique.mem_erase_iff.mpr ⟨ne,mj⟩)
    rw [away] at on
    contradiction
  exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_right _ _)) (high ▸ (id.symm ▸ lo)))

#print axioms realize
#print axioms flat
end WordAudit.Pairs
