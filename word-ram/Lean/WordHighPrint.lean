import WordHighCycleAll
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias.Pay
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}


open WordRelative.Signed (rawSource)
open Low32.Salary (amount cent formula)
variable {a₁:Sheet F P}



open Low32 (Const)
open Low32.Chrono (tracks)
open Low32.Chrono.Tint (number Reads load)
open Low32.Chrono.Relay (Live)
open Low32.Chrono.Tint.Photo (Archive shows)
open Low32.Ingest (bit dir)
open Account.Rise (see cursor seeRead prior readSame shown)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

open Low32.Chrono.Tint (iteE andE notE)
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Photo (Taken)
open Raw.Affine (boss)
open Account.Rise (waiting same)
variable {final:Bool} {old now:Sheet F P}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open Low32.Chrono.Tint.Station (access)
open Low32.Chrono.Double (read)

variable {V':Store} {M':Nat→Int} {J:File b} {l:Nat} {A:Nat→Nat}

namespace Cycle
open WordBootGate (captureAt)
open WordBootAuxCPU (jumpAt)
open Probe (index)
open Centers (Intact)
variable {op:Expr} {body:List Code} {pc dest header fee:Nat}


variable {Q:Inv b} {work:Nat→Bool} {L:Nat}


abbrev Target:=Store→(Nat→Int)→Nat→Nat→Nat→Prop
variable {start slot:Nat} {h₁:Mem b} {Y:Target} {V₀:Store} {M₀:Nat→Int}

structure Untouched (h g:Mem b) (work:Nat→Bool) (slot:Nat):Prop where
  keep:∀p,Small b p→∀j,Small b j→∀k,Small b k→
      (p=13→k=slot→∀i,j=i+1→work i=false)→get g .gram p j k=get h .gram p j k

theorem Untouched.plane (f:Untouched h₀ h₁ work slot) (p:Nat) (sp:Small b p) (ne:p≠13)
    (j k:Nat):get h₁ .gram p j k=get h₀ .gram p j k:=by
  have u:=f.keep p sp (idx b j).val (idx b j).isLt (idx b k).val (idx b k).isLt (fun a=>False.elim (ne a))
  unfold get at u
  rw [show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt),
    show idx b (idx b k).val=idx b k from Fin.ext (idx_eq (idx b k).isLt)] at u
  exact u

theorem Untouched.column (f:Untouched h₀ h₁ work slot) (sm:Small b 66)
    (k:Nat) (sk:k≤66) (ne:k≠slot) (j:Nat):get h₁ .gram 13 j k=get h₀ .gram 13 j k:=by
  have u:=f.keep 13 (sm.down (by decide)) (idx b j).val (idx b j).isLt k (sm.down sk)
    (fun _ e=>False.elim (ne e))
  unfold get at u
  rw [show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] at u
  exact u

structure Result (h₀:Mem b) (V₀:Store) (M₀:Nat→Int) (start slot:Nat) (work:Nat→Bool) (Y:Target)
    (i m:Nat) (V:Store) (M:Nat→Int) (h:Mem b):Prop where
  more:start≤m
  data:Intact V₀ M₀ start V M
  same:Untouched h₀ h work slot
  upto:∀j<i,work j=true→∃k:Nat,get h .gram 13 (j+1) slot=k ∧ Y V M m j k

theorem beginAt (h:Mem b) (V:Store) (M:Nat→Int) (start slot:Nat) (work:Nat→Bool) (Y:Target):
    Result h V M start slot work Y 0 start V M h:=
  ⟨Nat.le_refl _,fun _ _=>⟨rfl,rfl⟩,⟨fun _ _ _ _ _ _ _=>rfl⟩,fun _ h=>by omega⟩

structure Single (H D:File b) (i slot m:Nat):Prop where
  row:get D.main .gram 13 (i+1) slot=m
  other:∀p,Small b p→∀j,Small b j→∀k,Small b k→
    p≠13 ∨ j≠i+1 ∨ k≠slot→get D.main .gram p j k=get H.main .gram p j k

theorem Single.putAt (p:Published H i m) (lim:slot≤66) 
    (eq:D.main .gram=(put H.main .gram 13 (i+1) slot m) .gram):Single H D i slot m:=by
  have sz:=p.fixed.space
  have nn:=p.src.small
  constructor
  · unfold get
    rw [eq]
    simp [put,idx_eq (sz.down lim),idx_eq nn,idx_eq (sz.down (show 13≤66 by decide)),decode p.dst.fit]
  intro a sa j sj k sk ne
  unfold get
  rw [eq]
  simp [put,idx_eq sa,idx_eq sj,idx_eq sk]
  grind only

theorem print (lim:slot≤66)
    (stable:∀{V M m j k V' M'},Y V M m j k→Intact V M m V' M'→Y V' M' (m+1) j k)
    (guard:∀{H:File b} {i},i<N→Untouched h₀ H.main work slot→Const H.env→atReg H.env .old (i+1:Nat)→
      Reads H.main H.env op (bit (work i)))
    (call:∀{H:File b} {V M i m},i<N→start≤m→Intact V₀ M₀ start V M→Untouched h₀ H.main work slot→
      work i=true→m<L→Published H i m→TripleTable H V M m r w K→
      ∀front tail:List Code,Small b (front.length+body.length)→
      ∃D q V' M',Run C I (front++body++tail) (atPC σ H front.length)
        (.step (atPC σ D (front.length+body.length))) q ∧ q≤fee ∧
        TripleTable D V' M' (m+1) r w K ∧ Published D i (m+1) ∧
        Single H D i slot m ∧ Y V' M' (m+1) i m ∧ Intact V M m V' M'):
    Actor C I σ (Result h₀ V₀ M₀ start slot work Y) work op body N r w K L fee:=by
  refine ⟨fun hi s p=>guard hi s.same p.fixed p.src,?_,?_⟩
  · intro h V M i m lt r y
    refine ⟨r.more,r.data,r.same,?_⟩
    intro j hj v
    exact r.upto _ (by grind) v
  intro H V M i m lt r y fit p tb front tail room
  obtain ⟨D,q,V',M',t,d,e,g,f,z,u⟩:=call lt r.more r.data r.same y fit p tb front tail room
  refine ⟨D,q,V',M',t,d,e,g,⟨by have:=r.more;omega,r.data.trans r.more u,⟨?_⟩,?_⟩,u⟩
  · intro a sa j sj k sk ne
    rw [f.other _ sa _ sj _ sk (by grind)]
    exact r.same.keep _ sa _ sj _ sk ne
  intro j hj yes
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with sub|rfl
  · obtain ⟨v,here,val⟩:=r.upto _ sub yes
    have u₀:=p.fixed.space
    exact ⟨v,(f.other 13 (u₀.down (by decide)) _ (p.src.small.down (by omega)) _
       (u₀.down lim) (by omega)).trans here,stable val u⟩
  exact ⟨m,f.row,z⟩

theorem feeGrow {k:Nat} (le:m≤n):Dynamic.fee r w m k≤Dynamic.fee r w n k:=by
  unfold Native.Dynamic.fee insertCost layerCost offFee
  have := Nat.mul_le_mul_right ((1+1+1+entryFee k+1)+(1+1+1+entryFee k+1)+3) le
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _

#print axioms print
#print axioms feeGrow
end Cycle
end Bias.Pay
end WordRAM.Native
