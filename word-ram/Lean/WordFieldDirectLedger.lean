import WordBiasAtom
import WordBiasKeep
import WordFieldDirectBill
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



namespace Bias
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

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

def Seen (H:File b) (sc:Scalars P) (u:Input F P) (V:Store) (M:Nat→Int)
    (dec:Coord→Option Nat) (m i d:Nat) (X:ParityPrice.Lex P) :=
  ∃j:Nat,get H.main .gram 13 (i+1) d=j ∧ Label sc (Ground u) V M dec m j X

theorem Seen.move (z:Seen H sc u V M dec m i d X) (up:m≤n)
    (ext:∀l<m,V' l=V l ∧ M' l=M l)
    (frame:get D.main .gram 13 (i+1) d=get H.main .gram 13 (i+1) d):
    Seen D sc u V' M' dec n i d X:=by
  obtain ⟨j,e,p⟩:=z
  obtain ⟨v,w⟩:=ext j p.live
  exact ⟨j,frame.trans e,⟨⟨Nat.lt_of_lt_of_le p.live up,by rw [w];exact p.main,
    by rw [v];exact p.aux⟩,p.pos⟩⟩

/-- Exact physical sender pair and tip directories, except pending senders.
No raw p address is required for an unmarked non-tip. -/
structure Ledger (H:File b) (sc:Scalars P) (u:Input F P) (a:Sheet F P)
    (V:Store) (M:Nat→Int) (dec:Coord→Option Nat) (m:Nat) (todo:List Nat):Prop where
  send:∀i,role a i=.plus→i∉todo→
    Seen H sc u V M dec m i 1 (Raw.offset a i) ∧
    Seen H sc u V M dec m i 2 (half sc (Raw.offset a i))
  price:∀k∈a.book.cs,Seen H sc u V M dec m (tip a.book k) 0 (a.book.p (tip a.book k))

theorem Ledger.frame (z:Ledger H sc u a V M dec m todo) (ok:Ready sc u a) (up:m≤n)
    (ext:∀l<m,V' l=V l ∧ M' l=M l)
    (frame:∀i∈axes a,∀d,d≤2→get D.main .gram 13 (i+1) d=get H.main .gram 13 (i+1) d):
    Ledger D sc u a V' M' dec n todo:=by
  constructor
  · intro i pos no
    have f:=frame i (List.mem_filter.mp ((Raw.membership ok).mpr pos)).1
    exact ⟨(z.send i pos no).1.move up ext (f 1 (by decide)),(z.send i pos no).2.move up ext (f 2 (by decide))⟩
  exact fun k mk=>(z.price k mk).move up ext (frame _ (tipIdle ok mk).1 0 (by decide))

theorem Ledger.debit (z:Ledger H sc u a V M dec m []) (tr:Debit ok G post' E bill)
    (p:Stamp.Patch a.book post'.book loss gate) (up:m≤n)
    (ext:∀l<m,V' l=V l ∧ M' l=M l)
    (frame:∀i∈axes a,∀d,d≤2→get D.main .gram 13 (i+1) d=get H.main .gram 13 (i+1) d)
    (born:gate.isSome=true→
       let k:=Desk.spare (Stamp.rest a.book.cs loss)
       Seen D sc u V' M' dec n (tip post'.book k) 0 (post'.book.p (tip post'.book k))) :
    Ledger D sc u post' V' M' dec n (Raw.birth a post'):=by
  have q:=z.frame ok up ext frame
  constructor
  · intro i pos no
    have old:i∈Raw.plus a:=by
      by_contra ne
      exact no (List.mem_filter.mpr ⟨(Raw.membership tr.after).mpr pos,decide_eq_true ne⟩)
    rw [Raw.stableKey tr old]
    exact q.send i ((Raw.membership ok).mp old) (by simp)
  intro k mk
  by_cases kept:k∈Stamp.rest a.book.cs loss
  · obtain ⟨old,_,eq,v⟩:=retainedTip tr p kept
    rw [v,eq]
    exact q.price k old
  rw [p.order,Stamp.next] at mk
  split at mk
  next ready=>
    have e:=(List.mem_cons.mp mk).resolve_right kept
    subst k;exact born ready
  contradiction

theorem Ledger.withBirth (z:Ledger H sc u a V M dec m []) (tr:Debit ok G post' E bill)
    (p:Stamp.Patch a.book post'.book loss gate)
    (e:k=Desk.spare (Stamp.rest a.book.cs loss)) (fresh:tip post'.book k∉axes a)
    (sm:Small b 66) (width:∀i∈axes a,Small b (i+1))
    (f:TipFrame H D (tip post'.book k) m)
    (ext:∀l<m,V' l=V l ∧ M' l=M l)
    (new:Label sc (Ground u) V' M' dec (m+1) m (post'.book.p (tip post'.book k))) :
    Ledger D sc u post' V' M' dec (m+1) (Raw.birth a post'):=by
  apply z.debit tr p (Nat.le_succ _) ext
  · intro i mi d hd
    have ne:i≠tip post'.book k:=by rintro rfl;contradiction
    exact f.other 13 (sm.down (by decide)) _ (width i mi) d (sm.down (by omega)) (by omega)
  intro _
  subst k
  exact ⟨_,f.row,new⟩

theorem Ledger.drop (z:Ledger H sc u a V M dec m (i::todo))
    (ok:Ready sc u a) (sm:Small b 66) (width:∀i∈axes a,Small b (i+1))
    (f:Patched H D i m)
    (ext:∀l<m,V' l=V l ∧ M' l=M l)
    (full:Label sc (Ground u) V' M' dec (m+2) m (Raw.offset a i))
    (split:Label sc (Ground u) V' M' dec (m+2) (m+1) (half sc (Raw.offset a i))) :
    Ledger D sc u a V' M' dec (m+2) todo:=by
  have up:m≤m+2:=by omega
  constructor
  · intro j pos no
    by_cases e:j=i
    · subst j;exact ⟨⟨_,f.first,full⟩,⟨_,f.second,split⟩⟩
    have old:=z.send j pos (by simp [e,no])
    have q:=f.other 13 (sm.down (by decide)) _ (width j (List.mem_filter.mp ((Raw.membership ok).mpr pos)).1)
    exact ⟨old.1.move up ext (q 1 (sm.down (by decide)) (by omega)),
      old.2.move up ext (q 2 (sm.down (by decide)) (by omega))⟩
  intro k mk
  exact (z.price k mk).move up ext
    (f.other 13 (sm.down (by decide)) _ (width _ (tipIdle ok mk).1) 0 small_zero (by omega))

#print axioms Ledger.withBirth
#print axioms Ledger.drop
end Account
end Bias
end WordRAM.Native
