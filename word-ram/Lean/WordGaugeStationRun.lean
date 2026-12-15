import WordGaugeStation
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
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Station
open Reopen
open ParityDefect (single)
open ParityBud (ends)

variable {g₁ : ForestLine.Executable.Shelf F} {routes : Nat→List Nat} {origin : Lex P}


theorem site (p : Panel h N u g₁ w routes) (v : Vault sc u g₁ w)
    (a : Const ρ) (len : atReg ρ .terms N) (total : atReg ρ .tj (grand u))
    (si : atReg ρ .inner i) (mi : i∈g₁.axes) (on : headKey w i=some k) :
    Reads h ρ siteE (bit (decide (i=bud w k ∨ i∈routes k))) := by
  obtain ⟨key,sk,marked⟩:=keyRead p a si mi
  have mk:=(topAt v on).1
  have hb:=assigned v on
  rw [hb] at marked
  have sm : Small b (dir (bud w k)):=by
    have eq:=p.marked _ mi
    rw [hb] at eq
    change _=(dir (bud w k):Int) at eq
    have sf : Fits b (dir (bud w k)):=by rw [←eq];exact Subtype.property _
    exact sf
  have sj:=len.small.down (p.room _ mi)
  have axis:= (Reads.reg (h:=h) si).added (Reads.reg a.one) (by rw [←Int.natCast_succ];exact nat_fits sj)
  rw [←Int.natCast_succ] at axis
  have test:=Reads.equal a marked axis sm sj
  have e:decide (dir (bud w k)=i+1)=decide (i=bud w k):=by simp [dir,eq_comm]
  change Reads _ _ _ (bit (decide (dir (bud w k)=i+1))) at test
  rw [e] at test
  apply test.ite
  · intro hit
    have z:=_root_.of_decide_eq_true hit
    simp only [z,true_or,decide_true]
    exact .reg a.one
  intro miss
  have ne:=_root_.of_decide_eq_false miss
  simp only [or_iff_right ne]
  have key₁:=Reads.diff a key (.reg total) sk total.small
  rw [show Reopen.block u w i=grand u+k by rw [Reopen.block,on],Int.natCast_add,
    show (grand u:Int)+↑k-grand u=(k:Int) by omega] at key₁
  obtain ⟨_,r,d⟩:=key₁
  obtain ⟨_,s,m⟩:=axis
  rw [←p.route _ mk _ (p.room i mi)]
  refine .raw (.load (a.literal _ (by decide)) r s) ?_
  unfold rawE cutE axisE
  rw [load,show load (lit 15)=31 by decide];omega

def assignedTags (u : Input F P) (g : ForestLine.Executable.Shelf F) (w : Books P)
    (routes : Nat→List Nat) (i : Nat) :=
  if i∈g.axes then read (Reopen.desk u g w 0 routes).s i else ⟨false,false,false⟩

theorem readout (p : Panel h N u g₁ w routes) (v : Vault sc u g₁ w) (even : u.m%2=0)
    (a : Const ρ) (len : atReg ρ .terms N) (total : atReg ρ .tj (grand u))
    (si : atReg ρ .inner i) (lt : i<N) :
    Reads h ρ senderE (bit (assignedTags u g₁ w routes i).plus) ∧
    Reads h ρ idleE (bit (assignedTags u g₁ w routes i).idle) := by
  have act:=read8 (h:=h) a si (p:=3) (by decide)
  rw [p.active _ lt] at act
  by_cases mi:i∈g₁.axes
  · rw [ite_eq_left mi] at act
    unfold assignedTags
    rw [ite_eq_left mi]
    obtain ⟨_,_,marked⟩:=keyRead p a si mi
    change Reads _ _ _ (bit (decide (role u g₁ w routes i=.plus))) ∧
      Reads _ _ _ (bit (decide (role u g₁ w routes i=.idle)))
    cases eq:headKey w i with
    | none=>
      rw [(uncovered v even mi).mpr eq] at marked
      have bare₁:=bare p v even a len si mi eq
      refine ⟨act.no (by decide) (marked.yes ?_),act.no (by decide) (marked.yes ?_)⟩
      · simpa [role,eq,freeBound v even mi eq] using bare₁
      simpa [role,eq,freeBound v even mi eq] using bare₁.neg a
    | some k=>
      rw [assigned v eq] at marked
      have ne:((dir (bud w k)):Int)≠0:=by unfold dir;omega
      refine ⟨act.no (by decide) (marked.no ne ?_),act.no (by decide) (marked.no ne ?_)⟩
      · have e:role u g₁ w routes i≠.plus:=fun m=>by have:=Reopen.plus.mp m;grind
        simp only [decide_eq_false e];exact .zero
      have e : role u g₁ w routes i=.idle ↔ i=bud w k ∨ i∈routes k:=normalIdle eq
      simp only [e]
      exact site p v a len total si mi eq
  rw [ite_eq_right mi] at act
  simp only [assignedTags,ite_eq_right mi]
  exact ⟨act.yes .zero,act.yes .zero⟩

theorem supply (p : Panel h N u g₁ w routes) (v : Vault sc u g₁ w) (even : u.m%2=0)
    (a : Const ρ) (len : atReg ρ .terms N) (total : atReg ρ .tj (grand u))
    (cost : ∀k∈w.cs,Small b k) :
    Supplied form h ρ N (assignedTags u g₁ w routes) := by
  intro i mi y fr
  have c:Const (bind ρ .inner i):=⟨a.one,a.neg,a.space⟩
  have si:atReg (bind ρ .inner i) .inner i:=one_bound (len.small.down (by omega))
  have part (z : Mem b) (tz : UpTo h z (i+1)) :=
    readout (p.shift tz a.space cost) v even c len total si mi
  have f:=fr.incl (Nat.le_succ _)
  have t : UpTo h (First y i (assignedTags u g₁ w routes i)) (i+1):=f.put (by decide) (by decide) _
  have e : UpTo h (Second y i (assignedTags u g₁ w routes i)) (i+1):=t.put (by decide) (by decide) _
  have eq:(assignedTags u g₁ w routes i).plus=(assignedTags u g₁ w routes i).candidate:=by
    unfold assignedTags;split <;>rfl
  refine ⟨(part _ f).1,?_,(part _ e).2⟩
  rw [←eq]
  exact (part _ t).1

variable {c : Cursor sc u}
theorem afterPanel
    (live : Present h N (after c).line.desk.shelf.axes)
    (rows : tracks h 0 N (number (after c).line.desk))
    (marks : Marker.Stored h (after c).line)
    (sides : ∀i∈(after c).line.desk.shelf.axes,Decode.Data h (after c).line f i)
    (record : Chrono.Record.Data h N (after c))
    (room : ∀i∈(after c).line.desk.shelf.axes,i<N) :
    Panel h N u (after c).line.desk.shelf (after c).book (after c).routes := by
  refine ⟨live,?_,marks,?_,record,room⟩
  · intro i m
    rw [rows i (room _ m),number,ite_eq_left m]
    rfl
  intro i m
  rw [(sides i m).row]
  unfold Decode.side;split <;>rfl

theorem native (a : Const file.env) (len : atReg file.env .terms N)
    (total : atReg file.env .tj (grand u))
    (p : Panel file.main N u (after c).line.desk.shelf (after c).book (after c).routes)
    (keys : Marker.Keys file.main (after c).book.cs)
    (code : Native.fetch prog σ=.execute false form.op) :
    Yields codec I prog σ file N form (after c).line.desk := by
  have r:=(WordRelative.Source.cycle c).1.restart
  have v:Vault sc u (after c).line.desk.shelf (after c).book:=(Compact.ready r).force
  apply dispatch a len (supply p v r.present.even a len total (fun _ m=>keys.small m)) _ code
  intro i mi
  unfold assignedTags
  rw [ite_eq_left mi]
  rfl

#print axioms native

end Station

end Tint
end WordRAM.Native.Low32.Chrono
