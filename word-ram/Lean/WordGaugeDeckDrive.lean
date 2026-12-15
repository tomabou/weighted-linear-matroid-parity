import WordGaugeDeckTags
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


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)

open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}

open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain Delta)
open WordBootAuxCPU (jumpAt)
open WordRAM.FieldCPU.DonorScan.Deck (test)
variable {halt:Nat}

structure Supply (h:Mem b) (c:Cursor sc u) :Prop where
  field:∀j<totalC c,get h .gram 2 j 0=dir ((after c).book.link j).1
  map:mapped h c (totalT c)
  inv:inverse h c (totalT c) (physical u.n)
  tags:Tagged h c (totalC c)

theorem stocked (idx:Flat.Index h (after c).book (Flat.axes (after c)) dir (physical u.n+1))
    (a:mapped h c (totalT c)) (b:inverse h c (totalT c) (physical u.n))
    (t:Tagged h c (totalC c)):Supply h c:=by
  refine ⟨?_,a,b,t⟩
  intro j hj
  have m:j<(after c).book.cs.length:=by
    rw [show (after c).book.cs.length=totalC c from List.length_map _];exact hj
  have v:=idx.lhs _ m
  rw [Flat.key_dense c m] at v
  exact v

theorem Supply.relay (u₀:Supply h c) (boot:Boot ρ c p M) (d:Delta h out j):Supply out c:=by
  have e (i:Nat)(l:i≤66)(ne:i≠20):=d.gr 8 (boot.space.down (by decide)) i (boot.space.down l)
      (.inl (by decide)) (.inr ne)
  have a:Small b (totalC c):=boot.reach.down (by omega)
  exact ⟨fun i mi=>(d.gr 2 (boot.space.down (by decide)) i (a.down (by omega))
      (.inl (by decide)) (.inl (by decide)) 0).trans (u₀.field i mi),
    fun i mi=>(e 27 (by decide) (by decide) _).trans (u₀.map i mi),
    fun i mi=>(e 28 (by decide) (by decide) _).trans (u₀.inv i mi),
    fun i mi=>(e 29 (by decide) (by decide) _).trans (u₀.tags i mi)⟩

theorem Supply.panel (v:Supply h c) (chain:Chain h (physical u.n) c xs (j+1)):
    Panel h c j:=
  ⟨chain.pending _ (by omega),v.field _ chain.limit,v.map,v.inv,chain.limit⟩

theorem Boot.next (s:Boot ρ c p M) {δ:Env b}
    (keep:∀i:Reg,i≠.inner→i≠.hit→i≠.outer→i≠.ti→i≠.tj→δ i=ρ i):
    Boot δ c p M:=by
  have k (i:Reg) (a:i≠.inner) (b:i≠.hit) (x:i≠.outer) (y:i≠.ti) (z:i≠.tj)
      {v:Int} (r:atReg ρ i v): atReg δ i v:=by unfold atReg;rw [keep _ a b x y z];exact r
  exact ⟨⟨⟨k _ (by decide) (by decide) (by decide) (by decide) (by decide) s.one,
      k _ (by decide) (by decide) (by decide) (by decide) (by decide) s.neg,s.space⟩,
    k _ (by decide) (by decide) (by decide) (by decide) (by decide) s.terms,
    k _ (by decide) (by decide) (by decide) (by decide) (by decide) s.base,s.low,s.fit⟩,
    k _ (by decide) (by decide) (by decide) (by decide) (by decide) s.start,
    k _ (by decide) (by decide) (by decide) (by decide) (by decide) s.mid,
    k _ (by decide) (by decide) (by decide) (by decide) (by decide) s.last,
    k _ (by decide) (by decide) (by decide) (by decide) (by decide) s.size,
    k _ (by decide) (by decide) (by decide) (by decide) (by decide) s.class_,
    s.begin,s.bounds,s.split,s.reach⟩

def headCmd (n halt:Nat):List Code:=[
  .branch (.reg .ti) .zero halt,
  .compute false .ti (.add (.reg .ti) (.reg .scale)),
  .compute false .hit (.load .gram (lit 8) (lit 29) (.reg .ti)),
  .branch (.reg .hit) .zero (n+75)]
def drive (n halt:Nat):List Code:=
  headCmd n halt++(armCmd (n+4)++[.ordinary (.jump (n+79))])
theorem drive_length (n halt:Nat):(drive n halt).length=75:=rfl

theorem depart (loc:Site prog b n (drive n halt)) (pos:atReg file.env .ti j):
    Tick codec I prog (atPC σ file n)
      (.step (atPC σ file (if j=0 then halt else n+1))) 6:=by
  have sz:Small b n:=loc.cap.down (by omega)
  have line:prog.getD n (.ordinary .abort)=.branch (.reg .ti) .zero halt:=
    loc.line 0 (by rw [drive_length];decide)
  have act:Tick codec I prog (atPC σ file n) (chosen (go σ n) file j 0 halt) 6:=by
    unfold Tick Native.fetch atPC
    change Do codec I (go σ n) file (prog.getD (idx b n).val _) _ _
    rw [idx_eq sz,line]
    exact .branch (var_read pos) zero_read
  have eq:chosen (go σ n) file j 0 halt=.step (atPC σ file (if j=0 then halt else n+1)):=by
    unfold chosen atPC Ordinary.next go
    rw [idx_eq sz]
    by_cases z:j=0 <;> simp [z]
  rw [eq] at act;exact act

def stepFile (file:File b) (c:Cursor sc u) (j:Nat):=
  save (save file .ti j) .hit (baseRow c j)
theorem advanceCut (loc:Site prog b n (drive n halt)) (s:Boot file.env c p M)
    (u₀:Supply file.main c) (off:atReg file.env .ti (j+1:Nat))
    (cur:Chain file.main (physical u.n) c xs (j+1))
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x):
    let z:=stepFile file c j
    Run codec I prog (atPC σ file n)
      (.step (atPC σ z (if baseRow c j=0 then n+75 else n+4))) 97 ∧
      Boot z.env c p M ∧ atReg z.env .ti j:=by
  intro z
  have sm:Small b j:=off.small.down (by omega)
  have room:Small b (n+75):=loc.cap
  have cap(i:Nat)(mi:i<75):Small b (n+i):=room.down (by omega)
  have step₁:=depart (codec:=codec) (I:=I) (σ:=σ) loc off
  rw [ite_eq_right (Nat.succ_ne_zero j)] at step₁
  have down:Eval file.main file.env (.add (.reg .ti) (.reg .scale)) j 3:=by
    have d:=Eval.add (h:=file.main) (var_read off) (var_read s.neg)
      (by rw [show ((j+1:Nat):Int)+ -1=j by omega];exact nat_fits sm)
    simpa using d
  have step₂:=compute (C:=codec) (I:=I) (σ:=σ) (dst:=.ti) (cap 1 (by decide))
    (loc.line 1 (by rw [drive_length];decide)) down (nat_fits sm)
  let v:=save file .ti j
  have a:Const v.env:=⟨s.one,s.neg,s.space⟩
  have pos:atReg v.env .ti j:=one_bound sm
  have f:=Eval.load (h:=v.main) (a:=.gram) (a.literal 8 (by decide)) (a.literal 29 (by decide)) (var_read pos)
  change Eval _ _ _ (get file.main .gram 8 29 j) _ at f
  rw [u₀.tags _ cur.limit] at f
  have t:=s.terms.small.down (Nat.le_of_lt (boundTag cur.limit legal re))
  have step₃:=compute (C:=codec) (I:=I) (σ:=σ) (H:=v) (dst:=.hit) (cap 2 (by decide))
    (loc.line 2 (by rw [drive_length];decide)) f (nat_fits t)
  have step₄:=test (C:=codec) (I:=I) (σ:=σ) (H:=z) (t:=n+75) (n:=baseRow c j)
    (cap 3 (by decide)) (loc.line 3 (by rw [drive_length];decide)) (one_bound t)
  refine ⟨.more step₁ (.more step₂ (.more step₃ (.one step₄))),s.next ?_,pos⟩
  intro i _ h _ y _
  simp only [z,stepFile,save,bind,ite_eq_right h,ite_eq_right y]

#print axioms advanceCut
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
