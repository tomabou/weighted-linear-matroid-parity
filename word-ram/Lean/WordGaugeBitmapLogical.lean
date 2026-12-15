import WordGaugeDeckIssue
import WordGaugeBitmapEmit
import WordCPUUnique
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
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
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count

namespace Logical
def check (col:Bool) (e:Expr):=andE (Tint.eq e (.reg .inner))
  (Tint.eq (readSide 14 e) (lit col.toNat))
def real (col:Bool):=andE (.load .gram (lit 11) (.reg .outer) .zero) (check col (.reg .outer))
def dummy (col:Bool):=iteE baseE (either (check col (sourceE false)) (check col (sourceE true))) .zero

theorem checkAt (p:Plan ρ c) (s:Panels h c name) (active:i∈(src c).front.desk.shelf.axes)
    (a:Reads h ρ e i) (pos:atReg ρ .inner l) (col:Bool):
    Reads h ρ (check col e) (bit (matchAt c id col l i)):=by
  have y:=s.decoder i active
  have g:=readAt p a 14 (.inr rfl)
  rw [y.row] at g
  have sy:Small b i:=by
    obtain ⟨_,ev,_⟩:=a
    exact ev.fits
  have cy:Small b (Decode.side (src c).front i):=by
    have fit:Fits b (get h .gram 8 14 i):=(h _ _ _ _).property
    rw [y.row] at fit;exact fit
  have t:Reads h ρ (lit col.toNat) col.toNat:=by
    cases col <;>exact .raw (p.literal _ (by decide)) (by decide)
  exact (Reads.equal p.toConst a (.reg pos) sy pos.small).conj
    (Reads.equal p.toConst g t cy (p.space.down (by cases col <;>decide)))

theorem checkReal (p:Plan ρ c) (s:Panels h c name) (pos:atReg ρ .inner l) (col:Bool)
    (idx:atReg ρ .outer i) (mi:i<span u):
    Reads h ρ (real col) (bit (left c id col l i)):=by
  have ok:=(WordRelative.Source.cycle c).1.restart
  have active:i∈(src c).front.desk.shelf.axes:=
    (Compact.Indexed.station ok.contact.phase.base ok.contact.phase.even).all.subset
      (List.mem_append_left _ (List.mem_range.mpr mi))
  have g:=Eval.load (a:=.gram) (p.literal (h:=h) (11:Nat) (by decide)) (var_read idx) zero_read
  rw [s.turn i mi] at g
  exact Reads.conj (.raw g (by decide)) (checkAt p s active (.reg idx) pos col)

theorem checkDummy (p:Plan ρ c) (s:Panels h c name) (pos:atReg ρ .inner l) (col:Bool)
    (idx:atReg ρ .outer j) (mj:j<totalC c):
    Reads h ρ (dummy col) (bit (right c id col l j)):=by
  have ok:=(WordRelative.Source.cycle c).1.restart
  have single (z:Bool):Reads h ρ (check col (sourceE z)) (bit (used c id col l j z)):=by
    have m:side c j z<totalT c:=by
      have e:span u+2*totalC c=totalT c:=rfl
      have t:z.toNat≤1:=by cases z <;>decide
      unfold side;omega
    have v:prior c (side c j z)∈(src c).front.desk.shelf.axes:=WordOrbit.Packed.priorAxis ok m
    apply checkAt p s v _ pos
    obtain ⟨_,g,f⟩:=p.place (h:=h) idx mj z
    have d:=Eval.load (a:=.gram) (p.literal 5 (by decide)) g zero_read
    rw [dir,s.old.copy _ m] at d
    have rd:Reads h ρ (.load .gram (lit 5) (startE z) .zero) (dir (prior c (side c j z))):=
      .raw d (by change 11+_+1+1≤11+load (startE z)+1+1;omega)
    have h0:Fits b (get h .gram 5 (side c j z+1) 0):=(h _ _ _ _).property
    rw [s.old.copy _ m] at h0
    have q:=rd.added (.reg p.neg) (by unfold dir;unfold Fits dir at h0;unfold Fits;omega)
    rw [show (dir (prior c (side c j z)):Int)+ -1=↑(prior c (side c j z)) by unfold dir;omega] at q
    exact q
  have e:Reads h ρ (either (check col (sourceE false)) (check col (sourceE true)))
      (bit (used c id col l j false || used c id col l j true)):=by
    apply (single false).ite
    · intro n;rw [n,Bool.true_or];exact .reg p.one
    intro n;rw [n,Bool.false_or];exact single true
  have key:=Ingest.addrAt (h:=h) p.toConst _ idx (p.cuts.small.down mj) 5 (by decide)
  rw [s.old.key _ mj] at key
  have q:=Eval.load (a:=.gram) (p.literal 15 (by decide)) key zero_read
  rw [s.old.anchors _ mj] at q
  have v:Reads h ρ baseE (baseRow c j):=.raw q (by decide)
  by_cases n:baseRow c j=0
  · rw [n,Int.natCast_zero] at v
    simp only [right,n,ne_eq,not_true_eq_false,decide_false,Bool.false_and]
    exact v.yes .zero
  rw [right,decide_eq_true n,Bool.true_and];exact v.no (by omega) e

def choose (col:Bool):=either (search realE (real col)) (search (.reg .tj) (dummy col))
theorem getChoice (p:Plan ρ c) (s:Panels h c name) (pos:atReg ρ .inner l) (col:Bool):
    ∃k,Eval h ρ (choose col) (bitAt c id col l) k ∧
      k+13*bitAt c id col l≤tariff c ∧ Small b (bitAt c id col l):=by
  have et:span u+2*totalC c=totalT c:=rfl
  have lo:load (real col)+5≤1025:=by cases col <;>decide
  have hi:load (dummy col)+5≤2050:=by cases col <;>decide
  obtain ⟨a,k,act,fl,ar⟩:=scan (f:=left c id col l) p pos
    (p.size.small.down (show span u≤totalT c by omega)) p.real
    (fun a v _ m t=>checkReal a s v col t m)
  obtain ⟨b₀,n,sub,fh,dr⟩:=scan (f:=right c id col l) p pos p.cuts.small (var_read p.cuts)
    (fun a v _ m t=>checkDummy a s v col t m)
  have eq:l∈(axes (src c) col).map id ↔ a=true ∨ b₀=true:=(answer c id col l).trans
    (or_congr ar.symm dr.symm)
  have:=Nat.mul_le_mul_right (span u) lo
  have:=Nat.mul_le_mul_right (totalC c) hi
  unfold tariff bitAt
  by_cases on:a=true
  · rw [ite_eq_left (eq.mpr (.inl on)),Int.natCast_one]
    rw [bit,ite_eq_left on] at act
    exact ⟨_,.no act (by decide) (var_read p.one),by omega,p.space.down (by decide)⟩
  rw [bit,ite_eq_right on] at act
  by_cases d:b₀=true
  · rw [ite_eq_left (eq.mpr (.inr d)),Int.natCast_one]
    rw [bit,ite_eq_left d] at sub
    exact ⟨_,.yes act sub,by omega,p.space.down (by decide)⟩
  rw [ite_eq_right (mt eq.mp (not_or_intro on d)),Int.natCast_zero]
  rw [bit,ite_eq_right d] at sub
  exact ⟨_,.yes act sub,by omega,small_zero⟩

theorem source (p:Plan file.env c) (s:Panels file.main c name) (col:Bool):
    WordRAM.FieldCPU.DonorScan.Deck.Bits.Source (save file .hit 0) (choose col)
      (physical u.n) (tariff c) (bitAt c id col):=by
  refine ⟨p.neg,?_⟩
  intro i mi
  have a:Plan (bind (save file .hit 0).env .inner i) c:=
    ⟨⟨p.one,p.neg,p.space⟩,p.size,p.cuts,p.wide⟩
  exact getChoice a s (one_bound (p.wide.down (by omega))) col
def emit (n:Nat):List Code:=loader (choose false) n ++ loader (choose true) (n+14)
theorem writeBoth (plan:Plan file.env c) (s:Panels file.main c name)
    (loc:Site prog b n (emit n))
    (base:read σ 27=M) (zero:read σ 29=0) (ptr:read σ 30=p) (count:read σ 36=physical u.n)
    (low:37≤p) (fit:Small b (p+2*physical u.n)):
    ∃τ Y q, Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+28))) q ∧
      Printed τ c id p ∧ Pad σ τ p (2*physical u.n) ∧ Stable file Y ∧ q≤emitFee c:=by
  obtain ⟨g,A,j,one,r,cells,f,u₀,k₀⟩:=transfer (C:=codec) (I:=I) (H:=file) loc.left 
    (source plan s false) base zero ptr count low (fit.down (by omega))
  have next:Plan A.env c:=by
    refine ⟨⟨?_,?_,plan.space⟩,?_,?_,plan.wide⟩
    · unfold atReg;rw [←u₀.2.2 .labels (by decide) (by decide)];exact plan.one
    · unfold atReg;rw [←u₀.2.2 .scale (by decide) (by decide)];exact plan.neg
    · unfold atReg;rw [←u₀.2.2 .ti (by decide) (by decide)];exact plan.size
    · unfold atReg;rw [←u₀.2.2 .tj (by decide) (by decide)];exact plan.cuts
  obtain ⟨τ,Y,q,two,_,more,fr,u₁,k₁⟩:=transfer (C:=codec) (I:=I) (H:=A) loc.right
    (source next (show Panels A.main c name by rw [←u₀.1];exact s) true)
    r.base r.zero r.ptr r.count (by omega) (fit.down (by omega))
  refine ⟨_,_,_,one.append two,⟨?_,?_⟩,⟨?_,fr.data.trans f.data,fr.out.trans f.out⟩,
    ⟨u₀.1.trans u₁.1,u₀.2.1.trans u₁.2.1,fun r a b=>(u₀.2.2 r a b).trans (u₁.2.2 r a b)⟩,
    by unfold emitFee;omega⟩
  · intro i hi
    have z:=cells i hi
    rw [Nat.zero_add] at z
    exact (fr.other _ (fit.down (by omega)) (by omega) (by omega)).trans (z 0 (by simp))
  · intro i hi
    have z:=more i hi
    rw [Nat.zero_add] at z
    exact z 0 (by simp)
  intro i si ok free
  exact (fr.other _ si ok (by omega)).trans (f.other _ si ok (by omega))

#print axioms writeBoth
end Logical

def address (logical:Bool) (name:Nat→Nat):Nat→Nat:=if logical then id else name
def output (logical:Bool) (n:Nat):List Code:=if logical then Logical.emit n else emit n
theorem outputLength (logical:Bool) (n:Nat):(output logical n).length=28:=by cases logical <;>rfl
theorem dual (logical:Bool) (plan:Plan file.env c) (s:Panels file.main c name)
    (loc:Site prog b n (output logical n))
    (base:read σ 27=M) (zero:read σ 29=0) (ptr:read σ 30=p) (count:read σ 36=physical u.n)
    (low:37≤p) (fit:Small b (p+2*physical u.n)):
    ∃τ Y q, Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+28))) q ∧
      Printed τ c (address logical name) p ∧ Pad σ τ p (2*physical u.n) ∧ Stable file Y ∧ q≤emitFee c:=by
  cases logical
  · exact writeBoth plan s loc base zero ptr count low fit
  exact Logical.writeBoth plan s loc base zero ptr count low fit
#print axioms dual

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
