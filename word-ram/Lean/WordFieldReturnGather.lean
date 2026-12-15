import WordFieldReturnNames
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint.Return
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}
    {group:Bool}

open WordOrbit.Address (axes)
open Reopen
open Ingest (Same Grid)
open PortBill (physical)
variable {c:Cursor sc u} {H:File b}
local notation "C₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "T₀" => WordRAM.Native.Low32.Chrono.Tint.Archive.size

open WordOrbit.Address (initial)
open Decode (side table Data Pad)
open Flat (atAxis)
variable {flag:Bool} {o:Nat}

open Salary.Roster.Journal (Placed Shield)
open Reentry (Chart)
open Bias.Pay (Current)

structure Trace (h:Mem b) (N:Nat) (c:Cursor sc u) : Prop where
  chart: Chart (after c) h (N+1)
  record: Chrono.Record.Data h N (after c)

structure Clear (h y:Mem b) : Prop where
  gr:∀p,Small b p→p≠7→p≠8→p≠14→∀i j,p≠5 ∨ (idx b j).val≠9→
      get y .gram p i j=get h .gram p i j
  other:∀a,a≠.gram→ y a=h a

theorem Clear.step (s:Clear old h) (t:Clear h out):Clear old out:=
  ⟨fun p sm l r n i j d=>(t.gr p sm l r n i j d).trans (s.gr p sm l r n i j d),
    fun a ne=>(t.other a ne).trans (s.other a ne)⟩

theorem Clear.fromB (s:Blank h out n) (k:n=7 ∨ n=8):Clear h out:=
  ⟨fun _ sm _ _ _ i j _=>s.gr _ sm (by omega) i j,s.other⟩

theorem Clear.fromP (s:Pad h out):Clear h out:=by
  refine ⟨?_,s.other⟩
  intro p sp _ ne _ i j _
  have t:=s.gr p sp (idx b i).val (idx b i).isLt (.inl ne) j
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using t

theorem Clear.fromS (s:Shield h out):Clear h out:=by
  refine ⟨?_,s.other⟩
  intro p sp _ _ n i j d
  have t:=s.data p sp i (idx b j).val (idx b j).isLt n d
  simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] using t

theorem Trace.transfer (s:Trace h N c) (f:Clear h out) (a:Small b 66):Trace out N c:=
  ⟨s.chart.copy (fun p lo hi i j=>f.gr _ (a.down (by omega)) (by omega) (by omega) (by omega) i j (.inl (by omega))),
   fun _ m _ l=>(f.gr _ (a.down (by decide)) (by decide) (by decide) (by decide) _ _ (.inl (by decide))).trans
     (s.record _ m _ l)⟩

open Locate in
theorem point {h₀:Mem b} (a : Locate.Setup ρ u N (C₀ c)) (ix : Locate.Slots h₀ c N r):
    ∃z n,Exec h₀ ρ Locate.locate z n ∧ n≤4+Locate.rate N (C₀ c)*N ∧ Frame h₀ z 8 0 ∧
      tracks z 0 N (number (after c).line.desk):=by
  have aux (k:Nat) (le:k≤N) :
      ∃z q,Steps h₀ ρ .inner body k z q ∧ q≤1+rate N (Archive.count c)*k ∧
      Frame h₀ z 8 0 ∧ tracks z 0 k (number (after c).line.desk) := by
    induction k with
    | zero=>exact ⟨_,_,.start,by omega,.id,fun _ m=>by omega⟩
    | succ k ih=>
      obtain ⟨h,_,prev,fee,fr,tr⟩:=ih (by omega)
      have v:Locate.Setup (bind ρ .inner k) u N (Archive.count c):=
        ⟨⟨a.one,a.neg,a.space⟩,a.len,a.root,a.num,a.room⟩
      have sm:=a.len.small.down (show k≤N by omega)
      have atK:atReg (bind ρ .inner k) .inner k:=one_bound sm
      obtain ⟨_,ev,f,sz⟩:=Locate.resolve v (ix.shift fr a.space) atK le
      refine ⟨_,_,.step prev sm (.store (v.literal _ (by decide)) (v.literal _ (by decide))
        (var_read atK) ev),?_,fr.put _ _,?_⟩
      · rw [Nat.mul_succ]
        simp only [Int.cast_ofNat_Int] at *
        omega
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with past|rfl
      · rw [read_put _ _ _ (a.space.down (by decide)) small_zero (a.len.small.down (by omega))
          _ _ _ (nat_fits sz),ite_eq_right (by simp [Nat.ne_of_lt past])]
        exact tr _ past
      exact WordRAM.written (a.space.down (by decide)) small_zero sm (nat_fits sz)
  obtain ⟨z,q,run,fee,fr,t⟩:=aux _ (Nat.le_refl _)
  exact ⟨z,_,.loop (var_read a.len) run,by omega,fr,t⟩

structure Flags (h:Mem b) (N:Nat) (c:Cursor sc u)  : Prop extends Trace h N c where
  active : Present h N (axes (after c))
  pins : tracks h 0 N (number (after c).line.desk)
  rows : ∀j∈axes (after c),Decode.Data h (after c).line (initial (after c)) j
  mask : Index h N (after c).book

def gather:=Cmd.both Start.compile (.both Locate.locate (.both matrix names))
def gatherFee (N C T:Nat):=8+N*30+T*30+(4+Locate.rate N C*N)+Ingest.cost 7 1 C N 41+(8+187*T)
theorem total (c:Cursor sc u) : (axes (after c)).length=T₀ c:=by
  have rd:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
  have index := Compact.Indexed.station rd.state.mounted.st rd.state.even
  have l:=index.all.length_eq
  rw [Compact.count,Compact.capacity,cs] at l
  exact l.symm

theorem gatherAt (a:Locate.Setup ρ u N (C₀ c)) (s:Trace h N c)
    (used : atReg ρ .old (T₀ c)) (rows:atReg ρ .blk (after c).line.desk.shelf.rows.length)
    (cols:atReg ρ .ti (after c).line.desk.shelf.cols.length) (room:Small b (N+1)):
    ∃y q, Exec h ρ gather y q ∧ q≤gatherFee N (C₀ c) (T₀ c) ∧ Clear h y ∧ Flags y N c:=by
  obtain ⟨y,op,fy,live⟩:=Start.writePresent a.toConst a.len used h
  have fr:=Clear.fromB (erasedFrame fy) (.inr rfl)
  have ps:Present y N (axes (after c)):=by
    intro i mi;rw [live i mi];simp only [List.mem_range,axis c]
  have ix:Locate.Slots y c N (N+1):=⟨(s.transfer fr a.space).chart.idx,ps⟩
  obtain ⟨z,q,run,fee,fz,pins⟩:=point a ix
  obtain ⟨v,op₂,fv,m⟩:=maskAt a.toConst a.len a.num room (ix.shift fz a.space)
  have f₁:=fr.step ((Clear.fromB (erasedFrame fz) (.inr rfl)).step (Clear.fromB fv (.inl rfl)))
  have rd:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
  have sp:Small b (axes (after c)).length:=by rw [total c];exact used.small
  obtain ⟨l,op₃,fl,t⟩:=install a.toConst rows cols (s.transfer f₁ a.space).chart.idx
    rd.state.mounted.st.armed.ready.table.sparse.1 room sp
  have f₂:=f₁.step (Clear.fromP fl)
  have blank: Blank v l 8:=
    ⟨fun p sp ne i j=>by
       have val:=fl.gr p sp (idx b i).val (idx b i).isLt (.inl ne) j
       simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using val,
       fl.other⟩
  refine ⟨l,_,.both op (.both run (.both op₂ op₃)),?_,f₂,s.transfer f₂ a.space,?_,?_,t,
    fun _ e=>(blank.gr _ (a.space.down (by decide)) (by decide) _ _).trans (m.first _ e),
    fun _ e=>(blank.gr _ (a.space.down (by decide)) (by decide) _ _).trans (m.last _ e),
    fun _ e _ d=>(blank.gr _ (a.space.down (by decide)) (by decide) _ _).trans (m.bits _ e _ d)⟩
  · unfold gatherFee;rw [total];omega
  · intro i mi
    rw [fl.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) (by decide),
      fv.gr _ (a.space.down (by decide)) (by decide),fz.gr _ (a.space.down (by decide)) _
      (a.space.down (by decide)) (by decide)]
    exact ps i mi
  intro i mi
  rw [fl.gr _ (a.space.down (by decide)) _ small_zero (by decide),
    fv.gr _ (a.space.down (by decide)) (by decide)]
  exact pins i mi
#print axioms gatherAt

end Tint.Return
end WordRAM.Native.Low32.Chrono

