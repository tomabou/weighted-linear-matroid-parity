import WordGaugeArchiveChain
import WordGaugeSeedRun
import WordGaugeClone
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

namespace Archive
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordOrbit.Packed (previous high back)
open WordOrbit.Address (axes)
open PortBill (physical)
open Ingest (Grid Same addr Config)
open Flat (baseBook fromAxis fromCut)
variable {c : Cursor sc u} {B H : File b} {L₀ : Nat→Nat→Int} {K R₀ w₀ : Nat}
variable {xs ys : List Nat}


structure Unchanged (h out : Mem b) : Prop where
  read : ∀p,Small b p→p≠8→p≠15→p≠16→∀i j,get out .gram p i j=get h .gram p i j
  other : ∀a,a≠.gram→out a=h a

theorem preserve (m : Unchanged h out) (sm : Small b 66)
    (id : Flat.Index h w xs dir r) : Flat.Index out w xs dir r :=
  ⟨id.dim,
  fun _ l=>(m.read _ (sm.down (by decide)) (by decide) (by decide) (by decide) _ _).trans (id.lhs _ l),
  fun _ l=>(m.read _ (sm.down (by decide)) (by decide) (by decide) (by decide) _ _).trans (id.rhs _ l),
  fun _ l=>(m.read _ (sm.down (by decide)) (by decide) (by decide) (by decide) _ _).trans (id.tipAt _ l),
  fun _ l=>(m.read _ (sm.down (by decide)) (by decide) (by decide) (by decide) _ _).trans (id.ptr _ l),
  fun _ l _ s=>(m.read _ (sm.down (by decide)) (by decide) (by decide) (by decide) _ _).trans (id.mask _ l _ s)⟩

theorem Unchanged.dex (m : Unchanged h out) (sm : Small b 66)
    (a : Flat.Addressed c h r) : Flat.Addressed c out r := by
  have e:=m.read 1 (sm.down (by decide)) (by decide) (by decide) (by decide)
  refine ⟨a.zero,?_,?_⟩
  · intro j mj
    obtain ⟨p,v,k,dep,u,t⟩:=a.edge j mj
    exact ⟨_,v,(e _ _).trans k,dep,(e _ _).trans u,(e _ _).trans t⟩
  intro j mj
  obtain ⟨p,v,k,u,t⟩:=a.leaf j mj
  exact ⟨_,v,(e _ _).trans k,(e _ _).trans u,t⟩

theorem Delta.kept (d : Delta h out j) : Unchanged h out := by
  refine ⟨?_,d.other⟩
  intro p sp a₈ a₁₅ _ i k
  have e:=d.gr _ sp (idx b i).val (idx b i).isLt (.inl a₁₅) (.inl a₈) k
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using e

theorem saved {p : Nat} (f : Frame h out 8 p) : Unchanged h out := by
  refine ⟨?_,f.other⟩
  intro p sp ne _ _ i k
  have e:=f.gr _ sp (idx b i).val (idx b i).isLt (.inl ne) k
  simpa only [get,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] using e

theorem Plan.kept (f : Same h out 16 1 d) : Unchanged h out := by
  refine ⟨?_,f.other⟩
  intro p sp _ _ ne i k
  have e:=f.gr _ sp i (idx b k).val (idx b k).isLt (.inl ne)
  simpa only [get,show idx b (idx b k).val=idx b k from Fin.ext (idx_eq (idx b k).isLt)] using e

theorem firstTable (cfg : Config file.env (span u) (count c) (size c))
    (map : InputMap file.main c) (legal : u.Legal) (re : Reach T sc u (contactAt c).x)
    (idx : Flat.Index file.main (after c).book (axes (after c)) dir (N+1))
    (code : Native.fetch prog σ=.execute false stageCmd) :
    ∃z,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩)
      (5+count c*(7+117*size c)) ∧ Unchanged file.main z ∧
      Flat.Index z (after c).book (axes (after c)) dir (N+1) ∧
      Grid z 16 1 (count c) (size c) (startAt c) := by
  obtain ⟨z,op,f,m⟩:=copy cfg map legal re
  refine ⟨z,.one ?_,Plan.kept f,preserve (Plan.kept f) cfg.space idx,m⟩
  unfold Tick
  rw [code,show 5+count c*(7+117*size c)=Ingest.cost 16 1 (count c) (size c) 74+1 by
    unfold Ingest.cost;rw [Nat.mul_comm 117,show 4+size c*(1+2*16+1+(1+2*1+1+1)+74+1+3)+3=7+size c*117 by omega];omega]
  exact .execute op

def prepCmd:=Cmd.both Start.compile initial
theorem ready (re : Reach T sc u (after c))
    (idx : Flat.Index file.main (after c).book (axes (after c)) dir (N+1))
    (grid : Grid file.main 16 1 (count c) (size c) (startAt c))
    (a : Const file.env) (len : atReg file.env .terms N) (used : atReg file.env .old (size c))
    (code : Native.fetch prog σ=.execute false prepCmd) :
    ∃z,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=z}⟩)
      (13+94*N+30*size c) ∧ Unchanged file.main z ∧ Present z N (axes (after c)) ∧
      Chain z N c [] (count c) := by
  obtain ⟨y,op,fy,live⟩:=Start.writePresent a len used file.main
  obtain ⟨z,op₂,fz,v⟩:=startVisible a len y c
  have small:Small b (count c):=used.small.down (by unfold count size;omega)
  have index := Compact.Indexed.station re.authorized.1.state.mounted.st re.authorized.1.state.even
  have l:=index.all.length_eq
  rw [Compact.count,Compact.capacity,show (after c).book.cs.length=count c from List.length_map _] at l
  have cur : Present z N (axes (after c)):=by
    intro i mi
    have e : i∈axes (after c) ↔ i<size c:=by
      rw [dense re.authorized.1 (WordOrbit.Packed.renew c)]
      exact l.symm ▸ Iff.rfl
    rw [fz.gr _ (a.space.down (by decide)) _ (a.space.down (by decide)) (.inr (by decide)),live i mi]
    simp only [List.mem_range,e]
  have clean:Unchanged file.main z:=
    ⟨fun _ sp u t d i j=>((saved fz).read _ sp u t d i j).trans ((saved fy).read _ sp u t d i j),
      fun _ ne=>(fz.other _ ne).trans (fy.other _ ne)⟩
  refine ⟨z,.one ?_,clean,cur,Chain.begin re v cur (preserve clean a.space idx) ?_ small⟩
  · unfold Tick
    rw [code,show 13+94*N+30*size c=4+N*30+(4+size c*30)+(4+N*64)+1 by omega]
    exact .execute (.both op op₂)
  intro j mj i mi
  have sj:=small.down (Nat.le_of_lt mj)
  have ss:=a.space.down (show 16≤66 by decide)
  rw [fz.gr _ ss _ sj (.inl (by decide)),fy.gr _ ss _ sj (.inl (by decide))]
  exact grid _ mj _ mi

#print axioms firstTable
#print axioms ready
end Archive

end Tint
end WordRAM.Native.Low32.Chrono
