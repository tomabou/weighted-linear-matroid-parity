import WordGaugeTrail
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

namespace Trail
open WordOrbit.Parent Double BoardCalendar BoardWalk
open Relay (key parent Table putKey)
variable {q₀ : Tiles} {t₀ v e z : Nat} {G : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}


def stamp := putAt 4 (Double.read 0 ptr) prev
def roll := putAt 11 (.reg .labels) nextParent
def swap := putAt 11 .zero nextAxis
def step := Cmd.both stamp (.both roll swap)

structure Delta (h out : Mem b) : Prop where
  gr : ∀x,Small b x→∀y,Small b y→(x≠8 ∨ y≠4 ∧ y≠11)→∀z,get out .gram x y z=get h .gram x y z
  other : ∀a,a≠.gram→out a=h a

theorem Delta.ofFrame (f : Frame h out 8 j) (ok : j=4 ∨ j=11) : Delta h out :=
  ⟨fun _ sx _ sy ne=>f.gr _ sx _ sy (by omega),f.other⟩
theorem Delta.trans (f : Delta old h) (t : Delta h out) : Delta old out:=
  ⟨fun _ sx _ sy e z=>(t.gr _ sx _ sy e z).trans (f.gr _ sx _ sy e z),
    fun _ e=>(t.other _ e).trans (f.other _ e)⟩

theorem turn (a : Const ρ) (end_ : atReg ρ .width p)
    (m : Map h q₀ f xs p) (mi : (i,j)∈xs) (s : Slot h i r) (t : Relay.Table h) :
    ∃out,Exec h ρ step out 579 ∧ Delta h out ∧ Relay.Table out ∧ Map out q₀ f xs p ∧
      Slot out (forward q₀ i j p) (back j r p) ∧
      ∀k,Small b (k+1)→parent out k=WordOrbit.Parent.set (parent h) (f i) r k:=by
  obtain ⟨x,y,_,sr⟩:=refs a s
  have ss : Small b 11:=a.space.down (by decide)
  have sb : Small b 8:=a.space.down (by decide)
  obtain ⟨u,sm⟩:=Double.load a (by decide) x (m.data _ _ mi).1
  let w:=putKey h (f i+1) r
  have fr : Frame h w 8 4:=Frame.id.put _ _
  have ew:=fr.gr _ sb 11 ss (.inr (by decide))
  have mw:=m.shift fr ss (.inl rfl)
  have sw:Slot w i r:=⟨(ew _).trans s.1,(ew _).trans s.2⟩
  obtain ⟨a₀,_,sm₀,_⟩:=seek a end_ mw mi sw
  let z:=put w .gram 8 11 1 (back j r p)
  have fz : Frame w z 8 11:=Frame.id.put _ _
  have mz:=mw.shift fz ss (.inr rfl)
  have sz:Slot z i (back j r p):=by
    refine ⟨?_,written sb ss (ss.down (by decide)) (nat_fits sm₀)⟩
    unfold z
    rw [read_put _ _ _ sb ss small_zero _ _ _ (nat_fits sm₀),ite_eq_right (by simp)]
    exact sw.1
  obtain ⟨_,a₁,_,sm₁⟩:=seek a end_ mz mi sz
  let o:=put z .gram 8 11 0 (forward q₀ i j p)
  have fo : Frame z o 8 11:=Frame.id.put _ _
  have eq:∀l,get o .gram 8 4 l=get w .gram 8 4 l:=fun l=>
    (fo.gr _ sb _ (sb.down (by decide)) (.inr (by decide)) l).trans
    (fz.gr _ sb _ (sb.down (by decide)) (.inr (by decide)) l)
  obtain ⟨tw,save⟩:=t.write (k:=f i+1) sb sr
  refine ⟨o,.both (.store (a.literal _ (by decide)) (a.literal _ (by decide)) u y)
    (.both (.store (a.literal _ (by decide)) (a.literal _ (by decide)) (var_read a.one) a₀)
      (.store (a.literal _ (by decide)) (a.literal _ (by decide)) zero_read a₁)),
    (Delta.ofFrame fr (.inl rfl)).trans ((Delta.ofFrame fz (.inr rfl)).trans (.ofFrame fo (.inr rfl))),
    fun k sk=>by rw [eq];exact tw k sk,mz.shift fo ss (.inr rfl),
    ⟨written sb ss small_zero (nat_fits sm₁),?_⟩,?_⟩
  · unfold o
    rw [read_put _ _ _ sb ss (sb.down (by decide)) _ _ _ (nat_fits sm₁),ite_eq_right (by simp)]
    exact sz.2
  intro k sk
  change (get o .gram 8 4 (k+1)).natAbs=_
  rw [eq]
  simpa [parent,WordOrbit.Parent.set,Relay.key,w] using save _ sk
#print axioms turn
end Trail
end WordRAM.Native.Low32.Chrono
