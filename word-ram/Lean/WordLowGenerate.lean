import WordLowTree
import WordTreeContact
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

open WordTree (Tree names leaves chain)
open Reopen Reopen.Gauge
variable {w : Books P} {t₀ : Tree} {dir : Nat→Nat} {d : Nat} {ks : List Nat}

variable {x : Sheet F P} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}

theorem available (v : Enabled T sc u x) : ∃ t₀, Valid x t₀ := by
  have st := v.reached.authorized.1.state.mounted.st
  have dk := Slice.docket st v.reached.authorized.1.state.mounted.stock.cab
  have ne : x.line.desk.shelf.axes ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [RoundState.countAxes st v.even]
    have := v.big
    unfold grand;omega
  exact WordTree.actual dk ne st.escrow.toNetwork.loc.scope

theorem Valid.price (v : Valid x t₀) (en : Enabled T sc u x) : count t₀ ≤ 10*grand u := by
  obtain ⟨ok,_,_,_,_,act⟩ := en.reached.authorized
  exact v.bill ok (act.hist.place.bound act.hist.valid.final ok.state.mounted.st.escrow.unique)

/-- addresses are independent of all prices and of the CPU memory -/
def loc : Tree → Nat → Nat → Nat
  | .leaf _,k,_ => k
  | .wrap _ t,k,i => loc t (k+2) i
  | .join a c,k,i => if i∈leaves a then loc a k i else loc c (k+count a) i

theorem AtLeaf.mem {z : Nat} (a : AtLeaf t₀ k i ks z) : i∈leaves t₀ := by
  induction t₀ generalizing ks k with
  | leaf j => exact List.mem_singleton.mpr a.1
  | wrap j t ih =>
    obtain ⟨ls,_,q⟩ := a; exact ih q
  | join t u il ir =>
    rcases a with q|q
    · exact List.mem_append_left _ (il q)
    exact List.mem_append_right _ (ir q)

theorem AtLeaf.addr {z : Nat} (a : AtLeaf t₀ k i ks z) (nd : (leaves t₀).Nodup) :
    z=loc t₀ k i := by
  induction t₀ generalizing ks k with
  | leaf j => exact a.2.2
  | wrap j t ih =>
    obtain ⟨ls,_,q⟩ := a; exact ih q nd
  | join t u il ir =>
    rw [leaves,List.nodup_append] at nd
    rw [loc]
    rcases a with q|q
    · rw [ite_eq_left q.mem];exact il q nd.1
    rw [ite_eq_right (show i∉leaves t from fun mi => nd.2.2 i mi i q.mem rfl)]
    exact ir q nd.2.1

theorem Valid.fetch (v : Valid x t₀) (ok : Ready sc u x) (out : Output sc x.book h n t₀ r 0)
    (mi : i∈x.line.desk.shelf.axes) :
    loc t₀ r i < r+count t₀ ∧ Has sc h n (loc t₀ r i) (H x.book i) := by
  obtain ⟨z,path⟩ := atLeaf (v.prefixOK _ mi) r
  have nd : (leaves t₀).Nodup := v.perm.symm.nodup_iff.mp ok.state.mounted.st.armed.ready.live.sparse.1
  have y := out _ _ _ path
  rw [path.addr nd,WordTree.depth_sum,show (0:Lex P)+ParityShieldPort.depth _ _ _ _=
    ParityShieldPort.depth x.book.sets x.book.q x.book.cs i by grind only] at y
  exact y

def image (h : Mem b) (t₀ : Tree) (r i j : Nat) := get h .gram 0 (loc t₀ r i) j

theorem Has.physical (l : Has sc h n i X) :
    Shadow sc n X (get h .gram 0 i) ∧ Within n (get h .gram 0 i) 16 := by
  obtain ⟨α,p,z,enc,carry,init,eq⟩ := l.present
  refine ⟨⟨z,enc,carry,init,?_⟩,?_⟩
  · intro d md;rw [p.read _ (by omega)];exact eq d md
  intro d md;rw [p.read _ (by omega)];exact p.bound _ (by omega)

theorem Valid.bank (v : Valid x t₀) (ok : Ready sc u x) (out : Output sc x.book h n t₀ r 0) :
    LowBank sc n x.book (image h t₀ r) := by
  constructor
  intro k mk i on
  have mi := ok.state.mounted.st.escrow.toNetwork.loc.scope k mk i on
  exact (v.fetch ok out mi).2.physical

structure InputAt (sc : Scalars P) (n : Nat) (x : Sheet F P) (h : Mem b)
    (dir : Nat→Nat) (r d : Nat) : Prop where
  base : ∀i∈x.line.desk.shelf.axes,dir i<r ∧ Has sc h n (dir i) (x.book.p i)
  zero : d<r ∧ Has sc h n d 0

def priceBound (n : Nat) := 5+(12+14220*(n+1))*(10*n)

theorem generate (en : Enabled T sc u x) (v : Valid x t₀)
    (pre : InputAt sc (grand u) x file.main dir r d)
    (tape : Tape file.main x.book dir t₀ d r)
    (reg : Registers file.env (grand u) r (count t₀))
    (inst : fetch code σ=.execute false batch) :
    ∃ h cost, Run C I code ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩) cost ∧
      cost ≤ priceBound (grand u) ∧ Frame file.main h (grand u) r ∧
      LowBank sc (grand u) x.book (image h t₀ r) ∧
      ∀i∈x.line.desk.shelf.axes,loc t₀ r i<r+count t₀ ∧
        Has sc h (grand u) (loc t₀ r i) (H x.book i) := by
  have ok := en.reached.authorized.1
  obtain ⟨h,run,_,out⟩ := tree reg (Fast.start file.main file.env _ r) tape
    (v.raw ok pre.base) (by omega) pre.zero.2 pre.zero.1
  rw [Nat.zero_add] at run
  obtain ⟨c,ev,le⟩ := run.finish reg
  refine ⟨h,c+1,.one ?_,?_,run.toFrame,v.bank ok out,fun i mi=>v.fetch ok out mi⟩
  · unfold Tick;rw [inst];exact .execute ev
  have := Nat.mul_le_mul_left (12+14220*(grand u+1)) (v.price en)
  unfold priceBound;omega

theorem keep {V : Store} {M : Nat→Int} {R W K : Nat}
    (p : TripleTable file V M m R W K) (fr : Frame file.main h n r) :
    TripleTable {file with main:=h} V M m R W K := by
  refine ⟨p.br,p.bw,p.aux,?_,p.norm,p.size⟩
  intro l ml;change get h .digit 0 l 0=_
  unfold get;rw [fr.other];exact p.main _ ml

#print axioms generate
#print axioms keep
end WordRAM.Native.Low32
