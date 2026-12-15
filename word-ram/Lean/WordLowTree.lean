import WordLowBatch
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

/-- Number of balanced rows produced. Each wrap recomputes q from its
two live p prices first, and never touches an arbitrary cut register. -/
def count : Tree → Nat
  | .leaf _ => 1
  | .wrap _ t => count t+2
  | .join a b => count a+count b

theorem count_eq (t : Tree) : count t = (leaves t).length+2*(names t).length := by
  induction t with
  | leaf => rfl
  | wrap k t ih => simp [count,names,leaves,ih];omega
  | join l r il ir => simp [count,names,leaves,il,ir];omega

/-- Tape for a fixed tree. Directory d points to cumulative depth.
p slots dir and the initial zero slot are strictly below r. -/
def Tape (h : Mem b) (w : Books P) (dir : Nat→Nat) : Tree → Nat → Nat → Prop
  | .leaf i,d,k => Op h k (dir i) d (-1)
  | .wrap j t,d,k =>
    Op h k (dir (w.link j).1) (dir (w.link j).2) 1 ∧
    Op h (k+1) d k 1 ∧ Tape h w dir t (k+1) (k+2)
  | .join a c,d,k => Tape h w dir a d k ∧ Tape h w dir c d (k+count a)

def Leaves (w : Books P) (dir : Nat→Nat) (r : Nat) (sc : Scalars P)
    (h : Mem b) (n : Nat) (t : Tree) : Prop :=
  (∀i∈leaves t,dir i<r ∧ Has sc h n (dir i) (w.p i)) ∧
  (∀j∈names t,dir (w.link j).1<r ∧ dir (w.link j).2<r ∧
    Has sc h n (dir (w.link j).1) (w.p (w.link j).1) ∧
    Has sc h n (dir (w.link j).2) (w.p (w.link j).2) ∧ w.p (w.link j).1+w.p (w.link j).2=w.q j)

theorem Frame.shorter (p : Frame old h n m) (le : r≤m) : Frame old h n r :=
  ⟨fun i hi=>p.data i (Nat.lt_of_lt_of_le hi le),p.tape,p.other⟩

theorem Frame.compose (p : Frame old h n m) {h' : Mem b} (q : Frame h h' n m) :
    Frame old h' n m :=
  ⟨fun i hi k hk => (q.data i hi k hk).trans (p.data i hi k hk),
    fun i k => (q.tape i k).trans (p.tape i k),q.other.trans p.other⟩

def AtLeaf : Tree → Nat → Nat → List Nat → Nat → Prop
  | .leaf i,k,j,ks,z => j=i ∧ ks=[] ∧ z=k
  | .wrap a t,k,j,ks,z => ∃ls,ks=a::ls ∧ AtLeaf t (k+2) j ls z
  | .join a b,k,j,ks,z => AtLeaf a k j ks z ∨ AtLeaf b (k+count a) j ks z

theorem atLeaf (m : (i,ks)∈chain t₀) (k : Nat) : ∃z,AtLeaf t₀ k i ks z := by
  induction t₀ generalizing k ks with
  | leaf j =>
    have h := Prod.mk.inj (List.mem_singleton.mp m)
    exact ⟨k,h.1,h.2,rfl⟩
  | wrap j t ih =>
    obtain ⟨⟨i',ls⟩,m',e⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨z,h⟩ := ih m' (k+2)
    exact ⟨z,ls,rfl,h⟩
  | join a b il ir =>
    rcases List.mem_append.mp m with p|p
    · obtain ⟨z,h⟩ := il p k; exact ⟨z,.inl h⟩
    obtain ⟨z,h⟩ := ir p (k+count a); exact ⟨z,.inr h⟩

def Output (sc : Scalars P) (w : Books P) (h : Mem b) (n : Nat) (t₀ : Tree)
    (k : Nat) (X : Lex P) :=
  ∀ i ks z,AtLeaf t₀ k i ks z → z<k+count t₀ ∧ Has sc h n z (w.p i-(X+(ks.map w.q).sum))

theorem tree (reg : Registers ρ n r m) (prev : Fast old h ρ n r t)
    (tape : Tape old w dir t₀ d (r+t)) (raw : Leaves w dir r sc old n t₀)
    (len : t+count t₀≤m) (depth : Has sc h n d X) (hd : d<r+t) :
    ∃ h',Fast old h' ρ n r (t+count t₀) ∧ Frame h h' n (r+t) ∧
      Output sc w h' n t₀ (r+t) X := by
  induction t₀ generalizing h t d X with
  | leaf i =>
    obtain ⟨mi,pi⟩ := raw.1 i List.mem_cons_self
    obtain ⟨y,run,fr,val⟩ := Fast.next reg prev (by rw [count] at len;omega) tape
      (by omega) hd (pi.kept prev.toFrame mi) depth
    refine ⟨y,run,fr,?_⟩
    intro j ks z atz
    rw [AtLeaf] at atz
    obtain ⟨rfl,rfl,rfl⟩ := atz
    rw [List.map_nil,List.sum_nil,show X+0=X by grind only]
    exact ⟨Nat.lt_succ_self _,val⟩
  | wrap j t₀ ih =>
    rw [Tape,Nat.add_assoc,Nat.add_assoc] at tape
    obtain ⟨mi,mj,vi,vj,eq⟩ := raw.2 j List.mem_cons_self
    rw [count] at len ⊢
    obtain ⟨y,run,fr,val⟩ := Fast.next reg prev (by omega) tape.1 (by omega) (by omega)
      (vi.kept prev.toFrame mi) (vj.kept prev.toFrame mj)
    change Has sc y n (r+t) (w.p (w.link j).1+w.p (w.link j).2) at val
    rw [eq] at val
    obtain ⟨z,run₂,fr₂,val₂⟩ := Fast.next reg run (by omega) tape.2.1 (by omega) (by omega)
      (depth.kept fr hd) val
    have all : Leaves w dir r sc old n t₀ :=
      ⟨raw.1,fun j mj => raw.2 j (List.mem_cons_of_mem _ mj)⟩
    obtain ⟨g,run₃,fr₃,val₃⟩ := ih run₂ tape.2.2 all (by omega) val₂ (by omega)
    rw [show t+(count t₀+2)=t+2+count t₀ by omega]
    refine ⟨g,run₃,fr.compose ((fr₂.shorter (by omega)).compose (fr₃.shorter (by omega))),?_⟩
    intro i ks l p
    obtain ⟨ls,rfl,q⟩ := p
    rw [Nat.add_assoc] at q
    obtain ⟨ml,price⟩ := val₃ _ _ _ q
    rw [List.map_cons,List.sum_cons,show X+(w.q j+(ls.map w.q).sum)=
      (X+w.q j)+(ls.map w.q).sum by grind only]
    exact ⟨by rw [count];omega,price⟩
  | join a b il ir =>
    rw [Tape,Nat.add_assoc] at tape
    rw [count,←Nat.add_assoc] at len ⊢
    have left : Leaves w dir r sc old n a :=
      ⟨fun i mi => raw.1 i (List.mem_append_left _ mi),
       fun j mj => raw.2 j (List.mem_append_left _ mj)⟩
    have right : Leaves w dir r sc old n b :=
      ⟨fun i mi => raw.1 i (List.mem_append_right _ mi),
       fun j mj => raw.2 j (List.mem_append_right _ mj)⟩
    obtain ⟨y,run,fr,val⟩ := il prev tape.1 left (by omega) depth hd
    obtain ⟨z,run₂,fr₂,val₂⟩ := ir run tape.2 right len (depth.kept fr hd) (by omega)
    refine ⟨z,run₂,fr.compose (fr₂.shorter (by omega)),?_⟩
    intro i ks l p
    rw [AtLeaf,Nat.add_assoc] at p
    rw [count]
    rcases p with q|q
    · obtain ⟨ml,px⟩ := val _ _ _ q
      exact ⟨by omega,px.kept fr₂ (by omega)⟩
    obtain ⟨ml,px⟩ := val₂ _ _ _ q
    exact ⟨by omega,px⟩

theorem subset {ys : List Nat} (a : (k,ys)∈WordTree.families t₀) : k∈names t₀ := by
  induction t₀ with
  | leaf => contradiction
  | wrap j t ih =>
    rcases List.mem_cons.mp a with e|m
    · exact List.mem_cons.mpr (.inl (Prod.mk.inj e).1)
    exact List.mem_cons_of_mem _ (ih m)
  | join l r il ir => exact List.mem_append.mpr ((List.mem_append.mp a).imp il ir)

variable {x : Sheet F P}

def Valid (x : Sheet F P) (t₀ : Tree) :=
  WordTree.Local x.book.sets (tip x.book) x.book.cs x.line.desk.shelf.axes t₀

theorem Valid.namesLive (v : Valid x t₀) (ok : Ready sc u x) : names t₀ ⊆ x.book.cs := by
  have cap := Nat.le_trans v.cost (List.length_filter_le _ _)
  have st := ok.state.mounted.st
  have dk := Slice.docket st ok.state.mounted.stock.cab
  have sub : x.book.cs ⊆ names t₀ := by
    intro j mj
    have on := (dk.both mj).1
    obtain ⟨_,pair,_⟩ := v.group _ mj ⟨_,st.escrow.toNetwork.loc.scope _ mj _ on,on⟩
    exact subset pair
  intro j mj
  apply Classical.byContradiction
  intro no
  have nd : (j::x.book.cs).Nodup := List.nodup_cons.mpr ⟨no,st.escrow.unique⟩
  have b := nd.length_le_of_subset (List.cons_subset.mpr ⟨mj,sub⟩)
  simp only [List.length_cons] at b
  omega

theorem Valid.raw (v : Valid x t₀) (ok : Ready sc u x)
    (base : ∀i∈x.line.desk.shelf.axes,dir i<r ∧ Has sc old n (dir i) (x.book.p i)) :
    Leaves x.book dir r sc old n t₀ := by
  refine ⟨fun i mi=>base _ (v.perm.subset mi),?_⟩
  intro k mk
  have live := v.namesLive ok mk
  have st := ok.state.mounted.st
  obtain ⟨i,j⟩ := st.escrow.axes live
  obtain ⟨hi,ai⟩ := base _ i
  obtain ⟨hj,aj⟩ := base _ j
  exact ⟨hi,hj,ai,aj,st.escrow.due _ live⟩

theorem Valid.bill (v : Valid x t₀) (ok : Ready sc u x)
    (cuts : x.book.cs.length≤2*grand u) : count t₀≤10*grand u := by
  rw [count_eq,v.perm.length_eq,RoundState.countAxes ok.state.mounted.st ok.state.even]
  have cap := Nat.le_trans v.cost (List.length_filter_le _ _)
  omega

#print axioms tree
#print axioms Valid.raw
end WordRAM.Native.Low32
