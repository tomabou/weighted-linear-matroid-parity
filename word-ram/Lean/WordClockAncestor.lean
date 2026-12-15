import WordClockFixed
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}


namespace Reseat
open StencilCode ParityMachine
open RollCode (setI)
variable {Z:Tape F} {v₁ v₂ p₀ rPtr stopPtr color:Nat}


variable {t:TensorBlocks.Table} {u₀:Nat}

open WordAudit.Clock (Cycle.Array Cycle.loc Cuts.pop)
open WordAudit.Clock
variable {names colorAt J:Nat→Nat} {xs:List Nat} {slot cut endAt win fail line arg:Nat}


variable {old:State b f}

variable {I:InputROM b f}



open Native.Alarm (Quote Ground Label ReadyClock)
open WordClockMin (role hgt o both)
open WordClockJump (active)
variable {sender:Nat} {lane side:Bool}



open WordAudit.Clock.Heap (Pins)
variable {tree:Bank x}


variable {g₀:Key}

open FiveScanFast (eventTree)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
variable {pre tail:List Code} {z:Nat}

open WordAudit.Clock.Heap (mutableRoot)
abbrev Datum (x:Sheet F P):=Option (Key×FiveScanFast.Lane (task x))
def AtLeaf : Bank x→Nat→Nat→Datum x→Prop
  | .leaf v,b,p,r=>p=b ∧ r=v
  | .node _ l d,b,p,r=>AtLeaf l (b+4) p r ∨ AtLeaf d (b+4+words l) p r

variable {val val':Datum x} {p':Nat}

theorem AtLeaf.bounds (h:AtLeaf tree base p val) : base≤p ∧ p+5≤base+words tree := by
  induction tree generalizing base with
  | leaf=>simp only [AtLeaf] at h;rw [words,h.1];omega
  | node _ l r il ir=>
    rw [words]
    rcases h with e|e
    · have:=il e;omega
    · have:=ir e;omega

theorem rootBounds (h:mutableRoot tree base i) : base≤i ∧ i<base+words tree := by
  induction tree generalizing base with
  | leaf=>contradiction
  | node _ l r il ir=>
    rw [words]
    rcases h with e|e|e
    · omega
    · have:=il e;omega
    · have:=ir e;omega

theorem AtLeaf.fixed (h:AtLeaf tree base p val) (l:p≤i) (r:i<p+5) :
    ¬mutableRoot tree base i := by
  intro m
  induction tree generalizing base with
  | leaf=>contradiction
  | node _ _ _ il ir=>
    rcases h with e|e
    · have:=AtLeaf.bounds e
      rcases m with a|a|a
      · omega
      · exact il e a
      · have:=rootBounds a;omega
    have:=AtLeaf.bounds e
    rcases m with a|a|a
    · omega
    · have:=rootBounds a;omega
    · exact ir e a

theorem picked (sc:Scalars P) (tree:Bank x) (base:Nat) :
    AtLeaf tree base (owner (pair sc x) tree base) (item (pair sc x) tree) := by
  induction tree generalizing base with
  | leaf=>exact ⟨rfl,rfl⟩
  | node _ _ _ il ir=>
    rw [owner,item];split
    · exact Or.inl (il _)
    · exact Or.inr (ir _)

theorem AtLeaf.disjoint (h:AtLeaf tree base p val) (h':AtLeaf tree base p' val') :
    (p=p' ∧ val=val') ∨ p+5≤p' ∨ p'+5≤p := by
  induction tree generalizing base with
  | leaf=>exact Or.inl ⟨h.1.trans h'.1.symm,h.2.trans h'.2.symm⟩
  | node _ _ _ il ir=>
    rcases h with e|e <;> rcases h' with d|d
    · exact il e d
    · have:=AtLeaf.bounds e;have:=AtLeaf.bounds d;omega
    · have:=AtLeaf.bounds e;have:=AtLeaf.bounds d;omega
    · exact ir e d

def advanceTree (tree:Bank x):Bank x:=
  (pop (earlier (task x)) (FiveScanFast.step (task x)) tree).1

theorem advanceWords (sc:Scalars P) (tree:Bank x): words (advanceTree tree)=words tree := by
  unfold advanceTree
  rw [←senderOrder sc,Heap.sizePop]

theorem ancestor (sc:Scalars P) (h:AtLeaf (advanceTree tree) base p val) :
    (AtLeaf tree base p val ∧ p≠owner (pair sc x) tree base) ∨
    (p=owner (pair sc x) tree base ∧ val=Heap.replace (pair sc x) (FiveScanFast.step (task x)) tree) := by
  unfold advanceTree at h
  rw [←senderOrder sc] at h
  induction tree generalizing base with
  | leaf=>exact Or.inr h
  | node _ l r il ir=>
    rw [pop] at h
    rw [owner,Heap.replace,item]
    split
    next e=>
      rw [ite_eq_left e] at h
      simp only [FiveScanTree.join,AtLeaf,Heap.sizePop] at h
      rcases h with d|d
      · exact (il d).imp_left (fun h=>⟨Or.inl h.1,h.2⟩)
      have:=d.bounds;have:=Heap.footprint (pair sc x) l (base+4); exact Or.inl ⟨Or.inr d,by omega⟩
    next e=>
      rw [ite_eq_right e] at h
      simp only [FiveScanTree.join,AtLeaf] at h
      rcases h with d|d
      · have:=d.bounds;have:=Heap.footprint (pair sc x) r (base+4+words l); exact Or.inl ⟨Or.inl d,by omega⟩
      exact (ir d).imp_left (fun h=>⟨Or.inr h.1,h.2⟩)

#print axioms ancestor
end Reseat
end Repair
end WordRAM.FieldCPU

