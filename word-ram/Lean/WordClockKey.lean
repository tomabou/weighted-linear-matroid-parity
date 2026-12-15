import WordClockBanks
import WordAliasQuote
import WordAuditSort
import WordCPUProbe
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock
open WordRAM.Native WordRAM.Ordinary WordRAM.Native.Alarm WordRAM.Native.Stitch WordPairMachine
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}


def branches : Args := Virtual.args (.ptr 6) (.ptr 7) (.ptr 7) (.ptr 7)

def short (dest:Nat) : List Code :=
  [.capture .outer (.ptr 6),.capture .inner (.ptr 7),
    .prepare branches,.branch Alias.digitRow Alias.compareGram dest]

def unit (r w : Nat) := 274+2427*r+209*w

def quoteKey (sc:Scalars P) (x:Sheet F P) (lane:Bool) (i:Nat) :=
  if lane then half sc (bankKey x lane i) else bankKey x lane i

theorem quoteKey_le (sc:Scalars P) (x:Sheet F P) (lane:Bool) (i v:Nat) :
    quoteKey sc x lane i ≤ quoteKey sc x lane v ↔ bankKey x lane i ≤ bankKey x lane v := by
  unfold quoteKey;split
  · have := halves sc (bankKey x lane i)
    have := halves sc (bankKey x lane v)
    grind only
  rfl

structure Equipped (x:Sheet F P) (lane sideBit : Bool) (H:File b) (name:Nat→Nat)
    (mapping:Coord→Option Nat) (m r w n K:Nat) (V:Store) (M:Nat→Int) (sc:Scalars P) : Prop where
  table : Virtual.Table H V M m r w K
  stored : ∀ i ∈ raw x lane sideBit,
    Alarm.Label sc (List.range n) V M mapping m (name i) (quoteKey sc x lane i)
  order : (WordRAM.order r w).filterMap mapping=(List.range n).reverse
  covers : ∀ c j,mapping c=some j → j∈List.range n
  size : Small b (8*K)
  room : Room b 8 1 16 w

theorem keyThin (go : ReadyClock sc u x) (mi:i∈raw x lane sideBit) :
    ∃ α, Thin sc (Ground u) (quoteKey sc x lane i) α := by
  obtain ⟨h,r,o⟩:=laneInfo mi
  rcases r with p|p
  · have yes : lane=true := o.symm.trans (decide_eq_true p)
    rw [quoteKey,ite_eq_left yes,bankKey,ite_eq_left yes]
    have e:=quotePair (g:=(i,i)) go.1 go.2 p h (.inl p)
    obtain ⟨_,α,_,v,_⟩:=e
    have y:WordClockMin.both x (i,i)=true:=decide_eq_true ⟨p,p⟩
    rw [legs,ite_eq_left y] at v
    exact ⟨α,v⟩
  have no : lane=false := o.symm.trans (by simp [p])
  rw [quoteKey,bankKey,no,ite_eq_right (by decide : false ≠ true)]
  exact WordRelative.Signed.idleSmall (snap go.1) go.2 h p

theorem short_run (eq:Equipped x lane sideBit H name mapping m r w (grand u) K V M sc)
    (src:ReadyClock sc u x) (mi:i∈raw x lane sideBit) (mv:v∈raw x lane sideBit)
    (l:labelAt σ (.ptr 6)=name i) (p:labelAt σ (.ptr 7)=name v)
    (target:Nat) (a0:WordRAM.Native.fetch prog σ=.capture .outer (.ptr 6))
    (a1:WordRAM.Native.fetch prog (next σ)=.capture .inner (.ptr 7))
    (a2:WordRAM.Native.fetch prog (next (next σ))=.prepare branches)
    (a3:WordRAM.Native.fetch prog (next (next (next σ)))=.branch Alias.digitRow Alias.compareGram target) :
    ∃H' t,Run C I prog ⟨σ,H⟩
      (.step ⟨if bankKey x lane i≤bankKey x lane v
        then go (next (next (next σ))) target else next (next (next (next σ))),H'⟩) t ∧
      Equipped x lane sideBit H' name mapping m r w (grand u) K V M sc ∧
      t≤unit r w := by
  let A:File b:={H with env:=bind H.env .outer (name i)}
  let B:File b:={A with env:=bind A.env .inner (name v)}
  have e₀:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,A⟩) 3:=by
    unfold WordRAM.Native.Tick
    simp only [a0]
    have e:=Do.capture (C:=C) (I:=I) (σ:=σ) (H:=H) .outer (.ptr 6)
    rw [l] at e
    exact e
  have e₁:WordRAM.Native.Tick C I prog ⟨next σ,A⟩ (.step ⟨next (next σ),B⟩) 3:=by
    unfold WordRAM.Native.Tick
    simp only [a1]
    have e:=Do.capture (C:=C) (I:=I) (σ:=next σ) (H:=A) .inner (.ptr 7)
    have t:labelAt (next σ) (.ptr 7)=name v:=p
    rw [t] at e
    exact e
  have ready : Virtual.Table B V M m r w K :=
    eq.table.env (ρ:=B.env) eq.table.br eq.table.bw
  obtain ⟨α,u₁⟩:=keyThin src mi
  obtain ⟨β,u₂⟩:=keyThin src mv
  let s := next (next σ)
  have one : Alarm.Label sc (Ground u) V M mapping m (labelAt s (.ptr 6)) (quoteKey sc x lane i) := by
    rw [show labelAt s (.ptr 6)=name i from l];exact eq.stored i mi
  have two : Alarm.Label sc (Ground u) V M mapping m (labelAt s (.ptr 7)) (quoteKey sc x lane v) := by
    rw [show labelAt s (.ptr 7)=name v from p];exact eq.stored v mv
  have left := one.exactAux u₁ eq.covers
  have right := two.exactAux u₂ eq.covers
  have av := Piece.mk u₁.1 one.main
  have bv := Piece.mk u₂.1 two.main
  have q := ((av.add bv).add bv.neg).add bv.neg
  have present : ∀ j∈[Adr.ptr 6,.ptr 7,.ptr 7,.ptr 7],0<labelAt s j ∧ labelAt s j<m := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self]
    rintro _ (rfl|rfl)
    · exact ⟨one.pos,one.live⟩
    exact ⟨two.pos,two.live⟩
  obtain ⟨n,run,lim,end'⟩ := ready.quad (C:=C) (I:=I) (σ:=s) (.ptr 6) (.ptr 7)
    (.ptr 7) (.ptr 7) target a2 a3 eq.order left right right right q
    (fun j _ => by have := u₁.2 j;have := u₂.2 j;dsimp only;omega) present eq.size eq.room
  have cond : quoteKey sc x lane i+quoteKey sc x lane v+ -quoteKey sc x lane v+ -quoteKey sc x lane v ≤ 0 ↔
      bankKey x lane i≤bankKey x lane v := by rw [←quoteKey_le sc];grind only
  simp only [cond] at run
  exact ⟨_,_,.more e₀ (.more e₁ run),
    ⟨end',eq.stored,eq.order,eq.covers,eq.size,eq.room⟩,by unfold unit;omega⟩

#print axioms short_run
end Clock
end WordAudit



