import WordAuditPairTags
namespace WordAudit.Pairs.Build
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}


structure Frame (h a:Mem b):Prop where
  other:∀r,r≠.gram→a r=h r
  block:∀x,Small b x→∀y,Small b y→x≠8 ∨ (y≠0 ∧ y≠9 ∧ y≠26)→∀i,get a .gram x y i=get h .gram x y i

theorem Frame.refl (h:Mem b):Frame h h:=⟨fun _ _=>rfl,fun _ _ _ _ _ _=>rfl⟩
theorem Frame.trans (a:Frame h a') (d:Frame a' z'):Frame h z':=
  ⟨fun r e=>(d.other r e).trans (a.other r e),fun _ sx _ sy ok i=>
    (d.block _ sx _ sy ok i).trans (a.block _ sx _ sy ok i)⟩

theorem Frame.write (fr:Frame h a') (ad:j=0 ∨ j=9 ∨ j=26) (k:Nat) (v:Int):
    Frame h (put a' .gram 8 j k v):=by
  constructor
  · intro l ne
    funext x y z
    simp [put,ne,show a' l=h l from fr.other l ne]
  intro x sx y sy allow i
  rw [Nest.outside _ _ _ x sx y sy (by omega)]
  exact fr.block _ sx _ sy allow _

structure Aim (h:Mem b) (s:Frontline F P) (name:Nat→Nat) (N:Nat):Prop where
  low:Small b N
  lit:Small b 66
  live:∀i∈s.desk.shelf.axes,i<N
  dest:∀i∈s.desk.shelf.axes,name i<N
  decode:∀i∈s.desk.shelf.axes,Chrono.Decode.Data h s name i

theorem Aim.shift (w:Aim h s name N) (f:Frame h a'):Aim a' s name N:=by
  refine ⟨w.low,w.lit,w.live,w.dest,?_⟩
  intro i mi
  exact ⟨(f.block 8 (w.lit.down (by decide)) 12 (w.lit.down (by decide)) (by decide) _).trans (w.decode _ mi).inv,
    (f.block 8 (w.lit.down (by decide)) 13 (w.lit.down (by decide)) (by decide) _).trans (w.decode _ mi).fwd,
    (f.block 8 (w.lit.down (by decide)) 14 (w.lit.down (by decide)) (by decide) _).trans (w.decode _ mi).row⟩

/-- The non-tip ports submitted so far; outside them the ordinary block remains intact. -/
structure Draft (old h:Mem b) (N:Nat) (s:Frontline F P) (name:Nat→Nat) (q:Tiles)
    (off:Nat) (E:Nat→Prop):Prop extends Flags h N s name E where
  key:∀i<N,E i→get h .gram 8 0 i=off+q.key i+1
  pair:∀i<N,E i→get h .gram 8 9 i=q.pair i
  other:∀i<N,¬E i→get h .gram 8 0 i=get old .gram 8 0 i

def post (h:Mem b) (s:Frontline F P) (name:Nat→Nat) (i j d:Nat):Mem b:=
  put (put (tagged h s name i true) .gram 8 9 i j) .gram 8 0 i d

theorem posted (a:Aim h s name N) (r:Draft M h N s name q₀ g pred)
    (mi:i∈s.desk.shelf.axes) (key:g+q₀.key i+1=d)
    (pair:q₀.pair i=j) (sj:Small b j) (sd:Small b d):
    Frame h (post h s name i j d) ∧
    Draft M (post h s name i j d) N s name q₀ g (fun l=>l=i ∨ pred l):=by
  have tag:=tagged_ok true r.toFlags mi a.lit a.low a.decode
  have small:=a.lit
  have si:Small b i:=a.low.down (Nat.le_of_lt (a.live _ mi))
  refine ⟨(((Frame.refl h).write (j:=26) (by decide) _ _).write (j:=9) (by decide) _ _).write
    (j:=0) (by decide) _ _,?_,?_,?_,?_⟩
  · refine carry (retag tag (by intro l;unfold toggle; split <;> simp_all)) ?_
    intro k _
    unfold post
    rw [Nest.outside _ _ _ 8 (small.down (by decide)) 26 (small.down (by decide)) (by decide),
        Nest.outside _ _ _ 8 (small.down (by decide)) 26 (small.down (by decide)) (by decide)]
  · intro l ml pl
    unfold post
    rw [read_put _ _ _ (small.down (by decide)) small_zero (a.low.down (by omega)) _ _ _ (show Fits b d from sd)]
    split
    · simp_all only [true_and] ; omega
    rw [Nest.outside _ _ _ 8 (small.down (by decide)) 0 small_zero (by decide)]
    unfold tagged
    rw [Nest.outside _ _ _ 8 (small.down (by decide)) 0 small_zero (by decide)]
    exact r.key _ ml (pl.resolve_left (by simp_all))
  · intro l ml pl
    unfold post
    rw [Nest.outside _ _ _ 8 (small.down (by decide)) 9 (small.down (by decide)) (by decide)]
    rw [read_put _ _ _ (small.down (by decide)) (small.down (by decide)) (a.low.down (by omega)) _ _ _
      (show Fits b j from sj)]
    split
    · simp_all
    unfold tagged
    rw [Nest.outside _ _ _ 8 (small.down (by decide)) 9 (small.down (by decide)) (by decide)]
    exact r.pair _ ml (pl.resolve_left (by simp_all))
  intro l ml pl
  unfold post
  rw [read_put _ _ _ (small.down (by decide)) small_zero (a.low.down (by omega)) _ _ _ (show Fits b d from sd),
    ite_eq_right (by simp_all)]
  rw [Nest.outside _ _ _ 8 (small.down (by decide)) 0 small_zero (by decide)]
  unfold tagged
  rw [Nest.outside _ _ _ 8 (small.down (by decide)) 0 small_zero (by decide)]
  exact r.other _ ml (fun h=>pl (.inr h))

#print axioms posted
end WordAudit.Pairs.Build
