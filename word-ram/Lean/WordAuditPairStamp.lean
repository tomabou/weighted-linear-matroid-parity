import WordAuditPairDraft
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

variable {e₂ e₃:Expr}
def at8 (j:Nat) (e:Expr):Expr:=.load .gram (lit 8) (lit j) e

def Gets (h:Mem b) (ρ:Env b) (e:Expr) (v:Int):Prop:=∀a,Frame h a→Reads a ρ e v

theorem Gets.shift (g:Gets h ρ e v) (a:Frame h a'):Gets a' ρ e v:=fun _ f=>g _ (a.trans f)

theorem countLit (z:Nat) (sz:z≤33) : load (lit z)=1+2*(z:Int).natAbs:=by
  revert z;decide

theorem Gets.lane (c:Const ρ) (g:Gets h ρ e i)
    (lt:j≤33) (ok:j≠0 ∧ j≠9 ∧ j≠26) (val:get h .gram 8 j i=v):
    Gets h ρ (at8 j e) v:=by
  intro a f
  obtain ⟨n,r,s⟩:=g _ f
  rw [←val,←f.block 8 (c.space.down (by decide)) j (c.space.down (by omega)) (.inr ok)]
  refine ⟨_,.load (c.literal _ (by decide)) (c.literal _ (by omega)) r,?_⟩
  rw [at8,load,show load (lit 8)=17 from rfl,
    countLit j lt]
  omega

def paint (e:Expr) (B:Bool):Cmd:=
  .store .gram (lit 8) (lit 26) (at8 13 e) (if B then .add (at8 14 e) (.reg .labels) else .zero)

theorem colored (c:Const ρ) (r:Aim h s name N) (mi:i∈s.desk.shelf.axes)
    (g:Gets h ρ e i) (B:Bool) :
    ∃n,Exec h ρ (paint e B) (tagged h s name i B) n ∧ n≤180+2*load e:=by
  obtain ⟨u,x,m⟩:=(g.lane c (by decide) (by decide) (r.decode _ mi).fwd) h (.refl h)
  rw [at8,load,show load (lit 8)=17 from rfl,countLit 13 (by decide)] at m
  unfold paint tagged
  cases B
  · exact ⟨_,.store (c.literal _ (by decide)) (c.literal _ (by decide)) x zero_read,
      by norm_num;omega⟩
  have read:Reads h ρ (.add (at8 14 e) (.reg .labels)) (mark s i):=by
    rw [show mark s i=(Chrono.Decode.side s i:Int)+1 from by simp [mark,Chrono.Decode.side];split<;>decide]
    exact ((g.lane c (by decide) (by decide) (r.decode _ mi).row) h (.refl h)).added (.reg c.one)
      (by unfold Chrono.Decode.side;split<;>exact r.lit.down (by decide))
  obtain ⟨p,y,l⟩:=read
  rw [load,at8,load,load,show load (lit 8)=17 from rfl,countLit 14 (by decide)] at l
  exact ⟨_,.store (c.literal _ (by decide)) (c.literal _ (by decide)) x y,by norm_num;omega⟩

def stamp (i j d:Expr):Cmd:=
  .both (.both (paint i true) (.store .gram (lit 8) (lit 9) i j))
    (.store .gram (lit 8) .zero i d)

theorem stamped (c:Const ρ) (r:Aim h s name N) (mi:i∈s.desk.shelf.axes)
    (x₁:Gets h ρ e i) (x₂:Gets h ρ e₁ j) (x₃:Gets h ρ e₂ d):
    ∃n,Exec h ρ (stamp e e₁ e₂) (post h s name i j d) n ∧ n≤240+4*load e+load e₁+load e₂:=by
  obtain ⟨n,col,l⟩:=colored c r mi x₁ true
  have f:Frame h (tagged h s name i true):=(Frame.refl h).write (j:=26) (by decide) _ _
  obtain ⟨p,a,r⟩:=x₁ _ f
  obtain ⟨m,b,t⟩:=x₂ _ f
  have g:=f.write (j:=9) (by decide) i j
  obtain ⟨q,y,s⟩:=x₁ _ g
  obtain ⟨z,v,d⟩:=x₃ _ g
  exact ⟨_,.both (.both col (.store (c.literal _ (by decide)) (c.literal _ (by decide)) a b))
    (.store (c.literal _ (by decide)) zero_read y v),by norm_num;omega⟩

#print axioms stamped
end WordAudit.Pairs.Build
