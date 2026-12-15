import WordHighAnchor
namespace WordRAM.Native.Centers
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open WordRelative.Source
open WordWide (lit)
open Ordinary WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open FieldCPU.Gift (Charged)
open Low32 (Const)
open WordRoll.Buckets (shiftEnd shiftStart)
open Low32.Salary.Carry (remaining)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1500000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {r w b m k K : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {prog : List Code}
  {V : Store} {M : Nat→Int} {A B G : File b} {L : Nat→Nat→Int}


open Reopen
open Reopen.Gauge (Docket)
open Reopen.Gauge.Spine (depths)
open Low32.Flat (top key_mem paid pay prior)
open WordOrbit.Address (axes)
open WordOrbit.Raw (relPrice)
open WordOrbit.Raw.Affine (charge)
open WordRelative.Signed (Tiny)
open WordAudit.Anchor (ascend atChild Tight)
open WordRelative (Tagged)
variable {i j p q t : Nat} {W : Books P} {x : Sheet F P}



open Alarm (Label Ground)
open Stitch (Resident putAt before)
open Linear (Rule RoomFor)
open WordSize (mainAxis maxPrice)
open WordOrbit.Address (axes)
open ParityPrice
variable {X Y Z U:ParityPrice.Lex P} {dec:Coord→Option Nat} {a:Bool} {n:Nat}


def sign (a:Bool):Int := if a then -1 else 1
def orient (a:Bool) (X:ParityPrice.Lex P) := if a then -X else X
def legs (a:Bool) (i j k:Nat) : Terms Nat := [(i,1),(j,sign a),(k,-1)]

structure Row (sc:Scalars P) (u:Input F P) (V:Store) (M:Nat→Int)
    (dec:Coord→Option Nat) (m i:Nat) (X:ParityPrice.Lex P) (d:Int) : Prop where
  data:Resident sc (Ground u) V M dec m i X
  tiny:Tiny sc u d X

theorem Row.mono {d e:Int} (r:Row sc u V M dec m i X d) (le:d≤e):
    Row sc u V M dec m i X e:=⟨r.data,r.tiny.mono le⟩

theorem Row.physical {d:Int} (r:Row sc u V M dec m i X d) (le:d≤12)
    (cover:WordRoll.Covers dec (grand u)) :
    ∃ α,Piece sc (Ground u) X (M i) α ∧ V i=fill dec α ∧ ∀l,-d≤α l ∧ α l≤d := by
  obtain ⟨α,t,b⟩:=r.tiny
  exact ⟨α,⟨t,r.data.main⟩,r.data.exactAux ⟨t,fun l=>by have:=b l;omega⟩
    (fun c j e=>List.mem_range.mpr (cover c j e)),b⟩

theorem rowRule (p:Row sc u V M dec m i X 8) (s:Row sc u V M dec m j Y 4)
    (t:Row sc u V M dec m k Z 4) (eq:U=X+orient a Y-Z)
    (sm:(mainAxis sc).Small K U) (cover:WordRoll.Covers dec (grand u)) :
    ∃z v, Rule V M m K 1 (legs a i j k) 1 1 z v ∧
      Label sc (Ground u) (putAt V m v) (putAt M m z) dec (m+1) m U := by
  obtain ⟨α,first,va,ca⟩:=p.physical (by decide) cover
  obtain ⟨β,second,vb,cb⟩:=s.physical (by decide) cover
  obtain ⟨γ,last,vc,cc⟩:=t.physical (by decide) cover
  have y:Piece sc (Ground u) (orient a Y) (sign a*M j) (fun l=>sign a*β l):=by
    cases a
    · simpa [orient,sign] using second
    simpa [orient,sign] using second.neg
  have row:=(first.add y).add last.neg
  rw [show X+orient a Y+ -Z=U by grind only] at row
  let D:=fun l=>α l+sign a*β l+ -γ l
  let z:=M i+sign a*M j+ -M k
  have lim (l:Nat) : -16≤D l ∧ D l≤16:=by
    have:=ca l;have:=cb l;have:=cc l;cases a <;> simp [D,sign] <;>omega
  have li:=p.data.live
  have lj:=s.data.live
  have lk:=t.data.live
  refine ⟨z,fill dec D,⟨?_,?_,?_,sm.bound row.main,?_,by decide,by decide⟩,?_⟩
  · cases a <;>simp [legs,li,lj,lk,sign]
  · cases a <;>simp [legs,WordGram.row,z,sign] <;>omega
  · intro c
    rw [show combination V (legs a i j k) c=V i c+sign a*V j c+ -V k c by
          cases a <;>simp [legs,combination,sign] <;>omega,va,vb,vc]
    cases e:dec c <;>simp [fill,e,D]
  · intro c
    cases e:dec c with
    | none=>simp [fill,e]
    | some l=>have:=lim l;simp only [fill,e,Option.map_some,Option.getD_some];omega
  exact ⟨⟨by omega,by simpa [putAt,z] using row.main,D,row.aux,lim,by simp [putAt]⟩,by omega⟩

#print axioms rowRule
end WordRAM.Native.Centers
