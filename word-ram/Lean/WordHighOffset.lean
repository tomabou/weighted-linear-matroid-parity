import WordHighBank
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


open Low32.Flat (atAxis key_mem)
open Low32.Ingest (dir)
open WordRAM.Native.Dynamic (Feed Exact Same)
open Reentry (Chart)
variable {base start N : Nat} {D E : File b} {e e' : Expr} {z : Int}

open WordRoll.Buckets (ReadyAt Core expression walk nextReg)
open WordBootAuxCPU (jumpAt)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {J:File b} {v:Coord→Int} {args:Terms Nat} {dest:Nat}

open WordOrbit.Raw (LowBank Stable atMark fixedMask stalkUnique)
open WordOrbit.Raw.Affine (oldTip oldTip_exact commonRow small interior boss)
open WordClockMin (role hgt)
open WordAudit.Anchor (extract_center)
variable {buf : Nat→Nat→Int} {α β γ : Nat→Int} {initial : Sheet F P}
  {V' : Store} {M' : Nat→Int} {d : Nat}

theorem zeroRow (zero:Resident sc (Ground u) V M dec m 0 0)
    (cover:WordRoll.Covers dec (grand u)) :
    Piece sc (Ground u) 0 (M 0) (fun _=>0) ∧ V 0=fill dec (fun _=>0) := by
  have t:Tagged sc (Ground u) 0 (fun _=>0):=by
    rw [Tagged,ParityChain.code_zero _ _ (fun _ _ => rfl),ParityPriceRead.Enc,IntModule.zero_zsmul]
    change ((0:P)+0)+(0+0)=0
    grind
  exact ⟨⟨t,zero.main⟩,zero.exactAux ⟨t,fun _=>by dsimp;omega⟩
    (fun c j e=>List.mem_range.mpr (cover c j e))⟩

def joinedRow (initial:Sheet F P) (buf:Nat→Nat→Int) (n d:Nat) (p:Nat→Int) :=
  fun l=> -(commonRow initial buf n (oldTip initial d) l+p l)

def centerValue (initial:Sheet F P) (d:Nat) (Y:ParityPrice.Lex P):=
  -(charge initial (oldTip initial d)+Y)

structure Offset (sc:Scalars P) (u:Input F P) (initial:Sheet F P)
    (buf:Nat→Nat→Int) (V:Store) (M:Nat→Int) (dec:Coord→Option Nat)
    (m idx d:Nat) (Y:ParityPrice.Lex P) : Prop where
  active:idx<m
  main:(mainAxis sc).R (centerValue initial d Y) (M idx)
  data:∃p, Tagged sc (Ground u) Y p ∧ (∀l,-12≤p l ∧ p l≤12) ∧
    V idx=fill dec (joinedRow initial buf (grand u) d p)

theorem Offset.keep (s:Offset sc u initial buf V M dec m i d Y)
    (e:Intact V M m V' M') (le:m≤n) :
    Offset sc u initial buf V' M' dec n i d Y := by
  refine ⟨Nat.lt_of_lt_of_le s.active le,?_,?_⟩
  · rw [(e i s.active).2];exact s.main
  rw [(e i s.active).1];exact s.data

def receipt (base:Nat) (initial:Sheet F P) (d:Nat) := base+oldTip initial d

theorem offsetRule (s:Bank sc u initial V M dec m base)
    (a:Ready sc u initial) (bank:LowBank sc (grand u) initial.book buf)
    (cover:WordRoll.Covers dec (grand u))
    (mk:k∈initial.book.cs) (val:initial.book.stalk k=d)
    (src:Resident sc (Ground u) V M dec m i Y) (tiny:Tiny sc u 12 Y)
    (sm:(mainAxis sc).Small K (centerValue initial d Y)) :
    ∃z v,Rule V M m K 1 (legs true 0 (receipt base initial d) i) 1 1 z v ∧
      Offset sc u initial buf (putAt V m v) (putAt M m z) dec (m+1) m d Y := by
  let p:=receipt base initial d
  have p₀:oldTip initial d=tip initial.book k:=oldTip_exact a mk val
  obtain ⟨first,va⟩:=zeroRow s.zero cover
  have ch:p<m ∧ Piece sc (Ground u) (charge initial (oldTip initial d)) (M p)
      (commonRow initial buf (grand u) (oldTip initial d)) ∧
      V p=fill dec (commonRow initial buf (grand u) (oldTip initial d)):=by
    unfold p receipt
    rw [p₀]
    exact s.anchored a bank cover mk ((dk a).both mk).1 (atChild a mk (.inl rfl))
  obtain ⟨hp,second,vb⟩:=ch
  obtain ⟨γ,last,vc,cc⟩:=(Row.mk src tiny).physical (by decide) cover
  have row:=(first.add second.neg).add last.neg
  rw [show 0+ -charge initial (oldTip initial d)+ -Y=centerValue initial d Y by
      unfold centerValue;grind only] at row
  let D:=joinedRow initial buf (grand u) d γ
  let z:=M 0+ -M p+ -M i
  have lim (l:Nat) : -16≤D l ∧ D l≤16:=by
    have:=small initial buf (grand u) (oldTip initial d) l;have:=cc l
    unfold D joinedRow;omega
  have li:=src.live
  have lo:=s.zero.live
  change ∃z v,Rule V M m K 1 (legs true 0 p i) 1 1 z v ∧ _
  refine ⟨z,fill dec D,⟨?_,?_,?_,sm.bound row.main,?_,by decide,by decide⟩,?_⟩
  · simp [legs,li,lo,hp,sign]
  · simp [legs,WordGram.row,z,sign];omega
  · intro c
    rw [show combination V (legs true 0 p i) c=V 0 c+ -V p c+ -V i c by
          simp [legs,combination,sign];omega,va,vb,vc]
    cases e:dec c <;>simp [fill,e,D,joinedRow];omega
  · intro c
    cases e:dec c with
    | none=>simp [fill,e]
    | some l=>have:=lim l;simp only [fill,e,Option.map_some,Option.getD_some];omega
  exact ⟨by omega,by simp [putAt,z];exact row.main,γ,last.aux,cc,by simp [putAt,D]⟩

theorem centerBound (past:Enabled T sc u initial) (en:Enabled T sc u x)
    (wgt:WordSize.Axis.Integers sc u n) (mk:k∈initial.book.cs) (val:initial.book.stalk k=d)
    (live:d∈axes x) (fit:3*maxPrice u n≤K) :
    (mainAxis sc).Small K (centerValue initial d (x.book.p d)) := by
  have tp:=priceBound past wgt mk ((dk past.reached.authorized.1).both mk).1
  have px:=(WordSize.localBound en.big en.even en.legal wgt en.reached).1.raw d live
  rw [centerValue,oldTip_exact past.reached.authorized.1 mk val]
  exact (tp.add px).neg.mono (by omega)

#print axioms offsetRule
#print axioms centerBound
end WordRAM.Native.Centers
