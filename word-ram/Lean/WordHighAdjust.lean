import WordHighArchiveRun
import WordHighPublish
import WordHighAtom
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

open WordOrbit.Packed (Dense)
open PortController (span)
open Low32.Flat (Index key)
variable {h g y:Mem b} {ρ:Env b}


open WordRelative.Signed (interiorTag exposed)
theorem feeIdle (en:Enabled T sc u x) (md:d∈axes x) (p:WordOrbit.raw x.line d=.idle):
    Tiny sc u 12 (x.book.p d):=by
  have a:=en.reached.authorized.1
  by_cases cov:∃k∈x.book.cs,x.book.sets k d=true
  · have t:Tiny sc u 4 (x.book.p d):=interiorTag a.state.toRoundInvariant md cov
    exact t.mono (by decide)
  have clear:x.line.desk.s.g.role d=.idle ∧ boss x d=d:=by
    unfold WordOrbit.raw at p
    unfold boss
    cases e:x.line.mark (x.line.desk.s.g.block d) with
    | none=>exact ⟨by simpa [e] using p,rfl⟩
    | some j=>
      obtain ⟨k,mk,_,s⟩:=a.state.mounted.st.ports.top _ _ e
      have eq:d=j:=by
        by_contra ne;exact cov ⟨k,mk,(s _ md).mpr ⟨rfl,ne⟩⟩
      subst j
      exact ⟨by simpa [e] using p,rfl⟩
  obtain ⟨_,_,_,eq⟩:=WordOrbit.Raw.Affine.center a md clear.1
  rw [clear.2] at eq
  rw [←eq]
  exact exposed en.big en.even en.legal en.reached md clear.1

def offsetOps:List (Expr×Expr):=
  [(.zero,.reg .labels),(.load .gram (lit 13) (.reg .old) (lit 4),.reg .scale),
    (.load .gram (lit 13) (.reg .old) .zero,.reg .scale)]

def adjust:=Bias.edit 3 offsetOps 1 1

theorem offsetTape (cfg:Bias.Published D d m) (ar:Archived D.main initial base N)
    (mk:k∈initial.book.cs) (e:initial.book.stalk k=d) (lt:d+1<N)
    (paid:get D.main .gram 13 (d+1) 0=i):
    Feed D offsetOps (legs true 0 (receipt base initial d) i):=by
  have neg:=Bias.readReg cfg.fixed.neg (by decide) (by decide)
  have val:=ar.whereAt d lt
  rw [ite_eq_left (show ∃k∈initial.book.cs,initial.book.stalk k=d from ⟨k,mk,e⟩)] at val
  refine .cons (fun _ _=>⟨1,zero_read,by decide⟩) (Bias.readReg cfg.fixed.one (by decide) (by decide))
    (.cons ?_ neg (.cons ?_ neg .nil))
  · intro B s
    have a:=s.const cfg.fixed
    have src:atReg B.env .old (d+1:Nat):=(s.env .old (by decide) (by decide)).trans cfg.src
    have saved:get B.main .gram 13 (d+1) 4=receipt base initial d:=by unfold get;rw [s.tape];exact val
    rw [←saved]
    exact ⟨38,.load (a.literal 13 (by decide)) (var_read src) (a.literal 4 (by decide)),by decide⟩
  intro B s
  have a:=s.const cfg.fixed
  have src:atReg B.env .old (d+1:Nat):=(s.env .old (by decide) (by decide)).trans cfg.src
  have saved:get B.main .gram 13 (d+1) 0=i:=by unfold get;rw [s.tape];exact paid
  rw [←saved]
  exact ⟨30,.load (a.literal 13 (by decide)) (var_read src) zero_read,by decide⟩

theorem adjustAt (s:Bank sc u initial V M dec m base)
    (past:Enabled T sc u initial) (en:Enabled T sc u x)
    (bank:LowBank sc (grand u) initial.book buf)
    (cover:WordRoll.Covers dec (grand u))
    (md:d∈axes x) (p:WordOrbit.raw x.line d=.idle)
    (mk:k∈initial.book.cs) (e:initial.book.stalk k=d)
    (src:Resident sc (Ground u) V M dec m i (x.book.p d))
    (wt:WordSize.Axis.Integers sc u n) (fit:3*maxPrice u n≤K)
    (front tail:List Code) (pc:Small b (front.length+22))
    (tab:TripleTable D V M m r w K) (cfg:Bias.Published D d m)
    (ar:Archived D.main initial base N) (lt:d+1<N)
    (paid:get D.main .gram 13 (d+1) 0=i)
    (room:RoomFor b 3 1 K w 1 1) (sm:Small b (m+1)):
    ∃E q V' M',Run C I (front++adjust++tail) (atPC σ D front.length)
      (.step (atPC σ E (front.length+23))) q ∧ q≤2146+Dynamic.fee r w m 3 ∧
      TripleTable E V' M' (m+1) r w K ∧ Bias.Published E d (m+1) ∧
      E.main .gram=(put D.main .gram 13 (d+1) 3 m) .gram ∧
      Offset sc u initial buf V' M' dec (m+1) m d (x.book.p d) ∧ Intact V M m V' M':=by
  obtain ⟨out,v,rul,slot⟩:=offsetRule s past.reached.authorized.1 bank cover mk e src (feeIdle en md p)
    (centerBound past en wt mk e md fit)
  have tape:=offsetTape cfg ar mk e lt paid
  obtain ⟨E,q,go,cost,s,u,e⟩:=Bias.mutate3 (es:=offsetOps) (C:=C) (I:=I) (σ:=σ)
    front tail pc tab (d':=3) (by decide) cfg rul room sm (by simp [legs]) tape
  exact ⟨E,q,_,_,go,cost,s,u,e,slot,fun l lt=>⟨before _ _ lt,before _ _ lt⟩⟩

#print axioms adjustAt
end WordRAM.Native.Centers
