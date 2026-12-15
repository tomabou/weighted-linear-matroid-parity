import WordFieldReturnStartup
import WordGaugeBitmapCanonical
import WordBootScanInit
namespace WordRAM.FieldCPU.ContactSeed.Returning
open WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape queueBase)
open PortChart.Exit (Harvest)
open PortClip (Live)
open PortTwin.Seed (Form Arrival total)
open StencilClipSpec (agrees)
open FiveBound (width)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilStartup (directory)
open StencilPort (header)
open ContactPeel (afterPeel peelLength bitmapNative bitmapImage bitmapCost)
set_option maxRecDepth 9200
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {l b f n ret A J : Nat}

open Native.Low32.Chrono.Tint.Alumni
open WordRelative.Source (contactAt Reach)
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortController (grand)
open Gift (Charged)
variable {c: Cursor sc u} {L₀:Nat→Nat→Int} {R w K:Nat} {name:Nat→Nat}

open WordRelative.Source (after)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open DonorScan (raiseStart visited)
open ContactPeel (contactFromInstalled installedNumericFee boundConstant)
open WordRAM.Native.Low32.Chrono.Tint
open Native.Bias.Account

open WordBootAuxCPU (atPC)
open WordBootCursor (write write_read)
open PortController (grand)
open WordOrbit.Address (axes)
open WordRelative.Source
set_option maxHeartbeats 2600000
variable {W d halt:Nat}
variable {H Z:File b} {T:TensorBlocks.Table} {p q r:Nat}


def swap19 (X:Ctrl F P) (m:Nat):Ctrl F P:=
  {X with index:=ParityMachine.put X.index 19 m}

theorem raised (C:Codec F f) (X:Ctrl F P) (m:Nat) (room:Small b 19):
    lower b C (swap19 X m)=write (lower b C X) 19 m:=by
  have e:(fun i:Ix b=>idx b ((swap19 X m).index i.val))=
      ParityMachine.put (fun i:Ix b=>idx b (X.index i.val)) (idx b 19) (idx b m):=by
    funext i
    have eq:i=idx b 19 ↔ i.val=19:=by rw [Fin.ext_iff,idx_eq room]
    simp [swap19,ParityMachine.put,eq]
    split <;>rfl
  unfold lower write
  rw [e]
  rfl

theorem held {pr:List Code} (s:Stowed T X c (Alumni.room T u) (Alumni.block T u))
    (live:Live T u S X) (pre:Start pr u (jump X p) n):
    let Y:=swap19 X (physical u.n)
    Live T u S Y ∧ Stowed T Y c (Alumni.room T u) (Alumni.block T u) ∧
    Start pr u (jump Y p) n:=by
  let Y:=swap19 X (physical u.n)
  have h:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have l:header T+1<Alumni.room T u:=by have :=s.low;unfold directory at *;omega
  have lim:Alumni.room T u≤Alumni.block T u:=by have :=s.high;unfold finish at *;omega
  have same (i:Nat) (ne:i≠19):Y.index i=X.index i:=by simp [Y,swap19,ParityMachine.put,ne]
  refine ⟨?_,?_,⟨⟨pre.moves.1,?_⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩⟩
  · apply WordRAM.FieldCPU.Arena.preserve (Y:=tape Y) live _ rfl
    intro i pin
    have top:=s.top
    change i<7 ∨ i=9 ∨ (header T≤i ∧ i<directory T u.n+physical u.n*9) ∨ X.index (header T+1)≤i at pin
    exact same i (by omega)
  · apply s.held
    · intro i lo _;exact same i (by omega)
    exact Nat.le_of_eq (same _ (by omega)).symm
  intro i
  change Y.index i≤n
  by_cases k:i=19
  · subst i
    rw [show Y.index 19=physical u.n by simp [Y,swap19,ParityMachine.put],←live.live.dim]
    exact pre.moves.2 _
  rw [same i k];exact pre.moves.2 _

theorem lowWitness (legal:u.Legal) (s:Charged c H Z L₀ R w K)
    (room:Small b (2000*grand u+10)):
    ∃buf,WordOrbit.Raw.LowBank sc (grand u) (after c).book buf:=by
  let N:=physical u.n
  let x:=after c
  let G:=grand u
  let n:=Low32.Flat.steps x.book (axes x)
  have s₀:=Return.sizes c
  have s₁:=s₀.bound
  have s₂:=s₀.split
  have hi:n≤10*G:=by
    unfold n Low32.Flat.steps x G
    rw [Return.cs,Return.total];omega
  have l:N≤128*G:=(WordAudit.sizes legal).2.2
  have wide:Small b (N+1+n):=room.down (by unfold G at *;omega)
  let ρ : Env b:=fun j=>word b (match j with
    | .labels=>1 | .scale=> -1 | .outer=>↑(N+1) | .ti=>n | .inner=>↑(G+1)
    | .tj=>x.book.cs.length | .terms=>(axes x).length | _=>0)
  have len:(axes x).length≤n:=Nat.le_add_left _ _
  have cuts:x.book.cs.length≤n:=by unfold n Low32.Flat.steps;omega
  have a:=s.reg.fixed.space
  have reg:Low32.Flat.Regime ρ x.book (axes x) G (N+1):=
    ⟨⟨⟨decode s.reg.fixed.one.fit,decode s.reg.fixed.neg.fit,a⟩,
          decode (nat_fits (wide.down (by omega))),decode (nat_fits (wide.down (by omega))),
          decode (nat_fits (room.down (by unfold G;omega)))⟩,
       decode (nat_fits (wide.down (by omega))),decode (nat_fits (wide.down (by omega))),
       wide,by omega⟩
  obtain ⟨h,_,_,_,_,_,bank,_⟩:=Low32.Flat.stored (WordRelative.Source.cycle c).2.2.2.2.1 s.index reg s.prices
  exact ⟨_,bank⟩

#print axioms lowWitness
#print axioms held

end WordRAM.FieldCPU.ContactSeed.Returning

