import WordRenewRoom
import WordColdSigned
import WordColdStock
import WordFieldSeedRestart
import WordGiftSnapshot
import WordGaugeClone
import WordGiftWatermark
import WordColdRows
import WordColdPad
import WordHighRooted
import WordTurnAccount
import WordRollStrip

namespace WordRenewRoom
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordSize (maxPrice)
open PortController (grand)
open WordAudit (blockWidth blockDims)

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] {u : Input F P}

theorem sextuple {d W cold : Nat} (legal : u.Legal) (weights : W≤(u.n+2)^d)
    (size : Small cold 5000) :
    let b := WordGlobalWidth.bits cold d u.n
    let w := blockWidth (grand u)
    Linear.RoomFor b 6 1 (cap u W) w 1 1 := by
  let b := WordGlobalWidth.bits cold d u.n
  let w := blockWidth (grand u)
  let n := u.n+2
  have gn : grand u≤2*u.n := by
    have h := legal.2.1
    unfold grand ParityPriceDigits.count Input.n at *
    omega
  have gp : 1≤grand u := by have h:=legal.1;unfold grand;omega
  have ⟨w1,_,_,sq⟩ := blockDims gp
  have w8 : w≤8*u.n := by
    have leaf : w≤w*w := Nat.le_mul_of_pos_right w w1
    change w*w≤4*grand u at sq
    omega
  have n2 : 4≤n := by unfold n;have h:=legal.2.1;have h2:=legal.1;unfold Input.n at *;omega
  have np : 1≤n := by omega
  have m1 : 6*grand u≤n^3 := by
    have q := Nat.mul_le_mul_right n (show 16≤n*n from Nat.mul_le_mul n2 n2)
    rw [show n^3=n*n*n by ring]
    unfold n at *
    omega
  have a := WordGlobalWidth.cut (cold:=cold) legal weights 4 (by decide)
  have b' := WordGlobalWidth.address (d:=d) (n:=u.n) (j:=4) size (by decide)
  have nk : 6*cap u W≤(32*maxPrice u W)*n^3 := by
    have z := Nat.mul_le_mul_left (32*maxPrice u W) m1
    unfold cap
    convert z using 1
    ring
  have pad : 9216*w+64≤5000*n^3 := by
    have z := Nat.mul_le_mul_right n (show 16≤n*n from Nat.mul_le_mul n2 n2)
    rw [show n^3=n*n*n by ring]
    unfold n at *
    omega
  have hsum : 6*cap u W+9216*w+64 < 2^b := by
    change (32*maxPrice u W)*n^4<2^b at a
    change 5000*n^4<2^b at b'
    have v : n^3*2≤n^4 := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have aa := Nat.mul_le_mul_left (32*maxPrice u W) v
    have bb := Nat.mul_le_mul_left 5000 v
    rw [show (32*maxPrice u W)*(n^3*2)=2*((32*maxPrice u W)*n^3) by ring] at aa
    rw [show 5000*(n^3*2)=2*(5000*n^3) by ring] at bb
    omega
  have s:Small b (6*cap u W+9216*w+64):=hsum
  have c (z : Nat) (le : z≤64) : Small b z := s.down (by omega)
  have one := nat_fits (c 1 (by decide))
  refine ⟨c _ (by decide),c _ (by decide),one,one,one,s.down (by omega),s.down (by omega),
    c _ (by decide),s.down ?_,⟨s.down ?_,s.down ?_,s.down ?_⟩⟩
  all_goals try unfold gramMax
  all_goals omega
#print axioms sextuple
end WordRenewRoom












namespace WordRAM.Native.Birth.Cold
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before Resident)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
open WordRelative WordRelative.Signed WordRelative.Source
open WordPairMachine WordForest25 ForestLine.Executable WordRadixTrace WordTags
open Alarm (Ground Label)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}


variable {C:Codec F f} {I:InputROM b f} {σ:State b f} {T:TensorBlocks.Table}
  {A:Sheet F P} {limit W base p N:Nat} {R:Nat→Nat} {Y:File b}


open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult.Track.Flow.Grow (digits)
open Centers (Intact)


open Centers (Control Archived)
open Bias.Pay.Cycle (Rooted Fixed assignedAt)
open PortBill (physical)
open Reentry (ReadyFile)

open Bias.Account
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Marker (Stored)
open Low32.Salary.Roster.Journal (Placed)
open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing preserveFlags)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Bias.Pay.Cycle (ArchiveFrame donor labelAtRow)
open Consult.Cross (Light)
open WordOrbit.Raw (plus)

theorem budget (en:Enabled T sc u A):spent u A≤50000000*(grand u*grand u*highWidth u):=by
  let G:=grand u
  let w:=blockWidth G
  let r:=blockCount G
  obtain ⟨gp,_,nle⟩:=WordAudit.sizes en.legal
  obtain ⟨ok,_,_,_,_,act⟩:=en.reached.authorized
  have dim : (axes A).length≤6*grand u:=(ok.state.bounded act).2
  have len:(plus A).length≤(axes A).length:=List.length_filter_le _ _
  have eq:=totalColumns u en.even
  have ⟨lo,le,_,sq⟩:=WordAudit.blockDims gp
  have ss:=le_trans (Nat.mul_le_mul_right _ le) sq
  have ws : w≤4*G := le_trans (Nat.le_mul_of_pos_left _ lo) sq
  have ro: row u≤8*G:=by unfold row start shift G;omega
  have tot:total u≤11*G:=by unfold total G at *;omega
  have rw : r≤w:=le
  have gw : G≤G*w:=Nat.le_mul_of_pos_right _ lo
  have up : G*w≤G*G*w:=Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ gp)
  have tax (m k:Nat) (a:m≤11*G) (p:k=3 ∨ k=6):Dynamic.fee r w m k ≤ 20000*(G*w):=by
    have cost : layerCost w m k+3≤14000*G:=by
      unfold layerCost digitFee offFee entryFee diagFee quadCost
      rcases p with rfl|rfl <;>omega
    have work : r*(layerCost w m k+3) ≤14000*(G*w):=
      Nat.le_trans (Nat.mul_le_mul rw cost) (by apply Nat.le_of_eq;ring)
    unfold Dynamic.fee Linear.primFee insertCost
    omega
  have strip:Repack.Strip.fee r w (row u+1) ≤1000*(G*w):=by
    have rw' : r*(4+w*8+3)≤50*(G*w):=
      Nat.le_trans (Nat.mul_le_mul rw (show 4+w*8+3≤50*G by unfold G at *;omega))
        (by apply Nat.le_of_eq;ring)
    have rr : r*(4+(row u+1)*8+3)≤88*(G*w):=
      Nat.le_trans (Nat.mul_le_mul rw (show 4+(row u+1)*8+3≤88*G by unfold G at *;omega))
        (by apply Nat.le_of_eq;ring)
    unfold Repack.Strip.fee Repack.Strip.charge
    omega
  have r₁ : Centers.fee r w (total u) ≤25000*(G*w):=by
    have:=tax _ _ tot (.inl rfl)
    unfold Centers.fee
    unfold G at *
    omega
  have batch : span u * Centers.fee r w (total u)≤50000*(G*G*w):=
    Nat.le_trans (Nat.mul_le_mul (show span u≤2*G by unfold G;omega) r₁)
      (by apply Nat.le_of_eq;ring)
  have senders:(plus A).length*price u≤24000000*(G*G*w):=by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (len.trans dim))
    change 6*G*(4000000*(G*w))≤24000000*(G*G*w)
    apply Nat.le_of_eq;ring
  have first:=tax (row u) 6 (by omega) (.inr rfl)
  unfold spent overhead cashAt Centers.Batch
  change 2101+Dynamic.fee r w (row u) 6+5+Repack.Strip.fee r w (row u+1)+22+
    (12+span u*Centers.fee r w (total u))+110+42*(physical u.n+1)+14+170*physical u.n+
    (plus A).length*price u≤50000000*(G*G*w)
  unfold G at *
  omega
#print axioms budget
end WordRAM.Native.Birth.Cold














namespace WordRAM.Native.Birth.Cold
open Ordinary ParityCode PortController WordBootWeightSpec WordGram
open WordSize Low32.Seed
open PortChart (Job)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open Lean.Grind
open Low32.Salary.Gather (desc)
open Stitch (putAt before Resident)
open WordRAM.Native.Dynamic (Exact Feed Same)
open WordWide (lit)
open WordRelative WordRelative.Signed WordRelative.Source
open WordPairMachine WordForest25 ForestLine.Executable WordRadixTrace WordTags
open Alarm (Ground Label)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x : Ctrl F P} {L : Nat→Int}
  {J : Job F P} {b f r w m i j n K s k l : Nat}
  {H D : File b} {M : Nat→Int} {V : Store} {v : Coord→Int} {z y : Int} {e d : Expr}


variable {C:Codec F f} {I:InputROM b f} {σ:State b f} {T:TensorBlocks.Table}
  {A:Sheet F P} {limit W base p N:Nat} {R:Nat→Nat} {Y:File b}


open WordAudit (blockWidth blockCount)
open Repack.Strip (blank)
open Consult.Roster (Slot)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult.Track.Flow.Grow (digits)
open Centers (Intact)


open Centers (Control Archived)
open Bias.Pay.Cycle (Rooted Fixed assignedAt)
open PortBill (physical)
open Reentry (ReadyFile)

open Bias.Account
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Marker (Stored)
open Low32.Salary.Roster.Journal (Placed)
open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing preserveFlags)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Bias.Pay.Cycle (ArchiveFrame donor labelAtRow)
open Consult.Cross (Light)
open WordOrbit.Raw (plus)

open WordGlobalWidth (bits small_up room_up)
open WordRenewRoom (cap sextuple sufficient)
variable {d cold top : Nat}

theorem native (ok:Good T sc u (boot T sc u)) (en:Enabled T sc u (seed ok).x)
    (orig:First ok L (WordBootWarmBudget.K u.g W) H) (dir:Directory H.main u (seed ok).x)
    (input:weightsOK u sc L) (bounded:∀i<u.g,(L i).natAbs≤W)
    (weights:W≤(u.n+2)^d) (mem:Small cold 5000) (le:bits cold d u.n≤b)
    (num:Probe.index σ 19=physical u.n)
    (flag:Flags H.main (physical u.n) (seed ok).x.line.desk)
    (mark:Stored H.main (seed ok).x.line)
    (act:Present H.main (physical u.n) (axes (seed ok).x))
    (ord:Placed H.main (seed ok).x) (nums:Numbers H.main (seed ok).x top)
    (front tail:List Code) (pc:Small b (front.length+115)):
    ∃D z V M m,Run C I (front++program front.length++tail) (atPC σ H front.length)
       (.step (atPC σ D (front.length+116))) z ∧ z≤50000000*(grand u*grand u*highWidth u) ∧
       Goods T sc u (seed ok).x H D V M m (cap u W) top:=by
  have l:=en.legal
  have room:=room_up (sextuple l weights mem) le
  have mx:WordBootWarmBudget.K u.g W≤cap u W:=(sufficient l W).1
  have lim:2*(2*(u.g*W)+2)≤cap u W:=by unfold WordBootWarmBudget.K at mx;omega
  have gp:0<u.g:=by have:=l.1;have:=l.2.1;unfold Input.n at *;omega
  have full:=Launch.weightBound bounded (room.slot.down (by omega)) gp
  obtain ⟨cost,hi⟩:=Seeds.funded l weights mem
  have funded:Seeds.Room b (highWidth u) (cap u W) (highRows u)
      (2000*grand u+10) (price u):=
    ⟨room_up cost.full le,room_up cost.split le,small_up cost.cap le,cost.tariff⟩
  have ints:WordSize.Axis.Integers sc u W:=fun i hi=>⟨L i,input i hi,bounded i hi⟩
  have addr:=WordAudit.sizes l
  obtain ⟨D,j,V,M,m,run,pay,g⟩:=signed (C:=C) (I:=I) ok en orig dir input mx full.2 lim
    room funded ints hi num (funded.cap.down (by omega)) (funded.cap.down (by omega))
    flag mark act ord nums front tail pc
  exact ⟨D,j,V,M,m,run,pay.trans (budget en),g⟩
#print axioms native
end WordRAM.Native.Birth.Cold
