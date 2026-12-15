import WordContactView
import WordColdBudget
import WordCPUColdHistory
import WordGrowColdFilm
import WordColdSigned
import WordCPUColdAtlas
import WordCPUColdPacket

/-! Actual initial RAM setup after the ordinary Gauss/preorder prefix. -/
namespace WordRAM.FieldCPU.Cold
open Lean.Grind WordRAM Native Ordinary ParityCode ForestLine.Executable PortChart.Exit
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open PortChart.Exit.RoundState.Rotor
open WordRelative.Source (Good boot seed)
open PortController (grand)
open PortBill (physical)
open StencilPort (header)
open StencilStartup (directory)
open RollCode (Tape pack)
open _root_.WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Opening (free dirAt)
open _root_.WordRAM.Native.Low32.Chrono.Tint.Return.Inactive (coldPlan firstRelay)
open WordRAM.Native.Consult.Track.ColdRows (film toll)
open WordRAM.Native.Birth
open WordRAM.Native.Birth.Cold (Goods spent)
open WordRAM.Native.Bias.Account.Seeds (Room)
open WordRAM.Native.Bias.Pay.Cycle (donor labelAtRow)
open WordRAM.Native.Pane.Restart.Plant (whole)
open WordRAM.FieldCPU.Gift.Restore (highWidth highRows)
open WordAudit.Foreign.Weave (emit width)
open WordAudit.Clock.Agenda.Send (Arrival)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 2400000
set_option maxRecDepth 14200
set_option linter.unusedSectionVars false

def setupCode (T : TensorBlocks.Table) (p : Nat) : List Code :=
  coldPlan T ++ (film T (p+4) ++
    (Birth.Cold.program (p+86) ++ emit (WordRAM.Native.Pane.Restart.Plant.whole (header T)) (p+202)))
def doneAt (T : TensorBlocks.Table) (p : Nat) := p+202+width (WordRAM.Native.Pane.Restart.Plant.whole (header T))
def setupFee (T : TensorBlocks.Table) (u : Input F P) (s : Sheet F P) :=
  80+physical u.n*87+toll T u+spent u s+
    WordRAM.Native.Pane.Restart.Plant.fee (physical u.n) (grand u)

theorem setupLen (T:TensorBlocks.Table) (p:Nat) :
    (setupCode T p).length=202+width (WordRAM.Native.Pane.Restart.Plant.whole (header T)):=by
  unfold setupCode
  simp only [List.length_append,Consult.Track.ColdRows.filmLen,Birth.Cold.lengthProgram,WordAudit.Foreign.Weave.span]
  have h:(coldPlan T).length=4:=rfl
  omega

theorem setupDone (T:TensorBlocks.Table) (p:Nat):
    p+(setupCode T p).length=doneAt T p:=by
  rw [setupLen,doneAt,Nat.add_assoc]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {T : TensorBlocks.Table} {ok : Good T sc u (boot T sc u)}
  {b f n W L K B : Nat} {C : Codec F f} {I:InputROM b f} {H:File b}
  {x : Ctrl F P} {X : Tape F} {S : FiveStore.Store F} {weights : Nat→Int}

theorem initialBodyCore (front back : List Code) (en : Enabled T sc u (seed ok).x)
    (first : First ok weights L H)
    (cash : Low32.Salary.Cash.Live sc H.main (grand u) (free u) (seed ok).x (dirAt u))
    (rawDir : Birth.Cold.Directory H.main u (seed ok).x)
    (table : Low32.Chrono.Relay.Table H.main)
    (start : Start (front++setupCode T front.length++back) u (pack x X front.length) n)
    (dir : Pane.Directory b n (directory T u.n) (physical u.n) X (seed ok).x.line id)
    (buf : StencilRelink.Buffer T S (physical u.n) (FiveBound.width u.n) (directory T u.n) X)
    (geo : WordField.Model (seed ok).x.line id (PortController.span u) S)
    (sealKeep : Seal.kept (directory T u.n) (physical u.n) u X)
    (high : directory T u.n+physical u.n*physical u.n≤X.ix (header T+1))
    (blank : x.result=[]) (endPC : doneAt T front.length≤n)
    (limit : (front++setupCode T front.length++back).length≤n)
    (space : Small b (n+WordRAM.Native.Pane.Restart.Plant.fee (physical u.n) (grand u)))
    (six : Small b 66)
    (input : WordBootWeightSpec.weightsOK u sc weights)
    (up : L≤K) (caps : ∀j,(Launch.ext u weights j).natAbs≤B) (twice : 2*B≤K)
    (safe : Linear.RoomFor b 6 1 K (highWidth u) 1 1)
    (room : WordRAM.Native.Bias.Account.Seeds.Room b (highWidth u) K (highRows u) (2000*grand u+10) (Birth.Cold.price u))
    (ints : WordSize.Axis.Integers sc u W) (mx : 2*WordSize.maxPrice u W≤K) :
    let prog:=front++setupCode T front.length++back
    ∃t q m,Run C I prog (state C H (pack x X front.length)) (.step t) q ∧
      q≤setupFee T u (seed ok).x ∧ m≤46*grand u+2 ∧
      Arrival C prog T sc u (doneAt T front.length) K (seed ok).x t m
        (n+WordRAM.Native.Pane.Restart.Plant.fee (physical u.n) (grand u)) := by
  intro prog
  let p:=front.length
  let N:=physical u.n
  let D:=directory T u.n
  let f₁:=front++coldPlan T
  let f₂:=f₁++film T (p+4)
  let f₃:=f₂++Birth.Cold.program (p+86)
  let rest₃:=emit (WordRAM.Native.Pane.Restart.Plant.whole (header T)) (p+202)++back
  let rest₂:=Birth.Cold.program (p+86)++rest₃
  let rest₁:=film T (p+4)++rest₂
  have eq₁:prog=front++coldPlan T++rest₁:=by unfold prog setupCode rest₁ rest₂ rest₃ p; simp only [List.append_assoc]
  have eq₂:prog=f₁++film T (p+4)++rest₂:=by rw [eq₁];unfold f₁ rest₁;simp only [List.append_assoc]
  have eq₃:prog=f₂++Birth.Cold.program (p+86)++rest₃:=by rw [eq₂];unfold f₂ rest₂;simp only [List.append_assoc]
  have eq₄:prog=f₃++emit (WordRAM.Native.Pane.Restart.Plant.whole (header T)) (p+202)++back:=by rw [eq₃];unfold f₃ rest₃;simp only [List.append_assoc]
  have pl₁ : f₁.length=p+4 := by unfold f₁;rw [List.length_append];rfl
  have pl₂ : f₂.length=p+86 := by unfold f₂;rw [List.length_append,pl₁,Consult.Track.ColdRows.filmLen]
  have pl₃ : f₃.length=p+202 := by unfold f₃;rw [List.length_append,pl₂,Birth.Cold.lengthProgram]
  have cap : Small b n := space.down (Nat.le_add_right _ _)
  have pc₀ : p+202≤n := Nat.le_trans (Nat.le_add_right _ _) endPC
  have gN : 64≤N := by have a:=en.legal.1;have b:=en.legal.2.1;unfold N physical;omega
  have hh : D+64*N≤X.ix (header T+1) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right N gN) D).trans high
  have nH : D+64*N≤n := hh.trans (start.moves.2 _)
  have size : Small b (N+1) := cap.down (by omega)
  let σ := lower b C (pack x X p)
  have hdr : Probe.index σ (header T)=N := by
    change (idx b (X.ix (idx b (header T)).val)).val=N
    rw [idx_eq (show Small b (header T) from cap.down (by unfold D directory at nH;omega)),buf.live.dim,idx_eq (show Small b N from size.down (by omega))]
  obtain ⟨H₁,r₁,first₁,cash₁,dir₁,hist₁,aux₁,count₁,table₁⟩:=
    firstRelay (codec:=C) (I:=I) (σ:=σ) (H:=H) front rest₁
      (cap.down (by omega)) ok hdr (size.down (by omega)) first table cash rawDir
  rw [←eq₁] at r₁
  have entered : Run C I prog (state C H (pack x X p))
      (.step (state C H₁ (pack x X (p+4)))) (80+N*87) := r₁
  have st₁ : Start prog u (pack x X (p+4)) n :=
    Consult.Track.startAt start (Nat.le_refl _) (by omega)
  have atFilm : At (p+4) (film T (p+4)) prog := ⟨f₁,rest₂,pl₁.symm,eq₂.trans (List.append_assoc ..)⟩
  obtain ⟨Z,G,j,r₂,toll₂,land,growth,links⟩:=Consult.Track.ColdRows.launch C I atFilm en.legal
    st₁ buf dir sealKeep hh (by omega) first₁ cash₁ dir₁ count₁ table₁
  let τ:=lower b C (pack x Z (p+86))
  have read (i : Nat) (small : Small b i) : Probe.index τ i=Z.ix i:=by
    change (idx b (Z.ix (idx b i).val)).val=_
    rw [idx_eq small];exact idx_eq (cap.down (land.start.moves.2 i))
  have ix19:= (read 19 (six.down (by decide))).trans land.dim
  obtain ⟨G',r,V,M,m,step₃,bill₃,goods⟩:=
    Birth.Cold.signed (C:=C) (I:=I) (σ:=τ) ok en growth.first growth.dir input up caps twice safe room ints mx
      ix19 six size growth.flags growth.marker growth.present growth.journal growth.nums
      f₂ rest₃ (cap.down (by rw [pl₂];omega))
  rw [pl₂] at step₃
  have src₃ : Run C I prog (state C G (pack x Z (p+86)))
      (.step (state C G' (pack x Z (p+202)))) r := by
    rw [eq₃]
    exact step₃
  have st₃ : Start prog u (pack x Z (p+202)) n :=
    Consult.Track.startAt land.start (Nat.le_refl _) pc₀
  have hZ : D+64*N≤Z.ix (header T+1):=by rw [land.table _ (by have m:=StencilQuiet.low T;omega)];exact hh
  have atAtlas : Probe.Lines b (p+202) (emit (WordRAM.Native.Pane.Restart.Plant.whole (header T)) (p+202)) prog := by
    refine ⟨cap.down ?_,?_⟩
    · rw [WordAudit.Foreign.Weave.span];exact endPC
    intro i hi
    rw [eq₄]; have loc:=WordBootCell.embedded f₃ (emit (WordRAM.Native.Pane.Restart.Plant.whole (header T)) (p+202)) back i hi
    rw [pl₃] at loc;exact loc
  obtain ⟨Y,k,run₄,bill₄,newStart,buff,atlas,field,keep⟩:=atlasAt (C:=C) (I:=I) (H:=G')
    atAtlas en.legal en.even st₃ land.buffer land.sealKeep hZ endPC space
  let out:=state C G' (pack x Y (doneAt T p))
  have histG : History G.main (seed ok).x.book N :=
    ⟨fun i hi=>(links _ _).trans (hist₁.left i hi),fun i hi=>(links _ _).trans (hist₁.right i hi),hist₁.bound⟩
  have hM := goods.frame.matrix 2 (six.down (by decide)) (by decide)
  have hist : History G'.main (seed ok).x.book N :=
    ⟨fun i hi=>(hM _ _).trans (histG.left i hi),fun i hi=>(hM _ _).trans (histG.right i hi),histG.bound⟩
  have preserve (i:Nat) (h:D+11*N≤i) (l:i<D+16*N):Y.ix i=Z.ix i:=by
    apply keep
    right
    have f:=land.dir.lo
    omega
  have ax : ∀i∈(seed ok).x.line.desk.shelf.axes,i<N := fun i hi =>
    Nat.lt_of_lt_of_le (geo.lt i hi) (by have h:=PortController.totalColumns u en.even;have:=(WordAudit.sizes en.legal).2.1;omega)
  have axisLen:=Consult.Track.ColdRows.capacity ok en.legal
  have dir' := Gift.Restore.raiseDir (WordContactView.directory land.dir ax ax axisLen preserve)
    (Nat.le_add_right _ _) space
  have saved : Seal.kept D N u Y := by
    have a : 36<Seal.slot D N := by unfold Seal.slot D directory;omega
    have b : D+48*N≤Seal.slot D N:=by unfold Seal.slot;omega
    exact ⟨(keep _ (.inr ⟨a,.inr b⟩)).trans land.sealKeep.1,
      (keep (Seal.slot D N+1) (.inr ⟨by omega,.inr (by omega)⟩)).trans land.sealKeep.2⟩
  have ht : Y.ix (header T+1)=X.ix (header T+1) := by
    have a : 36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
    have b : header T+1<D+42*N := by unfold D directory;omega
    exact (keep (header T+1) (.inr ⟨by omega,.inl b⟩)).trans (land.table _ (by omega))
  have arrival := coldPacket (C:=C) en goods.cfg goods.bank goods.root goods.live goods.flags goods.mark hist
    goods.nums dir' buff geo saved newStart atlas blank (limit.trans (Nat.le_add_right _ _))
    (by rw [ht];exact high)
  refine ⟨out,(80+N*87)+(j+(r+k)),m,entered.append (r₂.append (src₃.append run₄)),?_,goods.lim,arrival⟩
  unfold setupFee N
  omega

#print axioms initialBodyCore
theorem initialBody {d cold:Nat} (front back : List Code) (en : Enabled T sc u (seed ok).x)
    (first : First ok weights (WordBootWarmBudget.K u.g W) H)
    (cash : Low32.Salary.Cash.Live sc H.main (grand u) (free u) (seed ok).x (dirAt u))
    (rawDir : Birth.Cold.Directory H.main u (seed ok).x)
    (table : Low32.Chrono.Relay.Table H.main)
    (start : Start (front++setupCode T front.length++back) u (pack x X front.length) n)
    (dir : Pane.Directory b n (directory T u.n) (physical u.n) X (seed ok).x.line id)
    (buf : StencilRelink.Buffer T S (physical u.n) (FiveBound.width u.n) (directory T u.n) X)
    (geo : WordField.Model (seed ok).x.line id (PortController.span u) S)
    (sealKeep : Seal.kept (directory T u.n) (physical u.n) u X)
    (high : directory T u.n+physical u.n*physical u.n≤X.ix (header T+1))
    (blank : x.result=[]) (endPC : doneAt T front.length≤n)
    (limit : (front++setupCode T front.length++back).length≤n)
    (space : Small b (n+WordRAM.Native.Pane.Restart.Plant.fee (physical u.n) (grand u)))
    (six : Small b 66)
    (input : WordBootWeightSpec.weightsOK u sc weights)
    (bounded:∀i<u.g,(weights i).natAbs≤W)
    (weightsFit:W≤(u.n+2)^d) (mem:Small cold 5000) (le:WordGlobalWidth.bits cold d u.n≤b) :
    let prog:=front++setupCode T front.length++back
    ∃t q m,Run C I prog (state C H (pack x X front.length)) (.step t) q ∧
      q≤setupFee T u (seed ok).x ∧ m≤46*grand u+2 ∧
      Arrival C prog T sc u (doneAt T front.length) (WordRenewRoom.cap u W) (seed ok).x t m
        (n+WordRAM.Native.Pane.Restart.Plant.fee (physical u.n) (grand u)) := by
  have l:=en.legal
  have room:=WordGlobalWidth.room_up (WordRenewRoom.sextuple l weightsFit mem) le
  have mx:WordBootWarmBudget.K u.g W≤WordRenewRoom.cap u W:=(WordRenewRoom.sufficient l W).1
  have lim:2*(2*(u.g*W)+2)≤WordRenewRoom.cap u W:=by unfold WordBootWarmBudget.K at mx;omega
  have gp:0<u.g:=by have:=l.1;have:=l.2.1;unfold Input.n at *;omega
  have full:=Launch.weightBound bounded (room.slot.down (by omega)) gp
  obtain ⟨cost,hi⟩:=Bias.Account.Seeds.funded l weightsFit mem
  have funded:WordRAM.Native.Bias.Account.Seeds.Room b (highWidth u) (WordRenewRoom.cap u W) (highRows u)
      (2000*grand u+10) (Birth.Cold.price u):=
    ⟨WordGlobalWidth.room_up cost.full le,WordGlobalWidth.room_up cost.split le,
      WordGlobalWidth.small_up cost.cap le,cost.tariff⟩
  have ints:WordSize.Axis.Integers sc u W:=fun i hi=>⟨weights i,input i hi,bounded i hi⟩
  exact initialBodyCore (C:=C) (I:=I) front back en first cash rawDir table start dir buf geo sealKeep
    high blank endPC limit space six input mx full.2 lim room funded ints hi

#print axioms initialBody
end WordRAM.FieldCPU.Cold
