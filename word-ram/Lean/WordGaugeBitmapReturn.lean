import WordFieldReturnCycle
import WordGaugeBitmapRetain
import WordFieldReturnDispatch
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
open _root_.WordRAM.Native.Bias.Account

open WordBootAuxCPU (atPC)
open WordBootCursor (write write_read)
open PortController (grand)
open WordOrbit.Address (axes)
open WordRelative.Source
set_option maxHeartbeats 2600000
variable {W d halt:Nat}
variable {H Z:File b} {T:TensorBlocks.Table} {p q r:Nat}

open WordSize (maxPrice)
open WordOrbit.Raw (LowBank)
open _root_.WordRAM.Native.Low32.Salary.Gather (desc)
open _root_.WordRAM.Native.Bias (Focused)
open _root_.WordRAM.Native.Bias.Pay.Cycle (Fixed)
open _root_.WordRAM.Native.Bias.Account (Ledger)
open _root_.WordRAM.Native.Centers (Archived)
open ContactPeel (afterBitmap)
variable {C:Codec F f} {I:InputROM b f} {Q:File b} {price:Nat}


variable {σ:Ordinary.State b f}


/-- A single code image carries charged price registers across field compaction,
then reconstructs the active Gram table and both logical and physical side data.
There is no post-compaction price or storage premise. -/
theorem canonicalRetain (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (dest:Nat) (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W)
    (priceRoom:Seeds.Room b w (WordRenewRoom.cap u W) R (2000*grand u+10) price)
    (w₀:Charged c H H L₀ R w (WordRenewRoom.cap u W)) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X)
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (resolve:ResolvedRetain a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X (src c))
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (pre : Start (built a d front back dest) u (jump X (front.length+177)) n₀)
    (size : (built a d front back dest).length≤n₀)
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (built a d front back dest)
      (state C H (jump X (front.length+177))) (.step (state C Y (jump y dest))) t ∧
      m₀*width u.n≤freshLimit c ∧
      t≤176+(repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁))+348+Rise.returnCost c R w price ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y R w (WordRenewRoom.cap u W) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (built a d front back dest) u (jump y dest)
        (max dest (max front.length (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))) := by
  let hd:=front++frame a.tab front.length dest
  let prog:=built a d front back dest
  have len:hd.length=front.length+178:=by unfold hd;rw [List.length_append,length]
  obtain ⟨tail,e⟩:=frontAt a d front back dest
  have h:front.length+178≤n₀:=by
    have k:=size;rw [e,List.length_append,List.length_append,length] at k;omega
  have earlier:n₀≤n:=by have k:=expand 0 (by simp);omega
  have pc:Small b (front.length+177):=fit.down (by omega)
  have getpark:prog.getD (front.length+177) (.ordinary .abort)=.execute true Reentry.park:=by
    rw [show prog=_ from e];exact parkAt _ _ _ _
  obtain ⟨B,first,wb,saved,eq⟩:=parked (C:=C) (I:=⟨Ordinary.image b C u,weights⟩) (X:=X)
    w₀ pc getpark
  have pre':Start prog u (jump X hd.length) n₀:=
    ⟨⟨show hd.length≤n₀ by omega,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  have next:Reach a.tab sc u (after c):=(en.reenter busy).reached
  obtain ⟨y,Y,S',j,t,m₀,tr,old,charge,al,st,ag,data,_,kept,chart,jb,stop⟩:=
    onCanonicalRetain (halt:=front.length) (d:=d) a C B weights hd back en.legal en.reached wb
      (by rw [eq];exact s) (by rw [eq];exact hints) (by rw [eq];exact route) live next flags countAt
      seedSeal form resolve n₀ n coefficient exponent R₁ ww pre' size expand fit budget room space sp cost rect
  have big:3*maxPrice u W≤WordRenewRoom.cap u W:=by
    have g:1≤grand u:=by have z:=en.legal.1;unfold grand;omega
    exact Nat.mul_le_mul_right _ (show 3≤32*grand u by omega)
  have atN:Small b (header a.tab):=sp.down (by unfold Alumni.peak Alumni.block directory;omega)
  have safe:Small b (max front.length (visited a c (Alumni.block a.tab u)
      (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0)):=by
    have q:=(room j jb).2
    unfold Small at pc q ⊢;omega
  change Start (built a d front back dest) u _ _ at stop
  rw [e] at stop
  obtain ⟨D,q,run,fee,res,lv,sto,fin⟩:=dispatch (C:=C) (I:=⟨Ordinary.image b C u,weights⟩)
    front tail dest pc en busy input big priceRoom wb saved kept chart data st al stop safe atN
  rw [←e] at run fin
  rw [len] at tr
  refine ⟨_,D,S',j,_,m₀,first.append (tr.append run),old,?_,lv,sto,ag,res,jb,fin⟩
  omega

#print axioms canonicalRetain

end WordRAM.FieldCPU.ContactSeed.Returning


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
open _root_.WordRAM.Native.Bias.Account

open WordBootAuxCPU (atPC)
open WordBootCursor (write write_read)
open PortController (grand)
open WordOrbit.Address (axes)
open WordRelative.Source
set_option maxHeartbeats 2600000
variable {W d halt:Nat}
variable {H Z:File b} {T:TensorBlocks.Table} {p q r:Nat}

open WordSize (maxPrice)
open WordOrbit.Raw (LowBank)
open _root_.WordRAM.Native.Low32.Salary.Gather (desc)
open _root_.WordRAM.Native.Bias (Focused)
open _root_.WordRAM.Native.Bias.Pay.Cycle (Fixed)
open _root_.WordRAM.Native.Bias.Account (Ledger)
open _root_.WordRAM.Native.Centers (Archived)
open ContactPeel (afterBitmap)
variable {C:Codec F f} {I:InputROM b f} {Q:File b} {price:Nat}


variable {σ:Ordinary.State b f}

theorem historyRetain (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (left right back : List Code)
    (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (input:WordSize.Axis.Integers sc u W)
    (priceRoom:Seeds.Room b w (WordRenewRoom.cap u W) R (2000*grand u+10) price)
    (w₀:Charged c H H L₀ R w (WordRenewRoom.cap u W)) (s:Flag.Panels H.main c name)
    (hints:Hints H.main (src c))
    (route:Low32.Chrono.Record.Data H.main (physical u.n) (contactAt c).x)
    (live : Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X)
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (src c).board.X (src c).board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (seedSeal:X.index (Seal.slot (directory a.tab u.n) (physical u.n)+1)=count u)
    (form : Form a.tab u (region a.tab u (src c)).A (region a.tab u (src c)).J X (src c).board.newGates)
    (resolve:ResolvedRetain a.tab u (FiveStore.initial (src c).front.desk.shelf.M) X (src c))
    (n₀ n coefficient exponent R₁:Nat)
    (ww : W≤(u.n+2)^d)
    (pre : Start (historical a d left right back) u (jump X ((stair a.tab left right).length+177)) n₀)
    (size : (historical a d left right back).length≤n₀)
    (expand : ∀j,j*width u.n≤freshLimit c →
      n₀+repairBase a c j+Flag.Fresh.fullFee a.tab true c≤n)
    (fit : Small b n) (budget : Small b (n+boundConstant a.tab R₁*(u.n*u.n*width u.n))) (room : ∀j,j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) →
      Small b (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) ∧
      Small b (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))
    (space : Small b (2*Low32.Flat.Main.offset d u.n)) (sp : Small b (Alumni.peak a.tab u))
    (cost : required a≤coefficient) (rect : StencilRepeat.fee a (physical u.n)≤R₁*(u.n*u.n)) :
    ∃ y Y S' j t m₀,Run C ⟨Ordinary.image b C u,weights⟩ (historical a d left right back)
      (state C H (jump X ((stair a.tab left right).length+177))) (.step (state C Y (jump y (left.length+2)))) t ∧
      m₀*width u.n≤freshLimit c ∧
      t≤176+(repairBase a c m₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+installedNumericFee a c R₁ j+Alumni.contactFee a.tab c d coefficient exponent R₁))+348+Rise.returnCost c R w price+(43+(physical u.n-(after c).book.cs.length)*87) ∧
      Live a.tab u S' y ∧ Alumni.Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (Alumni.src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (Alumni.src c) (contactAt c).x.routes).rows (post (Alumni.src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y R w (WordRenewRoom.cap u W) ∧
      CopyMap.History Y.main (after c).book (physical u.n) ∧
      j*width u.n≤2*((Alumni.src c).board.old.length+2*(Alumni.src c).board.new.length) ∧
      Start (historical a d left right back) u (jump y (left.length+2))
        (max left.length (max (stair a.tab left right).length (visited a c (Alumni.block a.tab u) (Alumni.contactStart a.tab c (n+installedNumericFee a c R₁ j)) 0))) := by
  let front:=stair a.tab left right
  obtain ⟨y,Y,S',j,t,m₀,tr,old,charge,al,st,ag,data,jb,stop⟩:=
    canonicalRetain (d:=d) a C H weights front back left.length en busy input priceRoom w₀ s hints route live
      flags countAt seedSeal form resolve n₀ n coefficient exponent R₁ ww pre size expand fit budget room
      space sp cost rect
  obtain ⟨tail,layout⟩:=frontAt a d front back left.length
  have len:front.length=left.length+2+right.length:=by
    unfold front stair;rw [List.length_append,List.length_append];rfl
  have ee:built a d front back left.length=left++Return.Inactive.program a.tab++
      (right++frame a.tab front.length left.length++tail):=by
    rw [layout];simp only [front,stair,List.append_assoc]
  have h:left.length+2≤n₀:=by
    have k:=size;change (built a d front back left.length).length≤n₀ at k
    rw [layout,List.length_append,List.length_append,len] at k;omega
  have earlier:n₀≤n:=by have k:=expand 0 (by simp);omega
  have atN:Small b (header a.tab):=sp.down (by unfold Alumni.peak Alumni.block directory;omega)
  have phys:Small b (physical u.n):=sp.down (by unfold Alumni.peak;omega)
  have hdr:Probe.index (lower b C y) (header a.tab)=physical u.n:=
    (DonorScan.stateIndex C atN (show Small b (y.index (header a.tab)) by change Small b ((tape y).ix (header a.tab));rw [al.live.dim];exact phys)).trans al.live.dim
  obtain ⟨D,run,fresh,hist,_⟩:=Return.Inactive.fresh (codec:=C) (I:=⟨Ordinary.image b C u,weights⟩)
    a.tab left (right++frame a.tab front.length left.length++tail) (fit.down (by omega))
    hdr phys en.legal (en.reenter busy).reached data
  rw [←ee] at run
  refine ⟨y,D,S',j,_,m₀,tr.append run,old,Nat.add_le_add charge (Nat.le_refl _),al,st,ag,fresh,hist,jb,?_⟩
  have s₀:left.length+2≤front.length:=by omega
  exact ⟨⟨s₀.trans ((le_max_left _ _).trans (le_max_right _ _)),stop.moves.2⟩,
    stop.prog,stop.rows,stop.pairs,stop.columns⟩

#print axioms historyRetain

end WordRAM.FieldCPU.ContactSeed.Returning


