import WordGiftWarmScan
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Sweep


theorem far (a : Decode.Pad Y G.main)
    (room : Small b 66) (k : Nat) (small : k≤14) (ne : k≠8) (i j : Nat) :
    get G.main .gram k i j=get Y .gram k i j:=by
  have p:=a.gr _ (room.down (show k≤66 by omega)) _ (show Small b (idx b i).val from (idx b i).isLt) (.inl ne) j
  have h : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq (idx b i).isLt)
  unfold get at p;rw [h] at p;exact p

theorem scanFrame (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (y : Mem b) (a : Decode.Pad H.main y) (room : Small b 66) :
    FrameIn T inp sc s name S X {H with main:=y} n top Q V M D₀ m K:=by
  have z:=r.bank.store
  have k:=r.bank.ordered
  have h:=r.bank.mask
  have g:=far (G:={H with main:=y}) a room
  have e (i j : Nat) (le : i≤4) :
      get y .gram 8 i j=get H.main .gram 8 i j:=
    a.gr _ (room.down (by decide)) _ (room.down (by omega)) (.inr (.inl (by omega))) j
  refine ⟨r.en,r.dir,r.model,r.small,r.archive,r.narrow,
    ⟨⟨z.br,z.bw,z.aux,?_,z.norm,z.size⟩,r.bank.keys,
      (g 13 (by decide) (by decide) _ _).trans r.bank.saved,
      fun _ mi=>(g 13 (by decide) (by decide) _ _).trans (r.bank.ptr _ mi), r.bank.prices,
      ⟨fun _ mi=>(g 14 (by decide) (by decide) _ _).trans (k.left _ mi),
       fun _ mi=>(g 14 (by decide) (by decide) _ _).trans (k.right _ mi),
       fun _ mi=>(g 14 (by decide) (by decide) _ _).trans (k.keys _ mi),
       (g 5 (by decide) (by decide) _ _).trans k.count⟩,
      ⟨fun _ mi=>(g 2 (by decide) (by decide) _ _).trans (h.first _ mi),
       fun _ mi=>(g 2 (by decide) (by decide) _ _).trans (h.last _ mi),
       fun _ mi _ mj=>(g 7 (by decide) (by decide) _ _).trans (h.bits _ mi _ mj)⟩⟩,
    fun _ hi=>(e 0 _ (by decide)).trans (r.rows _ hi),⟨?_,?_,r.live.room⟩⟩
  · intro i mi
    change get y .digit _ _ _=_
    unfold get;rw [a.other .digit (by decide)];exact z.main _ mi
  · intro i mi
    change 0≤get y .gram 8 4 i
    rw [e 4 i (by decide)]
    exact r.live.toTable i mi
  intro i mi
  change Relay.parent y _=_
  unfold Relay.parent Relay.key;rw [e 4 _ (by decide)];exact r.live.valid _ mi


theorem sustain (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (pin : Roots H s name X n s.line.desk.meet) (mk : Marker.Stored H.main s.line)
    (h : Prescan.Progress H G (physical inp.n) (physical inp.n) s.line name)
    (room : Small b 66) :
    FrameIn T inp sc s name S X G n top Q V M D₀ m K ∧ Roots G s name X n s.line.desk.meet ∧
      Marker.Stored G.main s.line ∧ ∀i∈s.line.desk.shelf.axes,Decode.Data G.main s.line name i:=by
  have k:=h.fresh
  refine ⟨(scanFrame r G.main h.same room).restore
    ⟨rfl,h.aux,k _ (by decide) (by decide) (by decide),k _ (by decide) (by decide) (by decide)⟩,?_,?_,?_⟩
  · intro i j a
    unfold Pointers at *
    simp only [atReg, k .inner (by decide) (by decide) (by decide), k .outer (by decide) (by decide) (by decide),
      k .seen (by decide) (by decide) (by decide), k .dig (by decide) (by decide) (by decide),
      k .ti (by decide) (by decide) (by decide), k .tj (by decide) (by decide) (by decide)]
    exact pin i j a
  · exact fun i mi => (h.same.gr 8 (room.down (by decide)) 18 (room.down (by decide))
      (.inr (.inr (by decide))) _).trans (mk i mi)
  exact fun i mi=>h.partials _ ((WordOrbit.Packed.high r.en.legal r.en.reached).2 _ mi) mi

structure Bound (T : TensorBlocks.Table) (b p : Nat) (prog : List Code) : Prop where
  first : Lines b p (startMark T) prog
  cursor : Lines b (p+4) (code T (p+4)) prog
  scan : Prescan.Placed b (p+26) prog
  last : Lines b (p+38) unpack prog

def script (T : TensorBlocks.Table) (p : Nat) :=
  startMark T ++ code T (p+4) ++ Prescan.code (p+26) ++ unpack

theorem split {a z : List Code} (h : Lines b p (a++z) prog) :
    Lines b p a prog ∧ Lines b (p+a.length) z prog:=by
  have c:=h.cap;rw [List.length_append] at c
  refine ⟨⟨c.down (by omega),?_⟩,c.down (by omega),?_⟩
  · intro i hi
    rw [h.line i (by rw [List.length_append];omega)]
    simp only [List.getD,List.getElem?_append_left hi]
  intro i hi
  rw [Nat.add_assoc,h.line _ (by rw [List.length_append];omega)]
  simp [List.getD,List.getElem?_append_right (show a.length≤a.length+i by omega)]

theorem bound (h : Lines b p (script T p) prog) : Bound T b p prog:=by
  obtain ⟨a,e⟩:=split h
  obtain ⟨d,c⟩:=split a
  obtain ⟨x,y⟩:=split d
  have f : (startMark T++code T (p+4)).length=26:=rfl
  have g : (startMark T++code T (p+4)++Prescan.code (p+26)).length=38:=rfl
  rw [f] at c;rw [g] at e
  exact ⟨x,y,⟨c.cap,c.line⟩,e⟩

theorem recover (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n)
    (buf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (pin : Roots H s name X n s.line.desk.meet)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (site : Bound T b p prog) (pos : σ.pc.val=p) (room : Small b 66) (head : Small b (header T+5)) :
    ∃τ G t,Run C I prog ⟨σ,H⟩ (.step (atPC τ G (p+43))) t ∧
      t≤548+309*physical inp.n+409*s.book.cs.length ∧
      FrameIn T inp sc s name S X G n top Q V M D₀ m K ∧
      Display C x X τ n ∧ Names G s X name n i j ∧ Marker.Stored G.main s.line ∧
      (∀i∈s.line.desk.shelf.axes,Decode.Data G.main s.line name i) ∧ G.aux=H.aux:=by
  obtain ⟨L,a,z,_,u,roots,mk,_,c⟩:=signed (I:=I) r d buf pin site.first pos room (head.down (by omega))
  obtain ⟨η,y,d',st⟩:=ready (I:=I) (H:=L) site.cursor (room.down (by decide)) r.dir.hi r.dir.cap head buf d
  obtain ⟨τ,A,k,v,cost,w,t⟩:=Prescan.scan (I:=I) site.scan r.dir d' r.model.toIndexed st z.rows c
  obtain ⟨fr,h,b₁,b₂⟩:=sustain z roots mk w room
  obtain ⟨G,q,last,le,g,kv,names⟩:=unpacked (I:=I) (C:=C) (σ:=Ordinary.go τ (p+38))
    fr meet same h b₁ b₂ site.last (idx_eq site.scan.room) room
  have sameGo : atPC (Ordinary.go τ (p+38)) G (p+38+5)=atPC τ G (p+43):=rfl
  rw [sameGo] at last
  exact ⟨τ,G,_,a.append (y.append (v.append last)),by omega,g,t,names,
    by rw [kv.main];exact b₁,by rw [kv.main];exact b₂,kv.aux.trans (w.aux.trans u)⟩

#print axioms bound
#print axioms recover
end Sweep
end WordRAM.Native.Consult.Track
