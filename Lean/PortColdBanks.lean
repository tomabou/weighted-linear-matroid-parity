import PortSeedStage
import PortSeedSeal
import PortLanePrefixSeal

/-! Sentinel installed immediately before building any of the four
resident trees. Thus no interior pointer ever shares the sentinel slot;
there is no assumption about the contents of a discarded register. -/
namespace PortCold
open Lean.Grind ParityCode ParityRectRun
open PortChart hiding physical
open PortTracked
open PortController (step join)
open PortPivot (phase2)
open TensorBlocks (Table)
open RollKernel (Recipe)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortResidual (period)
open FiveBound (width)
open StencilRelink (Buffer)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg : Nat} {rest gap tail : Program}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {x y z : Ctrl F P} {t : Table} {u : Input F P}

open PortPrefix (Certified)
open PortResidual (monotone tariff)
open PortLaunch (initialLog)
open PortChart.PriceBank (program)
variable {sc : Scalars P} {C : Nat}


open PortScanRecovered (banks)
open PortScanTariff (unit packet)
open PortScanBoot (entry pre amount)


open PortRecordStart (Reload output)
open PortScanRecovered (View Ready beforeScan)
open PortScanArena (Frame Arena Protected order below)
open PortRecordBank (Trees)
open PortSeedPair (Padded)

def Sealed (x : Ctrl F P) := ∀ i,100≤i → i<128 → x.index i=1

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem paint {t : Table} (wide : 128≤header t)
    (f : Frame t D.u x y) (ar : Arena t D.u (x.index 2) y)
    (b : Buffer t (PortScanRecovered.start D) D.N (width D.u.n) (directory t D.u.n) (tape y))
    (entry : Reload t D x y) (base : y.index 97=x.index 2) :
    ∃ z, Runs D.sc D.u PortLanePrefixSeal.program y z 28 ∧
      Sealed z ∧ Reload t D x z ∧ Arena t D.u (x.index 2) z ∧
      z.index 97=x.index 2 ∧ Frame t D.u x z ∧
      Buffer t (PortScanRecovered.start D) D.N (width D.u.n) (directory t D.u.n) (tape z) := by
  obtain ⟨z,r,l,g,field,val,res⟩ := PortLanePrefixSeal.run (sc:=D.sc) (u:=D.u) (x:=y)
  have lower := below t D.u
  have range := order t D.u
  have p : Protected t D.u (x.index 2) y z :=
    ⟨fun i h _ _=>g i (by omega),fun _ _=>congrFun field _,fun _ _ _=>congrFun val _,res⟩
  have ext : Frame t D.u x z :=
    ⟨by rw [g _ (by omega)];exact f.alloc,
      fun i m n=>(g i (by omega)).trans (f.keep _ m n),
      fun i m n=>(congrFun field i).trans (f.field _ m n),
      val.trans f.val,res.trans f.res⟩
  have buf := p.buffer ar b
  refine ⟨z,r,l,?_,p.arena ar,(g _ (by decide)).trans base,ext,buf⟩
  refine ⟨?_,(g _ (by decide)).trans entry.dim,(g _ (by decide)).trans entry.basePtr,?_,
    fun i m n=>(g _ (by omega)).trans (entry.words i m n),val.trans entry.vals⟩
  · exact ⟨buf.live.dim,(g _ (by omega)).trans entry.layout.pairs,entry.layout.small,
      by rw [g _ (by omega)];exact entry.layout.room⟩
  rw [g 23 (by decide),g 97 (by decide)]
  exact entry.arena

def four (t : Table) :=
  PortScanSetup.cmd t ;;ₚ PortLanePrefixSeal.program ;;ₚ PortRecordStart.cmd t

theorem banksReady (h : PortScanBoot.Ready a price D z) (wide : 128≤header a.tab) :
    ∃ (x y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D x) (trees : Trees),
      Runs D.sc D.u (four a.tab) z y (16*D.N*packet a.tab D.u.n+28) ∧
      Ready prior y trees ∧ Sealed y := by
  obtain ⟨x,prior,f,safe,_⟩ := h.prior
  obtain ⟨u,e,j,g,ar,p,b⟩ := PortScanSetup.run h prior f safe wide
  obtain ⟨v,r,locked,rel,live,loc,guard,buf⟩ := paint wide g ar b j p
  obtain ⟨y,trees,c,ac,data,first,last⟩ := PortRecordStart.run prior.toLoaded rel
  rw [loc] at ac data
  have view := beforeScan prior guard buf
  refine ⟨x,y,prior,trees,(e.seq (r.seq c)).mono ?_,
    ⟨(Protected.ofExterior wide ac).arena live,view.sorted wide live ac,data,first,last⟩,?_⟩
  · have l := PortScanRecovered.fare a.tab D.positive
    change PortScanSetup.fee D.N + 13*D.N*packet a.tab D.u.n ≤
      16*D.N*packet a.tab D.u.n at l
    omega
  intro i lo hi
  have lower := below a.tab D.u
  have area := order a.tab D.u
  have top := live.above
  exact (ac.keep i (by omega) (.inl (by unfold output;omega)) (.inl (by omega))).trans (locked i lo hi)

#print axioms paint
#print axioms banksReady
end PortCold
