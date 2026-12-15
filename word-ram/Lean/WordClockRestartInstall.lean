import WordClockRestartUnwrap
import WordFieldReturnLayout
namespace WordRAM.Native.Pane.Restart
open Ordinary Probe Lean.Grind ParityCode ForestLine.Executable
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortBill (physical)
open PortController (grand)
open WordRelative.Source
open WordOrbit.Address (axes initial)
open Low32 Low32.Chrono Low32.Chrono.Tint
open Consult.Track Consult.Track.Flow
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:Sheet F P} {sc:Scalars P} {u:Input F P} {c:Cursor sc u}
  {D N n b f i j k l pc:Nat} {T:TensorBlocks.Table} {H G J:File b} {h:Mem b}
  {σ τ υ:State b f} {C:Codec F f} {I:InputROM b f} {prog:List Code}
  {X Y:RollCode.Tape F}

open WordAudit.Foreign.Weave
variable {s t z:Slots} {g w d r:Nat}

open FieldCPU
open RollCode (pack Tape)
open StencilPort (header)
open StencilRelink (Buffer)
open FieldCPU.ContactSeed.Returning (Fresh)
variable {B:Ctrl F P} {S:FiveStore.Store F} {R W K:Nat}
theorem Keep.prepared (a:Keep H G) (f:Fresh sc u c H R W K):Fresh sc u c G R W K:=by
  refine ⟨⟨?_,?_,?_,a.cfg f.openAt.constants⟩,?_,?_,?_,?_⟩
  · unfold atReg;rw [a.same .hit (by decide) (by decide) (by decide) (by decide)];exact f.openAt.hit
  · unfold atReg;rw [a.same .blk (by decide) (by decide) (by decide) (by decide)];exact f.openAt.blk
  · unfold atReg;rw [a.same .dig (by decide) (by decide) (by decide) (by decide)];exact f.openAt.dig
  · obtain ⟨V,M,buf,u₁,t,l,m,p⟩:=f.paid
    refine ⟨V,M,buf,u₁,⟨?_,?_,?_,?_,t.norm,t.size⟩,?_,?_,p⟩
    · unfold atReg;rw [a.same .blocks (by decide) (by decide) (by decide) (by decide)];exact t.br
    · unfold atReg;rw [a.same .width (by decide) (by decide) (by decide) (by decide)];exact t.bw
    · rw [a.aux];exact t.aux
    · rw [a.main];exact t.main
    · exact l.frame (WordRelative.Source.cycle c).2.2.2.2.1 (Nat.le_refl _)
        (fun _ _=>⟨rfl,rfl⟩) (fun _ _ _ _=>by rw [a.main])
    rw [a.main];exact m
  · rw [a.main];exact f.ptr
  · rw [a.main];exact f.archive
  rw [a.main];exact f.metadata

theorem handed (main:H.main=G.main) (aux:H.aux=G.aux)
    (env:∀ r:Reg, r ≠ .terms → r ≠ .ti → r ≠ .tj → G.env r=H.env r) (f:Fresh sc u c H R W K):Fresh sc u c G R W K:=by
  have cf:=f.openAt.constants
  have fixed:Const G.env:=⟨by unfold atReg;rw [env .labels (by decide) (by decide) (by decide)];exact cf.one,
    by unfold atReg;rw [env .scale (by decide) (by decide) (by decide)];exact cf.neg,cf.space⟩
  refine ⟨⟨?_,?_,?_,fixed⟩,?_,?_,?_,?_⟩
  · unfold atReg;rw [env .hit (by decide) (by decide) (by decide)];exact f.openAt.hit
  · unfold atReg;rw [env .blk (by decide) (by decide) (by decide)];exact f.openAt.blk
  · unfold atReg;rw [env .dig (by decide) (by decide) (by decide)];exact f.openAt.dig
  · obtain ⟨V,M,buf,u₁,t,l,m,p⟩:=f.paid
    refine ⟨V,M,buf,u₁,⟨?_,?_,?_,?_,t.norm,t.size⟩,?_,?_,p⟩
    · unfold atReg;rw [env .blocks (by decide) (by decide) (by decide)];exact t.br
    · unfold atReg;rw [env .width (by decide) (by decide) (by decide)];exact t.bw
    · rw [←aux];exact t.aux
    · rw [←main];exact t.main
    · exact l.frame (WordRelative.Source.cycle c).2.2.2.2.1 (Nat.le_refl _)
        (fun _ _=>⟨rfl,rfl⟩) (fun _ _ _ _=>by rw [←main])
    rw [←main];exact m
  · rw [←main];exact f.ptr
  · rw [←main];exact f.archive
  rw [←main];exact f.metadata

local notation "N₀" => physical u.n

theorem install (C:Codec F f) (I:InputROM b f)
    (site:Lines b pc (program (header T) pc) prog)
    (ng:22<header T) (legal:u.Legal) (rc:Reach T sc u (after c))
    (high:D+16*N₀≤X.ix (header T+1))
    (init:Start prog u (pack B X pc) n) (buf:Buffer T S N₀ w D X)
    (sm:Small b (n+cost N₀)) (last:pc+length (header T)≤n)
    (fresh:Fresh sc u c H R W K):
    let q:=pc+length (header T)
    ∃Y G j, Run C I prog (state C H (pack B X pc)) (.step (state C G (pack B Y q))) j ∧
      j≤cost N₀ ∧ Keep H G ∧ Start prog u (pack B Y q) (n+cost N₀) ∧ Buffer T S N₀ w D Y ∧
      Directory b (n+cost N₀) D N₀ Y (after c).line (initial (after c)) ∧
      Fresh sc u c G R W K ∧ Y.mem=X.mem ∧
      ∀i,free i→(i<D+11*N₀ ∨ D+16*N₀≤i)→Y.ix i=X.ix i:=by
  intro q
  obtain ⟨pos,wide,_⟩:=WordAudit.sizes legal
  obtain ⟨Y,G,j,z,p,h,start,v,d,e⟩:=enter C I site ng (by have:=buf.ptr;omega) high init buf
    sm last (paper legal rc fresh.metadata.toFlags) fresh.openAt.constants
  exact ⟨Y,G,j,z,p,h,start,v,d,h.prepared fresh,e⟩

theorem quadratic (N:Nat):cost N≤4096*(N+1)*(N+1):=by
  have bc:Tint.load blockE≤300:=by decide
  have sc:Tint.load sideE≤300:=by decide
  have lc:Tint.load labelE≤300:=by decide
  have ac:Tint.load addrE≤300:=by decide
  have pace (k:Nat) (v:k≤300):(k+14)*(2*N+1)≤314*(2*N+1):=
    Nat.mul_le_mul_right _ (by omega)
  have lim:rate N≤2600*(N+1):=by
    simp only [rate,price,jobs,Bank.price,Bank.bill]
    have:=pace _ bc;have:=pace _ sc;have:=pace _ lc;have:=pace _ ac;omega
  have p:=Nat.mul_le_mul_right N lim
  unfold cost startCost
  rw [Nat.mul_assoc 2600,Nat.add_mul,Nat.one_mul] at p
  rw [Nat.mul_assoc 4096,Nat.mul_add (N+1) N 1,Nat.mul_one,Nat.add_mul,Nat.one_mul]
  omega
#print axioms install
#print axioms quadratic

end WordRAM.Native.Pane.Restart

