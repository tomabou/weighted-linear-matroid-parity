import WordClockRestartInstall
import WordFieldReturnSizes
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

namespace Stamp
open WordWide (lit)
open ParityPriceDigits (count)
open WordBootGate (save ownEnv captureAt)
open WordAudit.Clock.Agenda
local notation "NN" => physical u.n
local notation "X₀" => (after c)

def pairs:=Expr.quot (.reg .inner) (.mul (lit 16) (lit 8))
def dim:=Expr.quot (.add (.reg .tj) (.mul (.reg .scale) (.add (.reg .ti) (.reg .ti))))
    (.add (.reg .labels) (.reg .labels))
def targets : List Bank.Cmd:=[⟨10,false,pairs⟩,⟨11,false,dim⟩]
def result (u:Input F P) (i:Nat):=if i=10 then u.g else count u

theorem quote (legal:u.Legal) (cfg:Const H.env) (a:atReg H.env .inner NN)
    (r:atReg H.env .ti (after c).line.desk.shelf.rows.length) (t:atReg H.env .tj (axes X₀).length):
    Bank.Plan H 0 NN NN (result u) targets:=by
  obtain ⟨pos,wide,_⟩:=WordAudit.sizes legal
  have big:128≤NN:=by have:=wide;unfold physical Input.n at *;omega
  have sz:=a.small
  have sz₀:=cfg.space
  have lim:count u≤NN:=by unfold grand at wide;omega
  have per:NN=128*u.g:=by unfold physical Input.n;omega
  have num:Ask H pairs u.g:=by
    intro G g
    have c:=g.keep cfg
    refine Reads.raw (.quot (var_read (show atReg G.env .inner NN by unfold atReg;rw [g.same .inner (by decide)];exact a))
      (.mul (c.literal _ (by decide)) (c.literal _ (by decide)) ?_) ?_ ?_ (nat_fits (sz.down (by omega)))) (by decide)
    all_goals first | decide | (unfold Fits;unfold Small at sz;omega) | omega
  have h:=Tint.Return.sizes c
  have cnt:(axes X₀).length=2*count u+2*(after c).line.desk.shelf.rows.length:=by
    have ra:=h.rows
    have e:=h.split
    have total:=h.cols
    unfold grand at e
    simp only [axes,Shelf.axes,List.length_append]
    omega
  have tot:Ask H dim (count u):=by
    intro G g
    have w:=g.keep cfg
    have u₀:atReg G.env .ti (after c).line.desk.shelf.rows.length:=by
      unfold atReg;rw [g.same .ti (by decide)];exact r
    have v:atReg G.env .tj (axes X₀).length:=by
      unfold atReg;rw [g.same .tj (by decide)];exact t
    have lt:=t.small
    refine Reads.raw (.quot (.add (var_read v)
      (.mul (var_read w.neg) (.add (var_read u₀) (var_read u₀) ?_) ?_) ?_)
      (.add (var_read w.one) (var_read w.one) ?_) ?_ ?_ (nat_fits (sz.down lim))) (by decide)
    all_goals first | decide | (unfold Fits;unfold Small at sz₀ lt sz;omega) | omega
  refine ⟨by simp [targets,Bank.Safe],?_⟩
  intro m hm
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact ⟨sz₀.down (by decide),num,Nat.zero_le _,by change u.g≤0+NN;omega,by change u.g≤NN;omega⟩
  exact ⟨sz₀.down (by decide),tot,Nat.zero_le _,by change count u≤0+NN;omega,lim⟩

def program (pc:Nat):List Code:=[.capture .inner (.reg 1)]++(Bank.series targets (pc+1)++[.capture .terms (.reg 1)])
def fee (N:Nat):=6+Bank.price targets N

theorem pulse (site:Lines b pc (program pc) prog) (legal:u.Legal)
    (m:index σ 1=NN) (cfg:Const H.env)
    (r:atReg H.env .ti (after c).line.desk.shelf.rows.length) (t:atReg H.env .tj (axes X₀).length):
    ∃τ G q, Run C I prog (atPC σ H pc) (.step (atPC τ G (pc+17))) q ∧ q≤fee NN ∧
      Keep H G ∧ atReg G.env .terms NN ∧ Bank.Filled σ τ (result u) targets:=by
  have cap:Small b (pc+17):=site.cap
  unfold program at site
  obtain ⟨p₀,p₁⟩:=Sweep.split site
  obtain ⟨p₁,p₂⟩:=Sweep.split p₁
  let H₁:=save H .inner NN
  have k:Keep H H₁:=⟨rfl,rfl,fun r _ _ i _=>by simp [H₁,save,bind,i]⟩
  have a:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.inner) (a:=.reg 1)
    (cap.down (show pc≤pc+17 by omega)) (p₀.line 0 (by decide))
  rw [show labelAt σ (.reg 1)=NN from m] at a
  have small:Small b NN:=m ▸ (σ.ix (idx b 1)).isLt
  have word:atReg H₁.env .inner NN:=ownEnv H .inner (nat_fits small)
  have h:=quote (c:=c) legal (k.cfg cfg) word r t
  obtain ⟨τ,J,t,go,fee₀,h,f⟩:=Bank.batch (σ:=σ) (C:=C) (I:=I) (H:=H₁) (G:=H₁)
    (p:=pc+1) p₁ h (k.cfg cfg) ⟨rfl,rfl,fun _ _=>rfl⟩ small (by simp [targets])
  have q:=captureAt (C:=C) (I:=I) (σ:=τ) (H:=J) (dst:=.terms) (a:=.reg 1)
    (cap.down (show pc+16≤pc+17 by omega)) (p₂.line 0 (by decide))
  rw [show labelAt τ (.reg 1)=NN from (f.same _ (cfg.space.down (by decide)) (by simp [targets])).trans m] at q
  refine ⟨τ,save J .terms NN,_,.more a (go.append (.one q)),?_,k.trans ⟨h.main,h.aux,?_⟩,ownEnv J .terms (nat_fits small),f⟩
  · unfold fee;omega
  intro r _ _ _ v
  simp [save,bind,v,h.same r v]

#print axioms pulse
end Stamp

end WordRAM.Native.Pane.Restart

