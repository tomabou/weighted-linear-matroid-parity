import WordClockRestartPaper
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

def marker := fetch8 3 (.reg .inner)
def logical := fetch8 12 (.reg .inner)
def addrE:=Expr.add (.reg .old) (.test marker (.reg .inner) logical)
def blockE:=Expr.test marker .zero (.add (fetch8 0 logical) (.reg .scale))
def sideE:=Expr.test marker .zero (fetch8 14 logical)
def labelE:=Expr.test marker (.reg .outer) (.reg .inner)

def jobs : List Bank.Cmd := [⟨17,false,blockE⟩,⟨18,false,sideE⟩,
    ⟨14,false,labelE⟩,⟨15,true,addrE⟩]
def answer (x:Sheet F P) (D N j:Nat) (r:Nat):=
  if r=17 then Restart.block x j else if r=18 then side x j else if r=14 then token x N j
  else key D N (axis x j)

theorem Paper.read (a:Paper x N H.main) (m:j<N)
    (cfg:Const H.env) (idx:atReg H.env .inner j) (base:atReg H.env .old (D+14*N:Nat))
    (dead:atReg H.env .outer (N+1:Nat)) (sm:Small b (D+16*N)):
    Ask H blockE (Restart.block x j) ∧ Ask H sideE (side x j) ∧
    Ask H labelE (token x N j) ∧ Ask H addrE (key D N (axis x j)):=by
  have read:=askReg idx (by decide)
  have bit:=a.active j m
  simp only [a.dense j] at bit
  have here:=a.under m
  have fits:Small b (key D N (axis x j)):=sm.down (by unfold key;omega)
  have finish (got:Ask H (.test marker (.reg .inner) logical) (axis x j)):
      Ask H addrE (key D N (axis x j)):=by
    intro G g
    unfold key
    rw [Int.natCast_add ((D+14*N):Nat) (axis x j)]
    exact (askReg base (by decide) G g).added (got G g) (by
      rw [←Int.natCast_add];exact nat_fits fits)
  by_cases e:j<(axes x).length
  · rw [ite_eq_left e] at bit
    have ok:Ask H marker 1:=fetchKey cfg read (by decide) bit
    obtain ⟨mem,atj⟩:=a.slot e
    have inv:=(a.rows _ mem).inv
    rw [atj] at inv
    have log:Ask H logical (axis x j):=fetchKey cfg read (by decide) inv
    have row:=fetchKey cfg log (by decide) (a.rows _ mem).row
    have pin:=a.pins _ here
    rw [number,ite_eq_left mem] at pin
    have bk:=fetchKey cfg log (by decide) pin
    simp only [Restart.block,side,token,ite_eq_left e]
    refine ⟨?_,fun G g=>(ok _ g).no (by decide) (row G g),
      fun G g=>(ok _ g).no (by decide) (read G g),
      finish (fun G g=>(ok _ g).no (by decide) (log G g))⟩
    intro G g
    have z:Small b (x.line.desk.s.g.block (axis x j)):=sm.down (by have:=a.block _ here;omega)
    have a₁:= (bk G g).added (Reads.reg (g.keep cfg).neg) (by
      simp only [Int.natCast_add,Int.natCast_one,Int.add_assoc];simpa using nat_fits z)
    rw [show ((x.line.desk.s.g.block (axis x j)+1:Nat):Int)+ -1=x.line.desk.s.g.block (axis x j) by omega] at a₁
    exact (ok _ g).no (by decide) a₁
  rw [ite_eq_right e] at bit
  have ok:Ask H marker 0:=fetchKey cfg read (by decide) bit
  simp only [Restart.block,side,token,ite_eq_right e]
  refine ⟨fun G g=>(ok _ g).yes .zero,fun G g=>(ok _ g).yes .zero,
    fun G g=>(ok _ g).yes (askReg dead (by decide) G g),finish ?_⟩
  have eq:axis x j=j:=by simp [axis,List.getElem?_eq_none (Nat.le_of_not_gt e)]
  rw [eq]
  exact fun G g=>(ok _ g).yes (read G g)

theorem Paper.plan (a:Paper x N H.main) (m:j<N)
    (cfg:Const H.env) (idx:atReg H.env .inner j) (base:atReg H.env .old (D+14*N:Nat))
    (dead:atReg H.env .outer (N+1:Nat)) (sm:Small b (D+16*N)):
    Bank.Plan H (D+14*N) (2*N) (D+16*N) (answer x D N j) jobs:=by
  obtain ⟨b₁,b₂,b₃,b₄⟩:=a.read m cfg idx base dead sm
  have q:=a.under m
  have v:=a.block _ q
  refine ⟨by simp [jobs,Bank.Safe],?_⟩
  intro d md
  simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at md
  rcases md with rfl|rfl|rfl|rfl
  · refine ⟨cfg.space.down (by decide),b₁,Nat.zero_le _,?_,?_⟩
    all_goals change Restart.block x j≤_;unfold Restart.block;split<;>omega
  · refine ⟨cfg.space.down (by decide),b₂,Nat.zero_le _,?_,?_⟩
    all_goals change side x j≤_;unfold side Decode.side;split_ifs <;>omega
  · refine ⟨cfg.space.down (by decide),b₃,Nat.zero_le _,?_,?_⟩
    all_goals change token x N j≤_;unfold token;split<;>omega
  refine ⟨cfg.space.down (by decide),b₄,?_,?_,?_⟩
  all_goals simp [answer,key,Bank.source] <;> omega
#print axioms Paper.plan

end WordRAM.Native.Pane.Restart

