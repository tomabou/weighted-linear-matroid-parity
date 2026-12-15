import WordClockRestartLaunch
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


open WordAudit.Clock.Agenda
open WordAudit.Foreign
open StencilPort (header)
open FieldCPU FieldCPU.Arena
open RollCode (pack Tape)
open StencilRelink (Buffer)
variable {B:Ctrl F P} {S:FiveStore.Store F}

open ParityPriceDigits (count)
local notation "NN" => physical u.n
local notation "GG" => grand u

open FieldCPU.ContactSeed.Returning (Fresh)
variable {R W K:Nat}

def code (d pc:Nat):=program d pc++Plant.runCode d (pc+length d)
def outPC (d pc:Nat):=Plant.finishAt d (pc+length d)
def bill (u:Input F P):=cost (physical u.n)+Plant.charge (physical u.n) (grand u)
theorem spanCode (d pc:Nat):pc+(code d pc).length=outPC d pc:=by
  rw [code,List.length_append,←Nat.add_assoc,spanProgram,Plant.codeLen];rfl

theorem transport {m:Nat} (a:Paper x N h)
    (base:Directory b n D N X x.line (initial x))
    (inc:n≤m) (fit:Small b m)
    (fr:∀i,Plant.freeAt D N i→Y.ix i=X.ix i):
    Directory b m D N Y x.line (initial x):=by
  have lo:=base.lo
  have same (i:Nat) (off:D+11*N≤i ∧ i<D+16*N):Y.ix i=X.ix i:=
    fr i (by unfold Plant.freeAt Plant.frame;omega)
  have len:=a.limit
  refine ⟨lo,base.hi.trans inc,fit,?_,?_,?_,?_⟩
  · intro i mi
    have h:=base.hdr _ mi
    have t:initial x i<N:=Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr mi) len
    exact ⟨h.base,h.endAt.trans inc,h.cap,(same _ (by unfold address;omega)).trans h.block,
      by rw [same (address D N (initial x i)+1) (by unfold address;omega)];exact h.row,
      (same _ (by unfold address;omega)).trans h.label,h.limit.trans inc⟩
  · intro j lt off
    exact (same _ (by unfold address;omega)).trans (base.absent _ lt off)
  · intro i mi
    have: i<(axes x).length:=(a.dense _).mp mi
    exact (same _ (by unfold key;omega)).trans (base.ptr _ mi)
  intro j i e
  have lt:j<(axes x).length:=(List.getElem?_eq_some_iff.mp e).choose
  exact (same _ (by unfold order;omega)).trans (base.list _ _ e)

theorem episode (C:Codec F f) (I:InputROM b f)
    (site:Lines b pc (code (header T) pc) prog)
    (shape:D=header T+8+3*NN)
    (high:D+64*NN≤X.ix (header T+1))
    (init:Start prog u (pack B X pc) n)
    (buf:Buffer T S NN w D X)
    (sm:Small b (n+bill u)) (last:outPC (header T) pc≤n)
    (legal:u.Legal) (rc:Reach T sc u (after c))
    (fresh:Fresh sc u c H R W K)
    (r:atReg H.env .ti (after c).line.desk.shelf.rows.length) (t:atReg H.env .tj (axes (after c)).length):
    let q:=outPC (header T) pc
    ∃Y G j,Run C I prog (state C H (pack B X pc)) (.step (state C G (pack B Y q))) j ∧
      j≤bill u ∧ Keep H G ∧ atReg G.env .terms NN ∧
      atReg G.env .ti (after c).line.desk.shelf.rows.length ∧ atReg G.env .tj (axes (after c)).length ∧
      Start prog u (pack B Y q) (n+bill u) ∧ Buffer T S NN w D Y ∧
      Directory b (n+bill u) D NN Y (after c).line (initial (after c)) ∧
      Shelf.Atlas (lower b C (pack B Y q)) D NN GG ∧ Seal.kept D NN u Y ∧
      Fresh sc u c G R W K ∧ Y.mem=X.mem ∧
      Y.ix (header T+1)=X.ix (header T+1) ∧
      ∀i,Plant.freeAt D NN i→(i<D+11*NN ∨ D+16*NN≤i)→Y.ix i=X.ix i:=by
  intro q
  unfold code at site
  obtain ⟨p₀,p₁⟩:=Sweep.split site
  rw [spanProgram] at p₁
  have hd:36<header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have lhs:pc+length (header T)≤n:=by unfold outPC Plant.finishAt at last;omega
  unfold bill at sm
  obtain ⟨Z,J,k,run₁,c₁,h,mid,buf',dir,fresh',mem,e⟩:=
    install C I p₀ (by omega) legal rc (by omega) init buf (sm.down (by omega)) lhs fresh
  have keep:Z.ix (header T+1)=X.ix (header T+1):=e _ (by unfold free;omega) (by omega)
  have space:Small b (n+cost NN+Plant.charge NN GG):=by rwa [Nat.add_assoc]
  obtain ⟨Y,G,l,run₂,c₂,g,terms,start,out,atlas,seal₁,data,memory,fr⟩:=
    Plant.plant C I (c:=c) p₁ shape (by rw [keep];exact high) mid buf' space
      (last.trans (Nat.le_add_right _ _)) legal fresh'
      (by unfold atReg;rw [h.same .ti (by decide) (by decide) (by decide) (by decide)];exact r)
      (by unfold atReg;rw [h.same .tj (by decide) (by decide) (by decide) (by decide)];exact t)
  have joined:=h.trans g
  have final:=transport (paper legal rc fresh.metadata.toFlags) dir (Nat.le_add_right _ _) space fr
  rw [Nat.add_assoc] at start final
  refine ⟨Y,G,_,run₁.append run₂,Nat.add_le_add c₁ c₂,joined,terms,?_,?_,start,out,final,
    atlas,seal₁,data,memory.trans mem,(fr _ (by unfold Plant.freeAt Plant.frame;omega)).trans keep,?_⟩
  · unfold atReg;rw [joined.same .ti (by decide) (by decide) (by decide) (by decide)];exact r
  · unfold atReg;rw [joined.same .tj (by decide) (by decide) (by decide) (by decide)];exact t
  intro i fi di
  exact (fr _ fi).trans (e _ (by unfold Plant.freeAt Plant.frame Plant.retain at fi;unfold free;omega) di)

theorem quadraticBill (legal:u.Legal) : bill u≤710000*(NN+1)*(NN+1):=by
  obtain ⟨_,small,_⟩:=WordAudit.sizes legal
  have c₁:=quadratic NN
  have c₂:GG*GG≤NN*NN:=Nat.mul_le_mul (by omega) (by omega)
  have c₃:Stamp.fee NN≤300*(NN+1):=by
    have f (k:Nat) (h:k≤120):(k+14)*(NN+1)≤134*(NN+1):=Nat.mul_le_mul_right _ (by omega)
    have:=f (Tint.load Stamp.pairs) (by decide)
    have:=f (Tint.load Stamp.dim) (by decide)
    simp only [Stamp.fee,Stamp.targets,Bank.price,Bank.bill];omega
  unfold bill Plant.charge Plant.expense Plant.fee
  rw [Nat.mul_assoc 4096,Nat.mul_add (NN+1) NN 1,Nat.mul_one,Nat.add_mul,Nat.one_mul] at c₁
  rw [Nat.mul_assoc 710000,Nat.mul_add (NN+1) NN 1,Nat.mul_one,Nat.add_mul,Nat.one_mul]
  omega

#print axioms episode
#print axioms quadraticBill

end WordRAM.Native.Pane.Restart

