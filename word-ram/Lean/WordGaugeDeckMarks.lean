import WordGaugeDeckBits
import WordGaugeDeckInverse
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Stationary apexE)
def reverseAt (c:Cursor sc u) (j:Nat):= !(Reopen.Gauge.row (baseBook c) (fromCut c j))
def marks (c:Cursor sc u) (j:Nat):Nat→Nat:=fun i=>
  let v:=(baseBook c).sets (fromCut c j) i
  (if reverseAt c j then !v else v).toNat

def leftE:=Expr.load .gram (lit 2) (.reg .ti) .zero
def orientE:=Expr.load .gram (lit 4) (.reg .ti) leftE
def revE:=notE orientE
def rawE:=Expr.add (.load .gram (lit 8) (lit 27) apexE) (.reg .scale)
def assignedE:=Expr.load .gram (lit 8) (lit 28) (inc .inner)
def insideE:=Expr.test assignedE .zero (.load .gram (lit 4) (.reg .ti) assignedE)
def flagsE:=Expr.test orientE (notE insideE) insideE

structure Panel (h:Mem b) (c:Cursor sc u) (j:Nat):Prop where
  still: Stationary h (physical u.n) c j
  field:get h .gram 2 j 0=dir ((after c).book.link j).1
  map:mapped h c (totalT c)
  inv:inverse h c (totalT c) (physical u.n)
  on:j<totalC c

theorem Panel.flags (p:Panel h c j) (a:Const ρ) (slot:atReg ρ .ti j):
    Reads h ρ orientE (bit (Reopen.Gauge.row (baseBook c) (fromCut c j))):=by
  have r:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
  have mk:j∈(after c).book.cs:=by
    rw [(WordOrbit.Packed.renew c).1,List.mem_range,show (after c).book.cs.length=totalC c from List.length_map _]
    exact p.on
  have mi:= (r.state.mounted.st.escrow.axes mk).1
  have left:=Eval.load (a:=.gram) (a.literal (h:=h) 2 (by decide)) (var_read slot) zero_read
  rw [p.field] at left
  have mask:=Eval.load (a:=.gram) (a.literal 4 (by decide)) (var_read slot) left
  rw [p.still.mask _ mi] at mask
  have r₀:=(WordRelative.Source.cycle c).1.restart
  have k:fromCut c j∈(baseBook c).cs:=(Compact.Indexed.station r₀.present.base r₀.present.even).recoverCut p.on
  let ax:= Compact.axis (span u) (baseBook c)
  have t:=Compact.gate ax (Compact.cut (baseBook c)) k
  unfold fromCut at t
  rw [Compact.Alias.encode] at t
  have l: ((after c).book.link j).1=ax.put ((baseBook c).link (fromCut c j)).1:=congrArg Prod.fst t
  rw [l] at mask
  change Eval _ _ _ (bit ((baseBook c).sets (fromCut c j) (ax.get (ax.put _)))) _ at mask
  rw [ax.decode] at mask
  exact .raw mask (by decide)

theorem Panel.inside (p:Panel h c j) (a:Const ρ) (slot:atReg ρ .ti j)
    (len:atReg ρ .terms (physical u.n)) (index:atReg ρ .inner i) (mi:i<physical u.n):
    Reads h ρ insideE (bit ((baseBook c).sets (fromCut c j) i)):=by
  have asg:=Eval.load (a:=.gram) (a.literal (h:=h) 8 (by decide)) (a.literal 28 (by decide))
    (Ingest.Const.incAt a _ index (len.small.down mi))
  change Eval _ _ _ (get _ .gram 8 28 (dir i)) _ at asg
  rw [p.inv _ mi] at asg
  have rd:Reads h ρ assignedE _:=.raw asg (by decide)
  have eq:(after c).book.sets j (decodeOld c i)=(baseBook c).sets (fromCut c j) i:=
    congrArg ((baseBook c).sets (fromCut c j)) (Compact.Alias.decode _ _)
  by_cases live:decodeOld c i∈Flat.axes (after c)
  · have dim:decodeOld c i<totalT c:=by
      rw [←dimensions];exact WordOrbit.Packed.bound (WordOrbit.Packed.renew c)
        (WordRelative.Source.cycle c).2.2.2.2.1 live
    rw [ite_eq_left dim] at asg rd
    have mask:=Eval.load (a:=.gram) (a.literal 4 (by decide)) (var_read slot) asg
    rw [p.still.mask _ live,eq] at mask
    exact rd.no (by unfold dir;omega) (.raw mask (by decide))
  have no:¬decodeOld c i<totalT c:=by
    intro dim
    have r:=(WordRelative.Source.cycle c).1.restart
    have idx:=Compact.Indexed.station r.present.base r.present.even
    have axes: Flat.axes (after c)=((src c).restarted u (contactAt c).x.routes).desk.shelf.axes.map (decodeOld c):=
      idx.preserves.axes
    apply live;rw [axes]
    exact List.mem_map_of_mem (idx.axisSmall.mp dim)
  rw [ite_eq_right no] at rd
  rw [←eq,Bool.eq_false_iff.mpr (fun t=>live (p.still.scope _ t))]
  exact rd.yes .zero

theorem Panel.bitAt (p:Panel h c j) (a:Const ρ) (slot:atReg ρ .ti j)
    (len:atReg ρ .terms (physical u.n)) (index:atReg ρ .inner i) (mi:i<physical u.n):
    Reads h ρ flagsE (marks c j i):=by
  have m:=p.inside a slot len index mi
  have o:=p.flags a slot
  unfold marks reverseAt;dsimp only
  cases v:Reopen.Gauge.row (baseBook c) (fromCut c j)
  · rw [v] at o
    have l:=m.neg a
    cases w:(baseBook c).sets (fromCut c j) i <;> rw [w] at l <;>exact o.yes l
  rw [v] at o
  cases w:(baseBook c).sets (fromCut c j) i <;>rw [w] at m <;>exact o.no (by decide) m

open WordRAM.FieldCPU.DonorScan.Deck (Bits.Source)

theorem Panel.setup (p:Panel file.main c j) (a:Const file.env) (slot:atReg file.env .ti j)
    (len:atReg file.env .terms (physical u.n)):
    WordRAM.FieldCPU.DonorScan.Deck.Bits.Source (save file .hit 0) flagsE (physical u.n) 410 (marks c j):=by
  refine ⟨a.neg,?_⟩
  intro i mi
  let ρ:=bind (save file .hit 0).env .inner i
  have idx:atReg ρ .inner i:=one_bound (len.small.down (Nat.le_of_lt mi))
  have cn:Const ρ:=⟨a.one,a.neg,a.space⟩
  obtain ⟨t,ev,f⟩:=p.bitAt cn slot len idx mi
  have max:load flagsE+13≤410:=by decide
  have mv:marks c j i≤1:=by unfold marks;apply Bool.toNat_le
  exact ⟨t,ev,by omega,a.space.down (by omega)⟩

theorem Panel.raw (p:Panel h c j) (a:Const ρ) (slot:atReg ρ .ti j)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (cap:Small b (physical u.n)):
    Eval h ρ rawE (tip (baseBook c) (fromCut c j)) 87 ∧
      tip (baseBook c) (fromCut c j)<physical u.n:=by
  have r:=(WordRelative.Source.cycle c).1.restart
  have mk:fromCut c j∈(baseBook c).cs:=(Compact.Indexed.station r.present.base r.present.even).recoverCut p.on
  have k:j∈(after c).book.cs:=by
    rw [(WordOrbit.Packed.renew c).1,List.mem_range,show (after c).book.cs.length=totalC c from List.length_map _]
    exact p.on
  have ready:Ready sc u (after c):=(WordRelative.Source.cycle c).2.2.2.2.1
  have g:=ready.state.mounted.st.escrow.axes k
  have mi:tip (after c).book j∈Flat.axes (after c):=by unfold tip;split;exact g.1;exact g.2
  have l:tip (after c).book j<totalT c:=by
    rw [←dimensions];exact WordOrbit.Packed.bound (WordOrbit.Packed.renew c) ready mi
  have oldKey:=Compact.tip_eq (Compact.axis (span u) (baseBook c)) (Compact.cut (baseBook c)) mk
  unfold fromCut at oldKey
  rw [Compact.Alias.encode] at oldKey
  have eq:fromAxis c (tip (after c).book j)=tip (baseBook c) (fromCut c j):=by
    exact (congrArg (fromAxis c) oldKey).trans (Compact.Alias.decode _ _)
  have sm:=high legal re l
  rw [eq] at sm
  have v:=Eval.load (a:=.gram) (a.literal (h:=h) 2 (by decide)) (var_read slot) (a.literal 2 (by decide))
  rw [p.still.apex] at v
  have w:=Eval.load (a:=.gram) (a.literal 8 (by decide)) (a.literal 27 (by decide)) v
  rw [p.map _ l,eq] at w
  exact ⟨subone w a.neg (cap.down (Nat.le_of_lt sm)),sm⟩

#print axioms Panel.setup
#print axioms Panel.raw
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
