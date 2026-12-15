import WordLowSeedWrite
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

open PortController (slot loc Written)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootRow (Position)
variable {loop done p q z : Nat}

namespace Gate


open WordBootRow (Addr sample_eq move_position)
open WordBootCursor (bumpAll)
open WordBootRows (footer addrs)

namespace Serial

variable {launch odd : Bool} {x y₁ e : Expr} {w : Int}

def common : Cmd :=
  .both (.store .gram (lit 6) .zero .zero (.reg .seen))
    (.both (.store .gram (lit 6) .zero (.reg .labels) (.add (.reg .width) (.reg .hit)))
      (.store .gram (lit 6) .zero (lit 2) (.add (.reg .width) (.reg .blk))))

def emitAll : Cmd := .both bothLoops common
def publish : Cmd := .both emitAll (draw entry)

theorem common_run (a : Gate.Start J ρ) (p : Wrote J old h (span J.u) 0) :
    ∃ h' q, Exec h ρ common h' q ∧ h' .digit=old .digit ∧ Metadata J h' ∧ q≤59 := by
  have r := a.width.small
  have ut : up J<grand J.u := by have := J.offer.row;unfold up grand;omega
  have dt : down J<grand J.u := by have := J.offer.col;unfold down grand;omega
  have w := nat_fits a.line.small
  have z := nat_fits (r.down (show up J≤grand J.u+1 by omega))
  have x := nat_fits (r.down (show down J≤grand J.u+1 by omega))
  let b₁ := put h .gram 6 0 0 J.d.line
  let b₂ := put b₁ .gram 6 0 1 (up J)
  let b₃ := put b₂ .gram 6 0 2 (down J)
  have ec : Eval b₁ ρ (.add (.reg .width) (.reg .hit)) (up J) 3 := by
    unfold up;rw [Int.natCast_add]
    exact .add (var_read a.cols) (var_read a.top) (by simpa only [up,Int.natCast_add] using z)
  have ed : Eval b₂ ρ (.add (.reg .width) (.reg .blk)) (down J) 3 := by
    unfold down;rw [Int.natCast_add]
    exact .add (var_read a.cols) (var_read a.mate) (by simpa only [down,Int.natCast_add] using x)
  have s5 := a.space.down (show 5≤66 by decide)
  have s6 := a.space.down (show 6≤66 by decide)
  have s1 := a.space.down (show 1≤66 by decide)
  have s2 := a.space.down (show 2≤66 by decide)
  have data (i) (m : i<span J.u) (k) (hk : k<5) :
      get b₃ .gram 5 (i+1) k=desired J i k := by
    rw [←p.prior i m k hk]
    simp [b₃,b₂,b₁,get,put,idx_eq s5]
  have ev : Exec h ρ common b₃ 59 :=
    .both (.store (a.toConst.literal 6 (by decide)) zero_read zero_read (var_read a.line))
      (.both (.store (a.toConst.literal 6 (by decide)) zero_read (var_read a.one) ec)
        (.store (a.toConst.literal 6 (by decide)) zero_read (a.toConst.literal 2 (by decide)) ed))
  refine ⟨b₃,_,ev,?_,⟨fun i m=>data i m 0 (by decide),fun i m=>data i m 1 (by decide),
    fun i m=>data i m 2 (by decide),fun i m=>data i m 3 (by decide),fun i m=>data i m 4 (by decide),?_,?_,?_⟩,by decide⟩
  · rw [←p.kept];funext i j k;simp [b₃,b₂,b₁,put]
  · unfold b₃ b₂
    rw [read_put _ _ _ s6 small_zero small_zero _ _ _ x,ite_eq_right (by omega),
      read_put _ _ _ s6 small_zero small_zero _ _ _ z,ite_eq_right (by omega)]
    exact written s6 small_zero small_zero w
  · unfold b₃
    rw [read_put _ _ _ s6 small_zero s1 _ _ _ x,ite_eq_right (by omega)]
    exact written s6 small_zero s1 z
  exact written s6 small_zero s2 x

theorem metadata (a : Gate.Start J ρ) (p : current J old J.u.m 0) :
    ∃ h q, Exec old ρ emitAll h q ∧ h .digit=old .digit ∧ Metadata J h ∧ q≤67+823*grand J.u := by
  obtain ⟨_,_,gen,w,l⟩ := populated a p
  obtain ⟨_,_,finish,d,m,ll⟩ := common_run a w
  exact ⟨_,_,.both gen finish,d,m,by omega⟩

theorem publishAt {prog : PortChart.Cmd} (v : PortWeighted.Started T prog J y)
    (a : Gate.Start J file.env) (p₀ : current J file.main J.u.m 0)
    (size : span J.u<r) (room : Small b p)
    (site : code.getD p (.ordinary .abort)=.execute false publish) :
    ∃ h fee,Run C I code (atPC σ file p) (.step (atPC σ {file with main:=h} (p+1))) fee ∧
      h .digit=file.main .digit ∧
      InputAt J.sc (grand J.u) (Source.initialSheet T J.sc J.u y) h (fun i=>i+1) r 0 ∧
      fee ≤ 67+823*grand J.u+tariff (grand J.u) := by
  obtain ⟨g,c,ex,d,idx,le⟩ := metadata a p₀
  obtain ⟨h,q,ev,stable,data,bill⟩ := idx.exact.execute a.toHeader
  refine ⟨h,c+q+1,.one ?_,stable.main.trans d,⟨?_,by
    exact ⟨by omega,⟨_,data 0 (Nat.zero_le _),Reopen.Gauge.Word.Shadow.zero _ _⟩⟩⟩,?_⟩
  · unfold Tick Native.fetch atPC
    change Do C I (go σ p) file (code.getD (WordRAM.idx b p).val _) _ _
    rw [idx_eq room,site]
    have t := Do.execute (C:=C) (I:=I) (σ:=go σ p) (H:=file) (lane:=false) (.both ex ev)
    unfold onward Ordinary.next go at t
    rw [idx_eq room] at t
    exact t
  · intro i mi
    have on := List.mem_range.mp ((PortLaunch.launchedAxes v).2.mem_iff.mpr mi)
    refine ⟨by omega,?_⟩
    change Has J.sc h _ (i+1) (PortLaunch.read J.u y i)
    rw [PortLaunch.readExact v.fresh.signed on]
    exact ⟨_,data (i+1) on,shadow on⟩
  unfold tariff
  rw [←totalColumns J.u J.even,show 193+7=200 from rfl] at bill
  omega

def full (p : Nat) : List Code := program p (p+34) ++ [.execute false publish]

theorem length (p : Nat) : (full p).length=35 := rfl

def bounds (u : Input F P) := cost u + (67+823*grand u+tariff (grand u))

theorem from_loaded {prog : PortChart.Cmd} (v : PortWeighted.Started T prog J y)
    (front back : List Code) (space : Small b (front.length+34))
    (s : Gate.Start J file.env) (price : Weights J file.main)
    (pos : Position J.u σ 0 0 k m) (size : labelAt σ (.reg 6)=J.u.m)
    (room : Small b ((J.u.m+1)*span J.u+2)) (data : Matrix C J.u σ)
    (high : span J.u<r) :
    ∃ target out fee,Run C I (front++full front.length++back)
      (atPC σ file front.length) (.step (atPC target out (front.length+35))) fee ∧
      fee≤bounds J.u ∧ Gate.Start J out.env ∧
      InputAt J.sc (grand J.u) (Source.initialSheet T J.sc J.u y) out.main (fun i=>i+1) r 0 ∧
      out.main .digit=file.main .digit ∧ out.aux=file.aux ∧ target.data=σ.data ∧ target.out=σ.out := by
  let P := front++full front.length++back
  have runAt : Program P front.length (front.length+34) := by
    simpa only [P,full,List.append_assoc] using
      program_placed front ([.execute false publish]++back) (front.length+34)
  have pubAt : P.getD (front.length+34) (.ordinary .abort)=.execute false publish := by
    have e := WordBootCell.embedded (front++program front.length (front.length+34))
      [.execute false publish] back 0 (by decide)
    have eq : (front++program front.length (front.length+34)).length+0=front.length+34 := by
      rw [List.length_append];rfl
    rw [eq] at e
    change _ = Code.execute false publish at e
    simpa only [P,full,List.append_assoc] using e
  obtain ⟨target,tmp,fee,run₁,fee₁,a,c,g,b',d,o⟩ :=
    Gate.run (I:=I) runAt (space.down (by omega)) s price pos size room data
  obtain ⟨_,_,run₂,dg,init,fee₂⟩ := publishAt (C:=C) (I:=I) (σ:=target) v a c high space pubAt
  exact ⟨_,_,_,run₁.append run₂,by unfold bounds;omega,a,init,dg.trans g,b',d,o⟩

theorem panel (data : WordBootRows.Panel C J.u J.x σ file) :
    Matrix C J.u σ ∧ Weights J file.main := by
  refine ⟨?_,(data.rows 0 J.legal.1).main,(data.rows 0 J.legal.1).diffRoom⟩
  intro i hi c hc
  rw [(data.rows _ hi).cells _ hc,J.raw _ _ (by
    have := totalColumns J.u J.even
    unfold grand at this
    omega),ite_eq_left (.inl hi)]

#print axioms from_loaded
#print axioms panel
end Serial
end Gate
end Seed
end WordRAM.Native.Low32
