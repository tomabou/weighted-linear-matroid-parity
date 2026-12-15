import WordGrowCampus
import WordGaugeSeedRun
import WordGaugeClone
import WordGaugeReset
import WordGaugeEntryInit
import WordBasisFirst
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

namespace Cold
open PortChart (Job)
open Ingest (addrAt)
variable {J : Job F P} {Y : Ctrl F P} {program : PortChart.Cmd}

/-- Populate the exact block number vector, including zeros on all physical
holes. Initial launch metadata records the unshifted i/2. -/
def erase := Cmd.loop .inner (.reg .terms) (cell 0 .zero)
def labelAt:=Expr.add (Start.metadata 0) (.reg .labels)
def labels:=Cmd.loop .inner (.reg .old) (cell 0 labelAt)

theorem wipe (c:Const ρ) (len:atReg ρ .terms N) (h:Mem b):
    ∃y, Exec h ρ erase y (4+N*24) ∧ Frame h y 8 0 ∧ ∀i<N,get y .gram 8 0 i=0:=by
  apply GaugeClass.loop len (fun j y=>Frame h y 8 0 ∧ ∀i<j,get y .gram 8 0 i=0)
    ⟨.id,by simp⟩
  rintro i mi y ⟨fr,p⟩
  have a:Const (bind ρ .inner i):=⟨c.one,c.neg,c.space⟩
  have si:atReg (bind ρ .inner i) .inner i:=one_bound (len.small.down (by omega))
  refine ⟨_,.store (a.literal _ (by decide)) (a.literal _ (by decide)) (var_read si)
    zero_read,fr.put _ _,?_⟩
  intro j sj
  rw [read_put _ _ _ (c.space.down (by decide)) small_zero (len.small.down (by omega))
    _ _ _ (nat_fits small_zero)]
  split
  · rfl
  next e=>exact p j (by have : j≠i:=by intro eq;apply e;simp [eq]
                        omega)

theorem keys (c:Const ρ) (len:atReg ρ .terms N) (st:atReg ρ .old (span J.u))
    (md:Seed.Metadata J h) :
    ∃z, Exec h ρ (.both erase labels) z (4+N*24+(4+span J.u*41)) ∧
      Frame h z 8 0 ∧ ∀i<N,get z .gram 8 0 i=if i<span J.u then ((i/2+1:Nat):Int) else 0:=by
  obtain ⟨y,e,fr,zero⟩:=wipe c len h
  have w:∃z, Exec y ρ labels z (4+span J.u*41) ∧ Frame y z 8 0 ∧
      ∀i<N,get z .gram 8 0 i=if i<span J.u then ((i/2+1:Nat):Int) else 0:=by
    apply GaugeClass.loop st (fun q z=>Frame y z 8 0 ∧
      ∀i<N,get z .gram 8 0 i=if i<q then ((i/2+1:Nat):Int) else 0)
      ⟨.id,by simpa only [Nat.not_lt_zero,ite_false] using zero⟩
    rintro i mi z ⟨g,m⟩
    have a:Const (bind ρ .inner i):=⟨c.one,c.neg,c.space⟩
    have si:atReg (bind ρ .inner i) .inner i:=one_bound (st.small.down (by omega))
    have lt:=st.small.down (show i+1≤span J.u from mi)
    have eq:Eval z (bind ρ .inner i) (Start.metadata 0) (i/2:Nat) 16:=by
      have ex:=addrAt (h:=z) a _ si lt 0 (by decide)
      rw [(fr.trans g).gr _ (c.space.down (by decide)) _ lt (.inl (by decide)),md.coord i mi] at ex
      exact ex
    have fit:Fits b (i/2+1:Nat):=nat_fits (lt.down (by omega))
    have read:Eval z (bind ρ .inner i) labelAt (i/2+1:Nat) 18:=by
      rw [Int.natCast_succ] at fit ⊢
      exact .add eq (var_read a.one) fit
    refine ⟨_,.store (a.literal _ (by decide)) (a.literal _ (by decide)) (var_read si)
      read,g.put _ _,?_⟩
    intro j sj
    rw [read_put _ _ _ (c.space.down (by decide)) small_zero (len.small.down (by omega))
      _ _ _ fit,m j sj]
    grind
  obtain ⟨z,r,f,v⟩:=w
  exact ⟨z,.both e r,fr.trans f,v⟩

theorem coverage (v:PortWeighted.Started T program J Y) (size:span J.u≤N):
    let s:=(initialSheet T J.sc J.u Y).line.desk
    (∀i∈s.shelf.axes,i<N) ∧
    (∀i,s.s.g.role i=.plus → Seen (number s) N (s.s.g.block i+1)) ∧
    (∀i,number s i=if i<span J.u then i/2+1 else 0):=by
  intro s
  have ext (i:Nat):i∈s.shelf.axes ↔ i<span J.u:=
    (PortLaunch.launchedAxes v).2.mem_iff.symm.trans List.mem_range
  refine ⟨fun i m=>Nat.lt_of_lt_of_le ((ext i).mp m) size,?_,?_⟩
  · intro i hi
    have m:=PortLaunch.visible v.fresh.signed hi
    exact ⟨i,Nat.lt_of_lt_of_le m size,by rw [number,ite_eq_left ((ext i).mpr m)]⟩
  intro i
  simp only [number,ext];rfl

#print axioms keys
#print axioms coverage
open WordOrbit.Address (axes)
open Consult.Track.Flow (Flags liftRole)
open PortBill (physical)
structure Preserved (h z:Mem b) : Prop where
  gr:∀p,Small b p→p≠8→∀j k,get z .gram p j k=get h .gram p j k
  other:∀t,t≠.gram→z t=h t

def full:= Cmd.both Start.op (.both (.both erase labels) (.both Marker.mark (.both Entry.clear Relay.restart)))
def fee (N:Nat):=80+(340+Start.form.rate)*N

theorem install (c:Const ρ) (len:atReg ρ .terms N) (st:atReg ρ .old (span J.u))
    (v:PortWeighted.Started T program J Y) (md:Seed.Metadata J h)
    (zero:get h .gram 5 0 9=0) (tbl:Relay.Table h) (size:span J.u≤N):
    let x:=initialSheet T J.sc J.u Y
    ∃z, Fees h ρ full z (fee N) ∧ Preserved h z ∧ Flags z N x.line.desk ∧
      Marker.Stored z x.line ∧ Present z N (axes x):=by
  intro x
  have lo:=c.space
  obtain ⟨room,cov,num⟩:=coverage v size
  obtain ⟨q,e₀,f₀,ps⟩:=Start.writePresent c len st h
  have qmd:=Start.transfer md lo st.small (out:=q) (fun _ sp _ sj ne=>f₀.gr _ sp _ sj (.inl ne))
  obtain ⟨z,⟨n,e₁,bnd⟩,f₁,colors⟩:=change c len (Start.supply c len st qmd ps)
  have zmd:=Start.transfer qmd lo st.small (out:=z) (fun _ sp _ sj ne k=>f₁.gr _ sp _ sj k (.inl ne))
  obtain ⟨d,e₂,f₂,data⟩:=keys c len st zmd
  have rows:tracks d 0 N (number x.line.desk):=by
    intro i mi
    rw [data _ mi,num i]
    split <;> simp
  have short (a:Nat) (lt:a≤66):Small b a:=lo.down lt
  have keep (p:Nat) (sp:Small b p) (ne:p≠8) (j:Nat) (sj:Small b j) (k:Nat):
      get d .gram p j k=get h .gram p j k:=
    (f₂.gr p sp _ sj (.inl ne) k).trans ((f₁.gr p sp _ sj k (.inl ne)).trans
        (f₀.gr p sp _ sj (.inl ne) k))
  have ks:Marker.Keys d x.book.cs:=
    ⟨(keep 5 (short _ (by decide)) (by decide) _ small_zero _).trans zero,fun _ l=>nomatch l⟩
  have baseIdx:Index d N x.book:=⟨fun _ m=>(nomatch m),fun _ m=>(nomatch m),fun _ m=>nomatch m⟩
  have setup:Marker.Setup d N x.line x.book:=⟨rows,baseIdx,ks,fun _ m=>(nomatch m),room⟩
  obtain ⟨A,e₃,f₃,marked⟩:=Marker.all c len setup (initialReady v).1
  have more:tracks A 0 N (number x.line.desk):=(setup.keep f₃ lo).rows
  obtain ⟨B,e₄,f₄,gate⟩:=Entry.init c len more (G:=x.line.desk.s) rfl cov
  have prior:tracks B 0 N (number x.line.desk):=fun i m=>
    (f₄.gr _ (short _ (by decide)) _ small_zero (by decide) _).trans (more i m)
  have tb:Relay.Table B:=by
    intro i si
    simp only [f₄.gr 8 (short _ (by decide)) 4 (short _ (by decide)) (by decide),
      f₃.gr 8 (short _ (by decide)) 4 (short _ (by decide)) (by decide),
      f₂.gr 8 (short _ (by decide)) 4 (short _ (by decide)) (by decide),
      f₁.gr 8 (short _ (by decide)) 4 (short _ (by decide)) i (.inr (.inl (by decide))),
      f₀.gr 8 (short _ (by decide)) 4 (short _ (by decide)) (by decide)]
    exact tbl i si
  obtain ⟨D,e₅,f₅,live⟩:=Relay.freshStart c prior tb len (oldBook:=x.line.desk.s) rfl cov
  have side (j:Nat) (sj:Small b j) (u:j≠4) (t:j≠19) (i:Nat):get D .gram 8 j i=get A .gram 8 j i:=
    (f₅.gr 8 (short _ (by decide)) j sj (.inr u) i).trans (f₄.gr 8 (short _ (by decide)) j sj (.inr t) i)
  have role:Model z N x.line.desk:=⟨_,colors,Start.source v⟩
  have billed:Fees h ρ full D (fee N):=by
    refine ⟨_,.both (.both e₀ e₁) (.both e₂ (.both e₃ (.both e₄ e₅))),?_⟩
    change 4+N*30+(4+span J.u*30)+n+
      (4+N*24+(4+span J.u*41)+(4+N*79+(32+(1+0*409)+2)+(4+N*81+(4+N*51))))≤fee N
    unfold fee
    rw [Nat.add_mul,Nat.mul_comm Start.form.rate]
    omega
  refine ⟨D,billed,⟨?_,?_⟩,⟨?_,live,?_,?_⟩,?_,?_⟩
  · intro p sp ne j k
    have sj:Small b (idx b j).val:=(idx b j).isLt
    have eq: get D .gram p (idx b j).val k=get h .gram p (idx b j).val k:=
      (f₅.gr _ sp _ sj (.inl ne) _).trans ((f₄.gr _ sp _ sj (.inl ne) _).trans
        ((f₃.gr _ sp _ sj (.inl ne) _).trans (keep p sp ne _ sj k)))
    simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq sj)] using eq
  · intro t ne
    rw [f₅.other t ne,f₄.other t ne,f₃.other t ne,f₂.other t ne,f₁.other t ne,f₀.other t ne]
  · intro i mi
    exact (f₅.gr 8 (short _ (by decide)) _ small_zero (by decide) _).trans (prior i mi)
  · intro i mi
    exact (f₅.gr 8 (short _ (by decide)) _ (short _ (by decide)) (by decide) _).trans (gate i mi)
  · apply liftRole role
    intro p m l i
    have sm:=short p (by omega)
    exact (side p sm (by omega) (by omega) i).trans
      ((f₃.gr 8 (short _ (by decide)) _ sm (by omega) _).trans
        (f₂.gr 8 (short _ (by decide)) _ sm (by omega) _))
  · intro i mi
    exact (side 18 (short _ (by decide)) (by decide) (by decide) _).trans (marked i mi)
  intro i mi
  have sp:=short 3 (by decide)
  rw [side 3 sp (by decide) (by decide),f₃.gr 8 (short _ (by decide)) 3 sp (by decide),
    f₂.gr 8 (short _ (by decide)) 3 sp (by decide),
    f₁.gr 8 (short _ (by decide)) 3 sp i (.inr (.inl (by decide))),ps i mi]
  have ext:i∈axes x ↔ i∈List.range (span J.u):=(PortLaunch.launchedAxes v).2.mem_iff.symm
  simp only [ext]

#print axioms install
end Cold
end Tint
end WordRAM.Native.Low32.Chrono
