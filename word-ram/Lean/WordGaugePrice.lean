import WordGaugeInscribe
import WordGaugeClassify
import WordAuditRoots
namespace WordRAM.Native.Low32.Flat.Balanced
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span)
open WordRelative.Source
open Ingest (dir)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open PortController (grand)
open Reopen.Gauge.Word (Shadow Low Fine WordOf center target Bank)
variable {x : Sheet F P} {old h y : Mem b} {p q : Lex P} {α β : Nat→Int}
  {ρ : Env b} {k l m : Nat} {s : Int}

variable {xs : List Nat}

theorem finish (ok : Ready sc u x) (data : Index old x.book (axes x) dir r)
    (reg : Arrangement ρ x.book (axes x) n r)
    (base : Tape old x.book (axes x) dir r)
    (inv : Rev old x.book (axes x) r (axes x).length)
    (t : Nat) (le : t≤x.book.cs.length) :
    ∃ h q,Steps old ρ .old addrE t h q ∧ Clean old h ∧ Tape h x.book (axes x) dir r ∧
      Rev h x.book (axes x) r (axes x).length ∧
      (∀j<t,Target h x.book (axes x) r j) ∧ q≤1+183*t := by
  induction t with
  | zero=>exact ⟨_,_,.start,.refl,base,inv,by intro;intro;omega,by omega⟩
  | succ t ih=>
    obtain ⟨h,q,ev,cl,tap,rev,all,fee⟩:=ih (by omega)
    have sm:=reg.cuts.small.down (show t≤x.book.cs.length by omega)
    have a:=reg.set sm
    have d:=cl.data reg.space data
    obtain ⟨y,_,run,g,ops,keep,v,bnd⟩:=inscribe ok d rev a
      (one_saved reg.work (by decide)) (reg.more.down (by omega)) le
    refine ⟨_,_,.step ev sm run,cl.trans g,
      ⟨fun j hj=>ops (by unfold steps;omega) (tap.links j hj),
       fun j hj=>ops (by unfold steps;omega) (tap.roll j hj),
       fun j hj=>ops (by unfold steps;omega) (tap.leaf j hj)⟩,?_,?_,by omega⟩
    · intro j hj
      exact (keep _ (data.dim _ (axis_mem hj))).trans (rev _ hj)
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with prev|rfl
    · have st:=ok.state.mounted.st
      have dk:=Slice.docket st ok.state.mounted.stock.cab
      have mk:=key_mem (show j<x.book.cs.length by omega)
      have live:=st.escrow.toNetwork.loc.scope _ mk _ (dk.both mk).1
      refine ⟨ops (by omega) (all j prev).1,?_⟩
      rw [keep _ (data.dim _ live)]
      exact ops (by omega) (all j prev).2
    exact v

def prepare := Cmd.both schedule (.both (.loop .old (.reg .terms) invert) (.loop .old (.reg .tj) addrE))
def drive := Cmd.both prepare batch

theorem arranged (ok : Ready sc u x) (data : Index old x.book (axes x) dir r)
    (reg : Arrangement ρ x.book (axes x) n r) :
    ∃ h q,Exec old ρ prepare h q ∧ Clean old h ∧ Extend h x.book (axes x) r ∧
      q≤20+(103+30*x.book.cs.length)*(x.book.cs.length+(axes x).length)+24*(axes x).length+183*x.book.cs.length := by
  obtain ⟨h,_,run,cl,tap,bnd⟩:=program ok data reg
  have nd:(axes x).Nodup:=(ok.state.mounted.st.armed.ready.live.sparse).1
  obtain ⟨g,_,first,f,t',l,fee⟩:=inverse nd (cl.data reg.space data) reg tap _ (Nat.le_refl _)
  obtain ⟨y,_,second,w,z,v,all,cost⟩:=finish ok ((cl.trans f).data reg.space data) reg t' l _ (Nat.le_refl _)
  exact ⟨_,_,.both run (.both (.loop (var_read reg.work) first) (.loop (var_read reg.cuts) second)),
    (cl.trans f).trans w,⟨z,v,fun j hj=>(all j hj).1,fun j hj=>(all j hj).2⟩,by omega⟩

def rate (x : Sheet F P) (n : Nat) :=
  30+(103+30*x.book.cs.length)*(x.book.cs.length+(axes x).length)+
    24*(axes x).length+183*x.book.cs.length+(12+14220*(n+1))*count x

structure Protected (old h : Mem b) (n r : Nat) : Prop where
  main : h .digit=old .digit
  raw : ∀i<r,∀k<n+1,get h .gram 0 i k=get old .gram 0 i k
  rest : ∀p:Nat,Small b p→2≤p→∀i j,get h .gram p i j=get old .gram p i j

theorem native (ok : Ready sc u x) (data : Index file.main x.book (axes x) dir r)
    (reg : Arrangement file.env x.book (axes x) n r)
    (pre : InputAt sc n x file.main dir r 0)
    (inst : Native.fetch code σ=.execute false drive) :
    ∃ h q,Run C I code ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩) q ∧
      Protected file.main h n r ∧ Index h x.book (axes x) dir r ∧
      InputAt sc n x h dir r 0 ∧ Extend h x.book (axes x) r ∧
      Exact sc h x n r ∧ q≤rate x n := by
  obtain ⟨g,q₁,run,cl,tap,bnd⟩:=arranged ok data reg
  have init : InputAt sc n x g dir r 0 :=
    ⟨fun i mi=>⟨(pre.base i mi).1,cl.keep (pre.base i mi).2⟩,pre.zero.1,cl.keep pre.zero.2⟩
  obtain ⟨h,q₂,ev,fr,out,e,lim⟩:=generate ok tap reg.toRegisters init
  have save:=Freeze.save ev (by simp [Freeze.onlyZero,batch,row,Low32.cycle])
  refine ⟨h,q₁+q₂+1,.one ?_,⟨fr.other.trans cl.other.symm,?_,?_⟩,save.data reg.space (cl.data reg.space data),
    ⟨fun i mi=>⟨(init.base i mi).1,(init.base i mi).2.kept fr (init.base i mi).1⟩,
      init.zero.1,init.zero.2.kept fr init.zero.1⟩,out,e,?_⟩
  · unfold Tick;rw [inst];exact .execute (.both run ev)
  · intro i hi k hk
    exact (fr.data _ hi _ hk).trans (cl.grid 0 small_zero (by decide) _ _).symm
  · intro p sp lo i j
    exact (save _ sp (by omega) i j).symm.trans (cl.grid _ sp (by omega) _ _).symm
  unfold rate;omega

#print axioms native
end WordRAM.Native.Low32.Flat.Balanced
