import WordAfterCutHeader
namespace WordRAM.Native.Pane.AfterCut
open WordRAM WordRAM.Native Ordinary Low32
open WordRAM.Native.Probe (index Lines)
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open WordWide (lit)
open _root_.WordRAM.Native.Low32.Chrono.Tint (Reads load)
set_option maxRecDepth 8500
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc h i z N P fee top x tip p :Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ:State b f} {H J:File b} {prog:List Code}
  {ρ:Env b} {s:Mem b}

def prior:Expr:=.load .gram (lit 27) (lit 12) (.reg .old)
def last:Expr:=.load .gram (lit 13) .zero (lit 6)
def lead:Expr:=.load .gram (lit 27) (lit 31) (lit 3)
def point:Expr:=.load .gram (lit 27) (lit 31) (lit 5)
def face:Expr:=lookup 14 lead
def mate:Expr:=.add point (.reg .labels)
def row:Expr:=.test face point mate
def col:Expr:=.test face mate point
def shift:Expr:=.add (.reg .old) (.mul (.reg .scale) last)
def atAxis:Expr:=.test shift row (.test (.add shift (.reg .scale)) col prior)

structure Names (s:Mem b) (top tip p:Nat) (rev:Bool):Prop where
  prev:get s .gram 13 0 6=top
  lead:get s .gram 27 31 3=p
  next:get s .gram 27 31 5=tip
  dir:get s .gram 8 14 p=if rev then 1 else 0

def Source (s:Mem b) (top tip x i:Nat) (rev:Bool):Prop:=
  (x<top ∧ get s .gram 27 12 x=i) ∨
  (x=top ∧ i=(if rev then tip+1 else tip)) ∨
  (x=top+1 ∧ i=(if rev then tip else tip+1))

variable {rev:Bool}
theorem decodeAxis (c:Const ρ) (src:atReg ρ .old x) (a:Names s top tip p rev)
    (inv:Source s top tip x i rev) (room:Small b (top+1)) (free:Small b (tip+1)):
    Reads s ρ atAxis i := by
  have floor:Reads s ρ last top:=by
    rw [←a.prev]
    exact .raw (.load (c.literal _ (by decide)) zero_read (c.literal _ (by decide))) (by decide)
  have delta : Reads s ρ shift ((x:Int)-top):=Reads.diff c (.reg src) floor src.small (room.down (by omega))
  have choose:Reads s ρ lead p:=by
    rw [←a.lead]
    exact .raw (.load (c.literal _ (by decide)) (c.literal _ (by decide)) (c.literal _ (by decide))) (by decide)
  have flag:Reads s ρ face (if rev then 1 else 0):=by
    obtain ⟨k,a₁,l⟩:=choose
    rw [←a.dir]
    refine .raw (.load (c.literal _ (by decide)) (c.literal _ (by decide)) a₁) ?_
    exact Nat.add_le_add_right (Nat.add_le_add_left l _) _
  have edge : Reads s ρ point tip:=by
    rw [←a.next]
    exact .raw (.load (c.literal _ (by decide)) (c.literal _ (by decide)) (c.literal _ (by decide))) (by decide)
  have bud:Reads s ρ mate (tip+1:Nat):=by
    rw [Int.natCast_add,Int.natCast_one]
    exact edge.added (.reg c.one) (by simpa using nat_fits free)
  have a0:Reads s ρ row ((if rev then tip+1 else tip):Nat):=by
    cases rev
    · exact Reads.yes flag edge
    exact Reads.no flag (by decide) bud
  have a1:Reads s ρ col ((if rev then tip else tip+1):Nat):=by
    cases rev
    · exact Reads.yes flag bud
    exact Reads.no flag (by decide) edge
  rcases inv with ⟨small,key⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have q:Reads s ρ prior i:=by
      rw [←key]
      exact .raw (.load (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read src)) (by decide)
    have d:=delta.added (.reg c.neg) (by unfold Fits;unfold Small at room;omega)
    exact delta.no (by omega) (d.no (by omega) q)
  · rw [Int.sub_self] at delta
    exact delta.yes a0
  have d:=delta.added (.reg c.neg) (by unfold Fits;unfold Small at room;omega)
  rw [show ((top+1:Nat):Int)-top+(-1)=0 by omega] at d
  exact delta.no (by omega) (d.yes a1)

def paintAxis (pc:Nat):List Code:= [.capture .old (.reg 22)]++paint (pc+1) (addressBlock atAxis)

theorem axisRun (site:Lines b pc (paintAxis pc) prog)
    (a:Names H.main top tip p rev) (inv:Source H.main top tip (index σ 22) i rev)
    (room:Small b (top+1)) (free:Small b (tip+1))
    (data:get H.main .gram 8 0 i=(z+1:Nat)) (key:z<N) (dst:index σ 23=h) (low:25<h)
    (ready:atReg H.env .terms N) (wide:Small b (4*N)) (c:Const H.env)
    (base:index σ 25=P) (tree:WordRAM.Native.Low32.Flat.Trie.Tree P N σ) :
    ∃τ J q,Run C I prog (atPC σ H pc) (.step (atPC τ J (pc+20))) q ∧
      q≤WordRAM.Native.Low32.Flat.Trie.costAt N+(load atAxis+27) ∧ Placed σ τ H J h z:=by
  have cap:Small b (pc+20):=site.cap
  unfold paintAxis at site
  obtain ⟨before,last⟩:=Consult.Track.Sweep.split site
  let A:=save H .old (index σ 22)
  have e:=WordBootGate.captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.old) (a:=.reg 22)
    (cap.down (show pc≤pc+20 by omega)) (before.line 0 (by decide))
  have cfg:Const A.env:=⟨by simpa [A,atReg,save,WordRAM.bind] using c.one,
    by simpa [A,atReg,save,WordRAM.bind] using c.neg,c.space⟩
  have terms:atReg A.env .terms N:=by simpa [A,atReg,save,WordRAM.bind] using ready
  have address:atReg A.env .old (index σ 22):=ownEnv H .old (WordBootGate.captured σ (.reg 22))
  obtain ⟨r,got,cost⟩:=decodeAxis cfg address a inv room free
  have go:=readBlock cfg got data (wide.down (by omega))
  obtain ⟨τ,J,k,run,fee,hold⟩:=paintAt (C:=C) (I:=I) (σ:=σ) (H:=A) last go key dst low terms wide cfg base tree
  refine ⟨τ,J,_,Run.more e run,by omega,⟨hold.ptr,hold.value,hold.copied,hold.keep,hold.main,hold.aux,?_,hold.data,hold.out⟩⟩
  intro r l m n
  exact (hold.env _ l m n).trans (by simp [A,save,WordRAM.bind,l])

#print axioms decodeAxis
#print axioms axisRun
end WordRAM.Native.Pane.AfterCut
