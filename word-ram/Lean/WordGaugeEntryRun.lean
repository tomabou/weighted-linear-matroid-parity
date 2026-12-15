import WordGaugeEntryStep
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
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Entry
open WordOrbit.Parent BoardCalendar BoardWalk Trail
open Relay (parent Table)
variable {q₀ : Tiles} {v e : Nat} {Gph : ParityBR.Graph Nat} {pool : Nat→Roster} {xs : Legs}
  {l : Log F P} {A : Desk F P} {c : Cutout}


def SameGate (h : Mem b) (c : Nat→Int) := ∀k,Small b (k+1)→view h k=c k

theorem iterate (a : Const ρ) (end_ : atReg ρ .width p)
    (ch : Chain q₀ i p xs) (m : Map h q₀ f xs p) (s : Slot h i r)
    (tbl : Relay.Table h) (old : Nat→Nat) (same : Same b (parent h) old)
    (dict : Nat→Int) (pre : SameGate h dict)
    (tape : Steps out ρ .inner step k h (1+k*742)) (len : xs.length≤n) (cap : Small b (k+n)) :
    ∃z,Steps out ρ .inner step (k+n) z (1+(k+n)*742) ∧ Delta h z ∧ Relay.Table z ∧
      Same b (parent z) (WordOrbit.Parent.update old (script f r xs)) ∧ SameGate z (log dict f xs) := by
  induction n generalizing h i k r xs old dict with
  | zero=>cases ch <;> simp at len
  | succ n ih=>
    have cc : Const (bind ρ .inner k):=⟨a.one,a.neg,a.space⟩
    have ee : atReg (bind ρ .inner k) .width p:=end_
    have gl : Small b (k+1+n):=cap.down (by omega)
    have one {z : Mem b} (u : Exec h (bind ρ .inner k) step z 739) :
        Steps out ρ .inner step (k+1) z (1+(k+1)*742):=by
      rw [show 1+(k+1)*742=1+k*742+739+3 by omega]
      exact .step tape (cap.down (by omega)) u
    rw [show k+(n+1)=k+1+n by omega]
    cases ch with
    | @last i j=>
      obtain ⟨o,run,fr,to,mo,slot,eq,rec₀⟩:=advance cc ee m (List.mem_cons_self ..) s tbl
      have now : Same b (parent o) (WordOrbit.Parent.set old (f i) r):=by
        intro j sj;rw [eq _ sj];exact same.more _ sj
      have mid : SameGate o (assign dict (f i) i):=by
        intro k sk;rw [rec₀ _ sk];unfold assign;rw [pre _ sk]
      have hslot : Slot o i r:=by simpa [forward,back] using slot
      cases n with
      | zero=>exact ⟨o,one run,fr,to,now,mid⟩
      | succ n=>
        have sz : [(i,p)].length≤n+1:=Nat.succ_le_succ (Nat.zero_le _)
        obtain ⟨z,op,delta,tz,w,ng⟩:=ih .last mo hslot to _ now _ mid (one run) sz gl
        refine ⟨z,op,fr.trans delta,tz,?_,?_⟩
        · intro c sm;rw [w _ sm];simp [script,WordOrbit.Parent.update,WordOrbit.Parent.set];grind only
        intro c sm;rw [ng _ sm];simp [log,assign];grind only
    | @next i j p xs ne h=>
      obtain ⟨o,run,fr,to,mo,slot,eq,rec₀⟩:=advance cc ee m (List.mem_cons_self ..) s tbl
      have now : Same b (parent o) (WordOrbit.Parent.set old (f i) r):=by
        intro j sj;rw [eq _ sj];exact same.more _ sj
      have mid : SameGate o (assign dict (f i) i):=by
        intro k sk;rw [rec₀ _ sk];unfold assign;rw [pre _ sk]
      have hslot : Slot o (q₀.mate j) j:=by simpa [forward,back,ne] using slot
      have rest : Map o q₀ f xs p:=⟨fun _ _ t=>mo.data _ _ (List.mem_cons_of_mem _ t),
        fun _ _ t=>mo.next _ _ (List.mem_cons_of_mem _ t)⟩
      obtain ⟨z,op,delta,tz,w,ng⟩:=ih h rest hslot to _ now _ mid (one run) (Nat.le_of_succ_le_succ len) gl
      exact ⟨z,op,fr.trans delta,tz,w,ng⟩


def path := Cmd.both Trail.setup (.loop .inner (.reg .terms) step)
theorem execute (a : Trail.Args ρ N i r p)
    (ch : Chain q₀ i p xs) (m : Map h q₀ f xs p)
    (tbl : Relay.Table h) (le : xs.length≤N) :
    ∃z,Exec h ρ path z (742*N+90) ∧ Delta h z ∧ Relay.Table z ∧
      Same b (parent z) (WordOrbit.Parent.update (parent h) (script f r xs)) ∧ SameGate z (log (view h) f xs) := by
  have ss : Small b 11:=a.space.down (by decide)
  have sb : Small b 8:=a.space.down (by decide)
  let y:=WordRAM.put (WordRAM.put h .gram 8 11 0 i) .gram 8 11 1 r
  have fr : Frame h y 8 11:=(Frame.id.put _ _).put _ _
  have s:Slot y i r:=by
    refine ⟨?_,WordRAM.written sb ss (sb.down (by decide)) a.sender.fit⟩
    unfold y
    rw [read_put _ _ _ sb ss small_zero _ _ _ a.sender.fit,ite_eq_right (by simp)]
    exact WordRAM.written sb ss small_zero a.start.fit
  have tm:=fr.gr _ sb 4 (sb.down (by decide)) (.inr (by decide))
  have t:Relay.Table y:=fun k sk=>by rw [tm];exact tbl k sk
  have eq : Same b (parent y) (parent h):=by
    intro j sj;unfold parent Relay.key;rw [tm]
  have run : Exec h ρ Trail.setup y (43+43):=
    .both (.store (a.literal _ (by decide)) (a.literal _ (by decide)) zero_read (var_read a.start))
      (.store (a.literal _ (by decide)) (a.literal _ (by decide)) (var_read a.one) (var_read a.sender))
  have pre:SameGate y (view h):=fun _ _=>fr.gr _ sb _ (a.space.down (by decide)) (by decide) _
  have dl:Delta h y:=⟨fun _ sx _ sy ne=>fr.gr _ sx _ sy (by omega),fr.other⟩
  obtain ⟨z,op,delta,l,w,ng⟩:=iterate a.toConst a.stop ch (m.shift fr ss (.inr rfl)) s t _ eq _ pre
    (k:=0) Steps.start le (a.len.small.down (by omega))
  rw [Nat.zero_add] at op
  rw [show 742*N+90=43+43+(1+(1+N*742)+2) by omega]
  exact ⟨_,.both run (.loop (var_read a.len) op),dl.trans delta,l,w,ng⟩


variable {s : Log F P} {B : RebuildLive.State F (Lex P)} {mk : k∈B.w.keys}
  {δ : Lex P} {g₀ : Nat} {cells : Nat→Roster}
open RebuildMove (bud)

local notation "Z" => (Log.shade (s.openArm B k mk δ q₀ pool r p xs) cells)
theorem native (run : Thread s B k g₀ r mk sc δ q₀ pool e p xs)
    (ok : Break s B k r g₀ mk sc δ) (lay : Inside q₀ Gph B k g₀)
    (seq : Along q₀ Gph pool g₀ e p xs)
    (a : Trail.Args file.env N e r p) (physical : Trail.Packed file.main q₀ s.offset)
    (table : Relay.Table file.main)
    (old : Wired file.main s.desk.s)
    (prev : Used N s.desk.s (bud B.w k) p (parent file.main))
    (bound : bud B.w k<N) (len : q₀.units.length≤N)
    (room : ∀i,(Z).desk.s.g.role i=.plus → Small b ((Z).desk.s.g.block i+1))
    (code : Native.fetch prog σ=.execute false path) :
    ∃out,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=out}⟩) (742*N+91) ∧
      Delta file.main out ∧ Relay.Live out N (Z).desk.s ∧ Wired out (Z).desk.s := by
  have c:=chain seq.1 run.unique
  have m:=physical.load lay.layout (ok.named (width:=xs.length) (p:=p) lay) seq.1
  obtain ⟨y,op,fr,tb,stable,ng⟩:=execute a c m table (Nat.le_trans run.bound len)
  have post := unfoldArm (mk:=mk) (l:=s) (δ:=δ) (q:=q₀) (pool:=pool) (r:=r) (xs:=xs) bound prev
  have exact₀:=dim (pool:=cells) post
  have stored := spread (mk:=mk) (l:=s) (δ:=δ) (q₀:=q₀) (pool:=pool) (r:=r) (xs:=xs) (p:=p) old
  refine ⟨y,.one ?_,fr,⟨tb,fun i mi=>(stable _ (room i mi)).trans (exact₀ i mi),room⟩,
    fun i mi=>(ng _ (room i mi)).trans (stored i (Desk.dimPlus.mp mi))⟩
  unfold Tick;rw [code];exact .execute op

#print axioms native
end Entry

end Tint
end WordRAM.Native.Low32.Chrono
