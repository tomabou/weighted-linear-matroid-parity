import WordClockOfferLayout
import WordClockFacing
namespace WordBootWiredImage
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Repair.Reseat (At image returnPc bundle offerCode sizeOfRead placeLen)
open Native.Probe (Lines)
open RollKernel (Recipe)
set_option maxRecDepth 9100
set_option maxHeartbeats 95000
variable {b k resume stop done hit : Nat} {a : Recipe .rect (2*k) (4*k+1)}
  {o:Exits} {init beforeContact back text extra gap:List Code} {tail:Tail}


open WordRAM.FieldCPU.Repair.Reseat (recovery RouteTo routes)
def meeting (a : Recipe .rect (2*k) (4*k+1)) (o:Exits) (resume stop:Nat) (init:List Code):=
  returnPc a (clockStart a o resume stop init).length+2

def assembled (a : Recipe .rect (2*k) (4*k+1)) (o:Exits)
    (resume stop alt:Nat) (tail:Tail) (init extra back:List Code):=
  let d:=meeting a o resume stop init
  code a o resume stop d (d+12) tail init (recovery d alt++extra) back

theorem basicAt (u:List Code→List Code) (p:Nat) (t:List Code)
    (r:At (p+([]:List Code).length) t (u (([]++t)++[]))):At p t (u t):=by
  simpa only [List.nil_append,List.append_nil,List.length_nil,Nat.add_zero] using r

theorem prefixAt (a:Recipe .rect (2*k) (4*k+1)) (o:Exits) (resume stop done hit:Nat)
    (tail:Tail) (init text back:List Code):
    At (meeting a o resume stop init) text (code a o resume stop done hit tail init text back):=by
  exact basicAt (fun xs=>code a o resume stop done hit tail init xs back)
    (meeting a o resume stop init) text
    (beforeAt a o resume stop done hit tail init [] text [] back)

theorem assembledAt (alt:Nat) (tail:Tail) (extra back:List Code)
    (small:Small b (meeting a o resume stop init+16)) (limit:Small b alt):
    let pc:=(clockStart a o resume stop init).length
    let dest:=meeting a o resume stop init
    let q:=assembled a o resume stop alt tail init extra back
    (∃ rest,q=bundle a (clockStart a o resume stop init) dest rest) ∧
    Small b (returnPc a pc+1) ∧ Lines b (returnPc a pc+1) [Code.ordinary (.jump (dest+12))] q ∧
    RouteTo b dest alt q ∧ At (dest+16) extra q:=by
  intro pc dest q
  have cap:Small b (returnPc a pc+1+1):=small.down (Nat.le_add_right _ _)
  have h:At dest (recovery dest alt++extra) q:=
    prefixAt a o resume stop dest (dest+12) tail init _ back
  have m:=h.split (n:=16) rfl
  exact ⟨clock_layout a o resume stop dest (dest+12) tail init (recovery dest alt++extra) back,
    cap.down (Nat.le_add_right _ _),
    (jumpAt a o resume stop dest (dest+12) tail init (recovery dest alt++extra) back).lines (n:=1) rfl cap,
    routes m.1 small limit,m.2⟩

#print axioms assembledAt
end WordBootWiredImage

