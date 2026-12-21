import Sq28.DiscreteCases
import Sq28.Batch

/-! The scheduling hints select a grid and search budget.
Their origin and efficiency are irrelevant to coverage. -/
namespace Sq28.Discrete

inductive Route where
  | coarse
  | focus
  | medium
  | fine
  | mixed
  | extra
  deriving DecidableEq

def Route.grid : Route → Grid
  | .coarse => Sq28.Discrete.coarse
  | .focus => Sq28.Discrete.focus
  | .medium => Sq28.Discrete.medium
  | .fine => Sq28.Discrete.fine
  | .mixed => Sq28.Discrete.mixed
  | .extra => Sq28.Discrete.extra

def Route.plan : Route → Schedule
  | .coarse => ⟨false, 22, 451⟩
  | .focus => ⟨true, 25, 1001⟩
  | .medium => ⟨true, 28, 751⟩
  | .fine => ⟨false, 28, 1001⟩
  | .mixed => ⟨true, 28, 1601⟩
  | .extra => ⟨false, 32, 2001⟩

def focusSet : List ℕ := [
  4294434655,4293910367,4293656415,4294434527,4293910239,4294917855,4294819551,4294688479,
  4294426335,4293902047,4227841759,4294409951,4293394143,4227333855,4260888031,4227791839,
  4293906399,4293652447,4227592159,4293390303,4227330015,4285525983,4294909919,4294418399,
  4293894111,4227833823,4294860767,4294402015,4293386207,4294541279,4293525471,4285399007,
  4294924223,4293900223,4293392319,4278169535,4294795199,4294852543,4278042559,4294928255,
  4294432639,4293908351,4294801279,4293654399,4278169471,4294864767,4294799231,4294668159,
  4294406015,4293848959,4293652351,4293390207,4294860671,4294795135,4294369151,4293844863,
  4293779327,4278042495,4294737791,4293590911,4294936575,4294920191,4294428671,4293904383,
  4294682623,4294420479,4294174719,4294809599,4294416383,4293892095,4294662143,4294301695,
  4293646335,4294555647,4294293503,4294162431,4294539263,4294047743]

def mediumSet : List ℕ := [
  4294819295,4225760223,4294787039,4294655967,4293771231,4293640159,4294913983,4293898175,
  4294787007,4294279103,4277534655]

def fineSet : List ℕ := [
  4294688223,4292820959,4291805151,4294408127,4294668223,4294406079,4293652415,4293390271,
  4293771199,4293263295,4294666239,4293650431,4294793215,4293777407]

def mixedSet : List ℕ := [
  4261392319,4277661631,4260884415,4261265343,4294911999,4293896191]

def extraSet : List ℕ := [
  4294404095,4293388287,4293769215,4294277119]

def selectRoute (m : ℕ) : Route :=
  if m ∈ focusSet then .focus else
  if m ∈ mediumSet then .medium else
  if m ∈ fineSet then .fine else
  if m ∈ mixedSet then .mixed else
  if m ∈ extraSet then .extra else
  .coarse

def runRoute (k : Route) (ms : Array ℕ) : Bool :=
  batch k.grid k.plan (ms.filter fun m => decide (selectRoute m = k))

def band00 : List (Array ℕ) := [
  maskBlock00,maskBlock01,maskBlock02,maskBlock03,maskBlock04,maskBlock05,
  maskBlock06,maskBlock07,maskBlock08,maskBlock09]

def band01 : List (Array ℕ) := [
  maskBlock10,maskBlock11,maskBlock12,maskBlock13,maskBlock14,maskBlock15,
  maskBlock16,maskBlock17,maskBlock18]

def band02 : List (Array ℕ) := [
  maskBlock19,maskBlock20,maskBlock21,maskBlock22]

def band03 : List (Array ℕ) := [
  maskBlock23,maskBlock24,maskBlock25]

def band04 : List (Array ℕ) := [
  maskBlock26,maskBlock27,maskBlock28,maskBlock29,maskBlock30,maskBlock31,
  maskBlock32]

def band05 : List (Array ℕ) := [
  maskBlock33,maskBlock34,maskBlock35,maskBlock36,maskBlock37,maskBlock38,
  maskBlock39]

def band06 : List (Array ℕ) := [
  maskBlock40,maskBlock41,maskBlock42,maskBlock43]

def band07 : List (Array ℕ) := [
  maskBlock44,maskBlock45]

def band08 : List (Array ℕ) := [
  maskBlock46,maskBlock47]

def band09 : List (Array ℕ) := [
  maskBlock48,maskBlock49,maskBlock50,maskBlock51,maskBlock52,maskBlock53]

def band10 : List (Array ℕ) := [
  maskBlock54,maskBlock55,maskBlock56]

def band11 : List (Array ℕ) := [
  maskBlock57,maskBlock58,maskBlock59]

def band12 : List (Array ℕ) := [
  maskBlock60,maskBlock61]

def band13 : List (Array ℕ) := [
  maskBlock62]

def band14 : List (Array ℕ) := [
  maskBlock63]

def band15 : List (Array ℕ) := [
  maskBlock64]

def band16 : List (Array ℕ) := [
  maskBlock65,maskBlock66]

def band17 : List (Array ℕ) := [
  maskBlock67]

def band18 : List (Array ℕ) := [
  maskBlock68]

def band19 : List (Array ℕ) := [
  maskBlock69]

def band20 : List (Array ℕ) := [
  maskBlock70,maskBlock71]

def bands : List (List (Array ℕ)) := [
  band00,band01,band02,band03,band04,band05,band06,
  band07,band08,band09,band10,band11,band12,band13,
  band14,band15,band16,band17,band18,band19,band20]

set_option maxRecDepth 8000 in
theorem bands_all : bands.flatten.toArray = maskBlocks := by rfl

end Sq28.Discrete
