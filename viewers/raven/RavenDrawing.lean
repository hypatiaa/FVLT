import Lean

namespace Raven

/-- Each constructor determines its own number of samples. The successors encode
positive count and positive quadratic denominator without an unchecked default. -/
inductive Recipe where
  | deltas (q0 : Int) (changes : List Int)
  | quadraticFloor (q0 b a : Int) (denPred countPred : Nat)
deriving Repr

def Recipe.count : Recipe → Nat
  | .deltas _ ds => ds.length + 1
  | .quadraticFloor _ _ _ _ n => n + 1

def walk (q : Int) : List Int → List Int
  | [] => [q]
  | d :: ds => q :: walk (q + d) ds

def quadratic (q0 b a : Int) (denPred k : Nat) : Int :=
  let i := (k : Int)
  q0 + i*b + (a*i*(i-1)) / (2*((denPred : Int)+1))

def Recipe.lifts : Recipe → List Int
  | .deltas q ds => walk q ds
  | .quadraticFloor q b a dp n => (List.range (n+1)).map (quadratic q b a dp)

theorem walk_length (q : Int) (ds : List Int) : (walk q ds).length = ds.length + 1 := by
  induction ds generalizing q with
  | nil => rfl
  | cons d ds ih => simp [walk, ih]

theorem lifts_length (r : Recipe) : r.lifts.length = r.count := by
  cases r <;> simp [Recipe.lifts, Recipe.count, walk_length]

theorem walk_append (q : Int) (xs ys : List Int) :
    walk q (xs ++ ys) = (walk q xs).dropLast ++ walk (q + xs.sum) ys := by
  induction xs generalizing q with
  | nil => simp [walk]
  | cons d ds ih =>
    have hn : walk (q+d) ds ≠ [] := by cases ds <;> simp [walk]
    simp [walk, ih, List.dropLast_cons_of_ne_nil hn, Int.add_assoc]

structure Stroke where
  id : String
  conductor : Nat
  validConductor : 2 ≤ conductor
  start : Rat × Rat
  step : Rat
  positiveStep : 0 < step
  recipe : Recipe

/-- A drawing instruction is an exact turn address q mod C, measured in teeth. -/
def tooth (C : Nat) (q : Int) : Int := q % (C : Int)

theorem tooth_whole_turns (C : Nat) (q t : Int) :
    tooth C (q+t*(C : Int)) = tooth C q := by simp [tooth]

def Stroke.teeth (s : Stroke) := s.recipe.lifts.map (tooth s.conductor)

theorem teeth_length (s : Stroke) : s.teeth.length = s.recipe.count := by
  simp [Stroke.teeth, lifts_length]

/-- Interpret a tooth using the caller's direction table. A complex-plane renderer
can supply its coordinate interpretation separately. -/
def path {V : Type} (advance : V → Int → V) (start : V) (teeth : List Int) : List V :=
  teeth.scanl advance start

theorem path_vertex_count {V : Type} (advance : V → Int → V) (start : V) (s : Stroke) :
    (path advance start s.teeth).length = s.recipe.count + 1 := by
  simp [path, teeth_length]

/-- Rational signed phase between ticks, in teeth. The final tick uses q1=q0. -/
def interpolate (q0 q1 : Int) (u : Rat) : Rat :=
  (q0 : Rat) + ((q1 : Rat) - (q0 : Rat))*u

theorem interpolate_start (q r : Int) : interpolate q r 0 = (q : Rat) := by
  grind [interpolate]

theorem interpolate_end (q r : Int) : interpolate q r 1 = (r : Rat) := by
  grind [interpolate]

theorem final_tick_hold (q : Int) (u : Rat) : interpolate q q u = (q : Rat) := by
  grind [interpolate]

/-- Identical graphical endpoints can have different sound trajectories. -/
theorem one_extra_turn :
    tooth 4 0 = tooth 4 4 ∧ interpolate 0 0 (1/2) ≠ interpolate 0 4 (1/2) := by decide +kernel

example : (.deltas 0 [1,1,1] : Recipe).lifts = [0,1,2,3] := by decide
example : quadratic 0 0 (-1) 1 2 = -1 := by decide

end Raven

namespace Raven

structure Ink extends Stroke where
  label : String := ""
  colour : String := "#292b2c"
  width : Rat := 1

structure Audio where
  sampleRate : Nat
  ticksPerSecond : Rat
  carrierHz : Rat
  gain : Rat
  repetitions : Nat

structure Score where
  title : String
  viewport : Rat × Rat × Rat × Rat
  streams : List Ink
  audio : Audio

/-- Surface syntax uses the positive denominator and actual sample count. -/
syntax "quadPhases(" term "," term "," term "," term "," term ")" : term
macro_rules
  | `(quadPhases($q, $b, $a, $d, $n)) =>
    `(let denom : Nat := $d; let count : Nat := $n
      have _ : 0 < denom := by decide
      have _ : 0 < count := by decide
      Recipe.quadraticFloor $q $b $a (denom-1) (count-1))

/-- A native Lean score with the same field names and two heading primitives. -/
def square : Ink where
  id := "gesture-1"
  label := "quarter-turn square"
  conductor := 4
  validConductor := by decide
  start := (0,0)
  step := 1
  positiveStep := by decide +kernel
  recipe := .deltas 0 [1,1,1]

def rosette : Ink :=
  { square with
    id := "path-1"
    conductor := 10080
    validConductor := by decide
    recipe := quadPhases(0,16,1,8,1008) }

def exampleScore : Score where
  title := "Square and quadratic-floor rosette stroke"
  viewport := (0,0,1145,1374)
  audio := ⟨24000,600,220,9/50,3⟩
  streams := [square, rosette]

/-- At conductor four the graphical vectors have integer Cartesian coordinates. -/
def squareVertices := path (fun (p : Int × Int) t =>
  match t with
  | 0 => (p.1+1,p.2)
  | 1 => (p.1,p.2+1)
  | 2 => (p.1-1,p.2)
  | _ => (p.1,p.2-1)) (0,0) square.toStroke.teeth

theorem square_closes :
    squareVertices = [(0,0),(1,0),(1,1),(0,1),(0,0)] := by decide +kernel

end Raven

/-! Executable drawing-command compiler for the frozen v0.5.3 Raven.
    Inputs are 13 sampled region stencils, the orientation field, brush settings,
    reserve recipes, and the shared 10080-tooth coordinate table. -/
open Lean
namespace Raven.Finishing

structure Family where
  kind : String
  src : String
  region : Nat
  layer : Int
  spacing : String
  tooth : String
  jitter : Int
  cross : Int
  add : Int
  m : Int
  b : Int
  len : Nat
  a : Int
  clip7 : Bool
  clipLum : Bool
  deriving FromJson, Inhabited

structure Brush where
  layer : String
  kind : String
  x : String
  y : String
  width : String
  q : Int
  b : Int
  a : Int
  n : Nat
  deriving FromJson, Inhabited

structure Settings where
  width : Nat
  height : Nat
  conductor : Nat
  cols : Nat
  rows : Nat
  step : Nat
  rot : Array Int
  coh : Array Int
  eye : Array Int
  den : Nat
  families : Array Family
  branches : Array Brush
  deriving FromJson

abbrev Point := Float × Float
abbrev Pen := StateM ByteArray Unit

def f (i : Int) : Float := i.toInt64.toFloat
def flo (x : Float) : Int := x.floor.toInt64.toInt
def rnd (x : Float) : Int := flo (x+0.5)
def bits (s : String) := Float.ofBits s.toNat!.toUInt64
def num (n : Nat) : Pen := modify fun b =>
  ((b.push n.toUInt8).push (n >>> 8).toUInt8 |>.push (n >>> 16).toUInt8).push (n >>> 24).toUInt8
def real (x : Float) : Pen := do
  let u := x.toBits.toNat
  num u
  num (u >>> 32)
def pt (p : Point) : Pen := do real p.1; real p.2
def read64 (bs : ByteArray) (i : Nat) : Float := Id.run do
  let mut u : UInt64 := 0
  for j in [:8] do u := u ||| ((bs[i+j]!).toUInt64 <<< (j*8).toUInt64)
  return Float.ofBits u

def heading (c : Nat) (fml : Family) (m : Int) (j : Nat) : Nat :=
  let a := if fml.kind == "arc" then
    let b := if fml.src == "eye" then fml.b else rnd (f (fml.b*fml.m)/f m)
    b*((j : Int)-(m-1)/2)
  else
    let k := (j : Int)-(fml.len/2 : Nat)
    fml.a*(k*(k-1)/2)
  (a % (c : Int)).toNat

def pattern (c : Nat) (circle : Array Point) (family : Family) (m : Int) : Pen := do
  let n := if family.kind == "arc" then m.toNat else family.len
  num n
  let mut x := 0.0
  let mut y := 0.0
  let mut points : Array Point := #[(0,0)]
  let mut xmin := 0.0
  let mut xmax := 0.0
  let mut ymin := 0.0
  let mut ymax := 0.0
  for j in [:n] do
    let q := heading c family m j
    num q
    let (dx,dy) := circle[q]!
    x := x + bits family.tooth * dx
    y := y + bits family.tooth * dy
    let a := x.toFloat32.toFloat
    let b := y.toFloat32.toFloat
    points := points.push (a,b)
    xmin := min xmin a; xmax := max xmax a
    ymin := min ymin b; ymax := max ymax b
  for (a,b) in points do
    pt ((a-(xmin+xmax)/2).toFloat32.toFloat, (b-(ymin+ymax)/2).toFloat32.toFloat)

structure Tile where
  x : Float
  y : Float
  h : Nat
  variant : Nat
  deriving Inhabited

def maskAt (mask : ByteArray) (w : Nat) (x y : Float) : Nat :=
  let i := 2*(y.toUInt64.toNat*w+x.toUInt64.toNat)
  mask[i]!.toNat + 256*mask[i+1]!.toNat

def oriented (s : Settings) (x y : Float) : Nat :=
  min (s.rows-1) (y.toUInt64.toNat / s.step) * s.cols +
  min (s.cols-1) (x.toUInt64.toNat / s.step)

def regularTile (s : Settings) (mask : ByteArray) (g : Family) (k l : Int)
    (x y : Float) : Option Tile := Id.run do
  if x<0 || y<0 || x>=f s.width || y>=f s.height then return none
  let ms := maskAt mask s.width x y
  let has := fun i => ms.testBit i
  let foot := has 10
  let eye := g.src=="eye"
  if !has g.region || (g.clip7 && !has 7) || (foot && y>850 && g.layer != -1) then return none
  if g.src=="bark" && (foot || (x>=430 && x<=890 && y>=905 && !has 0 && (k+l)%2!=0)) then return none
  if has 12 && (if y<=840 then g.clipLum else g.layer != -1 || g.src=="hl" || g.src=="bark") then return none
  if g.kind=="curlicue" && foot && y>850 then return none
  let dx := x-f s.eye[0]!
  let dy := y-f s.eye[1]!
  if !eye && (has 11 || Float.sqrt (dx*dx+dy*dy)<=f s.eye[2]!) then return none
  if eye then
    let h := rnd (Float.atan2 dy dx / (2*3.141592653589793) * f s.conductor) + 2520 + g.add
    return some ⟨x,y,(h%(s.conductor : Int)).toNat,0⟩
  let index := oriented s x y
  let footDetail := foot && y>880
  let noise := (1009*k+2017*l)%(2*g.jitter+1)-g.jitter
  let jit := if footDetail then rnd (f noise*0.25) else noise
  let cross := if !footDetail && (k+l)%2==1 then g.cross else 0
  let h := (s.rot[index]!+jit+cross)%(s.conductor : Int)
  let mut v := 0
  if g.kind=="arc" then
    let cc := f s.coh[index]!
    let m := if g.src=="hl" then (if foot then 9 else 25+2*rnd (cc*5/100))
      else if g.src=="bark" then 7+2*rnd (cc*3/100)
      else if footDetail then 7+2*rnd (cc*2/100) else 9+2*rnd (cc*18/100)
    v := ((max 7 (m-2*((31*k+17*l)%3))-7)/2).toNat
  return some ⟨x,y,h.toNat,v⟩

partial def toneTiles (s : Settings) (mask : ByteArray) (ki : Nat) (g : Family) : Array Tile := Id.run do
  let sp := bits g.spacing
  let ox := f ki*sp*0.37
  let oy := f ki*sp*0.23
  let mut tiles := #[]
  let mut l : Int := -2
  while f l*sp*Float.sqrt 3/2+oy < f s.height+sp do
    let y0 := f l*sp*Float.sqrt 3/2+oy
    let mut k := flo ((-sp-f l*sp/2-ox)/sp)
    let last := ((f s.width+sp-f l*sp/2-ox)/sp).ceil.toInt64.toInt
    while k<=last do
      let x := f k*sp+f l*sp/2+ox+f ((7919*k+104729*l)%7)*sp/7
      let y := y0+f ((6271*k+3571*l)%7)*sp/7
      if let some tile := regularTile s mask g k l x y then tiles := tiles.push tile
      k := k+1
    l := l+1
  if g.kind=="arc" && [0,2,3,4].contains g.layer then
    let step := if g.layer==4 then 1.75 else if g.layer==3 then 2.6 else if g.layer==2 then 3.5 else 2.9
    let mut iy : Int := 0
    let mut y0 := 850.0
    while y0<f s.height do
      let mut ix : Int := 0
      let mut x0 := 500.0
      while x0<865 do
        let x := x0+f ((7919*ix+104729*iy+31*(ki : Int))%7-3)*step/7
        let y := y0+f ((6271*ix+3571*iy+17*(ki : Int))%7-3)*step/7
        if x>=0 && x<f s.width && y>=0 && y<f s.height then
          let ms := maskAt mask s.width x y
          if ms.testBit 10 && !(ms.testBit 11) && ms.testBit g.region && !(ms.testBit 12) then
            let j := rnd (f ((1009*ix+2017*iy)%(2*g.jitter+1)-g.jitter)*0.18)
            let h := (s.rot[oriented s x y]!+j)%(s.conductor : Int)
            tiles := tiles.push ⟨x,y,h.toNat,0⟩
        ix := ix+1; x0 := x0+step
      iy := iy+1; y0 := y0+step
  return tiles
def snap (v : Float) := ((v*3).toInt64.toFloat+0.5)/3

def disc (x y r : Float) : Pen := do
  let x0 := (x*3-r).toInt64.toFloat
  let x1 := (x*3+r).toInt64.toFloat
  let y0 := (y*3-r).toInt64.toFloat
  let y1 := (y*3+r).toInt64.toFloat
  pt (((x0+x1)/2+0.5)/3, ((y0+y1)/2+0.5)/3)
  real (((x1-x0)/2+0.5)/3)

def nib (b : Brush) (i : Nat) (p p' : Point) : Pen := do
  let u := (f i+0.5)/f b.n
  let env := if b.kind=="heavy_lift" then
      1.28*Float.pow (1-0.88*u) 0.82*min 1 ((u+0.12)/0.20)
    else Float.pow (Float.sin (3.141592653589793*u)) 0.65*(1.18-0.28*u)
  let w := max 0.45 (bits b.width * env * 3)
  let r := w/2
  let x1 := snap p.1; let x2 := snap p'.1
  let y1 := snap p.2; let y2 := snap p'.2
  let dx := x2-x1; let dy := y2-y1
  let length := Float.sqrt (dx*dx+dy*dy)
  let h := if length==0 then 1 else length
  let ux := dx/h; let uy := dy/h
  let hw := f (max 1 (rnd w))/3/2
  let nx := -uy*hw; let ny := ux*hw
  let ex := 0.5/3
  let ax := x1-ux*ex; let ay := y1-uy*ex
  let bx := x2+ux*ex; let byy := y2+uy*ex
  let quad : Array Point := #[(ax+nx,ay+ny),(bx+nx,byy+ny),(bx-nx,byy-ny),(ax-nx,ay-ny)]
  let mut area := 0.0
  for k in [:4] do
    let (x,y) := quad[k]!; let (xx,yy) := quad[(k+1)%4]!
    area := area+(x*yy-xx*y)
  for v in (if area<0 then quad.reverse else quad) do pt v
  let caps := if r<0.8 then 0 else if i+1==b.n then 2 else 1
  num caps
  if caps>=1 then disc p.1 p.2 r
  if caps==2 then disc p'.1 p'.2 r

def branch (s : Settings) (circle : Array Point) (idx : Nat) (b : Brush) : Pen := do
  num idx; num b.n
  let mut pos : Point := (bits b.x,bits b.y)
  pt pos
  for j in [:b.n] do
    let k : Int := j
    let q := ((b.q+k*b.b+b.a*k*(k-1)/(2*(s.den : Int)))%(s.conductor : Int)).toNat
    let d := circle[q]!
    let next := (pos.1+d.1,pos.2+d.2)
    num q; pt next; nib b j pos next
    pos := next

def compile (s : Settings) (mask : ByteArray) (circle : Array Point) : Pen := do
  num 1; num s.conductor; num s.families.size
  for k in [:s.families.size] do
    let g := s.families[k]!
    let nv := if g.kind=="arc" && g.src != "eye" then 20 else 1
    num nv
    for v in [:nv] do pattern s.conductor circle g (if g.src=="eye" then g.m else 7+2*(v : Int))
    let tiles := toneTiles s mask k g
    num tiles.size
    for t in tiles do pt (t.x,t.y); pt circle[t.h]!; num t.h; num t.variant
  for layer in ["reserve","hatch","tips"] do
    num ((s.branches.filter (·.layer == layer)).size)
    for idx in [:s.branches.size] do
      let b := s.branches[idx]!
      if b.layer==layer then branch s circle idx b

end Raven.Finishing

open Raven.Finishing in
def main (args : List String) : IO Unit := do
  let [dir,output] := args | throw (IO.userError "usage: lean --run RavenFinishing.lean INPUT_DIR OUTPUT.bin")
  let path := System.FilePath.mk dir
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile (path/"inputs.json")) >>= fromJson? (α := Settings))
  let mask ← IO.FS.readBinFile (path/"mask.bin")
  let table ← IO.FS.readBinFile (path/"roots.bin")
  unless mask.size==2*cfg.width*cfg.height && table.size==16*cfg.conductor do
    throw (IO.userError "incorrect raster stencil or direction table size")
  let circle := (Array.range cfg.conductor).map fun i => (read64 table (16*i),read64 table (16*i+8))
  let (_,out) := (compile cfg mask circle).run ByteArray.empty
  IO.FS.writeBinFile output out
  IO.println s!"Emitted {out.size} bytes of drawing commands."

namespace Raven.Performance

def pen (id label : String) (start : Rat × Rat) (recipe : Recipe) : Ink where
  id := id
  label := label
  start := start
  conductor := 10080
  validConductor := by decide
  step := 1
  positiveStep := by decide +kernel
  colour := "#292b2c"
  width := 17/20
  recipe := recipe

def stroke000 : Ink :=
  pen "ink-0" "edge" (3671/4, 1328/4)
    (.deltas 1693 [
      -122, -191, -66, 277, -15, 351, -247, -110,
      7, 0, 0, -1, -240, -82, 7, -1,
      160, 168, -12, 1, -1, 1, 212, 44,
      -184, 390, 16, 512, -51, 4, 0, 55,
      529, 395, 253, -118, -295, -434, -527, -417,
      17, -448, 462, -371, 240, 161, -21, 3,
      -187, -182, 420, -58, 8, -2, 1, 538,
      -562, 27, -3, 441, -359, -95, 15, 350,
      -166, -219, 39, 254, 304, -321, -292, 59,
      -12, 2, -82, -415, 572])

def stroke001 : Ink :=
  pen "ink-1" "edge" (3673/4, 1656/4)
    (.deltas 1880 [
      121, 3, -1, -325, 145, -44, -64, 290,
      -1, 0, -47, -383, 393, -331, -60, 1,
      0, 19, 414, -436, 345, -235, 125, 201,
      -6, 0, 0, 0, -1, 1, 54, 480,
      -19, 55, 482, -20, 0, -505, -12, 1,
      0, -506, -10, 0, 419, 102, -5, 0,
      0, 0, 0])

def stroke002 : Ink :=
  pen "ink-2" "edge" (3640/4, 1896/4)
    (.deltas 2520 [
      0, 0, 0, 0, 0, 0, 0, -516,
      0, -1, 435, 82, -436, -81, 0, 355,
      -192, -168, -245, -22, 148, -272, 423, -28,
      2, 0, 0, -1, 1, 0, 0, 0,
      -1, 284, 251, -19, -285, -251, 22, 197,
      350, -35, -196, -353, 39, 105, 457, -55,
      7, -2, 2])

def stroke003 : Ink :=
  pen "ink-3" "edge" (3592/4, 2256/4)
    (.deltas 3036 [
      0, 1, -1, 0, -377, -522, -136, 331,
      194, -6, 0, 0, 0, -332, -192, 8,
      247, 535, 267, -18, -161, -382, 30, -167,
      -382, 33, 72, 484, -46, 4, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 75, 484, -47, 4,
      -547, 579])

def stroke004 : Ink :=
  pen "ink-4" "edge" (3491/4, 2396/4)
    (.deltas 3160 [
      -121, -451, -66, -2, 0, 451, 64, 1,
      -371, 231, 141, -1, -294, 72, 229, -7,
      -215, -313, 12, 217, 316, -18, -130, -277,
      438, -32, 2, 1, -1, 0, 0, 0,
      0, -418, 316, 112, -11, 1, 0, 227,
      220, 34, 639, 848, 958, 262, 85, -10,
      -704, -967, -748, -115, 17, -335, -331, -485,
      267, 163, -29, -297, 49, 305, -64, 13,
      -2, 0, 1, -1, 0, -5, -609, 728,
      -133, 22, -515, -5, 514, 3, 0, -414,
      -121, 441, 112, -21, -318, -235, 373, 223,
      -49, -213, -362, 83, -245, -354, 84, 223,
      1001, -256, 38, -619, 137, -8, 605, -126,
      25, -544, 29, -6, 1, 0, 0, 0,
      538, -26, 5, -439, 348, 109])

def stroke005 : Ink :=
  pen "ink-5" "edge" (3239/4, 2868/4)
    (.deltas 3160 [
      -121, -3, 1, -1, 0, 0, 0, -284,
      60, 223, 2, -209, -100, 314, -6, -126,
      -403, 142, 403, -17, 2, -1, 0, 0,
      0, 0, 1, -408, 296, 118, -8, 2,
      -1, 219, 94, -336, 25, -2, 30, 428,
      -430, 343, -221, -163, 14, 0, -1, 0,
      0, 107, 338, -487, 46, -4, 0, 379,
      -233, 102, 31, -313, 38, -4, 0, 1,
      13, 463, 533, 358, 471, -150, -489, -279,
      -206, 33, -4, -27, -338, 56, -343, 202,
      -52, -288, 55, -11, 3, -88, -426, 613,
      -100, 506, -93, 253, 92, -17, -297, -20,
      -198, -269, 51, -9, 1, 1, -1, 0,
      0, 0, 1, -1, 0, 0, 0, 0,
      1, 271, 16, -205])

def stroke006 : Ink :=
  pen "ink-6" "edge" (2756/4, 3516/4)
    (.deltas 2520 [
      0, 0, 0, -516, 0, -1, 435, 518,
      82, -2, -354, 192, 168, -310, -530, -211,
      265, 30, -308, -134, -224, 378, -464, 466,
      -390, 264, -133, -184, -41, -287, 34, -3,
      0, 0, 0, 38, 313, -39, 6, -180,
      -156, 21, -4, 1, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      -16, -339, 43, -5, 0, 1, -1, 0,
      1, -306, -138, 19, -3, 0, 0, 149,
      266, -448, 524, -73, 11, -2, 0, 1,
      -1, 0, 1, 156, 182, -25, 4, -1,
      0, 0, 0, 0, -343, -335, -75, 324,
      289, 161, -24, -220, -108, 16, -2, 1,
      -1, 0, 148, 196, -394, 58, 205, 357,
      74, -100, -264, 43, -7, 1, 0, 0,
      0, 0, 0, 0, 0, -340, 27, -5,
      119, 232, -38, 6, -29, -337, 56, -343,
      -108, -322, -555, -166, 32, 240, 327, -68,
      15, -4, 1, 0, 0, 0, 0, 0,
      -249, -324, 69, 134, 452, -100, 22, 145,
      450, -101, 22, -4, 0, 504, -490, 353,
      73, 103, 246, -55, 12, -28, -354, 77,
      -17, 4, -1, 1, -1, 329, -14, -8,
      -372, -347, -501, -36, 7, -1, 0, 0,
      0, 484, 39, -9, 3, -350, -206, -601,
      -387])

def stroke007 : Ink :=
  pen "ink-7" "edge" (3629/4, 3864/4)
    (.deltas 8200 [
      272, 30, 169, 146, 3, 0, 0, 0,
      -275, -41, -445, -511, -242, -44, 545, 285,
      128, 303, -21, 311, -162, -159, 12, -1,
      305, 177, 164])

def stroke008 : Ink :=
  pen "ink-8" "edge" (4041/4, 3488/4)
    (.deltas 8200 [
      272, -279, -115, -324, -193, -1, 0, 0,
      327, 190, -1, -245, -276, 5, -249, -275,
      -152, -206, 382, 12, 510, -23, 30, 510,
      -24, 423, -327, 211, 129, 88, 234, -13,
      -155, -172, 11, -1, 0, -297, -139, 9,
      1, -243, -54, 327, 120, 248, -444, 40,
      -566, 61, -7, 1, -9, -560, 58, -6,
      487, 33, -4, 2, -2, 488, 411, 471,
      234, -29, 3, -354, 41, -4, 0, 0,
      0, 0, 0, -181, -153, -30, -429, 55,
      -7, 2, -1, 0, 0, 0, -391, -142,
      19, -2, 395, 139, 462, 686, 346, -29,
      -379, -52, 11, 78, 536, 1001, -184, 31,
      -572, 59, -10, -561, 54, -419, -18, 3,
      0, -1, 1, -302, -18, 4, -1, -214,
      -119, 19, -3, 359, -49, 63, 302, -48,
      8, -201, -88, 334, -54])

def stroke009 : Ink :=
  pen "ink-9" "edge" (4264/4, 3284/4)
    (.deltas 2520 [
      516, 0, 1, -1, 0, 0, -349, -169,
      2, 0, -353, -167, 4, 271, 253, 267,
      252, -11, -189, -347, 213, 346, -158, -546,
      -382, 34, -4, 1, 0])

def stroke010 : Ink :=
  pen "ink-10" "edge" (4180/4, 3784/4)
    (.deltas 7560 [
      516, 0, 1, -435, 354, 81, 0, -1,
      0, 246, 185, -3, -1, 0, -332, 213,
      -99, -18, 138, -349, -54, -396, 504, -36,
      2, -539, 563, -26, 3, -1, 0, 0,
      0, 0, 1])

def stroke011 : Ink :=
  pen "ink-11" "edge" (4404/4, 3604/4)
    (.deltas 5040 [
      0, 0, -516, -405, -258, -82, 1, -291,
      -26, 0, 99, 221, -3, 0, 0, 0,
      0, 0, 0, -265, -52, 0, 1, -9,
      -424, -499, -13, 1, 0, 0, 0, 505,
      12, 370, 58, 144, 175, -4, 0, 0,
      0, 0, 0, 0, 0, -179, -142, 5,
      -1, 618, 16, 0, -112, -212, 7, -168,
      -155, 7, -1, 0, -313, -473, -166, 10,
      -1, 0, 0, 0, 0, 356, 172, -13,
      -269, 7, 289, -28, -182])

def stroke012 : Ink :=
  pen "ink-12" "edge" (4204/4, 3984/4)
    (.deltas 8820 [
      0, 0, 0, 240, 315, 453, 259, -7,
      0, 0, -266, -259, -165, -265, 12, -1,
      1, 0, -128, -198, 9, 0, 47, 284,
      -15, 1, -179])

def stroke013 : Ink :=
  pen "ink-13" "edge" (4312/4, 3952/4)
    (.deltas 4097 [
      -1, 1, -125, -193, 1, -180, -138, 1,
      1, 306, 185, 144, -3, 1, -303, -14,
      0, 0, 0, 0, 0, 0, -146, -285,
      -426, -417, 15, -2, 107, 428])

def stroke014 : Ink :=
  pen "ink-14" "edge" (4149/4, 4140/4)
    (.deltas 1880 [
      121, 451, 517, 66, 1, 0, 284, 142,
      2, 21, 333, 277, 1, -227, -89, 0,
      0, 152, 165, 0, 0, -279, -38, 0,
      0, 0, -69, -250, 2, 0, 197, 58,
      -259, 4, 0, 1, -1, -81, -354, 9,
      -1, 0, 425, -335, 223, 118, 99, 223,
      -306, -20, 0, 0, -40, -423, -481, 540,
      -24, 1, 0, 0, 342, -163, -189, -239,
      -286, -231, -289, 25, -2, -1, 1, 142,
      981, -99, 9, -1088, -362, -255, -78, 6,
      0, 162, 168])

def stroke015 : Ink :=
  pen "ink-15" "edge" (4100/4, 4544/4)
    (.deltas 0 [
      516, 0, 382, -251, 143, 156, 72, 248,
      259, 323, 161, -230, -312, -216, 9, 0,
      -21, -309, 14, -296, -139, -293, -231, 16,
      -1, 0, 304, 229, -18, 1, 1, 128])

def stroke016 : Ink :=
  pen "ink-16" "edge" (4304/4, 4748/4)
    (.deltas 7560 [
      -516, 0, -1, 1, -335, -93, 1, -1,
      1, -311, -6, 0, 0, -234, -84, 1,
      1, -1, -399, -29, 2, 330, 279, 610,
      281, -14, 1, 0, -156, -336, -266, 14,
      0, 0])

def stroke017 : Ink :=
  pen "ink-17" "edge" (3959/4, 4708/4)
    (.deltas 6920 [
      -272, -30, -2, 1, 57, 361, 9, 0,
      0, -386, -41, -161, -154, -2, -216, -99,
      -2, 0, 1, -1, -288, 129, -22, -250,
      -161, -360, 176, 478, 312, -15, 2, 216,
      342, 308, -2, -247, -2, -319, 21, -1,
      0, 0, 0, 0, -333, 18, -2, 0,
      -79, -440, -456, 101, 483, -39, 3, 1,
      -1, 0, 0, 0, 318, -107, -231, -191,
      -122, 373, -44, -120, -442, -68, -530, -334,
      -301, 26, -3, 0, 257, 318, 465, 253,
      -38, 281, 280, 129, 303, -52, 360, -240,
      -300, -452, -361, 68, -13, 2, 171, 412,
      7, 422, -573, 552, -56, 391, 299, -2,
      454, -87, 17, -4, 548, 508, -27, -956,
      -87, -329, -100, -84, -261, 54, -11, 3,
      -2, -234, -99, -88, -392, 85, -18, 4,
      -1, -588, 87, -18, -580, 80, -16, 968,
      81, 330, 102, 80, 266, -59, -156, -306,
      -448, -302, 591, -137, 6, -1220, 242, -41,
      6, -400, -255, -105, 19, -3, 133, 295,
      435, 406, -618, 108, -17, 568, -58, 10,
      -3, 565, -55, 8, -466, -527, -46, 6,
      748, 344, 191, 56, -377, -39, -502, -8,
      -586, -312, 71, 372, 487, 88, -21, -434,
      -97, 23, 333, 225, -58, -326, -226, 61,
      220, 363, -103, 30, -9, 2, 239, 527,
      272, 286, -364, -21, -153, -348, -19, -542,
      158, -163, -500, 143, -28, 652, -187, -585,
      145, -35, 555, -40, 10, -2, 0, 0,
      0, 0, 0, 0, -545, 36, -9, 443,
      93, -22, -439, -91, 22, 337, 220, -56,
      -332, -220, 59, 226, 114, -458, 137, 96,
      371, -649, 194, -56, 17, -6, 3, -2,
      1, 0, 0, 0, -1, 1, 0, -247,
      -98, 344, -555, 166, -48, 13, 210, 96,
      -404, 125, -421, 308, 109, 27, 457, -655,
      646, -520, 344, -163, -20, 366, 51, 495,
      -140, 38, -10, 3, -2, 2, -2, 2,
      -2, 2, -2, -152, -350, 647, -66, 405])

def stroke018 : Ink :=
  pen "ink-18" "edge" (2620/4, 4643/4)
    (.deltas 4213 [
      236, 78, 372, 150, -389, -437, -137, 12,
      12, 447, -485, 27, -3, 1, 0, -1,
      1, 0, 258, -53, -224, 20, -1, -1,
      329, -196, 65, 257, -30, 3, -110, -344,
      510, -527, 48, -206, -128, 14, 262, 60,
      -7, -47, -302, 37, -114, -283, -452, -1048,
      -343, 37, 276, 787, 457, 138, 348, 332,
      209, -37, -321, 12, -3, 1, 0, 0,
      0, 302, 17, 202, 85, -268, 435, -543,
      555, -49, 489, -440, -49, -336, 145, 21,
      -303, 65, -14, 3, 320, -163, -5, 180,
      -361, 570, -142, 668, -152, 35, -9, 626,
      -711, 103, -594, 611, -38, 6, -2, -535,
      23, -394, 248, -97, -59, 222, -390, 557,
      -618, 120, -252, -27, 310, -60, 11, -1,
      -1, 1, 0, -370, 276, 111, -20, 3,
      -362, 53, -9, 1, 0, 0, 0, 0,
      179, 164, -32, 7, -1, -1, 1, 0,
      -1, 1, 438, -424, -17, -149, -197, 38,
      -7, 1, 0, 0, -126, -229, 46, -484,
      504, -33, 6, -1, 1, -1, 326, -10,
      -14, -357, 65, -11, 164, 175, -400, 74,
      -14, 157, 193, -37, 7, -65, -300, 56,
      -11, 216, 122, -22, 3, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, -68, -296, 56, -406, 334,
      -192, -499, -524, -222, 276, 348, -83, 248,
      355, 44, 365, -596, 663, -145, 30, -5,
      0, 0, 378, -73, 14, -2, 0, 0,
      0, 0, 0, -33, -342, 70, 246, 354,
      27, -135, -227, 48, -9, 1, 0, 0,
      0, 0, 0, -168, -180, 21, -506, 609,
      -506, 352, -193, -209, -213, -327, 74, -17,
      3, 0])

def stroke019 : Ink :=
  pen "ink-19" "edge" (1552/4, 5196/4)
    (.deltas 8820 [
      0, 0, 0, -240, -315, -453, 7, 267,
      164, 328, 337, 233, -12, -281, -37, 2,
      0, -201, -122, -83, -294, 409, -27, 252,
      70, -4, 0, -169, -159, -31])

def stroke020 : Ink :=
  pen "ink-20" "edge" (1500/4, 5032/4)
    (.deltas 9564 [
      -405, -258, -82, 1, 0, -159, -160, -39,
      -372, 419, -6, 206, 113, -2, 0, 128,
      193, -4, 434, -418, -17, -173, -147, 4,
      0, -95, -229, 7, 1, 224, 6, -240,
      9, 1, -1, 0, 1, 19, 310, -14,
      1, 0, 0, 134, 191, -9, 1, -266,
      -53, 2, 0, -185, -139, -61, -379, -3,
      -546, -490, 28, -424, 328, 101, 338, 185,
      -14, -348, -447, -290, -191, 19, -2, -45,
      -298, 351, 606, 142, -13, 43, 478, -570,
      54, -455, 382, -258, 130, 219, 206, 91,
      -533])

def stroke021 : Ink :=
  pen "ink-21" "edge" (1208/4, 4820/4)
    (.deltas 4524 [
      0, -1, 435, -354, -81, 0, 1, -269,
      -298, -182, 5, -192, -300, -441, -162, 593,
      659, 235, 382, -32, 2, -1, 1, 0,
      0, 0, 394, -265, -143, 16, -3, 1,
      -205, -138, 300, -432, 520, -50, 5, 0,
      -363, 195, -53, -90, 238, -389, 534, -568,
      463, 37, 398, 131, -19, -404, -439, -272,
      -164, 395, -67, 314, -133, -26, 186, -399,
      81, -16, 4, -2, -108, -251, 52, 164,
      174, -37, 8])

def stroke022 : Ink :=
  pen "ink-22" "edge" (1160/4, 5020/4)
    (.deltas 4524 [
      0, -1, 435, -354, -81, 0, 1, 0,
      0, 0, -1, -174, -170, 355, 39, 432,
      -498, 17, -436, 356, -242, 127, 205, 219])

def stroke023 : Ink :=
  pen "ink-23" "edge" (868/4, 5055/4)
    (.deltas 4213 [
      236, -257, -100, 5, -1, 1, 423, 4,
      453, 67, -4, 0, -456, -419, -73, 5,
      0, -1, 1, 0, 258, -53, -81, 215,
      -352, 487, -52, 5, -420, -249, -83, 9,
      301, 16, 215, 44])

def stroke024 : Ink :=
  pen "ink-24" "edge" (704/4, 5123/4)
    (.deltas 9031 [
      100, 6, -1, -57, -248, -10, -111, -199,
      -8, 1, 463, 165, 5, -48, -263, -6,
      0, 0, 0, -154, -160, -41, -368, 402,
      4, 199, 118, 0, -254, -63, -171])

def stroke025 : Ink :=
  pen "ink-25" "edge" (645/4, 4944/4)
    (.deltas 6733 [
      236, 78, 372, 150, -389, -146, 11, 291,
      243, -20, 297, 241, -22, 1, 0, 0,
      -114, -445, 48, 109, 448, -51, -18, -524,
      605, -63, 5, -499, -19, 2, 501, 17,
      -2, -409, -120, 15, 410, 117, -14, -320,
      -222, 356, 215, 186, 127, -303, 454, -564,
      83, -536, 10, 522, -8, 2, -429, -102,
      17, 427, 100, -16, -333, -214, 378, 204,
      -39, 8, -2, 0, 0, 0, 62, 437,
      -552, 500, -359, -104, 19, -3, 0, 0,
      1, 143, 296, -509, 587, -522, 393, -243,
      90, 68, -233, 402, -571, 118, -24, 5,
      431, -335, 187, -26, -317, 73, -17, 92,
      416, -599, 585, -442, -58, 11, -3, 2,
      -1, 0, 0, 1, -1, 0, 0, 0,
      0, 1, -1, 0, 0, 0, 1, -1,
      -393, -149, 31, -6, 2, -2, 397, 148,
      -34, 7, -1, 188, 213, -495, 116, -27,
      6, -1, 0, 1, -1, 0, 0, 0,
      1, -1, 239, 100, -422, 11, -462, 663,
      -158, 36, -8, 1, 0, 1, -1, 0,
      0, 0, 0, 1, -1, 203, 180, -475,
      114, -27, 6, 509, -502, 363, -199, -213,
      51, -12, 3, -2, 2, -1, 0, 0,
      1, -1, 0, 0, 0, 0, 1, -1,
      0, 0, 0, 1, -1, 0, 0, 0,
      0, 1, -1, 0, 0, -600, 103, 571,
      -89, 18, -3, 0, 0, -388, 235, -172,
      -607, -606, -306, 87, -676, -955, -781, -169,
      56, -19, -133, -238, 79, -26, 314, 12,
      -4, 2, -206, -149, 50, -17, 377, -75,
      25, -8, -265, -66, 22, 4, 409, -135,
      44, -15, -324, 15, -5, 77, 319, -423,
      38, -13, 71, 328, -414, 24, -7, 2,
      -1, 0, 1, 221, 125, -39, -283, -33,
      11, -3, 0, 1, -1, 0, 1, -1,
      0, 371, -268, -135, 42, -13, 5, -2,
      -262, 15, 330, -106, 451, -394, -45, 15,
      -5, 2, -1, 1, -1, 0, 1, -1,
      0, 1, -1, 0, 1, -1, 0, 0,
      1, -1, 0, 1, -1, -314, 136, 239,
      -81, 27, -9, 3, -1, 1, -1, 0,
      1, -1, 0, 1, -1, 0, 1, -1,
      0, -156, -239, 522, -733, 763, -199, 54,
      -15, 4, -1, 1, -1, -299, 108, 247,
      -71, 19, -4, 0, 0, 1, -47, -475,
      664, -179, 45, -11, 3, -1, 1, -1,
      -332, 185, -8, -183, 382, -580, 682, -183,
      47, -12, 3, -1, 0, 1, -1, 0,
      1, -1, 0, 1, -1, -229, -49, 355,
      -97, 415, -321, -93, 24, -6, 2, -1,
      220, 366, 279, 62, -379, 110, -415, 95,
      -74, -337, 94, -27, 214, 178, 317, -88,
      400, 480, 529, 411, 267, 355, 257, 348,
      -106, 33, -11, 4, 642, -162, 44, -11,
      2, 633, -146, 36, -530, 530, -9, 3,
      -1, 0, 1, -1, 0, 199, 198, -503,
      134, -35, 9, -2, 0, 0, 1, -2,
      2, -1, 0, 0, 1, -1, 0, 163,
      280, -559, 146, -38, 11, -4, 1, 1,
      -1, 0, 0, 0, 1, -1, 0, 0,
      0, 0, -117, -502, 246, 469, -81, 515,
      -588, 72, -17, 4, -1, 0, 0, 260,
      54, -392, 97, -23, 45, 480, -576, 497,
      -341, -124, 28, -6, 2, -1, 0, 0,
      0, 0, 41, 475, -565, 60, -13, 3,
      341, -134, -45, 224, -484, 121, -29, 6,
      520, -526, 6, -1, 0, 0, 1, -1,
      212, 160])

def stroke026 : Ink :=
  pen "ink-26" "edge" (211/4, 4412/4)
    (.deltas 7946 [
      -367, 482, 16, -1, -417, -102, 3, 0,
      0, 0, 0, 0, 420, 100, -4, -335,
      -191, 10, 0, 0, 0, 0, 340, 188,
      -13, -252, -28, 308, 135, 293, -31, 4,
      -352, -84, 9, -1, 0, 0, 199, 256,
      -31, 3, 1, -294, 119, 198, 28, 302,
      -309, -51, 7, 48, 306, -43, 5, 0,
      -322, -330, -105, 15, -315, -235, 37, 310,
      -51, -23, 332, 120, 219, -425, 554, -584,
      71, -14, 2, 354, 89, -19, 4, -1,
      0, 1, -1, -143, -228, 451, -96, 20,
      -5, -214, -69, 349, -79, 390, -72, -35,
      -328, 72, -16, 208, 137, -31, -263, -58,
      12, 34, 345, -341, -298, -208, 48, -11,
      -162, -273, 657, 258, -63, 15, -322, 157,
      205, -54, 14, -3, 0, 215, 129, -34,
      9, -120, -252, 67, -17, 4, -265, -208,
      58, 160, 327, -93, 26, -7, 1, 128,
      243, -69, 19, -5, 1, 0, 0, 0,
      0, -169, -307, -346, 101, -30, 10, -4,
      1, 488, -77, 217, 120, -411, 116, -33,
      386, 331, -99, 29, -360, 48, -27, -387,
      -344, 4, -1, 0, 0, 308, 300, 176,
      -52, -201, -134, 39, -11, 381, -288, -117,
      34, -10, 373, -70, 21, -7, 3, -1,
      0, 0, -171, -189, 48, -556, 678, -159,
      41, -11, 3, -1, 0, 1, -295, 99,
      91, -286, 503, -144, 377, -37, 10, -2,
      239, 99, -27, 7, -400, 104, -28, 8,
      -3, 2, -2, 2, -2, -33, -359, 97,
      -396, 276, -106, -82, 281, -485, 635, -184,
      52, -15, 4, 43, 348, -95, -87, -268,
      75, -497, 511, -373, 199, 184, -52, 14,
      -3, 0, 226, 117, -34, 11, -132, -241,
      68, -19, 294, 35, -10, -356, 53, -15,
      116, 262, -423, 62, -18, 108, 274, -418,
      51, -14, 99, 283, -410, 40, -11, 3,
      -1, 0, -440, 428, -287, 111, 244, -72,
      21, -6, 2, -1, 0, -48, -488, 139])

def stroke027 : Ink :=
  pen "ink-27" "edge" (737/4, 3320/4)
    (.deltas 8200 [
      272, -279, -115, -2, 0, 222, 65, -170,
      282, -395, 426, -3, 196, 59, -258, 3,
      -344, -84, 1, 0, 0, 0, 1, 180,
      160])

def stroke028 : Ink :=
  pen "ink-28" "edge" (693/4, 3072/4)
    (.deltas 6733 [
      236, 78, 372, 150, -10, 1, 0, 379,
      148, -12, 1, 217, 228, -19, 1, -401,
      -28, 3, -1, 0, 0, 1, -1, -243,
      -54, 331, 117, 250, -416, 495, -473, 382,
      42, 142, 193, -380, 46, -5, 1, -1,
      0, 1, -1, 0, 1, 63, 284, -307,
      -46, 6, 56, 293, -37, 5, -2, 2,
      -2, 2, -2, -239, -87, 12, 23, 330,
      -43, 5, 0, 0, -147, -193])

def stroke029 : Ink :=
  pen "ink-29" "edge" (904/4, 2640/4)
    (.deltas 8076 [
      0, 1, -1, 0, 0, 0, 0, 243,
      29, -277, 6, -1, 0, 0, 0, 1,
      427, 0, -1, 0, 1, -1, 315, -179,
      -139, -66, -321, 401, -10, 228, -3, -234,
      8, 1, 223, 97, -4, -282, -36, 1,
      82, 246, -11, 0, -2, -329, 15, -1,
      133, 193, -9, 0, -53, -277, 14, -1,
      184, 141, -8, -243, -78, 5, -1, 0,
      1, -325, 192, 142, 77, 248, -19, 1,
      0, 0, 0, -63, -275, 23, -2, 1,
      -175, -276, 151, 328, -32, 4, -1, 161,
      171, -16, 1, 0, 0, 0, 0, 0,
      0, -196, -133, -61, -344, 464, -52, 252,
      178, 233, -27, 3, -241, 9, 260, -32,
      418, -374, 247, -110, -203, 30, -5, 1,
      -1, 1, 0, -1, 1, -340, 216, 142,
      -21, 3, -334, 19, -2, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      -282, -40, 6, -1, 1, -1, 0, 206,
      128, -19])

def stroke030 : Ink :=
  pen "ink-30" "edge" (1412/4, 1760/4)
    (.deltas 8820 [
      186, 131, 0, -1, -311, -5, 48, 271,
      -3, 324, -196, 84, 30, -146, 266, -380,
      20, -2, 1, 0, -1, 1, 0, -1,
      -188, -84, 289, -18, 2, -184, -141, 9,
      -2, -101, -229, 15, -909, -537, -694, -69,
      -1, -337, -349, -485, 551, 1624, 878, -33,
      403, -47, 274, 53, -7, 1, -184, -149,
      18, -2, 1, -1, 182, 355, 109, -72,
      -292, 40, -5, 0, 0, 0, 0, 0,
      0, 94, 253, -34, 4, -237, -92, 14,
      -2, 0, 0, 361, -51, 8, -144, -198,
      27, -3, 0, 0, 0, 116, 231, -35,
      5, -261, -64, 9, -325, -329, -105, 16,
      258, 194, 14, 322, -54, 9, -1, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 93, 261, -44,
      8, -240, -91, 15, -2, 0, 0, 0,
      0, 0, 0, -277, -47, 9, 101, 626,
      -112, 20, -203, -137, 23, 260, 63, -11,
      -35, -331, 317, 59, -9, 0, 1, 0,
      341, -214, -153, 31, -6, 0, 1, 0,
      0, -1, -2, -375, 73, -15, 4, -1,
      0, 0, 0, 197, 143, -28, 6, -349,
      37, -7, 1, 0, 0, 0, 320, -4,
      1, -92, -269, 53, 145, 195, -38, 6,
      -306, 136, 204, -41, 8, -2, 1, 0,
      -1, 1, 0, 400, -342, -70, 14, -3,
      1, 473, -499, 30, -5, 1, 0, -1,
      -324, 177, 178, -18, 499, -600, 499, -348,
      193, -35, -129, 300, -473, 617, -620, 485,
      -326, 167, -5, -289, 48, -380, 83, -18,
      3, 308, 10, -1, -75, -295, 65, -15,
      4, -2, 2, -2, 2, -2, -112, -296,
      -432, -507, 129, 572, -116, 496, -428])

def stroke031 : Ink :=
  pen "ink-31" "edge" (2288/4, 716/4)
    (.deltas 8820 [
      0, 54, 264, -2, 1, -180, -90, 272,
      -2, 0, -175, -102, 281, -4, -1, -168,
      -152, 4, 226, 93, -2, 0, -1, 1,
      0, -159, -163, 6, -216])

def stroke032 : Ink :=
  pen "ink-32" "edge" (2664/4, 339/4)
    (.deltas 9440 [
      -272, 279, 115, 324, 193, -326, -190, 1,
      245, 27, -280, 8, 0, 0, -1, 80,
      374, -473, 21, -1, 0, -1, 1, 444,
      -371, -77, 4, 361, 165, -10, -366, -162,
      13, -1, 0, -181, -180, 331, -435, 42,
      -259, -67, 5, -314, -733, -650, 290, 1586,
      616, -511, 397, 69, 372, 152, -16, 3,
      -1, -383, -148, 16, 292, 251, -32, -292,
      -250, 34, 199, 359, -52, 7, -2, 2,
      -2, 2, -2, 2, -2, 2, -2, 2,
      -2, 2, -2, 2, -208, -358, 57, 101,
      363, -618, -327, -289, 21, 34, 325, 393,
      494, 13, -2, 0, 0, 0, 0, 0,
      0, 507, 11, -2, -411, -123, 21, 411,
      120, -21, -315, -236, 367, 226, -47, -435,
      -902, -182, -309, 344, 41, 140, 347, 29,
      522, -127, 143, 494, -120, 29, -7, 1,
      0, 0, 1, -1, 0, 0, 309, -55,
      -145, 337, -526, 635, -616, 502, -338, 168,
      195, -49, 13, -3, -399, 337, -188, -223,
      -194, -353, 98, -26, 6, -1, 254, 338,
      55, 341, -593, 693, -617, 462, -287, 111,
      68, -392, 105, -27, 56, 476, -602, 538,
      -381, 208, -31, -328, 88, -24, 7, -73,
      -494, 710, -179, 569, -132, 30, -7, -99,
      -329, 527, -606, 553, -404, 242, 143, 55,
      287, -62, 14, -4, 1, 0, 0, 0,
      -284, -40, -165, -167, 419, -98, 364, -35,
      7, -1, 0, -86, -293, -447, -506, 87,
      -18, 604, 365, 242, 62, -12, -332, -328,
      -98, 19, -3, -288, -278, 60, 279, 280,
      121, 235, -508, 95, -630, 171, 564, -122,
      25, -4, 0, 0, -449, -81, 17, -4,
      1, 0, 452, 79, 301, -78, -295, -121,
      -423, 106, -27, 201, 404, -104, -62, -456,
      674, -166, 38, -8, 1, 0, -519, 4,
      518, -4, 2, -418, 297, 152, 252, -2,
      -205, 405, -617, 172, -681, 159, 586, -124,
      29, -7, 1, 0, 0, 1, -1, 0,
      0, 201, 280, -66, 15, -3, -304, -153,
      38, -10, 3, -1, 0, 0, 1, -1,
      18, 507, -557, 447, -287, -158, 37, -9,
      3, -1, 0, 104, 401, -618, 625, -482,
      318, -155, -12, 305, -72, 16, -3, -328,
      179, -9, -340, -77, -468, 126, 135, 453,
      -124, 33, -9, 3, 531, -131, 265, 30,
      -338, 87, -22, 230, 115, -31, 9, -2,
      0, -362, 57, -285, 49, 152, -351, 543,
      -686, 670, -127, 28, -5, 0, 0, 362,
      -55, 12, -2, 0, 0, 0, 333, -20,
      4, -98, -269, 387, -25, 6, -92, -277,
      62, 143, 201, -47, 534, -609, 100, -19,
      3, 71, 386, -550, 561, -470, 320, -163,
      4, 162, -335, 509, -602, 570, -43, 8,
      -2, 1, 0, 0, 0, 264, 39, -374,
      87, 147, 271, -542, 133, 34, 567, -136,
      32, -7, 1, 0, 0, 0, 0, 0,
      64, 557, -128, 953, 660, 686, 516, 692,
      172, 399, -571, 549, -435, -21, -144, -202,
      40, -9, 3, -2, 2, -123, -295, -393,
      80, -17, 4, -558, 49, -565, 49, -10,
      457, 72, -13, -454, -72, 14, 356, 191,
      -40, 9, -2, 0, -363, -187, 41, 254,
      315, -74, 18, -5, -264, -314, 79, 142,
      449, -113, 27, -169, -443, 113, 31, 580,
      -146, 36, -8, 1, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 58,
      569, -137, 32, -595, 89, -20, 5, -1,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 584, -628, 53, -554,
      543, 2, 0, 0, 0, -508, -10, -363,
      -75, 15, 52, 450, -93, 19, -4, 553,
      -592, -379, -250, -6, 307, 439, 508, -75,
      -573, -376, -243, -66, 12, -3, 175, 302,
      446, 403, -77, -115, -465, 39, -465, 88,
      -278, -62, 12, -330])

def stroke033 : Ink :=
  pen "ink-33" "edge" (3976/4, 587/4)
    (.deltas 827 [
      -236, -78, 3, 0, 1, -1, 0, 188,
      156, -293, 403, -28, 259, 63, -4, -317,
      1, -1, 111, 222, -328, -5, 0, 104,
      231, -20, 2, 0, 0, 223, 101, -8,
      -14, -327, 27, 71, 265, -23, 2, -1,
      1, 0, -2, -342, 29, 58, 279, -24,
      361, -262, 136, 215, -24, 205, 845, 2940,
      670, -47, -245, -74, 5, 307, 11, -2,
      -101, -231, 319, 15, -2, -94, -240, 19,
      -1, 0, 0, -213, -112, 9, 5, 337,
      -28, 2, 0, 0, 0, 0, 0, 0,
      -40, -300, 25, -333, 204, -75, -59, 293,
      -36, 5, -382, -52, 339, 281, 120, -347,
      46, -331, 184, -41, -106, 259, -415, 520])

def stroke034 : Ink :=
  pen "ink-34" "edge" (2664/4, 3689/4)
    (.deltas 640 [
      272, 30, 169, 146, 3, 0, 0, 0,
      0, 0, 17, 294, 5, 1, -280, -353,
      -1, 0, 1, -1, 0, 1, -1, 0,
      -357, 266, 92, 0, -1, 0, 1, 246,
      71, -1, 0, 0, 0, 0, 0, 0,
      0, 281, 36, 0, -87, -234, 4, -142,
      -179, 5, -1, 271, 184, 184, -6, 1,
      0, -1, 182, 97, -291, 13, -317, 0,
      0, 0, 0, 98, 273, 414, 501, -27,
      1, 0, 0, 0, 0, -22, -521, 563,
      513, 710, 17, 0, 0, 230, 91, -4,
      -28, -306, 242, 309, 224, -15, 1, 137,
      270, -443, 39, 46, 508, -44, 3, 0,
      0, 0, 49, 509, -46, 5, -520, 522,
      -3, 0, -863, -189, 22, -2, 0, -236,
      -216, -4, -324, 40, 89, 252, -32, 418,
      14, -1, 0, -310, 80, 75, -225, 378,
      -495, 81, -13, 2, -1, -43, -316, -209,
      -76, 14, -3, 0, 0])

def stroke035 : Ink :=
  pen "ink-35" "edge" (2520/4, 3955/4)
    (.deltas 5680 [
      272, 260, 334, 321, 175, 2, 0, -162,
      -265, 0, -310, -7, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 211, 105, 113,
      229, -344, 436, -419, 311, -200, -129, -91,
      -230, 8, 152, 171, -6, -1, 1, 291,
      142, -6, -221, -218, -18, -303, 243, 95,
      -5, -1, 1, 0, -1, -155, -155, 332,
      -23, 296, -129, 1, 285, 132, 397, -40,
      -157, -396, -38, -389, 44, -5, 1, 174,
      134, -295, 468, -60, 589, 502, -59, 7,
      -971, -70, 9, 394])

def stroke036 : Ink :=
  pen "ink-36" "edge" (2236/4, 3776/4)
    (.deltas 1260 [
      186, 131, 0, -1, -311, -5, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 212,
      106, 111, 230, -350, 8, -261, 70, 196,
      -6, 1, 0, -1, 1, -59, -266, 259,
      68, -3, 1, 0, -1, 1, 0, -1,
      1, 0, -1, 1, 241, -25, -98, 222,
      -364, 25, -1, 0, 194, 79, -217, 350,
      -444, 467, -403, 279, 134, -13, 1, -209,
      -128, 287, -423, 51, -283, 87, 215, -28,
      468, -42, 502, 21, -2, 497, 22, -3,
      -815, -252, 40, -6, 1, 0, 222, 570,
      561, 649, 196, 326, -517, 102, -289, 61,
      304, 401, -79, 15, -2, 542, -31, 6,
      -1, 0, 542, -31, 6, -1, 0, 0,
      -342, 138, 248, -335, -561, -223, 270, 142,
      -466, -2, -414, 107, -356, -142, -197, 55,
      406, 266, 395, -459, 339, -175, -2, 189,
      -437, 123, -395, 66, -18, 5, -1, 0,
      0, 0, -166, -193, 54, -14, 3, -1,
      -219, -267, 75, -20, 6, -89, -467, 709,
      -196, 52, -640, 140, 585, -117, 26, -6,
      690, 812, -16, -367, -70, 173, 488, 212,
      -544, 138, -34, 9, -3, 1, 0, -1,
      1, 488, 35, -498, -31, 7, 384, 166,
      -44, 11, -2, 0, 0, -390, -160, -223,
      -219, 29, -381, 107, -132, -266, 74, -20,
      269, 162, 265, -74, 475, -42, 490, 47,
      -15, 6, -3, 1, 0, 479, 48, -423,
      -546, -408, 78, 167, -448, 144, -45, 14,
      -4, 0, 54, 491, -153, 47, -15, 5,
      -460, 42, -14, 5, -2, 1, 0, -1,
      -168, -193])

def stroke037 : Ink :=
  pen "ink-37" "edge" (1637/4, 4532/4)
    (.deltas 8200 [
      272, -279, -115, -2, 0, 1, -1, 0,
      0, 0, 1, -1, -75, -360, 433, 2,
      0, 0, 0, 0, -423, 334, 90, -1,
      -345, 175, 175, -5, 1, -1, 0, -179,
      -171, 370, -21, -93, -354, 479, -32, -6,
      -543, 43, 539, -33, 1, 0, 632, 412,
      18, -309, -473, -308, 31, -3, -18, -548,
      55, 12, 547, -52, 5, -492, 465, 28,
      -2, -401, 278, 138, -17, -313, -227, 348,
      222, -31, -222, -337, 53, -8, 229, 337,
      -57, 9, -1, 0, -34, -562, 127, 544,
      -86, 13, -535, 19, 530, -18, 2, -435,
      -94, 15, -2, 0, 438, 430, 88, -15,
      -34, -457, 77, -592, 650, -79, 12, -3,
      2, -1, -380, -157, 24, 380, 156, -27,
      -284, -269, 340, 259, -50, -184, -195, 471,
      -101, -75, -516, 111, 73, 515, -110, 24,
      -622, 727, -129, 23, -5, 2, -1, -405,
      277, 154, -31, -306, 67, 300, -68, 15,
      -4, 124])

def stroke038 : Ink :=
  pen "ink-38" "edge" (1859/4, 3956/4)
    (.deltas 7946 [
      133, -2, 365, -216, -155, 5, 0, 0,
      -194, -141, 356, -22, 1, 0, 0, -21,
      -504, 557, -34, 3, -482, -37, 2, 0,
      482, 37, 348, 81, -5, 1, -1, -440,
      14, -1, 1, -1, -772, -289, 32, 301,
      238, 279, 241, -34, -211, -346, 51, -7,
      2, -2, 2, -2, 219, 346, -55, -114,
      -461, 77, -13, 3, 121, 461, -77, -14,
      -574, 95, -15, 3, -1, 0, 0, 25,
      569, -90])

def stroke039 : Ink :=
  pen "ink-39" "edge" (1628/4, 4884/4)
    (.deltas 3780 [
      0, 54, 264, -2, 1, -180, -138, 1,
      -236, -81, 0, 0, 1, -1, 0, 1,
      -1, 0, 1, 294, 22, 0, 0, 0,
      0, 0, 0, 140, 180, -4, 1, -268,
      -50, 2, 321, -5, 0, -128, -194, -313,
      -341])

def stroke040 : Ink :=
  pen "ink-40" "ridge" (2976/4, 292/4)
    (.deltas 7400 [
      -330, -578, -357, -439, -192, -159, -80, 2,
      1, 0, -1, -132, -98, 3, 0, 0,
      0, 0, 0, 0, 0, 0, 0])

def stroke041 : Ink :=
  pen "ink-41" "ridge" (2720/4, 368/4)
    (.deltas 4880 [
      -88, -26, -166, -195, -15, 0, 136, 68,
      -120, 17, 104, -2, -76, -128, 2, 22,
      182, 6, 213, 1, 227, -2])

def stroke042 : Ink :=
  pen "ink-42" "ridge" (3712/4, 476/4)
    (.deltas 5650 [
      -135, -12, -4, -187, -45, 171, 49, -1,
      -143, -76, 1, -1, -139, 51, 90, -1,
      128, 92, -1, -1, -93, -128, 3, -90,
      -141, 3, 0, 90, 226, 134, -4, 1,
      -1, 0, -30, -194, 6, 0, 0, 19,
      205, -6, 1, -218, 39, -7, -104])

def stroke043 : Ink :=
  pen "ink-43" "ridge" (3644/4, 496/4)
    (.deltas 5784 [
      -54, -139, -86, -19, -142, -223, -81, 0,
      -147, -81, 0, 1, -1, 0, 1, -1,
      1, -1, 0, 1, -1, 0, 115, 114,
      -1])

def stroke044 : Ink :=
  pen "ink-44" "ridge" (3628/4, 524/4)
    (.deltas 5040 [
      0, 0, 0, 0, -228, 1, -1, 0,
      1, -1, 0, 212, 16, 0, 0, 0,
      -211, -17, 0, 1, -1, 0, 1, 195,
      32, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0])

def stroke045 : Ink :=
  pen "ink-45" "ridge" (3648/4, 576/4)
    (.deltas 9470 [
      135, 12, -244, -160, -487, -545, -655, -655,
      -538, -519, -359, -265, -159, 9, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, -65, -174, 12, 0, -1, 0,
      1, 48, 191, -13])

def stroke046 : Ink :=
  pen "ink-46" "ridge" (3680/4, 664/4)
    (.deltas 5040 [
      0, 0, 0, 0, 0, 0, 0, 0,
      0, -228, 1, -1, 0, 1, -1, 0,
      212, 16, 0, 0, 0, 0, 0, 0,
      0, 212, 16, -1, 1, 0, -1, 1,
      -196, -32, 0, 0, -196, -32, 1, -1,
      0, 1, -1, 180, 48, 0, -180, -48,
      1, -1, 0, 1, 166, 228, -103, -65,
      1, 0, 0, -165, -64, 162, 68, -1,
      0, 0, 0, 0, 0, 0, 0, -161,
      -68, 2, -1, 0, -24, -39, 297])

def stroke047 : Ink :=
  pen "ink-47" "ridge" (3812/4, 684/4)
    (.deltas 5508 [
      -78, -113, -46, -4, 1, -1, 1, 0,
      -1, 1, 0, -1, 1, 0, -1, 172,
      47, 1, -145, -75, 0, 1, -142, -86,
      0, 0])

def stroke048 : Ink :=
  pen "ink-48" "ridge" (2840/4, 752/4)
    (.deltas 0 [
      0, 0, 0, 0, 0, 0, -228, 1,
      -1, 0, 1, 215, 12, 216, 12, 0,
      -210, -18, -246, -120, -102])

def stroke049 : Ink :=
  pen "ink-49" "ridge" (3688/4, 812/4)
    (.deltas 0 [
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, -228, 1, -1, 0, 1,
      -1, 0, 212, 16, 0, 0, 0, 0,
      0, 0])

def stroke050 : Ink :=
  pen "ink-50" "ridge" (3556/4, 1044/4)
    (.deltas 6384 [
      8, 108, 110, -45, 147, 153, 46, -1,
      0, 1, -1, 1, -26, -158, 181, 2,
      166, 37, 161, 59, 162, 65, 0, 163,
      65, 26, 68, 147])

def stroke051 : Ink :=
  pen "ink-51" "ridge" (2864/4, 1204/4)
    (.deltas 8028 [
      72, 1, -84, -10, -1, 1, -1, 1,
      -1, 1, -1, -104, -114, -1, -101, -127,
      1, 0, 0, 0])

def stroke052 : Ink :=
  pen "ink-52" "ridge" (2996/4, 1148/4)
    (.deltas 2837 [
      -1, 164, -28, 172, 26, -142, -62, 0,
      -126, -93, 1, 0, -1, 1, 0, -1,
      1, -111, -118, 1, 0, 0, 0, 0,
      111, 118, -2, 1, 0, -1, 17, -127,
      -119])

def stroke053 : Ink :=
  pen "ink-53" "ridge" (3040/4, 1376/4)
    (.deltas 7243 [
      -159, -239, 49, 16, 1, 112, 91, 103,
      223, 121, -1, -106, -224, -118, 1, 1,
      0, -1, 48, 220, 183, -4, 0, 0,
      0, -47, -184, 3, 1, -1, 0, 1,
      29, 203, -5, 0, 0])

def stroke054 : Ink :=
  pen "ink-54" "ridge" (2380/4, 1280/4)
    (.deltas 9763 [
      1, 41, -162, -9, 0, 180, 38, 1,
      -175, 121, 53, 1, -1, 1, -1, 159,
      70, -1, 0, 0, 0, 0, 0, 0])

def stroke055 : Ink :=
  pen "ink-55" "ridge" (3120/4, 1352/4)
    (.deltas 1653 [
      86, 95, -1, 38, 0, -1, 0, 1,
      -1, 1, -1, 185, 18, 182, 37, 1,
      181, -136, -46, 0, -168, -51, 1, 0,
      132, 88, -2, 132, 98, -134, -98, 3,
      -22, -51, -17])

def stroke056 : Ink :=
  pen "ink-56" "ridge" (3084/4, 1376/4)
    (.deltas 2360 [
      -88, -26, 45, 220, 9, 0, 218, 10,
      -1, 1, -209, -229, -17, -1, 0, 1,
      -1, -32, 258, 2])

def stroke057 : Ink :=
  pen "ink-57" "ridge" (3172/4, 1632/4)
    (.deltas 2520 [
      0, 0, 0, 228, -1, 1, 0, -1,
      1, 0, -212, -16, 0, 0, 0, 0,
      -212, -16, 1, -1, -34, -9, 111])

def stroke058 : Ink :=
  pen "ink-58" "ridge" (3280/4, 1680/4)
    (.deltas 2203 [
      1, 41, 261, 14, 215, 218, 14, -1,
      -178, -409, -320, -441, -42, 1, -1, 157,
      232, 307, 229, 19, 209, 19, 0, 32,
      58, -1])

def stroke059 : Ink :=
  pen "ink-59" "ridge" (3252/4, 1768/4)
    (.deltas 7400 [
      -88, -26, 45, 2, -1, 1, -1, 0,
      1, -1, 0, 1, -1, 195, 33, 0,
      0, 0, 0, 0])

def stroke060 : Ink :=
  pen "ink-60" "ridge" (3704/4, 1844/4)
    (.deltas 7560 [
      -181, -93, 46, -212, -6, -181, -23, 145,
      59, 0, -1, 1, 0, -1, -87, -117,
      -45, -120, 169, -3, 1, -156, 99, 57,
      68, 8, 83])

def stroke061 : Ink :=
  pen "ink-61" "ridge" (3600/4, 1752/4)
    (.deltas 2520 [
      -181, -93, 46, 0, 1, -1, 1, 210,
      17, 0, 0, 0, -211, -218, -279, -220,
      -16, -147, -24, 108, 321, 376, 243, 119,
      428])

def stroke062 : Ink :=
  pen "ink-62" "ridge" (3676/4, 1892/4)
    (.deltas 7400 [
      -88, -236, 33, 4, 1, -166, 110, 56,
      141, 78, -138, -82, 120, -17, -104, 1,
      -84, -54, 141, -53, -123, 153, -187, 5,
      195, -180, -94, 89, -107])

def stroke063 : Ink :=
  pen "ink-63" "ridge" (2580/4, 2020/4)
    (.deltas 8304 [
      -54, -139, 62, -94, -73, 1, -115, 7,
      205, 144, 201, 381, 378, 470, 330, 75,
      -176, -140, -481])

def stroke064 : Ink :=
  pen "ink-64" "ridge" (3580/4, 2244/4)
    (.deltas 9048 [
      -261, -343, -161, -286, -211, 0, -228, 2,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, -2, -228, 2,
      1, -1, -213, -6, 1, 187, 31, -182,
      -37, 166, 54, -1, 1, -1, 0, -25,
      -81, -281])

def stroke065 : Ink :=
  pen "ink-65" "ridge" (3628/4, 2220/4)
    (.deltas 7560 [
      0, -227, -1, 0, 0, 1, -1, 1,
      210, -194, -17, 0, 1, -196, -23, -1,
      169, -115, -105, -95, -18])

def stroke066 : Ink :=
  pen "ink-66" "ridge" (3472/4, 2316/4)
    (.deltas 2988 [
      72, 1, 86, 23, -135, -69, 1, -119,
      -101, -118, -110, 120, 110, -2, 1, 0,
      -109, -120, -211, -240, -75, -126, 48, 195,
      133, 334])

def stroke067 : Ink :=
  pen "ink-67" "ridge" (3560/4, 2336/4)
    (.deltas 1137 [
      444, 360, 173, 266, 228, 143, -3, -1,
      -74, -157, 4, -75, -157, -63, -157, 56,
      174, -6, 0, 1, 39, 234, 188, -6,
      -1, 6, 47, -48])

def stroke068 : Ink :=
  pen "ink-68" "ridge" (3356/4, 2660/4)
    (.deltas 2520 [
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, -228, 226, 2, 0, 0,
      0, 0, 442, -203, -12, 1, -1, 1,
      0, -203, -25, 0, 203, 58, 138, 213])

def stroke069 : Ink :=
  pen "ink-69" "ridge" (1796/4, 3012/4)
    (.deltas 2988 [
      -78, 83, -18, -9, -174, -45, 1, 168,
      -109, -60, 1, 0, -158, -71, -156, -72,
      1, 1, -1, 147, 82, 146, 220, 81,
      112, 176, 99, 23, 141, -158, -78, 83,
      -237])

def stroke070 : Ink :=
  pen "ink-70" "ridge" (2940/4, 3344/4)
    (.deltas 8170 [
      1, -66, 76, 29, -125, 38, -12, -105,
      0, 1, -1, 1, -55, -114, 170, 31,
      158, -191, 83, 83, -2])

def stroke071 : Ink :=
  pen "ink-71" "ridge" (1860/4, 3844/4)
    (.deltas 2680 [
      88, 26, -45, -2, 1, -1, -210, -17,
      0, 0, 0, 211, 17, 0, -1, 1,
      0, 189, -152, 142, 198, 45, 0, 48,
      -28, -173])

def stroke072 : Ink :=
  pen "ink-72" "ridge" (808/4, 4404/4)
    (.deltas 7560 [
      181, 93, -46, 212, 6, 1, 171, -122,
      96, 58, -111, 9, 103, -1, -1, 1,
      -1, 1, -1, -181, -22, -178, 136, -125,
      -52, 164, 57, 45, 95, -120])

def stroke073 : Ink :=
  pen "ink-73" "ridge" (3108/4, 4380/4)
    (.deltas 0 [
      0, 0, 0, 0, 0, -228, 1, -1,
      -212, -6, -1, 1, 177, 41, -173, 119,
      55, -1, 1, -157, -63, 139, -55, -85,
      2, -1, 102, 119, -1, 98, 131, -2,
      0, 99, 253, 353, 282, 548])

def stroke074 : Ink :=
  pen "ink-74" "ridge" (780/4, 4532/4)
    (.deltas 8170 [
      -135, -197, -45, -6, 187, 32, 1, -1,
      1, -1, 1, -125, -95, 120, 101, -2,
      88, 48, -117, 89, -32])

def stroke075 : Ink :=
  pen "ink-75" "foot" (2720/4, 3164/4)
    (.deltas 5040 [
      -516, 0, -382, 251, -143, -296, -553, -620,
      -277, -222, -474, -312, -256, 22, -123, -282,
      -426, -470])

def stroke076 : Ink :=
  pen "ink-76" "foot" (2704/4, 3208/4)
    (.deltas 3036 [
      707, 785, 984, 432, 488, 408, 680, 608,
      -56])

def stroke077 : Ink :=
  pen "ink-77" "foot" (2712/4, 3328/4)
    (.deltas 9336 [
      -49, -118, -60, -68, -98, 141, 125, 39,
      177, 401, 610, 800, 571, 365, 325, 349,
      -19, 0, -47, -305, -481, -1036, -604, -603,
      -319, -243, -170, -214, -259, -168, 25, 118,
      169, -17, 1, 1, -1, 1, -107, -233,
      -162, -183, 18, -2, 221, -220, 0, -1,
      -187, -227, -36, -374, -132, -102, -146])

def stroke078 : Ink :=
  pen "ink-78" "foot" (2804/4, 3316/4)
    (.deltas 9564 [
      488, 925, -668, -239, -727, -222, -99, -218,
      17, -176, -154, 14, -2])

def stroke079 : Ink :=
  pen "ink-79" "foot" (2672/4, 3436/4)
    (.deltas 4723 [
      1, 41, 45, 3, -1, 209, 19, -209,
      -217, -278, -349, -427, -619, -507, -454, -687,
      -683, -652, -568, -526, -449, -162, -114, -309])

def stroke080 : Ink :=
  pen "ink-80" "foot" (2816/4, 3324/4)
    (.deltas 2680 [
      88, 236, -33, 177, 22, -1, -127, -76,
      -120, -99, 1, 113, 310, 478, 473, 465,
      513, 430, 474, 164, 391, 342, 268, 215,
      184, -8])

def stroke081 : Ink :=
  pen "ink-81" "foot" (2888/4, 3912/4)
    (.deltas 2520 [
      0, 0, 0, 228, 216, 2, 1, -1,
      1, -144, -552, -517, -190, -160, 2, -1,
      87, 113, 145, 122, -2, 1, -1, 0,
      185, -239, -349, -207, -222, -884])

def stroke082 : Ink :=
  pen "ink-82" "foot" (2876/4, 3960/4)
    (.deltas 5040 [
      -516, 0, -1, 435, -354, -81, 0, 1,
      0, -246, -185, 3, 1, 420, 7, -374])

def stroke083 : Ink :=
  pen "ink-83" "foot" (2500/4, 3448/4)
    (.deltas 2520 [
      0, 0, 0, 0, 0, 0, 0, -228,
      -216, -285, -378, -386, -346, -272, -219, -192,
      -33, -227, -218, -317, -373, -318, -123, -78,
      2, -184, 168, 139, 115, 39, -118, 3,
      90, 124, 113, 86, 29, 188, 266, 193,
      217, 226, 268, 352])

def stroke084 : Ink :=
  pen "ink-84" "foot" (2876/4, 4028/4)
    (.deltas 5983 [
      1, -1, 125, 193, -1, 0, 48, 271,
      406, 486, 50, -1, 0, 0, 0, 0])

def stroke085 : Ink :=
  pen "ink-85" "foot" (2796/4, 3220/4)
    (.deltas 3500 [
      -29, -52, 1, -112, -138, -1, 1, -1,
      164, -115, -49, 0, 1, -79, -125, 0,
      55, 188, 207, 619])

def stroke086 : Ink :=
  pen "ink-86" "foot" (2696/4, 3356/4)
    (.deltas 3264 [
      49, 118, 60, -26, -87, 138, 131, 10,
      0, -1, -138, -125, -40, -83, -101, -54,
      -201, -167, 8, 48, -63])

def stroke087 : Ink :=
  pen "ink-87" "foot" (2752/4, 3348/4)
    (.deltas 3780 [
      -303, -360, -152, -292, -156, 4, -1, 93,
      226, 238, 330, 378, 261, 114, 5, -122,
      -252, -273, -210, -145, -62, -141, 7, 42,
      145, -198, 4, -224, 13, -2, 231, -233,
      222, -1, 1, -1, 1, -1, 153, 115,
      269, 387, 373, 313, 417, 513, 447, 496,
      562, 629, 432, 313, 219, 191, 262, 229,
      161, 206, 166, 63, 222])

def stroke088 : Ink :=
  pen "ink-88" "foot" (2468/4, 3532/4)
    (.deltas 8076 [
      405, 22, -232, -451, -9, 468, 311, 241,
      260, 324, 465])

def stroke089 : Ink :=
  pen "ink-89" "foot" (2504/4, 3500/4)
    (.deltas 2520 [
      0, 0, 0, 0, 0, 516, 0, 1])

def stroke090 : Ink :=
  pen "ink-90" "foot" (2508/4, 3528/4)
    (.deltas 0 [
      225, 616, 483, 576, 177, 169, -177, -27,
      -189, -170, -260, -18, 0, 100, -20, -8,
      183, 253, 166, -114, -335, -290, -209, -319,
      -322, -220, -45, -175, -305, -721, -370, -164,
      -202, -169, -42, -160, 10, -1, -20, -193,
      227, -14, 216, 165, 6, -119, -68, 3,
      1, -56, -259, -360, 79, 187, -14, 0,
      1, 38, 221, 167, -223, 72, -142, 115])

def stroke091 : Ink :=
  pen "ink-91" "foot" (2668/4, 3508/4)
    (.deltas 2520 [
      181, 305, -35, 179, 170, 140, 118, 63,
      -127, -144, 103, -41, -80, 24, 112, 162,
      168, 132, 160, 99, 175, 6, -73, 102,
      310])

def stroke092 : Ink :=
  pen "ink-92" "foot" (2724/4, 3368/4)
    (.deltas 2520 [
      516, 0, 1, -1, 0, 0, -349])

def stroke093 : Ink :=
  pen "ink-93" "foot" (2548/4, 3572/4)
    (.deltas 9920 [
      -330, -578, -357, -306, -46, 1, 142, 176,
      136, 64, -21, -133, -283, -154, -357, -448,
      -428, -92, 5, -1, 85, 292, 562, 468,
      276, 458])

def stroke094 : Ink :=
  pen "ink-94" "foot" (2592/4, 3240/4)
    (.deltas 1488 [
      -261, -593, -492, -632, -603, -558, -367, -223,
      -223, -60, 174, 221, 59, -3, -1, 1,
      35, -88, -372])

def stroke095 : Ink :=
  pen "ink-95" "foot" (2604/4, 3256/4)
    (.deltas 2520 [
      0, 0, 0, 0, 0, 0, 0, 228,
      -1, 1, 0, -1, 1, 0, -212, -16,
      0, 0, 0, 0, 211, 218, 18, -1,
      1, 154, 48, 1, -101, -11, 221, 245,
      74, -104, 130, -163, -1, -204, -88, -198,
      -4, -402, -45, 1, -206, -280, -153, -107])

def stroke096 : Ink :=
  pen "ink-96" "foot" (2608/4, 3300/4)
    (.deltas 9920 [
      -254, -405, -122, -164, -130, -187, -167, -141,
      -143, -7, -199, -217, -227, 3, 231, -4,
      1, 0, -1, 212, 7, -192, -27, 0,
      1, 0, -190, 151, 39, 0, 0, 173,
      99, 96, 15])

def stroke097 : Ink :=
  pen "ink-97" "foot" (2852/4, 3840/4)
    (.deltas 7560 [
      0, 0, 0, -228, -315, -379, -222, -164,
      -124, -93, -161, 135, 112, 92, 88, -1,
      126, 149, 254, 212, 341, 421, 944, 561,
      457, 310, 5, 222, 6, -1, 208, 280,
      219, 166, 131, 279, 292, 207, 68, 124,
      227, 228, 260, 191, 295, 540])

def stroke098 : Ink :=
  pen "ink-98" "foot" (2868/4, 3792/4)
    (.deltas 0 [
      516, 0, 382, 45, 156, 139, -298, -373,
      -51, 0, -421, -1402, 166, 704, 455, -18,
      0])

def stroke099 : Ink :=
  pen "ink-99" "foot" (2588/4, 3360/4)
    (.deltas 5040 [
      0, 0, 0, -874, -622, -524, -91, -425,
      16, -108, -542, -805])

def stroke100 : Ink :=
  pen "ink-100" "foot" (2804/4, 3760/4)
    (.deltas 5907 [
      0, -62, -13, 41, 0, -16, -168, 1,
      -1, 152, 32, 85, 30, -93, 140, 0,
      0, -73, -90, 1, 0, 282, 0, 112,
      144, 112, 42, 0, 0, -137, -84, -97,
      -86, -127, 1, -107, -148, -176, -43, 131,
      -3, -21, -185, 9, 201, 277, 14, -179,
      -22, 1, 0, 0, 0, -1, 1, 0,
      0, -78, -281, -260, -13, 355, 524, 675,
      468, 328, 61, -3])

def stroke101 : Ink :=
  pen "ink-101" "foot" (2640/4, 3644/4)
    (.deltas 7560 [
      0, 0, 516, 0, -460, -520, -414, -67,
      -137, -182, 4])

def stroke102 : Ink :=
  pen "ink-102" "foot" (2796/4, 3752/4)
    (.deltas 8028 [
      -78, -113, 153, 194, 100, 185, 429, 606,
      647, 721, 460, 427, 200, -9, 1, -17,
      -52, 51, -81])

def stroke103 : Ink :=
  pen "ink-103" "foot" (2964/4, 3996/4)
    (.deltas 9902 [
      -408, -303, -55, -30, -160, -275, 3, -143,
      -190, -232, -100, -2, 176, 27, 0, -1,
      1, -86, -204, -305, -292, 9, 79, 246,
      341, 486, 771, 104, 89, 101, -249, -210])

def stroke104 : Ink :=
  pen "ink-104" "foot" (3108/4, 4080/4)
    (.deltas 7092 [
      -202, -251, -134, -138, -152, -182, 2, -142,
      -152, -180, 44, -15, -106, -89, -12, 294,
      221, 161, 284, 379, 169, -101, -66, 4,
      -1, -5, -164, 8, 95, 149, 73, -118,
      -297, -360, -507, -138, -141, 268])

def stroke105 : Ink :=
  pen "ink-105" "foot" (3028/4, 4012/4)
    (.deltas 5040 [
      -516, 0, -1, 435, 82, -436, 330, 522,
      665, 188, -9, 0, 0])

def stroke106 : Ink :=
  pen "ink-106" "foot" (2728/4, 3640/4)
    (.deltas 2520 [
      0, -297, -220, 1, -1, -116, -112, 58,
      38, -126, -295, -316, -266, -164, -119, -142,
      50, 202, 274, 149, 293, -6, 94, 26,
      16, -2, -138, -59])

def stroke107 : Ink :=
  pen "ink-107" "foot" (2724/4, 3656/4)
    (.deltas 5040 [
      0, -516, -405, -258, -82, 1, -291, -1673,
      -3621, 440, 85, 16])

def stroke108 : Ink :=
  pen "ink-108" "foot" (2708/4, 3652/4)
    (.deltas 6300 [
      133, 51, -176, -8, 297, 20, 0, 169,
      463, 318, 223, -3, 222, 194, 6, -160,
      -43, 1, -1, -137, -224, -86, 142, 223,
      84, -2, 1, -1, 1, -81, -142, 80,
      238, 327, 377, 380, 329, 365, 636, 673,
      616, 457, 315, 25, -2, 0, 0, 0,
      203, 281, 414, 507, 437, 345, 246, 96,
      -10, 1])

def stroke109 : Ink :=
  pen "ink-109" "foot" (2728/4, 3512/4)
    (.deltas 7560 [
      0, 0, 0, 0, 0, 0, 0, 0,
      -516, -707, -785, -489, -23, 0])

def stroke110 : Ink :=
  pen "ink-110" "foot" (2684/4, 3632/4)
    (.deltas 5040 [
      516, 405, 258, 82, -1, 0, 0, 27,
      292, 379, 480, 84, -2, -437, -422, -274,
      -79, 278, 415])

def stroke111 : Ink :=
  pen "ink-111" "foot" (2572/4, 3256/4)
    (.deltas 2520 [
      516, 0, 1, -435, -82, -436, -421, -276,
      -130, 3, -245, -316, -455, -256, 12])

def stroke112 : Ink :=
  pen "ink-112" "foot" (2764/4, 3688/4)
    (.deltas 8028 [
      -78, -113, -46, 194, -365, -290, -286, -43,
      -186, -53, -147, 25, 98, 175, -3, 182,
      21, -164, -107, -26, -161, -39, 1, 0,
      136, 281, 233, 222, 72, -1])

def stroke113 : Ink :=
  pen "ink-113" "foot" (2956/4, 3844/4)
    (.deltas 4173 [
      -72, -157, -63, -113, -111, 0, -65, -115,
      -139, -169, -419, -288, -587, -502, -159, -153,
      -238, -178, -190, -420, -294, -536, -489, -125,
      -112, 84, 32, 145, 150, 69, 216, -8,
      181, 2, 164, 41, 129, 40, 288])

def stroke114 : Ink :=
  pen "ink-114" "foot" (2920/4, 3876/4)
    (.deltas 5040 [
      516, 707, 785, 489, 23, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0])

def stroke115 : Ink :=
  pen "ink-115" "foot" (2944/4, 3904/4)
    (.deltas 2520 [
      516, 0, 1, -435, 638, 1180, 108, -5,
      192, 895, -57, -9, -533, 31, -2, 0])

def stroke116 : Ink :=
  pen "ink-116" "foot" (3000/4, 3916/4)
    (.deltas 5040 [
      0, 0, 0, 516, 0, 382, 45, 156])

def stroke117 : Ink :=
  pen "ink-117" "foot" (2748/4, 3380/4)
    (.deltas 9137 [
      341, 473, 131, 389, 657, 806, 541, 518,
      133, -10])

def stroke118 : Ink :=
  pen "ink-118" "foot" (2980/4, 3920/4)
    (.deltas 2520 [
      0, 0, -516, -405, -496, -162, 2])

def stroke119 : Ink :=
  pen "ink-119" "foot" (2692/4, 3560/4)
    (.deltas 4097 [
      -1, 256, -60, -52, 167, -348, -335, -270,
      10, -154, -3970])

def stroke120 : Ink :=
  pen "ink-120" "foot" (2732/4, 3600/4)
    (.deltas 3394 [
      490, 215, -2, 0, -1, -161, -158, 3,
      0, 137])

def stroke121 : Ink :=
  pen "ink-121" "foot" (3084/4, 4016/4)
    (.deltas 874 [
      390, -122, -201, 2, 621, 344, 473, 144,
      -5, 0, 0, 547])

def stroke122 : Ink :=
  pen "ink-122" "foot" (2764/4, 3180/4)
    (.deltas 2520 [
      0, 0, 228, 216, 195, 169, 25, 90,
      119, 96, -2, 1, 47, 76, 0, 118,
      -73, -46, -30, -131, -163, -103, -168, -184,
      128, 42, 112, 147, 49, -126, 0, 1,
      0, 0, 0, -60, -125, 2, 10, 175,
      -170, -126, -180, 110])

def stroke123 : Ink :=
  pen "ink-123" "foot" (2512/4, 3372/4)
    (.deltas 6384 [
      44, 553, 92, 121, 220, 307, 291, -67,
      -160, 2, 1, 0, -53, -118, 304, 160,
      123, 102, 128, 71, -67, -125, -44, 94,
      -142, 178, -185, 158, -112, -52, -109, 6,
      109, 54, 100, -152, 185, 147, 198, 150,
      137, 109, -6, -39, -104, -159, -391, -204,
      17, 238, 273, 57, 210, 323])

def stroke124 : Ink :=
  pen "ink-124" "foot" (2472/4, 3384/4)
    (.deltas 4880 [
      -330, -578, -268, -273, -333, -245, -109, 110,
      116, -92, -135, 5, -1, 1, -80, -154,
      6, -80, -153, -67, -212, -229, -461, -427,
      -695, -1040, -696, -257, -31, 41, 160, 111,
      -10, 129, 16, -33, -121, -160, -154, -129,
      -240, -331])

def stroke125 : Ink :=
  pen "ink-125" "foot" (2440/4, 3504/4)
    (.deltas 7560 [
      0, 516, 405, 258, 82, -1, 765])

def stroke126 : Ink :=
  pen "ink-126" "foot" (2464/4, 3380/4)
    (.deltas 7560 [
      181, 93, -46, 0, -1, 1, 205, -183,
      -23, 1, 0, 187, 32, -171, 119, 201,
      54, 0, -95, -110, 1, 1, -67, -91,
      161, -4, 35, 172, -3, -206, 2, -203,
      -15, -1, -204, -23, 0, 0, 205, 23,
      192, 198, 170, 46, 47, 33, -48, 1])

def stroke127 : Ink :=
  pen "ink-127" "foot" (2512/4, 3200/4)
    (.deltas 0 [
      0, 0, 0, -516, -405, -258, 23, 270])

def stroke128 : Ink :=
  pen "ink-128" "foot" (2524/4, 3204/4)
    (.deltas 2520 [
      0, 516, 0, 382, 45, 156, 162, -1,
      211, 651])

def stroke129 : Ink :=
  pen "ink-129" "foot" (1940/4, 3444/4)
    (.deltas 8503 [
      248, 425, 151, 507, 454, 20, -233, -463,
      -490, -514, -411, 13, 0, -1, 1, -132,
      -206, -87, -131, -97, 3, 134, 223, 202,
      177, 182, 254, 258, 270, 158, 185, 208,
      224, 47, -2, -211, -431, -511, -225, -164,
      -113, 52, 83, -5, 0, -140, -152, -181,
      -80, -110, -112, 8, 107, 120, -9, -79,
      -150, 11, 0, -158, -525, -472, -693, -626,
      -604, -317, -244, -169, -136, -106, -91, 140,
      -8, 1, 0, -13, -149, 19, 136, 8,
      164, 157, 192, 101, -5, 0, -136, -215,
      -192, -214, -192, 26, -41, -83, 11, 181,
      206, 210, 166, 138, 153, -20, 3, 0,
      -274, -177, -371, -338, -200, -203, -225, -96,
      -117, 17, 262, 112, 41, 320])

def stroke130 : Ink :=
  pen "ink-130" "foot" (1968/4, 3444/4)
    (.deltas 2520 [
      0, 0, 0, 0, 0, 0, 0, 0,
      516, 0, 1, -435, -82, 436, 81, -383,
      -847])

def stroke131 : Ink :=
  pen "ink-131" "foot" (2000/4, 3356/4)
    (.deltas 7560 [
      0, 516, 0, 382, -251, -132, -303, 91,
      221, -8, -224])

def stroke132 : Ink :=
  pen "ink-132" "foot" (2100/4, 3324/4)
    (.deltas 8076 [
      405, 22, 0, -145, -161, 338, 461, 1216,
      441, 388, -18])

def stroke133 : Ink :=
  pen "ink-133" "foot" (2528/4, 3456/4)
    (.deltas 7560 [
      0, 0, 0, 228, -1, 1, 0, -1,
      209, 10, -190, -28, -1, 185, 35, -168,
      -51, 0, -1, 1, -162, -67, 1, 0,
      0, 0, 162, 67, -2, 150, 71, 121,
      130, -29, 143])

def stroke134 : Ink :=
  pen "ink-134" "foot" (2868/4, 3312/4)
    (.deltas 2520 [
      516, 0, 1, -873, -164, 392, 852, 413,
      132, -9, 0, 96, 238, -19, 2])

def stroke135 : Ink :=
  pen "ink-135" "foot" (2300/4, 3716/4)
    (.deltas 7092 [
      239, 444, 295, 440, 165, 129, 16, 195,
      356, 328, 284, 613, 699, 530, 253, 200,
      223, -15, -123, 10, 0, -1, 109, 257,
      514, 559, 239, 140, 106, -10, -121, -116,
      -110, -224, -104, -124, -60, -53, -138, 16,
      5, 317, 540, 319, 312, 541, 540, 319,
      100, -3, 155, 230, 131, -29, -94, 11,
      -135, -129, -2, 0, 0, 168, 275, 400,
      260, 176, -69, -199, -17, -231, -171, 21,
      -3, 0, 177, 30, 167, 405, 111, -14,
      2, 0, 156, 208, 65, 78, 112, -16,
      2, 0, -169, -184, -208, -50, 6, 162,
      207, 169, 146, 118, 123, -19, 75, 45,
      -134, -107, -238, -215, -179, -824])

def stroke136 : Ink :=
  pen "ink-136" "foot" (1984/4, 3584/4)
    (.deltas 7560 [
      0, 227, 1, 214, 5, -198, -224, -25,
      -203, -25, -190, -29, 174, 403, 99, 167,
      268, 235, 281, 315, 225, 129, -40, -273,
      -243, -471, -384, -219, 55, 214, 192, 283,
      158, 275, 249, 171, 57, -2, -77, -141,
      -152, -322, -303, -239, 13, 0, -196, 179,
      170, 31, 81, 42, -151, -166, 10, -199,
      -5, 0, 1, 164, 172, 211, 255, 221,
      145, 78, -7, -112, 3, -165, -252, -250,
      -84, 51, 133, 105, -51, 237, 173])

def stroke137 : Ink :=
  pen "ink-137" "foot" (2236/4, 3624/4)
    (.deltas 5040 [
      0, 0, 0, -228, -216, -2, -186, -168,
      -222, -255, -294, -442, -558, -319, -198, -85,
      -70, -141, -112, -165, -238, -422, -591])

def stroke138 : Ink :=
  pen "ink-138" "foot" (2316/4, 3680/4)
    (.deltas 8076 [
      -488, -925, 275, 107, 334, 186, -5, 0,
      -339, -443])

def stroke139 : Ink :=
  pen "ink-139" "foot" (2312/4, 3668/4)
    (.deltas 5040 [
      0, 0, 0, -228, -216, -2, -186, -17,
      -1, 132, 343, 494, 366, 455, 365, 289,
      210, 72, -116, -195, -518, -971, -450, -753,
      -169])

def stroke140 : Ink :=
  pen "ink-140" "foot" (2192/4, 3632/4)
    (.deltas 4880 [
      512, 734, 314, 298, 242, 254, 344, 40,
      233, 206, 162, -10, 1, -1, 164, 21,
      -1, 0, 40, 131, 141, -9, 49, 105,
      130, 167, -11, -145, -22, -224, -173, -120,
      -63, 16, 99, -82, 5])

def stroke141 : Ink :=
  pen "ink-141" "foot" (2460/4, 4140/4)
    (.deltas 516 [
      0, 1, -1, 585, 434, -164, -340, 70,
      345, 291, 279, 117, 222, -1172, -1111, -514,
      -417])

def stroke142 : Ink :=
  pen "ink-142" "foot" (2252/4, 3648/4)
    (.deltas 0 [
      0, 0, 0, 0, 0, 0, 1000, 1198,
      341, -20])

def stroke143 : Ink :=
  pen "ink-143" "foot" (2576/4, 4124/4)
    (.deltas 160 [
      88, 236, 245, 356, 183, 138, 0, 97,
      22, 0, 0, 0, 147, 15, 0, 0,
      -32, -210, -488, -255, -53, -44, -201, -180,
      38, 189, -22, -221, -213, 5, 0, 0,
      0])

def stroke144 : Ink :=
  pen "ink-144" "foot" (2172/4, 3388/4)
    (.deltas 2988 [
      202, 346, 203, 152, 111, -5, -115, -104,
      -84, -262, -80, 0, -173, -185, -28, -171,
      -49, -172, -451, -430, -352, -578, -455, -308,
      0, -283, -286, -184, -44, -229, -281, -104,
      6, -178, -194, -258, -238, -92])

def stroke145 : Ink :=
  pen "ink-145" "foot" (2224/4, 3472/4)
    (.deltas 2520 [
      181, 395, 192, 177, 8, 163, -2, 1,
      -202, -81, -74, -110, -45, -159, -64, -481,
      -538, -42, -126, 276])

def stroke146 : Ink :=
  pen "ink-146" "foot" (2312/4, 4180/4)
    (.deltas 0 [
      -516, -405, -258, -187, -330, -966, -836, -574,
      -348, -472])

def stroke147 : Ink :=
  pen "ink-147" "foot" (2024/4, 3620/4)
    (.deltas 7560 [
      -181, -93, 46, 0, 219, 9, 0, 218,
      10, 0, -1, -208, -19, 0, 0, 0,
      0, 0, 0, -210, -280, -256, 3, -1,
      0, 28, 236, 394])

def stroke148 : Ink :=
  pen "ink-148" "foot" (2272/4, 3580/4)
    (.deltas 943 [
      254, 586, 810, 455, -13, 2, -502, -16])

def stroke149 : Ink :=
  pen "ink-149" "foot" (2192/4, 3536/4)
    (.deltas 5200 [
      88, 26, 166, 195, 262, 304, 202, 337,
      520, 455, 235, 195, 170, 142, 166, 161,
      -4, 0, 95, -27, -104, -132, -178, -271,
      -462, -741, -418, -374, -373])

def stroke150 : Ink :=
  pen "ink-150" "foot" (2016/4, 3400/4)
    (.deltas 468 [
      -78, -113, -268, -386, -573, -213, -162, -120,
      -59, 249, 124, 233, 180, 177, 97, -3,
      -28, -89, -322, -97])

def stroke151 : Ink :=
  pen "ink-151" "foot" (2456/4, 3932/4)
    (.deltas 4524 [
      -334, -421, -239, -295, -66, 0, 1, -1,
      1, 0, -150, -206, -224, -228, -219, -201,
      -74, 179, 373, 341, 946, 765, 718, 347,
      583, 194, 325, 281, -10, 0, 0, -120,
      23, 32, -128, 25, 182, -14, 196, 421,
      584, 667, 46, -4, -139, -346, -208, -252,
      -218, -291, -290, -35, -237, 13, 7, 96,
      -11, -92, -359, -177, -141, -103, 87, 123,
      147, 191, 215, 166, 164, -18, 2, 6,
      237, -27, 2, -330, -210, -452, -45, -32,
      -50, 434, 233, 35, -51, -177, -273, 36,
      -6, -117, 54, 73, 0, 115, 141, -19])

def stroke152 : Ink :=
  pen "ink-152" "foot" (2376/4, 3876/4)
    (.deltas 4097 [
      341, 473, 522, 126, 276, -38, -82, 282,
      -15, 327, -10, 50, 282, 410, 488])

def stroke153 : Ink :=
  pen "ink-153" "foot" (2420/4, 4016/4)
    (.deltas 2520 [
      -181, -93, -168, -5, 1, -1, 1, 170,
      48, 174, 54, 0, 0, 0, -173, -55,
      -162, -200, -241, -299, -316, -244, -265, -244,
      -76, 192, 82, -3, 0, -36, -298, -315,
      -378, -189, -293, -315, -283, 2, -296, 15,
      0, 149, 143, 167, 188, 136, 269, 162,
      185, 26, 173, 47, -3, 0, -27, -19,
      291])

def stroke154 : Ink :=
  pen "ink-154" "foot" (2404/4, 3912/4)
    (.deltas 5040 [
      -516, 0, -1, 435, 82, 0, 0, 677,
      711, 640, -25, 1, -1, 1, 471, 47])

def stroke155 : Ink :=
  pen "ink-155" "foot" (2472/4, 4088/4)
    (.deltas 7720 [
      88, 26, -45, 208, 9, -191, -424, -248,
      -274, -348, -353, -13, 104, 168, 52, 299,
      126, 178, -131, 54, 243, 686, 680, 215,
      302, -296, -38, -381, -259])

def stroke156 : Ink :=
  pen "ink-156" "foot" (2004/4, 3628/4)
    (.deltas 7560 [
      0, 0, 0, 516, 706, 357, 920])

def stroke157 : Ink :=
  pen "ink-157" "foot" (2020/4, 3464/4)
    (.deltas 7560 [
      0, 0, 516, 0, 382, 45, 156, 162,
      -1, 0, 78, 260, 412, 511, -1, 0])

def stroke158 : Ink :=
  pen "ink-158" "foot" (2304/4, 3752/4)
    (.deltas 5040 [
      516, 405, 258, -23, -270, -413, -442, 503,
      417, 884, 592, 865, 185, 109, 211, 308,
      -9, 253, 191])

def stroke159 : Ink :=
  pen "ink-159" "foot" (2604/4, 4080/4)
    (.deltas 5040 [
      0, 0, 0, -516, -707, -785, -489, -517,
      -696, -793, -22, 370, 478, 419, 443, 313,
      -19])

def stroke160 : Ink :=
  pen "ink-160" "foot" (2576/4, 4096/4)
    (.deltas 5040 [
      0, 0, 0, 0, 0, -228, -216, -2,
      -1, -176, -170, -218, -179, -161, -289, -328,
      -239, -87, 129, 204, 176, 184, 227, 117,
      311, 89, 469])

def stroke161 : Ink :=
  pen "ink-161" "foot" (2028/4, 3544/4)
    (.deltas 0 [
      0, 227, 316, 425, 470, 436, 342, 240,
      66, -2, 0, 0, 0, 0, 0, 0,
      0, 0, 0, -190, -397, -622, -567, -452,
      -304, -307, -463, -572, -573, -159, -163, 231,
      193, 281, 148, 141, 112, 112, 39, -4,
      2, -272, 6, 83, 67, 49, 127, -10,
      0, -25, -222, -392, -248, -43, 26, 77,
      268, 4914])

def stroke162 : Ink :=
  pen "ink-162" "foot" (2148/4, 3552/4)
    (.deltas 3036 [
      0, 1, -1, 0, 312, -111, -204, -216,
      -528, -459, -265, 12, -1, -251, -340, -321,
      97, 32, -299])

def stroke163 : Ink :=
  pen "ink-163" "foot" (2048/4, 3540/4)
    (.deltas 7560 [
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, -228, -315, -424, -375, -212,
      -281, -76])

def stroke164 : Ink :=
  pen "ink-164" "foot" (2088/4, 3584/4)
    (.deltas 7243 [
      1, 41, 45, 3, -203, 177, 25, 1,
      -1, 1, -1, 188, 40, 0, 0, 0,
      -188, -40, 185, 43, 0, 0, 0, 184,
      219, 44, 146, 57, 51, 116, 50])

def stroke165 : Ink :=
  pen "ink-165" "foot" (2448/4, 4176/4)
    (.deltas 5040 [
      0, 0, -228, 1, -1, 0, 1, -1,
      0, 212, 16, 212, 16, 198, -170, -28,
      0, -1, -378, -77, -178, 129, 224, 258,
      287, 605, 518])

def stroke166 : Ink :=
  pen "ink-166" "foot" (2432/4, 4172/4)
    (.deltas 6816 [
      -116, -207, -41, 107, 58, -1, 115, 268,
      242, 222, 98, -1, 151, 359, 655, 1079,
      762, 464, 303, 179, 302, 340])

def stroke167 : Ink :=
  pen "ink-167" "foot" (2412/4, 4152/4)
    (.deltas 5040 [
      0, 0, 0, -516, -405, -258, -187, -330,
      -3756, -1117])

def stroke168 : Ink :=
  pen "ink-168" "foot" (2408/4, 4112/4)
    (.deltas 4097 [
      341, 473, -260, -130, 3, 0, -1, 1,
      222, 81, -319, 185, 538, 349, -137, -547,
      -404, 35])

def stroke169 : Ink :=
  pen "ink-169" "foot" (2268/4, 3720/4)
    (.deltas 8820 [
      -186, -492, -815, -299, 166, 239, -418, 31])

def stroke170 : Ink :=
  pen "ink-170" "foot" (2104/4, 3580/4)
    (.deltas 2360 [
      -88, -236, 33, -341, 95, 181, -55, -80,
      2, -1, 1, -1, -15, -170, -102, -162,
      -16, -98, -115, -121, -63, 108, 293, -3,
      -1, 1, 152, 132, -42, -125, -143, 3,
      54, 113, 140, -167, -90, -124, -165, -221,
      -376, -323, -223, -228, -217, 167, -66, 45])

def stroke171 : Ink :=
  pen "ink-171" "foot" (2156/4, 3352/4)
    (.deltas 3463 [
      1, -256, -173, 1, 187, 244, -3, -1,
      -360, 270, 93, 118, 202])

def stroke172 : Ink :=
  pen "ink-172" "foot" (2296/4, 3788/4)
    (.deltas 3463 [
      -341, -865, -804, -457, 128, 350, 295, 254,
      142])

def stroke173 : Ink :=
  pen "ink-173" "foot" (2116/4, 3476/4)
    (.deltas 2520 [
      516, 0, 1, -435, -82, 0, 436, 81,
      0])

def stroke174 : Ink :=
  pen "ink-174" "foot" (2736/4, 4052/4)
    (.deltas 9564 [
      0, -382, 251, 132, 303, 217, -5, 308,
      449])

def stroke175 : Ink :=
  pen "ink-175" "foot" (2740/4, 4160/4)
    (.deltas 5040 [
      0, 0, 0, 0, 0, 310, 394, 279,
      100, -1, 141, -210, -154, -26, -82, -103,
      2, -37, -128, 263, -34, -44, 503])

def stroke176 : Ink :=
  pen "ink-176" "foot" (3308/4, 4132/4)
    (.deltas 0 [
      1000, 926, -121, -405, -507, -399, -1062, -367])

def stroke177 : Ink :=
  pen "ink-177" "foot" (3388/4, 4408/4)
    (.deltas 8427 [
      131, 264, -2, 81, 197, 151, 169, 184,
      32, 166, 225, 56, -1, -172, -272, -371,
      -530, -536, -524, -329, -385])

def stroke178 : Ink :=
  pen "ink-178" "foot" (3164/4, 4432/4)
    (.deltas 0 [
      0, 0, -516, 0, -1, 1, 0, -312,
      -116, -206, -491, -409])

def stroke179 : Ink :=
  pen "ink-179" "foot" (3112/4, 3932/4)
    (.deltas 8210 [
      928, 305, 407, 234, -4, 0, 0, -27,
      -205, 4, 1, -1, 0, 14, 232, 214,
      -4, 0, -1, 1, 0, -465, 10, -1,
      1, -1, 220, 9, 430, 16, 179, 259,
      191, 40, 75, 71, 10, 114, -3, -116,
      -134, 4, 0, 0, 0, -1, -126, -16,
      62, 69, -134, 4, 79, 121, 236, 151,
      -6, 50, 63, -22, -148, -125, -85, -30,
      108, 121, 121, 104, 115, 410])

def stroke180 : Ink :=
  pen "ink-180" "foot" (3088/4, 3920/4)
    (.deltas 6950 [
      135, -58, -207, -4, -18, -193, -161, -136,
      82, 34, -1, 0, 0, 0, 1, -1,
      -103, -20, 0, -28, -128, -110, -138, -23,
      89, 74, -1, 0, 0, 0, 57, 86,
      -1, 0, -65, -78, 1, 143, 83, 39,
      -37, -110, 4, 146, -3, 0, -103, -165,
      3, 0, -114, -151, -38, 53, -1, -135,
      -30, 94, -161])

def stroke181 : Ink :=
  pen "ink-181" "foot" (3192/4, 3952/4)
    (.deltas 2520 [
      -225, -616, -483, -576, -177, -169, 217, 183,
      163, 155, 108, 38, -1, 0, 0, -67,
      -77, 2, 0, 0, 0, 46, 98, -147,
      3, 0, 0, 0, 0, -141, -22, 92,
      120, 96, -4, 88, 37, 70, 201, -7,
      134, 153, 60, -1, -1, -90, -212, -33,
      -135, 6, 179, -183, 3, 219, 66, 82,
      103, -5, 38, 204, 161, -190, 220, -12,
      -11, -217, 11, -208, 194, 14, 0, -57,
      189, 162])

def stroke182 : Ink :=
  pen "ink-182" "foot" (3136/4, 3952/4)
    (.deltas 0 [
      0, 516, 0, 1, -435, 354, 81, 316,
      113, -3, -53, -420])

def stroke183 : Ink :=
  pen "ink-183" "foot" (3344/4, 4052/4)
    (.deltas 2520 [
      0, -516, 0, -1, 435, 82, 436, 1350])

def stroke184 : Ink :=
  pen "ink-184" "foot" (2864/4, 3900/4)
    (.deltas 9137 [
      -254, -586, -696, 487, -12, 0, -1004, -715,
      -372, -334, -99])

def stroke185 : Ink :=
  pen "ink-185" "foot" (2736/4, 3968/4)
    (.deltas 5040 [
      -516, -405, -258, -82, 1, 0, 0, 28,
      291, 379, 480, 84, -2])

def stroke186 : Ink :=
  pen "ink-186" "foot" (2708/4, 3992/4)
    (.deltas 1910 [
      135, 197, 45, 201, 32, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, -196,
      -277, -418, -493, -441, -481, -354, -91, 3,
      1, -120, -138, 87, -175])

def stroke187 : Ink :=
  pen "ink-187" "foot" (2708/4, 4048/4)
    (.deltas 5040 [
      0, 0, 0, -516, -405, -258, -187, -212,
      1, 297, 759, 491])

def stroke188 : Ink :=
  pen "ink-188" "foot" (3140/4, 3988/4)
    (.deltas 2520 [
      0, 0, 0, -874, -390, 122, 64, -1044,
      -837, -627])

def stroke189 : Ink :=
  pen "ink-189" "foot" (2852/4, 4032/4)
    (.deltas 5040 [
      516, 0, 1, -435, -82, 0, 0, 0,
      0, -436, -675, -428, -39, 1, -103])

def stroke190 : Ink :=
  pen "ink-190" "foot" (3272/4, 4076/4)
    (.deltas 9564 [
      -405, -496, -162, 2, 1, -1, 0, 1])

def stroke191 : Ink :=
  pen "ink-191" "foot" (3328/4, 4184/4)
    (.deltas 3500 [
      -29, -52, 1, -112, -138, -1, 1, -200,
      -210, -558, -268, -159, -76, -123, 95, 203,
      25, 201, 195, -5, -47, 37])

def stroke192 : Ink :=
  pen "ink-192" "foot" (3184/4, 4092/4)
    (.deltas 7560 [
      -181, 132, 353, 457, 570, 942, 573, 355,
      158, 153, 4, 70, 74, -3, -126, -122,
      -59, -57, -130, -23, -205, -196, 9, -17,
      -222, 12, 18, 311, 306, 436, 323, 313,
      321, 47, 162, -104, -65, 299, 164, -13,
      1, 151, 226, 75, -130, -102, 8, 117,
      3, -132, 13, -2, -101, -138, -188, -356,
      -161, -169, -258, -289, -2, -304, -347])

def stroke193 : Ink :=
  pen "ink-193" "foot" (2828/4, 4192/4)
    (.deltas 5650 [
      119, 187, 130, 139, 115, 150, 240, 182,
      186, 209, -166, 155, -144, -39, -151, -245,
      -301, -119, -190, -127, -159, -229, -110, 5,
      -75, -149, -68, -161, 7, -2, 74, 161,
      -7, 64, 212, 153, 5, 179, -181, 147,
      28, -100, -180, -29, 66, -152, -43, -129,
      190, -11, -21, -208, 11, 14, 211, -190,
      188, 169])

def stroke194 : Ink :=
  pen "ink-194" "foot" (2240/4, 4136/4)
    (.deltas 4097 [
      -1, 256, -60, -199, -41, -277, 5, 0,
      0, -290, -330, -127, 261, 175, -86, -429])

def stroke195 : Ink :=
  pen "ink-195" "foot" (3144/4, 4152/4)
    (.deltas 2520 [
      0, 0, 0, 0, 0, 0, 0])

def stroke196 : Ink :=
  pen "ink-196" "foot" (2272/4, 4204/4)
    (.deltas 7560 [
      0, 0, -516, 488, 28, 1201, 79, 302,
      -282, -41, 11, 313, 355])

def stroke197 : Ink :=
  pen "ink-197" "foot" (2772/4, 4168/4)
    (.deltas 3463 [
      -341, -473, -131, 2, 391, 128, -340, -527,
      -176, 294, 244, -304, -621, -818])

def stroke198 : Ink :=
  pen "ink-198" "foot" (2840/4, 4308/4)
    (.deltas 7400 [
      -254, -306, -99, -126, -51, -31, -112, 133,
      250, 231, 80, 113, -6, -111, -86, -236,
      -246, -124, 120, 27, 54, 111, -8, -109,
      -141, -57, -340, -122, -91, -67, 177, 156])

def stroke199 : Ink :=
  pen "ink-199" "foot" (2588/4, 4240/4)
    (.deltas 5040 [
      -516, 0, -1, 873, 766, 799, 516, 88,
      -5, 0, 432, 90, -6, -345, -185])

def stroke200 : Ink :=
  pen "ink-200" "foot" (2560/4, 4216/4)
    (.deltas 5040 [
      0, 874, 622, 524, 91, 425, -16, 0,
      0, 0])

def stroke201 : Ink :=
  pen "ink-201" "foot" (2232/4, 4204/4)
    (.deltas 3036 [
      0, 382, -251, -132, -303, 91, 455])

def stroke202 : Ink :=
  pen "ink-202" "foot" (2828/4, 4324/4)
    (.deltas 4008 [
      -261, -571, -154, -89, -158, 194, 9, 195,
      176, 4, -123, -181, -328, -452, -308, -94,
      4, -1, 31, 203, 218, 206, -30, -218,
      -37, -190, -150])

def stroke203 : Ink :=
  pen "ink-203" "foot" (2672/4, 4204/4)
    (.deltas 3463 [
      -341, -473, -131, 393, 128, -3, -308, 96,
      460, 190, -67, -431, -486, 32, -2])

def stroke204 : Ink :=
  pen "ink-204" "foot" (2812/4, 4336/4)
    (.deltas 5040 [
      0, 0, -228, 226, 2, 225, 3, 0,
      -1, 209, 10, 177, 27, 127, 144, 119,
      97, 123, 0, 21, 103, 120, 237, 240,
      204, 220, 117, -204, -645, -511, -160, -118,
      50, 224, 113, 265, -11, -71, -51, -48,
      -207, -277, -238, -253, -98, -198])

def stroke205 : Ink :=
  pen "ink-205" "foot" (2804/4, 4364/4)
    (.deltas 5040 [
      516, 707, 785, -4, 0, 0, 409])

def stroke206 : Ink :=
  pen "ink-206" "foot" (2784/4, 4296/4)
    (.deltas 0 [
      0, 1000, 1198, 341, 258, 256, 166, 172,
      -385, -18])

def stroke207 : Ink :=
  pen "ink-207" "foot" (2864/4, 4240/4)
    (.deltas 6300 [
      186, 295, 439, 99, -1163, -1086, -33])

def stroke208 : Ink :=
  pen "ink-208" "foot" (3172/4, 4224/4)
    (.deltas 3036 [
      405, 22, 0, 1, 43, 274, -232, -86,
      0, 1, -1, 0, 1, 163])

def stroke209 : Ink :=
  pen "ink-209" "foot" (3352/4, 4316/4)
    (.deltas 8503 [
      1, -1, 0, -81, -348, 2, 0, 1,
      -1, 0, 0, -423, -94, 427, 92, -1,
      -345, -178, 6])

def stroke210 : Ink :=
  pen "ink-210" "foot" (2752/4, 4244/4)
    (.deltas 0 [
      0, 0, 874, 622, 524, 91, 425, 92,
      428, -72, -538, -466, 26, 532])

def stroke211 : Ink :=
  pen "ink-211" "foot" (2664/4, 4320/4)
    (.deltas 1032 [
      261, 343, 161, 286, 208, -220, 218, -210,
      -6, 1, 0, -1, 170, 50, 171, 230,
      54, 0, -1, 1, 0, -1, -155, -73,
      1, 0, 0, 156, 73, -1, -1, 1,
      0, -1, 1, 0, -1, 1, 125, 96,
      98, 51, -36, 240])

def stroke212 : Ink :=
  pen "ink-212" "foot" (3348/4, 4324/4)
    (.deltas 3780 [
      0, 0, 0, 0, 0, 0, 0, -163,
      -154, 0, 0, 580, 54, 0, 0, 43,
      414, 518, 493, 779, 714, 510])

def stroke213 : Ink :=
  pen "ink-213" "foot" (2632/4, 4452/4)
    (.deltas 5983 [
      248, 425, 151, 100, 181, 26, -161, -173,
      -54, -63, -100, 2, 0, 116, 150, 178,
      107, 83, 224, 141, -4, 0, 0])

def stroke214 : Ink :=
  pen "ink-214" "foot" (2632/4, 4388/4)
    (.deltas 2520 [
      0, 516, 405, 258, 82, -1, -789, -4025,
      -95])

def stroke215 : Ink :=
  pen "ink-215" "foot" (2868/4, 4548/4)
    (.deltas 7877 [
      -1, -41, 162, 9, 0, -180, -38, -1,
      1, -179, -50, 1, 0, 0, 0, 0,
      180, 77, 107, 248])

def stroke216 : Ink :=
  pen "ink-216" "foot" (2812/4, 4568/4)
    (.deltas 7560 [
      181, 305, -35, 179, -146, -38, -161, -58,
      -163, -64, 0, 0, 0, 0, 163, 66,
      25, 68, 148])

def stroke217 : Ink :=
  pen "ink-217" "foot" (2652/4, 4516/4)
    (.deltas 2988 [
      202, 115, 23, 186, 188, 114, 111, -1,
      174, 106, 154, 31, 133, 71, 125, 94,
      273, 467, 645, 1087, 615, 426, 229])

def stroke218 : Ink :=
  pen "ink-218" "foot" (2796/4, 4640/4)
    (.deltas 4723 [
      -159, -62, 83, 191, 225, 757, 1123, 915,
      435, 308, 118, 89, 79, -6, -68, -89,
      -114, 8, -131, -92, -122, -176])

def stroke219 : Ink :=
  pen "ink-219" "foot" (2692/4, 4039/4)
    (.deltas 4654 [
      -133, -388, -262, -93, 2, 0, 0, 0,
      0, 0, -67, -258, 9, -1, 393, 432,
      250, -15, -105, -311, 1478, 2030, -59, 4,
      0, 496, 21, 361, -199, 69, 61, -195,
      367, -41, 311, -152, -174, 21, -3, 604,
      34, -5, 1, -1, 1, 0, -1, 211,
      470, 75])

def stroke220 : Ink :=
  pen "ink-220" "foot" (3184/4, 4100/4)
    (.deltas 2520 [
      0, 0, -516, 0, -1, 435, 82, 0,
      0, 0, 436, 82, -2, -354, -166, 4,
      0, 0, 358, 164, -6, -275, 26, 265,
      -17, 1, 0, 110, 321, -461, 482, -384,
      263, -140, 13, 339, 336, 201, -21, -322,
      8, 33, 312, -33, 4, 108, 3322, 816,
      -612, -20, 531, -238, 103, -44, 40, 570,
      -733, 187, -69, 25, -10, -395, -164, 64,
      -25, 412, 155, -61, -264, -331, 135, -55,
      22, -8, 3, -292, -319, 133, 117, 511,
      -212, -87, -519, 210, -28, 673, -257, 94])

def stroke221 : Ink :=
  pen "ink-221" "foot" (2260/4, 4173/4)
    (.deltas 4400 [
      -272, -30, -2, 1, 0, -1, -578, -53,
      -225, 1, 104, -215, 337, -4, 262, 56,
      -1, -318, 2, -1, 247, 479, 415, 385,
      -446, 1055, 2063, -107, 518, 5, -1, 0,
      0, 0, -334, 144, 206, 216, 73, -219,
      378, -41, 5, -1, -208, -60, 302, -38,
      355, 164, 134, -17, 2, -344, 30, 45,
      302, -37, 356, 85, -12])

def stroke222 : Ink :=
  pen "ink-222" "foot" (3368/4, 4184/4)
    (.deltas 2520 [
      0, -516, 0, -1, 435, 82, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      436, 82, -2, -354, 192, 168, -6, -275,
      26, 265, 167, 170, -313, 419, -471, 425,
      -304, 178, 154, 145, 528, -59, 6, -221,
      -106, 11, 280, 40, -5, -67, -278, 536,
      3814, 229, -15, -67, 163, -314, -20, 0,
      -1, 391, -277, -108, -5, -1, 0, -245,
      -260, -11, 0, 248, 262, 6, -169, -343,
      -4, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0])

def stroke223 : Ink :=
  pen "ink-223" "foot" (2880/4, 4260/4)
    (.deltas 2520 [
      -516, 0, -1, 435, 82, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 436, 82,
      -2, -354, 192, 168, -6, -275, 26, 265,
      167, 170, -313, 419, -471, 1850, 2713, -950,
      283, -155, 41, 250, 166, 359, -22, 1,
      -181, -360, 27, 90, 458, -37, 3, 0,
      0, 0, -92, -460, 38, 1, 555, -45,
      3, 0, 0])

def stroke224 : Ink :=
  pen "ink-224" "foot" (2676/4, 4388/4)
    (.deltas 2520 [
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 516, 0, 1, -435, -82, 0,
      436, 81, 0, -1, 0, 246, 26, -144,
      263, -383, 438, -400, 310, 75, -4, 0,
      0, 1, 262, 57, -3, 321, -5, 1,
      -119, -210, 328, 336, 98, -7, -262, 249,
      3900, -114, -25, 219, 27, 285, 17, -65,
      -237, -12, -2, 0, 1, -86, -262, 333,
      -378, 337, -235, -133, -301, -215, -4, 301,
      214, 1, -220, -299, 3, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0])

def stroke225 : Ink :=
  pen "ink-225" "foot" (2872/4, 4468/4)
    (.deltas 2520 [
      0, 0, 0, 0, 0, 0, 0, 0,
      516, 0, 1, -435, -82, 0, 436, 81,
      0, -355, 192, 168, 245, 22, -148, 272,
      -398, 456, -417, 324, 70, 129, 197, -15,
      -192, -134, 11, 0, 328, 174, 142, 54,
      353, -456, 454, -377, 253, -124, -9, 147,
      -224, 3690, 792, -194, 45, -11, 3, -1,
      0, -20, -499, 623, -528, 372, -209, 45,
      123, -413, 98, -24, 7, -2, 0, 0,
      0, -534, 23, -7, 3, 532, -21, 5,
      -431, -107, 26, -6, 1, 0, 0, 0,
      0, 0, 0, 0])

def stroke226 : Ink :=
  pen "ink-226" "bark" (4284/4, 3208/4)
    (.deltas 5040 [
      0, 0, 0, 310, 454, 569, 905, 371,
      219, 143, 49, 186, 148, -190, 6, 159,
      -39, 66, -83])

def stroke227 : Ink :=
  pen "ink-227" "bark" (4256/4, 3212/4)
    (.deltas 1577 [
      341, 86, -518, -807, -171, 509, 816, 548,
      152, 351, 447, 148, -105, -379, 82, 433])

def stroke228 : Ink :=
  pen "ink-228" "bark" (4136/4, 3224/4)
    (.deltas 3463 [
      1, -1, 125, 193, -1, 0, -48, -271,
      -406, -486, -50])

def stroke229 : Ink :=
  pen "ink-229" "bark" (4196/4, 3292/4)
    (.deltas 7243 [
      1, -164, 28, 5, 183, 224, 40, 0,
      188, 275, 262, 182, 480, 440, 350, 97,
      169, 79])

def stroke230 : Ink :=
  pen "ink-230" "bark" (4176/4, 3420/4)
    (.deltas 1910 [
      280, 336, -6, 405, 43, 166, 172, -59,
      -80, 3, -64, -144, -46, -223, -179, 57,
      182, -5, 41, 214, 172, -5, -1, -184,
      -20, 2, -173, -225, -51, 180, 220, 199,
      172, 202, 256, 255, 231, 166, 431, 216,
      229, -8, 221, -1, 187, 16, 0, 118,
      148, 83, -3, 148, 82, 109, 182, 266,
      348, 210, 266, 385, -10, 200, 181, -175,
      -20, 2, -1, 1, -1, -67, -145, 10,
      41, 151, -193, 219, -229, 214, 0, -1,
      1, 0, -109, -2, 39, -70, 200, 135,
      -11, 165, -2, -84, -85, 8, -6, -193,
      -189, -212, -6, -1, 1, -211, -18, -210,
      -18, -196, -23, 2, -1, 1, 306, 153,
      144, 77, 140, 207, 233, 212, 274, 388,
      481, 502, 665, 841, 469, 326, 382, 342,
      238, 147, 182, 278, 324, 273])

def stroke231 : Ink :=
  pen "ink-231" "bark" (4160/4, 3464/4)
    (.deltas 5508 [
      -78, -113, -46, -4, 42, 448, 722, 802,
      364, 148, -5, -1, -64, -105, 177, -7,
      -58, -236, -178, -42, -474, -234])

def stroke232 : Ink :=
  pen "ink-232" "bark" (3888/4, 4200/4)
    (.deltas 0 [
      0, 0, 0, 0, 0, -874, -490, -180,
      288, -4, 210, 791, 964, 597, -303, -628,
      -1003])

def stroke233 : Ink :=
  pen "ink-233" "bark" (4104/4, 3856/4)
    (.deltas 3130 [
      195, 401, 232, 357, 258, 278, 191, -2,
      -35, -237, -333, -357, -302, -380, -327, -237,
      -88, 4, -130, -103, 136, 263, 279, 216,
      57, 108, 141, 112, 78, -132, 7, 0,
      70, 28, -105, -146, -257, -161, -182, -206,
      -223, 87, 376, 369, 225, 134, -10, -27,
      -146, -272, -160, -185, -24, 1, 1, -1,
      1, 127, 180, 85, -7, 9, 166, -155,
      95, 52, 22, 115, 147, 132, 168, 289,
      184, 18, -168, -38, 132, 79, -118, -182,
      -100, -5, -136, -329, -295, -88, 115, 134,
      15, 184, -15, 0, -225, -329, -60, 5,
      97, 396, 345, 113, 93, 189, 184, 8,
      -183, -168, -40, 3, -49, -130, -135, 11,
      -1, 15, 138, -12, 113, 55, -5, -33,
      -140, -112, -129, -114, -205, -167, -106, -280])

def stroke234 : Ink :=
  pen "ink-234" "bark" (3772/4, 4208/4)
    (.deltas 5040 [
      0, 0, 0, -310, -454, -569, -575, -117,
      -3, 185, 160, 158, 0, 0, 0, 1,
      -1, 102, 256, 265, 423, 510, 228, 403,
      282, -1, 298, 155, 9, 196, 187, 86,
      145, 365, 296, 421, 291, 131, 128, 84,
      47, -2, 0, 0, 0])

def stroke235 : Ink :=
  pen "ink-235" "bark" (3720/4, 4264/4)
    (.deltas 2520 [
      0, 0, -516, 0, 460, 906, 95, -214,
      -452, -291, 13, 232, 596, 814, 614])

def stroke236 : Ink :=
  pen "ink-236" "bark" (3376/4, 4348/4)
    (.deltas 9612 [
      78, -83, 18, 9, -1, 1, -1, 1,
      139, 80, -1, 139, 90, -1, 0, 0,
      0, -139, -90, 2, -1, 0, 1, -1,
      123, 230, 104, -1, -1, -113, -231, -220,
      -204, -178, -117, -6, -156, 3, 98, 150,
      100, 53, 104, -104, 409, 222, 225, 215,
      319, 403, 432, 173, 57, -89, -40, -195,
      -159, -276, -106, -1, 137, 135, -8, 1,
      -131, -15, -112, -187, -275, -238, -220, -87,
      5, 0, -142, -91, -127, -206, -175, -149,
      -128, -260, -112, -238, -177, -177, -316, -459,
      -321, -100, 9, -1, 1, -1, 449, 210,
      229, -12, 2, 222, 193, 8, -2, 1,
      -1, 1, 36, 5, -212])

def stroke237 : Ink :=
  pen "ink-237" "bark" (4104/4, 3368/4)
    (.deltas 8076 [
      0, 382, 45, 156, 162, -1, 344, 3951])

def stroke238 : Ink :=
  pen "ink-238" "bark" (3540/4, 4248/4)
    (.deltas 2520 [
      0, 0, 228, 315, 424, 472, 435, 341,
      242, 228, 219, 263, 341, 384, 576, 638,
      719, 417, 846])

def stroke239 : Ink :=
  pen "ink-239" "bark" (3496/4, 4256/4)
    (.deltas 5040 [
      0, -227, -330, -647, -569, -458, -300, -222,
      6, 232, -238, -316, -426, -472, -436, -338,
      -405, -337, -366, -515, -432, -331, -398])

def stroke240 : Ink :=
  pen "ink-240" "bark" (4072/4, 4460/4)
    (.deltas 4430 [
      135, 197, 243, 424, 305, 226, 168, 133,
      104, 59, -1, 126, -77, -50, 0, -124,
      2, 87, 141, 91, 81, 223, 286, 253,
      101, -4, -125, -262, -280, -313, -245, -148,
      -33, 79, 237, 253, 259, 249, 219, 118,
      -119, -123, 8, -1, 1, -1, 97, 438,
      467, 443, 269, 327, 62, -5, 209, -6,
      -190, -14, -219, -80, -110, -223, -257, -211,
      -131, 13, -2, -218, 17, 199, 167, 139,
      46, 28, 121, 108, -60, -90, -122, -153,
      -155, -183, -208, -224, -67, 6, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 161,
      227, 259, 345, 385, 193, 103, -61, -40,
      -193, -330, -184, -112, -181, -142, -31, -193,
      24, -90, -417, 94, 296, 172, 136, 108,
      349, 75, -98, -138, -77, 11, 56, 159,
      121, 329, 203, 366, 258, 212, 189, -27,
      3, 41, 176, -249, 37, -6, 1, 0,
      -74, -403, 287, -43, 6, -1, -2, 17,
      244])

def stroke241 : Ink :=
  pen "ink-241" "bark" (4068/4, 4176/4)
    (.deltas 0 [
      516, 0, 382, 45, 1, -123, -544, -830,
      -16, -391, 429, -373, -263, -339, -75, 111,
      223])

def stroke242 : Ink :=
  pen "ink-242" "bark" (4016/4, 4300/4)
    (.deltas 3036 [
      0, 1, -435, -82, 436, 81, 0, -355,
      -166])

def stroke243 : Ink :=
  pen "ink-243" "bark" (4148/4, 3624/4)
    (.deltas 5040 [
      0, -227, -218, -284, -213, -166, -129, -102,
      -5, 84, 0, 237, 29, 69, 93, -15,
      -114, -155, -143, -144, -2, -211, -72, 73,
      56, -129, 1, -1, -139, 80, 61, 39,
      238, 578, 604, 773, 930, 741, 631, 800,
      543, 354, 390])

def stroke244 : Ink :=
  pen "ink-244" "bark" (3508/4, 4340/4)
    (.deltas 1260 [
      -186, -295, -439, -348, 8, 0, -173, -477,
      -306, 13, 388, 482, 77, -4, -444, -422])

def stroke245 : Ink :=
  pen "ink-245" "bark" (4084/4, 3728/4)
    (.deltas 3500 [
      26, 87, -5, -93, -162, 137, 25, -63,
      -99, 0, 0, 0, -1, -114, -278, -357,
      -900, -220, 5, 77, 316, 341, 72, 164,
      230, 61, 154, 66, -3, -127, -226, -228,
      -97, 5, -22, -52, 290])

def stroke246 : Ink :=
  pen "ink-246" "bark" (3812/4, 4116/4)
    (.deltas 943 [
      -341, -473, -131, 393, 431, 444, 455, 299,
      -17, -55, -393, 440, 9])

def stroke247 : Ink :=
  pen "ink-247" "bark" (4072/4, 3592/4)
    (.deltas 2988 [
      286, 467, 242, 330, 84, 200, -4, -195,
      -264, -183, -237, -186, -237, -224, -203, -120,
      -94, -37, 232, 240, 272, 237, 251, 85,
      -26, -154, -230, -331, -352, -505, -278, 21,
      -1, -1, 1, 25, 256, 451, 317, 435,
      472, 428, 327, 460, 492, 592, 354, 133,
      310, -216, -164, -139, -104, -52, -12, -61])

def stroke248 : Ink :=
  pen "ink-248" "bark" (3788/4, 4232/4)
    (.deltas 1176 [
      -44, -631, -356, -345, -335, -227, -252, -126,
      -94, -27, -50, -137, -191, -262, -194, -204,
      -4, -235, -217, 1, -220, -310, -565, -316,
      -969])

def stroke249 : Ink :=
  pen "ink-249" "bark" (4108/4, 4572/4)
    (.deltas 4880 [
      -254, -405, -122, -3, 183, 17, 539, 524,
      173, 161, -10, -201, 5, -213, -225, -9,
      0, 0, 0, 218, 10, 206, 12, 175,
      255, 304, 212, 513, 600, 481, 380, -13,
      0, -1, -155, -405, -555, -392, -208, -268,
      -318, -236, 53, 81, -71, -49, 46, 132,
      140, -11, 1, -9, -144, -133, -20, 65,
      126, 289, 294, 371, 324, 220, 0, -229,
      2, -1, -212, -7, 194, 28, 193, 35,
      226, 521, 359, 267, 461, 343, 124, -13,
      -149, -296, -307, -388, -372, -126, -171, 15,
      -145, 129])

def stroke250 : Ink :=
  pen "ink-250" "bark" (4100/4, 4568/4)
    (.deltas 6300 [
      186, 131, -58, -438, -580, 73, 380, 292,
      -154, -154, -43, -368, 432, -16])

def stroke251 : Ink :=
  pen "ink-251" "bark" (3924/4, 3832/4)
    (.deltas 4430 [
      135, 12, 4, 187, 45, -1, 0, -165,
      -103, -206, -213, -170, -133, -43, 1, 8,
      117, 105, 121, 78, 38, 122, -165, 3,
      0, -110, -117, -60, 127, -2, 110, 150,
      177, 201, 133, -87, -239, -276, -233, -317,
      -300, -296, -432, -421, -352, -351, -136, -123,
      8, 109, 148, 241, 224, 309, 373, 162,
      280])

def stroke252 : Ink :=
  pen "ink-252" "bark" (4128/4, 3464/4)
    (.deltas 2520 [
      181, 93, -46, 0, -1, 1, -1, -210,
      -17, 0, 0, 211, 17, 198, 21, 0,
      -1, 0, -154, -224, -255, -150, -278])

def stroke253 : Ink :=
  pen "ink-253" "bark" (3904/4, 4064/4)
    (.deltas 9137 [
      -1, 1, -125, -193, -311, -5, -247, 44,
      312, 336, 272, 420, 1052, 902, -39, -239,
      27, -4, -53, -784, -1033])

def stroke254 : Ink :=
  pen "ink-254" "bark" (3464/4, 4404/4)
    (.deltas 0 [
      0, 0, 0, 0, -228, 1, -1, 0,
      1, -1, -205, 183, -172, -25, 1, -1,
      1, 151, 223, 228, 72, -1, 1, 0,
      -1, -141, -87, 1, 142, 265, 274, 216,
      47, -1, 1, -128, -138, -29, 0, 76,
      111, -3, -1, 1, -149, -342, -282, -227,
      -62, -153, -263, -343, -241, -502, -693, -628,
      -458, -433, -636])

def stroke255 : Ink :=
  pen "ink-255" "bark" (3672/4, 4428/4)
    (.deltas 610 [
      1, -66, -84, 138, 51, 104, 2, -107,
      46, 154, 147, -1, -104, -148, -94, 0,
      1, -28, -218, -410, 7, -1, 0, -22,
      -208, 19, 197, -217, 2, -46, -112, -82])

def stroke256 : Ink :=
  pen "ink-256" "bark" (3432/4, 4268/4)
    (.deltas 6617 [
      910, 1527, 542, -35, 3, 0, 0, 503,
      13, 0, 909])

def stroke257 : Ink :=
  pen "ink-257" "bark" (3840/4, 4212/4)
    (.deltas 317 [
      -1, -41, 162, 9, 176, -130, -46, 1,
      133, -46, -88, -108, -111, -107, -247, -432,
      -190, 5, 1, -1, 122, 415, 213])

def stroke258 : Ink :=
  pen "ink-258" "bark" (3740/4, 4228/4)
    (.deltas 2169 [
      -642, -495, -63, -108, 124, 231, 296, 279,
      384, 210, 143, -8, 0, 86, 67, -164,
      -72, -154, 10, -1, 0, 72, 239, 284,
      305, -48, -192, 16, -2, -232, -226, -227,
      12, 234, 228, 303, 443, 379, 83, 81,
      57, -5, 1, -1, 92, 165, 40, 61,
      151, -58, -170, 15, -2, 0, 190, 14,
      -59, 177, 12])

def stroke259 : Ink :=
  pen "ink-259" "bark" (3632/4, 4428/4)
    (.deltas 3463 [
      248, 263, 100, 260, 362, 282, 64, 160,
      367, 238, 144, 50, -122, 162, 225, 130,
      143, 180, 226, 266, 297, 54])

def stroke260 : Ink :=
  pen "ink-260" "bark" (3472/4, 4400/4)
    (.deltas 7560 [
      0, 0, 0, 0, 0, 516, 405, 22,
      0, 1, -1, 0, 1, -1, -106])

def stroke261 : Ink :=
  pen "ink-261" "bark" (3936/4, 4584/4)
    (.deltas 317 [
      -1, -41, -45, -241, -555, -775, -607, -395,
      -184, 7, 0, -78, -343, -371, -415, -532,
      -298, -38, 1, -33, -195, 10, -1, -24,
      -214, 11, 0, 0, 0, 30, 311, 265,
      146, -9, 1, 105, 45, -65, 5, 1,
      170, 107, 88, 57, -128, 8, 0, -16,
      -133, -144, -152, -183, -205, -224, -228, -85,
      6, -1, 1, 129, 236, 96, 115, 105,
      87, 117, 42, 156, 121, 319, 188, 225,
      503])

def stroke262 : Ink :=
  pen "ink-262" "bark" (3720/4, 4316/4)
    (.deltas 0 [
      516, 706, 357, -258, -708, -523, -93, 4,
      -2])

def stroke263 : Ink :=
  pen "ink-263" "bark" (3764/4, 4364/4)
    (.deltas 9612 [
      78, -83, 18, 9, 174, 45, 176, 479,
      841, 557, 446, -4, -202, 8, 0, -210,
      -269, -174, -131, -31, -242, -158, -28, 121,
      214, 191, 283, 172, 41, -112, -263, -482,
      -425, -326, -227, 189, 22, -205, -26, 3,
      -1, 0, -204, -26, -30, -260, 4, 0,
      0, -44, 154, 413])

def stroke264 : Ink :=
  pen "ink-264" "bark" (4040/4, 3608/4)
    (.deltas 8076 [
      0, 1, -435, 354, 81, 0, -355, 192,
      168, 245, 22, -148, 272, -398, 456, -417,
      324, -538])

def stroke265 : Ink :=
  pen "ink-265" "bark" (3924/4, 4360/4)
    (.deltas 2520 [
      225, 559, 286, 319, 321, 320, -120, -40,
      128, -42, 13, 14, -183, -78, 131, -171,
      5, 0, -111, 20, 159, 90])

def stroke266 : Ink :=
  pen "ink-266" "bark" (3856/4, 4376/4)
    (.deltas 8503 [
      1, -256, -173, -253, -525, -262, 9, 0,
      -120])

def stroke267 : Ink :=
  pen "ink-267" "bark" (4132/4, 3620/4)
    (.deltas 8503 [
      -341, -473, 260, 130, -3, -308, 96, 224,
      -13, -226, -538, -455])

def stroke268 : Ink :=
  pen "ink-268" "bark" (4152/4, 3972/4)
    (.deltas 2520 [
      0, 0, 516, 0, 1, -435, 595, 648,
      258, -6, 0, -1, -221, -430, 19, -420,
      -8, -449, -70])

def stroke269 : Ink :=
  pen "ink-269" "bark" (3940/4, 3868/4)
    (.deltas 9470 [
      -1, 66, -76, -29, -112, -146, -87, 0,
      163, -1, 129, 55, -1, 0, 1, -49,
      -135, 0, -156, 113, 149, 179, 102, 90,
      130, 88, 229, 154, 47, 258])

def stroke270 : Ink :=
  pen "ink-270" "bark" (3568/4, 4424/4)
    (.deltas 5040 [
      0, 0, 0, 0, 0, 0, 0, 0])

def stroke271 : Ink :=
  pen "ink-271" "bark" (3384/4, 4340/4)
    (.deltas 7560 [
      181, 305, 246, 370, 389, 307, 95, 183,
      -3, 1, -1, 1, 200, 18, 1, 201,
      -176, -26, 0, -187, -32, 1, -52, 134,
      -105])

def stroke272 : Ink :=
  pen "ink-272" "bark" (3952/4, 3744/4)
    (.deltas 1260 [
      -437, -597, -519, 24, 24, -488, -379, -519,
      -408, -506])

def stroke273 : Ink :=
  pen "ink-273" "bark" (3984/4, 4124/4)
    (.deltas 0 [
      -516, 0, 460, 1196, 853, 489, 40, -482,
      -38, 613, 2140, 302, -222, -334, 24, 116])

def stroke274 : Ink :=
  pen "ink-274" "bark" (3652/4, 4072/4)
    (.deltas 0 [
      0, 0, 0, -516, -707, -785, -489, -23,
      0])

def stroke275 : Ink :=
  pen "ink-275" "bark" (3812/4, 4428/4)
    (.deltas 1260 [
      0, 0, 0, 93, 93, 113, 129, -1,
      0, 0, -67, -226, -217, -117, -102, -139,
      -171, -199, 190, 11, -158, -206, 99, 63,
      -2, -132, -65, 54, -144])

def stroke276 : Ink :=
  pen "ink-276" "bark" (3992/4, 4120/4)
    (.deltas 8503 [
      -341, -473, -131, 2, 0, -391, -431, -285,
      -158, 5, 0, 0, 0, 0, -137, -283])

def stroke277 : Ink :=
  pen "ink-277" "bark" (3636/4, 4340/4)
    (.deltas 5040 [
      0, -227, -218, -194, 104, 282, 1851, 1149,
      1, -109, -132, -94, -270, -357, -450, -766,
      -474, -421, -152, -74, -67, 8])

def stroke278 : Ink :=
  pen "ink-278" "bark" (4088/4, 3916/4)
    (.deltas 2203 [
      173, 365, 220, 5, 1, 171, 32, -137,
      -67, -128, 35, 95, -1, 93, 111, -59,
      -148, -41, -137, 214, 174, -5, 183, 0,
      112, 52, -75, -304, -194, -217, -212, -11,
      -216, 17, 235, 224, 210, 202, 167, 11,
      0, -1, -120, -398, -391, -157, 7, -1,
      0, 52, 235, 177, -1, 117, 328, 331,
      202, 152, -42, -247, -249, -264, -244, -220,
      -346, -250, -233, -319, -193, -357, -193])

def stroke279 : Ink :=
  pen "ink-279" "bark" (4016/4, 4176/4)
    (.deltas 4464 [
      -535, -85, 115, -98, 87, 254, 148, -2,
      -224, -383, -468, -735, -488, -187, 7, 1,
      -1, 1, 117, 209, 100, 114, 115, -7,
      235, 370, 329, 382, 168, 498, 414])

def stroke280 : Ink :=
  pen "ink-280" "bark" (3972/4, 4212/4)
    (.deltas 3264 [
      49, 4, -111, -36, -89, -202, -48, 137,
      90, 278, 184, 176, 243, 108, 139, 249,
      306, 886, 223, 346, -171, -232, -97, 147,
      223, 175, 111, 136, 149, 152, 169])

def stroke281 : Ink :=
  pen "ink-281" "bark" (4036/4, 4076/4)
    (.deltas 5040 [
      0, 0, 1000, 1198, 341, -20, -277, -463])

def stroke282 : Ink :=
  pen "ink-282" "bark" (3896/4, 4380/4)
    (.deltas 6950 [
      135, 392, 84, 200, 26, 190, 30, 158,
      111, 278, 384, 372, 26, 95, 0, -243,
      -189, -133, -47, 36, 135, 169, 222, 281,
      215, 209, -6, 0, 0])

def stroke283 : Ink :=
  pen "ink-283" "bark" (3972/4, 3704/4)
    (.deltas 5040 [
      0, 0, 0, -298, -270, -230, -146, 0,
      1, 43, 278, 423, 577, 639, 348, 163,
      118, 42, 55, 159, 182, 413, 656, 690,
      340, 156, -57, -81, 7, -37, -266, -290,
      21, -101, -21, 1, 0, 0, 244, 108,
      39, -3, 0, 0, 58, 116, 140, -184,
      12, 0, 54, 117, -11, -172, -209, -47,
      -53, -140, -196, -262, -192, -201, 15, 0,
      9, 227, 200, 165, 137, 31, -54, -120,
      11, -1, -168, -184, -37, 2, 141, 178,
      35, -2, 217, 74])

def stroke284 : Ink :=
  pen "ink-284" "bark" (3940/4, 3644/4)
    (.deltas 5040 [
      0, 0, -516, 0, -1, 435, 82, 0,
      436, 675, 801, 949, 188, -14])

def stroke285 : Ink :=
  pen "ink-285" "bark" (4000/4, 3608/4)
    (.deltas 3463 [
      -341, -473, -131, 2, 391, 128, -3, -308,
      -216, -304, -214, -202, -229, -8, -313])

def stroke286 : Ink :=
  pen "ink-286" "bark" (3992/4, 3608/4)
    (.deltas 6617 [
      758, 614, 420, 98, 108, 215, -11, 171,
      292])

def stroke287 : Ink :=
  pen "ink-287" "bark" (4044/4, 4128/4)
    (.deltas 9470 [
      135, 197, -205, -205, -568, -565, -477, -194,
      334, 385, 390, 478, 406, -38, -137, -239])

def stroke288 : Ink :=
  pen "ink-288" "bark" (3660/4, 4004/4)
    (.deltas 2520 [
      0, 0, 1000, 1198, 63, -276, -163, -334,
      -585, -1176, -370, -338, 42])

def stroke289 : Ink :=
  pen "ink-289" "bark" (3552/4, 4388/4)
    (.deltas 7720 [
      330, 578, 357, 306, 233, 113, -115, -179,
      -99, -1, 80, 2941, 1170, -259, -131, -479,
      -510, -694, -776, -822, -374, -135, -37, 290,
      4112])

def stroke290 : Ink :=
  pen "ink-290" "bark" (3892/4, 3692/4)
    (.deltas 5040 [
      -1000, -1198, -341, -258, -464, -305, -231, 305,
      31, -2, -159, -552, -977, -901, -208])

def stroke291 : Ink :=
  pen "ink-291" "bark" (4028/4, 4644/4)
    (.deltas 7560 [
      0, 0, -516, -405, -496, -162, 2, 88,
      560, 893, 950, 30, -237, -458, -2, 289,
      -21])

def stroke292 : Ink :=
  pen "ink-292" "bark" (4004/4, 4612/4)
    (.deltas 5040 [
      0, 0, 516, 0, 1, -435, 354, 675,
      428, 322, 148])

def stroke293 : Ink :=
  pen "ink-293" "bark" (4116/4, 3836/4)
    (.deltas 7560 [
      0, 0, 228, -226, -2, 0, 0, 0,
      225, -220, 433, 8, -197, -224, -228, -481,
      -380, -745, -507, -577, -640, -360, -244, -72,
      2, -188, 176, 138, 37, 80, 203, 131,
      39, 301, 315])

def stroke294 : Ink :=
  pen "ink-294" "bark" (4156/4, 3772/4)
    (.deltas 3463 [
      -341, -473, -131, 393, 128, 276, -38, -82,
      341, 439, 688, 405, -30, 2])

def stroke295 : Ink :=
  pen "ink-295" "bark" (4076/4, 4652/4)
    (.deltas 3463 [
      254, 1331, 1007, 257, -13, 55, 280, -18,
      -255, -341, -319, -157, -267])

def stroke296 : Ink :=
  pen "ink-296" "bark" (4076/4, 4664/4)
    (.deltas 1540 [
      29, 52, -65, -31, 0, -133, -8, -1,
      0, -121, -2, -19, -105, 1, 0, 0,
      0, -1, -80, -61, 16, 126, 0, -68,
      -115, -130, -64, -15, -280])

def stroke297 : Ink :=
  pen "ink-297" "bark" (3892/4, 3836/4)
    (.deltas 8028 [
      202, 251, 56, 18, 0, 0, -156, -321,
      -243, -48, 1, 163, 267, 238, 382, 204,
      45, 20, 144, -4, 0, 1, -61, -13,
      40, -1])

def stroke298 : Ink :=
  pen "ink-298" "bark" (3920/4, 4136/4)
    (.deltas 9920 [
      -254, -405, -122, -164, -10, -103, -114, -139,
      -48, 76, -176, -232, -271, -174, 3, -38,
      -194, 6, -1])

def stroke299 : Ink :=
  pen "ink-299" "bark" (4120/4, 3568/4)
    (.deltas 3463 [
      -341, -473, 260, 130, -3, 0, 1, 206,
      109, -329, -74])

def stroke300 : Ink :=
  pen "ink-300" "bark" (3948/4, 4448/4)
    (.deltas 980 [
      -95, -322, -88, -148, -223, -105, 1, -142,
      -358, -581, -620, -466, -319, 161, 280, 260,
      355, 502])

def stroke301 : Ink :=
  pen "ink-301" "bark" (3644/4, 3868/4)
    (.deltas 8713 [
      161, 136, -40, 123, 122, -58, -112, -142,
      -247, -168, -218, -267, 5, 113, 374, 218,
      226, 303, 245, 151, -40, -156, 198, -7,
      0, -199, -168, -229, -164, -249, -242, -269,
      -240, -68, 269, 604, 476, 148, 105, -164,
      -218, -135, -107, -92, 128, 1, 79, 189,
      218, 133, -9, 0, 1, -1, 0, -139,
      -145, -108, -112, -184, -257, -26, -269, 21,
      -214, 214, -2, 150, -83, 30, 22, -73,
      149, -12, 1, -163, 123, 44, 71, 83,
      -66, 50, 219])

def stroke302 : Ink :=
  pen "ink-302" "bark" (3556/4, 4188/4)
    (.deltas 6177 [
      444, 360, 259, 417, 50, -251, -344, -491,
      -809, -661, -119, 169, 300, 358, 543, 509,
      219, 5, 243, 197])

def stroke303 : Ink :=
  pen "ink-303" "bark" (3824/4, 3724/4)
    (.deltas 867 [
      0, 38, 119, 206, 358, 424, 558, 447,
      344, 161, -7, 0, 122, 21, -1, 0,
      0, 72, 98, 84, 141, 129, 152, 180,
      205, 99, 116, 113, -6, 0, 0, 120,
      114, -7, 20, 52, 18])

def stroke304 : Ink :=
  pen "ink-304" "bark" (4084/4, 4520/4)
    (.deltas 6122 [
      -36, -153, 66, 24, -151, -169, -14, -152,
      -51, -147, -72, 1, 141, 258, 338, 251,
      45, -1, 0, 0, -100, -115, -51, 14,
      109, -22, 168])

def stroke305 : Ink :=
  pen "ink-305" "bark" (3932/4, 4276/4)
    (.deltas 1577 [
      341, 473, 131, -2, 0, 0, 391, 431])

def stroke306 : Ink :=
  pen "ink-306" "bark" (3956/4, 3868/4)
    (.deltas 2520 [
      181, 93, -46, 0, -1, 1, -214, -228,
      -14, 1, -1, 1, -1, 400, 247, 197,
      170, 214, 186, 158, 214, 97])

def stroke307 : Ink :=
  pen "ink-307" "bark" (3868/4, 4188/4)
    (.deltas 7560 [
      0, -874, -390, 279, 653, 347, -185, -482])

def stroke308 : Ink :=
  pen "ink-308" "bark" (4092/4, 3708/4)
    (.deltas 7560 [
      516, 405, 22, -232, -197, 2, 1, -170,
      -355, 179, 357, -12])

def stroke309 : Ink :=
  pen "ink-309" "bark" (4028/4, 4228/4)
    (.deltas 7560 [
      516, 405, 258, 187, 212, -1, 0, -1,
      226, 452])

def stroke310 : Ink :=
  pen "ink-310" "bark" (3772/4, 3924/4)
    (.deltas 4296 [
      54, 139, -62, -37, -101, -196, -169, 2,
      -1, 1, 161, 193, 248, 287, -9, -214,
      -201, -167, -139, -115, -93, -98, -97, -93,
      -115, -157, -368, -214, -227, -213, 237, 298,
      357, 553, 321, 274, 350])

def stroke311 : Ink :=
  pen "ink-311" "bark" (3736/4, 3952/4)
    (.deltas 1260 [
      0, 0, 0, 0, 0, 0, 0, 63,
      89, 113, 157, 155, 343, 278, 228, 220,
      199, 174, 198, 161, 55, 262, 259, -7,
      -88, -23, 0, 142, 60, -2, 190, 104,
      -59, -409, -484, -440, -486, -343, 58, 260,
      294, 58, -3, 242, -34, -276, -276, -136,
      325, 314, 337, 324, 220, 245, 76, 109,
      -13, -111, -53, -133, 10, -306, -113, -204,
      -74, 35, 116, 150, 227, 340, 261, 192,
      -20, 3, -1, 1, -1, 0, 60, 185,
      -19, 2, 0, 0, 0, 0, 0, 0,
      0])

def stroke312 : Ink :=
  pen "ink-312" "bark" (3776/4, 4004/4)
    (.deltas 0 [
      0, 0, 0, -228, 1, -1, 0, 1,
      -1, -205, -76, -242, -194, -316, -144, -106,
      -120, -56, -64, -173, -105, 132, -198, -199,
      1, 15, 211, 198, -193, -12, 1, -1,
      1, -163, -57, 159, 200, 173, 200, 253,
      256, 235, 171, -3, -1, 1, -1, 0,
      110, 186, 428, 571, 530, 350, 287, 204,
      61, 271, 505, 455, 283, 191, 143, 104,
      -57, -123, -145, -206, 18, -1, -98, -70,
      51, 128, -12, 125, 84, 104, 155, 246,
      -23, 173, 125, 189, -131])

def stroke313 : Ink :=
  pen "ink-313" "bark" (3720/4, 3956/4)
    (.deltas 2520 [
      0, -227, -1, 0, 0, -209, -196, -262,
      -160, -344, -175, -281, -190, -208, -40, 1,
      29, -237, -20])

def stroke314 : Ink :=
  pen "ink-314" "bark" (3704/4, 3948/4)
    (.deltas 6020 [
      -95, -210, 116, 84, 179, 563, 576, 523,
      235, 195, 169, 40, -2, -1, 1, 1,
      167, 108, 29, -1, 0, -1, 66, 60,
      -2, 87, 91, 91, -4, -113, -126, -171,
      -232, -152, -85, 4, 170, 140, 37, -2,
      -10, -159, -166, -125, -272, -276])

def stroke315 : Ink :=
  pen "ink-315" "bark" (4096/4, 3928/4)
    (.deltas 1653 [
      0, 62, 112, 236, 231, -1, -1, 0,
      1, -88, -206, -130, 38, 169, 19, 201,
      14, 195, -236, -285, -130, -573])

def stroke316 : Ink :=
  pen "ink-316" "bark" (3540/4, 4280/4)
    (.deltas 0 [
      0, 0, 0, 0, 0, 0, -228, -315,
      -424, -375, -278, -213, -38, 1, 57, 172,
      246, 147, 311, 206, 260, 278, 197, -4,
      30, 202, -5, 1, 0, -1, 1, -27,
      -449, -204, 6, 109, 105])

def stroke317 : Ink :=
  pen "ink-317" "bark" (3640/4, 4276/4)
    (.deltas 5040 [
      0, 0, -516, 0, -1, 435, 82, 0,
      0, 0, 0, 0])

def stroke318 : Ink :=
  pen "ink-318" "bark" (3852/4, 3736/4)
    (.deltas 9564 [
      -405, -496, -162, 2, 45, 277, -5, -162,
      -2659])

def stroke319 : Ink :=
  pen "ink-319" "bark" (4016/4, 4016/4)
    (.deltas 7560 [
      516, 0, 382, -251, 143, -33, -81, 199,
      -374, 16, -1, 0, 1, -490, -28, -488,
      -29, 2])

def stroke320 : Ink :=
  pen "ink-320" "bark" (3960/4, 3788/4)
    (.deltas 3036 [
      405, 22, -232, -818, -1526, -968, 87, -6,
      -557, -390, -504, -389])

def stroke321 : Ink :=
  pen "ink-321" "bark" (3624/4, 3876/4)
    (.deltas 4880 [
      -254, -306, 56, 15, -1, 0, 1, -1,
      1, -42, -155, -150, 1, 0, 62, 145,
      169, 198, 197, -4, -16, -212, -197, 4,
      -1, 0, 141, 64, 132, 224, 91, -139,
      -223, -202, -175, -149, -112, 3, -124, -18,
      0, 0, 131, 122, 150, 87, -3, 53,
      156, -6, 1, -1, 1, 1, 225, -8,
      0, 1, -1, 0, -214, -70, -102, 4])

def stroke322 : Ink :=
  pen "ink-322" "bark" (3476/4, 3940/4)
    (.deltas 1176 [
      -25, -314, -121, -107, -163, 1, 15, 188,
      0, -185, -208, -29, -194, -413, -234, -37,
      1, -1, -83, -101, 28, 159, -3, 1,
      181, 22, 179, 223, 45, 183, 45, -1,
      170, 49, -153, 83, -71, -81, 141, 83,
      109, 94, -157, -279, 12, -154, -389, -281,
      -413, -132, -204, -337])

def stroke323 : Ink :=
  pen "ink-323" "bark" (4172/4, 4036/4)
    (.deltas 8503 [
      1, -256, -173, 1, 325, 595, 274, 307,
      83, 442])

def stroke324 : Ink :=
  pen "ink-324" "bark" (3856/4, 3904/4)
    (.deltas 5040 [
      0, 0, 0, 0, 0, 0, 516, 405,
      820, 1024])

def stroke325 : Ink :=
  pen "ink-325" "bark" (3960/4, 3912/4)
    (.deltas 9137 [
      341, 473, 131, -393, -128, -276, 38, 82,
      -341, -439, -688])

def stroke326 : Ink :=
  pen "ink-326" "bark" (4024/4, 3820/4)
    (.deltas 7560 [
      0, 516, 405, 258, 82, -1, 291, 1673])

def stroke327 : Ink :=
  pen "ink-327" "bark" (3672/4, 4216/4)
    (.deltas 5784 [
      -54, -139, -86, -170, 129, 368, 338, 585,
      465, 522, 47, 193, 25, -176, -45, 1,
      -175, -111, -268])

def stroke328 : Ink :=
  pen "ink-328" "bark" (4308/4, 3700/4)
    (.deltas 4430 [
      -119, -187, -130, -139, -76, -6, -117, 1,
      0, -16, -126, 0, 0, 0, 0, 0,
      0, 88, 123, 162, 159, -2, 155, 155,
      36, -1, 110, 95, -2, -84, -217, -241,
      -232, -289, -199, -167, -48, -155, 6, 10,
      12, -239])

def stroke329 : Ink :=
  pen "ink-329" "bark" (4372/4, 3476/4)
    (.deltas 5040 [
      -181, -305, -157, -6, -1, -124, -59, 68,
      117, 38, 166, -3, 17, 205, -3, 11,
      207, -302, -304, -352, -307, -379, -326, 32,
      -30, 3, 25, -129, 6, 0, -55, -172,
      -43, -134, 241, 206, 182, 169, -9, 133,
      113, 91, 101, 323, 203, 564, 475, 376,
      321, 215, 131, 200, 206, 151, 171, 339])

def stroke330 : Ink :=
  pen "ink-330" "bark" (4192/4, 3676/4)
    (.deltas 8427 [
      -86, -95, 1, -144, 1, 26, -124, 64,
      141, 23, 161, 278, 286, 366, 532, 450,
      217, 2, 1, -388, -258, -475, -408, -34,
      2, -81, -67, -15, -133, 154, -4, -72,
      -53, 2, 0, -1, 40, 87, -117, -9,
      32, 94, -3, 125, 21, 0, 140, 210,
      119, -5, -13, -176, 181, 184, 28, 0,
      -1, 153, 226, -86, -77, -22, -60, -162])

def stroke331 : Ink :=
  pen "ink-331" "bark" (4376/4, 3544/4)
    (.deltas 2520 [
      181, 93, -46, 0, -1, 1, 205, 13,
      256, 222, 20, -1, 0, -155, -45, -81,
      -12, 126, 208, 255, 255, 225, 167, 196,
      215, -4, -1, -221, 3, -1, -180, -23,
      1, -114, -123, -133, -190, -202, -16, -269,
      -165, -185, -177, -556, -303, -188, 6, -57,
      -119, 99, 100, -27, -243])

def stroke332 : Ink :=
  pen "ink-332" "bark" (4268/4, 3676/4)
    (.deltas 4880 [
      -254, -306, -99, -126, -173, -175, -91, -133,
      -123, -149, -178, -202, -126, 2, 88, 207,
      131, -4, 16, 173, -5, -147, -182, -207,
      -71, 26, -195, -59])

def stroke333 : Ink :=
  pen "ink-333" "bark" (4304/4, 3632/4)
    (.deltas 8076 [
      0, 1, -1, 0, 312, 116, 103, 216,
      -3, 159, 160, 38, 394, -7, 518, -2,
      518, 403])

def stroke334 : Ink :=
  pen "ink-334" "bark" (4360/4, 3440/4)
    (.deltas 4430 [
      -1, 66, 84, 178, 56, -161, -264, -93,
      -154, -44, -1, 1, 131, 431, 475, 430,
      130, -5, 1, 0, -102, -387, -221, -175,
      7, 46, 244, 416, 618, 462, 421, 320,
      221, 0, 0, 228, -226, -2, -226, -287,
      -139, -582])

def stroke335 : Ink :=
  pen "ink-335" "bark" (4248/4, 3460/4)
    (.deltas 2520 [
      516, 706, 357, -3, -381, -432, -437, -340,
      199, 479, 325, 288, -244, -310, -453, -293,
      25])

def stroke336 : Ink :=
  pen "ink-336" "bark" (4232/4, 3476/4)
    (.deltas 6100 [
      159, 381, 156, 20, 273, 216, 28, -1,
      1, -184, 138, 47, -2, 0, 1, -1,
      168, 61, -1, 0, 0, 0, 0, 168,
      61, -2, 1, 0, -1, 1, -152, -78,
      2, 0, 0])

def stroke337 : Ink :=
  pen "ink-337" "bark" (4084/4, 3360/4)
    (.deltas 2520 [
      516, 0, 382, -251, -132, -303, 91, 455,
      193, -62, -429, -520, -480, 25, 520, 946])

def stroke338 : Ink :=
  pen "ink-338" "bark" (4164/4, 3824/4)
    (.deltas 2520 [
      0, 516, 405, 258, 187, 267, 414, 481,
      -8])

def stroke339 : Ink :=
  pen "ink-339" "bark" (3664/4, 3888/4)
    (.deltas 5040 [
      -516, -405, -258, -82, 1, 292, 332, 468,
      -178, -445])

def stroke340 : Ink :=
  pen "ink-340" "bark" (3444/4, 4024/4)
    (.deltas 6693 [
      -131, -264, 78, 70, 48, 124, -33, -108,
      -70, -342, -430, -331, -429, 130, 36, -1,
      0, 0, 0, 226, -222, -4])

def stroke341 : Ink :=
  pen "ink-341" "bark" (3620/4, 4004/4)
    (.deltas 7044 [
      0, -1, 873, 766, 799, 87, -4, 0])

def stroke342 : Ink :=
  pen "ink-342" "bark" (3744/4, 4100/4)
    (.deltas 0 [
      181, 305, -35, 179, 170, -89, -179, -327,
      -630, -462, -404, -243, 113, 124, 271, 87,
      -5, -89, -181, -437, -370, 79, 173, 63,
      191, 145, 115, 122, -176, -78, 0, -145,
      7, 0, 0, 0, 0, 132, 84, 98,
      79, 18, 32, 107])

def stroke343 : Ink :=
  pen "ink-343" "bark" (2908/4, 4052/4)
    (.deltas 9564 [
      0, -1, 435, -354, -675, -428, 170, 653,
      563])

def stroke344 : Ink :=
  pen "ink-344" "bark" (3072/4, 4196/4)
    (.deltas 0 [
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, -310, -454, -763, -791, -405, -254,
      11, -1, 61, 226, 237, 390, 349, 158,
      460])

def stroke345 : Ink :=
  pen "ink-345" "bark" (3116/4, 4152/4)
    (.deltas 5907 [
      131, 358, 168, 118, 125, 174, 134, -55,
      -184, -154, -160, -93, -224, -161, -105, -142,
      -170, -196, -218, -229, -339, -445, -180, -138,
      3, 1, 147, 116, 19, 94, 179, 117,
      -5, 0, 59, 224, 170, -64, -176, 60,
      243, 298, 322, 444, 472, 382, 230])

def stroke346 : Ink :=
  pen "ink-346" "bark" (3052/4, 4092/4)
    (.deltas 7560 [
      0, 0, -310, -394, -373, -315, -160, -112,
      79, 61, -28, -137, 2, -161, -183, -208,
      -222, -61, 2, 0, -168, -61, 1, 0,
      1, -27, -29, 290])

def stroke347 : Ink :=
  pen "ink-347" "bark" (2792/4, 4080/4)
    (.deltas 9137 [
      -1, 256, 173, 253, 268, -264, -458, -237,
      23, 432, 506, -9, 1])

def stroke348 : Ink :=
  pen "ink-348" "bark" (4172/4, 4084/4)
    (.deltas 9137 [
      -1, 1, -125, -193, 313, 339, 473, 139,
      -3, 0, 0])

def stroke349 : Ink :=
  pen "ink-349" "bark" (3636/4, 4104/4)
    (.deltas 4097 [
      341, 473, 131, -2, -391, -431, -125, 130,
      436, 400, -20])

def stroke350 : Ink :=
  pen "ink-350" "bark" (3552/4, 4084/4)
    (.deltas 2520 [
      516, 707, 785, 489, 23, 0, 0, 0])

def stroke351 : Ink :=
  pen "ink-351" "bark" (2804/4, 4120/4)
    (.deltas 610 [
      -280, -336, 6, -207, -21, 1, -1, 197,
      32, -198, -31, -185, -35, -154, -48, 0,
      101, 13, -42, 135, 123, 332, -12, 0,
      138, 186])

def stroke352 : Ink :=
  pen "ink-352" "bark" (3228/4, 4148/4)
    (.deltas 0 [
      0, 0, 0, -516, -405, -258, -187, -267,
      -414, -481, -30, -502, -792, -700, -500])

def stroke353 : Ink :=
  pen "ink-353" "bark" (3308/4, 4180/4)
    (.deltas 5040 [
      -874, -490, -215, 2, -393, -483, -69, 2,
      0])

def stroke354 : Ink :=
  pen "ink-354" "bark" (3476/4, 4196/4)
    (.deltas 4572 [
      78, 113, 46, 4, -1, 1, -1, 0,
      1, -1, 0, 188, 40, 0, 0, 218,
      453, 581, 367, 35, -102, -480, -375, -384,
      -325])

def stroke355 : Ink :=
  pen "ink-355" "bark" (2452/4, 4264/4)
    (.deltas 7560 [
      0, 227, 218, 284, 377, 388, 344, 274,
      217, 193, -36, -197, -25, -213, -184, -295,
      -503, -379, -549, -496, -542, -418, -73, 114,
      -139, -171, -194, 163, -123])

def stroke356 : Ink :=
  pen "ink-356" "bark" (2448/4, 4248/4)
    (.deltas 5040 [
      0, -516, 0, -1, 435, -354, -81, 0,
      355])

def stroke357 : Ink :=
  pen "ink-357" "bark" (2916/4, 4236/4)
    (.deltas 0 [
      -516, 0, -1, 435, -595, -599, 83, 257,
      -7, -526, -112, 5, 128, 531, 419, 491,
      7, 0, 0])

def stroke358 : Ink :=
  pen "ink-358" "bark" (2984/4, 4240/4)
    (.deltas 0 [
      0, -874, -490, -146, 579, -13, 1, -327,
      -453])

def stroke359 : Ink :=
  pen "ink-359" "bark" (2228/4, 4348/4)
    (.deltas 6910 [
      -627, -311, -335, -531, -67, -198, -218, -30,
      0, 1, 153, 67, 153, 75, -2, -155,
      -75, 2, 1, -1, -138, -83, 123, 102,
      -120, -106, -28, 70, -31])

def stroke360 : Ink :=
  pen "ink-360" "bark" (2216/4, 4332/4)
    (.deltas 8427 [
      131, 358, 168, 225, 123, -2, 1, -1,
      -25, -160, 2, -138, -98, -119, -160, -172,
      -58, 2, -1, 145, 317, 223, 109, 172,
      143, -179, 207, -216, 7, 172, -133, -173,
      -114, -139, -141, -213, -236, -64, 9, 117,
      317, -12, 328, 285, 184, 209, 224, 229,
      393, 287, 170, 182, 437])

def stroke361 : Ink :=
  pen "ink-361" "bark" (2272/4, 4300/4)
    (.deltas 0 [
      0, 0, 0, -516, 0, -1, 435, 82,
      720, 1364])

def stroke362 : Ink :=
  pen "ink-362" "bark" (3204/4, 4308/4)
    (.deltas 5040 [
      0, 0, 516, -488, -28, -490, 437, -412,
      -416, -269, -41, 255, -8, 1])

def stroke363 : Ink :=
  pen "ink-363" "bark" (3288/4, 4236/4)
    (.deltas 516 [
      0, 382, 265, 660, 186, -6, 1, 565,
      505, -41, -201, -341, 32, -3, 0, 0,
      0])

def stroke364 : Ink :=
  pen "ink-364" "bark" (3188/4, 4300/4)
    (.deltas 8076 [
      490, 478, 94, 343, 251, 125, -5, 0,
      88, 58, -234, -136, 6, -1, 46, 182,
      -9, 40, 197, -10, 2, -42, -232, -182,
      9, -9, -204, -84, -148, -93])

def stroke365 : Ink :=
  pen "ink-365" "bark" (2520/4, 4248/4)
    (.deltas 0 [
      516, 0, 1, -435, -82, 0, 436, 81,
      0, -355])

def stroke366 : Ink :=
  pen "ink-366" "bark" (3876/4, 4312/4)
    (.deltas 7560 [
      874, 490, 146, -579, -383, -484, -520, 366,
      524])

def stroke367 : Ink :=
  pen "ink-367" "bark" (3880/4, 4284/4)
    (.deltas 5040 [
      0, -516, -405, -496, -398, -710, -898, -792,
      -597])

def stroke368 : Ink :=
  pen "ink-368" "bark" (2352/4, 4360/4)
    (.deltas 9470 [
      135, 197, 45, 201, 32, 0, -196, -31,
      -1, 0, -179, -39, -151, -53, -103, -196,
      -211, -113, -134, -116, -2, 0, 1, 5,
      138, 197, 362, 287, 315, 454, 455, 409,
      141, -133, 9, 300, -10, 136, -68, 41,
      422])

def stroke369 : Ink :=
  pen "ink-369" "bark" (2412/4, 4300/4)
    (.deltas 9137 [
      341, 473, 131, -2, 0, 0, 391, 657,
      1219, 1055, 351])

def stroke370 : Ink :=
  pen "ink-370" "bark" (2684/4, 4316/4)
    (.deltas 0 [
      -516, 0, -1, 1, 0, -312, -285, -590,
      -597, -230])

def stroke371 : Ink :=
  pen "ink-371" "bark" (3060/4, 4296/4)
    (.deltas 2520 [
      516, 0, 1, -1, 335, 464, 435, 262,
      -9, 1])

def stroke372 : Ink :=
  pen "ink-372" "bark" (2896/4, 4372/4)
    (.deltas 8427 [
      131, 358, 62, 47, 61, -1, -1, 134,
      29, 0, 66, 173, 199, 220, 128, -184,
      -40, -179, 4, -1, 1, -1, 1, -198,
      112, -149, -306])

def stroke373 : Ink :=
  pen "ink-373" "bark" (1596/4, 4508/4)
    (.deltas 3130 [
      -135, -197, -243, -424, -227, -170, -144, -66,
      1, 0, 148, 153, 181, 24, -96, -539,
      -597, -268, -267, -234, -31, 1, -197, -219,
      -197, -171, 53, -2, -105, 6, -1, 0,
      0, 0, -92, -73, 3, 0, 0, 0,
      0, 0, 0, 160, 2, -109, 15, 98,
      -4, 0, 1, -138, -26, -43, -149, -250,
      -156, -98, 5, 91, 130, 343, 179, 104,
      8, 113, -24, -155, -118, -104, 40, -3])

def stroke374 : Ink :=
  pen "ink-374" "bark" (1892/4, 4376/4)
    (.deltas 9612 [
      239, 231, -2, 216, 11, -210, -228, -17,
      -199, -196, -169, -143, 2, 102, -15, -152,
      144, 153, 52, 109, -5, -107, 67, 85,
      -153, 16, 106, -20, 86])

def stroke375 : Ink :=
  pen "ink-375" "bark" (2004/4, 4544/4)
    (.deltas 5650 [
      62, 315, 54, -174, 0, 150, 66, -122,
      99, 355, 647, 517, 511, 267, 321, 256,
      280, -7, 279, 111, 284, 456, 156, 109,
      180, 37, -115, 48, -259])

def stroke376 : Ink :=
  pen "ink-376" "bark" (1988/4, 4544/4)
    (.deltas 3463 [
      -341, -86, 518, 807, 546, 140, -7, 0,
      0, 378, 148, 256, 304, 541, 636])

def stroke377 : Ink :=
  pen "ink-377" "bark" (1436/4, 4636/4)
    (.deltas 2680 [
      -90, -296, -218, -472, -155, -189, -144, -106,
      -15, 49, 158, 228, 95, 156, 320, 418,
      451, 99, -2, 133, 72, -100, -205, -221,
      -130, -110, -353, -521, -680, -466, -328, -62,
      -167, -223, -199, -60, -91, -30, 133, 24,
      238, 408, -32, 32, 188, -234, 18, -26,
      -218, 16, 0, -1, 0, 1, -9, -226,
      -80, -217, -21, -176, -7, -163, 196, 101,
      156, -118, 69, -19, -99, -25, -140, 178,
      -147, 78, 68, 49, 181, 198, 156, -220,
      7, -209, 18, -2, 0, 1, 135, 210,
      223, 88, -7, 0, 0, 0, 0, 0,
      -141, -227, -253, -257, -171, -72, -40, -109,
      11, -1, 89, 37, 1, 152, -15, 102,
      243, 413, 481, 534, 274, 72, -10, -16,
      -188, -198, -73, -217, -213, 261, -25, 2,
      1, -407, -287, -303, -446, -133, 16, -128,
      -22, 4, -2, 2, 150, 150, 17, -1,
      -1, 1, -103, -339, -190, -267, -195, -208,
      110, 280, 345, 235, 453, 105, 77, -11,
      -201, -130, 20, -36, 134])

def stroke378 : Ink :=
  pen "ink-378" "bark" (1856/4, 4500/4)
    (.deltas 6384 [
      25, 314, 179, 323, 467, 590, 531, 266,
      208, 233, 201, 58, -248, -329, -216, -183,
      -388, -323, -47, 205, 328, 69, 345, 155,
      104, -147, -96, -194, -217, -205, -251, -193,
      -267, -424, -187, -198, -515, -675, -760, -746,
      -441, -111, 11, 124, 146, 225, 86, 60,
      76, -141, 200, -23, 3, -1, 1, -1,
      1, -1, 0, 147, 309, 36, 178, 132,
      186])

def stroke379 : Ink :=
  pen "ink-379" "bark" (1940/4, 4604/4)
    (.deltas 3463 [
      145, 172, 0, -62, -137, -174, -240, -265,
      -219, -306, -419, -308, -706, -806, -419, -292,
      -170, -148, -131, -254, 17, -184, -161, -141,
      -174, -154, 132, 213, 184, 215, 254, 224])

def stroke380 : Ink :=
  pen "ink-380" "bark" (1960/4, 4636/4)
    (.deltas 9763 [
      1, 41, -162, -9, 0, -1, 1, -152,
      -52, 116, 88, 0, 98, 24, -123, -73,
      -181, -168, -250, -464, -193, -324, -600])

def stroke381 : Ink :=
  pen "ink-381" "bark" (1800/4, 4652/4)
    (.deltas 3463 [
      1, -1, 0, -81, -348, 38, 395, 561,
      365, 465, 189, 328, 190, 222, 65, -315,
      -93, -319, 537, 347])

def stroke382 : Ink :=
  pen "ink-382" "bark" (1476/4, 4692/4)
    (.deltas 9612 [
      -202, -251, 50, 38, 0, 0, 8, 177,
      -2, 177, 27, -161, -43, 125, 79, 0,
      -101, -178, -109, -15, -148, -123, -86, -55,
      1, -90, -34, -12, -131, 2, 76, 121,
      160, 291, 284, 466, 469, 109, 43, 96,
      157])

def stroke383 : Ink :=
  pen "ink-383" "bark" (1556/4, 4660/4)
    (.deltas 8820 [
      0, 0, 141, 245, 170, 180, 204, 223,
      227, 99, -1, 0, -1, 1, -1, -112,
      -231, -221, -112, 3, -76, -130, 3, -1,
      -2, -184, -139, -21, 1, 0, 0, 156,
      155, 181, 362, 302, 355, 139, -107, -106,
      5, -167, -381, -213, -140, 8, -1, 1,
      33, 229, 228, 224, 246, 638, 203, 637])

def stroke384 : Ink :=
  pen "ink-384" "bark" (1284/4, 4864/4)
    (.deltas 9100 [
      -26, -87, -27, -17, 0, -72, -51, 0,
      0, 0, 0, 115, 8, -37, -86, 0,
      -128, -148, -187, -284, -16, 210, 160, 488,
      352, 112, -13, -84, 131, -169, 3, -133,
      66, 68, -31, -125, -149, -164, -301, -191,
      -79, 1, 180, 95, 271, 181, 110, 40,
      -1, 0, -118, -128, -20, 64, 85, 30,
      144, 20, 204, 1, -160])

def stroke385 : Ink :=
  pen "ink-385" "bark" (1900/4, 4524/4)
    (.deltas 9564 [
      0, -1, 1, 0, -312, -116, 0, 54,
      414, 482, 30, 495, 419, -6, -267])

def stroke386 : Ink :=
  pen "ink-386" "bark" (1328/4, 4768/4)
    (.deltas 2520 [
      516, 0, 1, -435, -802, -1364, -460, 26])

def stroke387 : Ink :=
  pen "ink-387" "bark" (1636/4, 4580/4)
    (.deltas 3463 [
      1, -1, 125, 193, 311, 5, -1, -237,
      -480])

def stroke388 : Ink :=
  pen "ink-388" "bark" (1792/4, 4660/4)
    (.deltas 4097 [
      341, 473, 131, -393, -431, -284, -199, -1133])

def stroke389 : Ink :=
  pen "ink-389" "bark" (1580/4, 4712/4)
    (.deltas 7560 [
      0, 0, 0, 0, 516, 707, 785, -4,
      -384])

def stroke390 : Ink :=
  pen "ink-390" "bark" (1816/4, 4644/4)
    (.deltas 8503 [
      -341, -86, 297, 289, 160, -2, -212, -107,
      2, 18, 306, 200, 305, 240, -154, -336,
      -274, 249, 84, -5])

def stroke391 : Ink :=
  pen "ink-391" "bark" (1784/4, 4624/4)
    (.deltas 9137 [
      -1, 1, -249, -392, 7, 1, 254, 63,
      -1, 311, 5, 244, 190, -7, -172, -328,
      -253, 11, -1, 0, 0])

def stroke392 : Ink :=
  pen "ink-392" "bark" (1380/4, 4728/4)
    (.deltas 8076 [
      0, 382, 45, 1, -1, 0, 1, 561,
      73, -2, 1, 0, -1, -279, -336, 216,
      338, 318, -57, -207])

def stroke393 : Ink :=
  pen "ink-393" "bark" (1524/4, 4736/4)
    (.deltas 2520 [
      516, 405, 496, 398, 452, 262, -9, 377,
      799, 361])

def stroke394 : Ink :=
  pen "ink-394" "bark" (1712/4, 4564/4)
    (.deltas 9763 [
      -159, -62, -94, -18, -128, 45, 84, 75,
      62, -139, 1, 13, 189, -204, -171, -139,
      58, 72, -73, -233, -124, -134, -151, -188,
      -121, -14, 192, 104, 186, 318, 295, 226,
      201, 33, -68, 96, -266])

def stroke395 : Ink :=
  pen "ink-395" "bark" (1832/4, 4496/4)
    (.deltas 2520 [
      516, 0, 382, 45, 156, 186, 294, -2,
      289, 140, 293, 228])

def stroke396 : Ink :=
  pen "ink-396" "bark" (1808/4, 4532/4)
    (.deltas 1577 [
      341, 473, -433, -1444, -672, -377, 20, 48,
      492, -75, -493, 29, -445, 368, 79, 364,
      158])

def stroke397 : Ink :=
  pen "ink-397" "bark" (1784/4, 4540/4)
    (.deltas 2520 [
      181, 305, -35, 179, 260, 189, 133, 116,
      136, 149, 104, 156, -3, 1, -1, 0,
      1, 129, 74, -113, 3, 111, -80, -182,
      -169, -248, -140, -331])

def stroke398 : Ink :=
  pen "ink-398" "bark" (1176/4, 4860/4)
    (.deltas 8998 [
      -1, 36, 129, 99, 169, 201, -190, 164,
      29, 0, -1, 1, -1, 136, 84, 0,
      -130, -90, 0, -95, -179, -113, 1, 0,
      1, -128, -113, -33, 113, -2, 0, 88,
      76, -2, 16, 170, -93, 95, -100])

def stroke399 : Ink :=
  pen "ink-399" "bark" (2820/4, 4368/4)
    (.deltas 7560 [
      0, 0, 0, -516, -405, -496, -398, -452,
      -262, 9, 0])

def stroke400 : Ink :=
  pen "ink-400" "bark" (2516/4, 4388/4)
    (.deltas 7720 [
      330, 578, 357, 306, 233, 241, 91, -4,
      -122, -100, 4, -1, 1, -1, -62, -167,
      -159, -240, -119, -845])

def stroke401 : Ink :=
  pen "ink-401" "bark" (2512/4, 4380/4)
    (.deltas 5040 [
      -181, -93, 46, 0, 1, -1, 1, 210,
      17, -211, -17, -198, -21, -168, -35, 1,
      -1, 1, 162, 350, 308, 353, 153, 168,
      314, 104])

def stroke402 : Ink :=
  pen "ink-402" "bark" (3256/4, 4352/4)
    (.deltas 0 [
      0, -227, -1, 0, 0, 1, -1, 1,
      210, 17, 0, 0, 212, 217, 18, -1,
      1, -1, -157, -224, -372, -307])

def stroke403 : Ink :=
  pen "ink-403" "bark" (2212/4, 4376/4)
    (.deltas 2520 [
      0, -1000, -1198, -341, 20, -1, 0, -278,
      -463])

def stroke404 : Ink :=
  pen "ink-404" "bark" (2740/4, 4524/4)
    (.deltas 9470 [
      135, 12, -165, 130, -92, -60, 0, -80,
      -136, -160, -416, -377, -392, -311, -226, 0,
      224, 4, 0, 0, 0, 224, 3, 1,
      0, 205, 14, 174, 29, 199, 304, 225,
      98, 592])

def stroke405 : Ink :=
  pen "ink-405" "bark" (2780/4, 4476/4)
    (.deltas 4880 [
      -88, -26, 45, 2, -1, 262, 711, 567,
      572, 102, -268, -836, -818, -446, -254, -247,
      -155, -240, -64, -254, -38, -257, 26, 312,
      156, 127, 304, 92, 354, 220])

def stroke406 : Ink :=
  pen "ink-406" "bark" (2748/4, 4404/4)
    (.deltas 5040 [
      0, 516, 0, -460, -906, -319, -93, 2,
      0, 145, 177, -5, -1])

def stroke407 : Ink :=
  pen "ink-407" "bark" (1980/4, 4432/4)
    (.deltas 4097 [
      341, 473, -260, -130, -276, 38, 82, -282,
      14, 0, 0, -1])

def stroke408 : Ink :=
  pen "ink-408" "bark" (4076/4, 4436/4)
    (.deltas 0 [
      181, 93, -46, 212, 195, 261, 187, 133,
      262, 173, 37, -1, -32, -132, -115, -254,
      -250, -182, -74, -82, -205, -137, 82, 144,
      -3, -1, 0, 31, 178, -6, 1, 166,
      229, 164, 250, 122, -4, 0, -71, -281,
      -380, -175, -151, 45, -12, -17, 189, 115,
      -16, -183, 10, -188, -17, 2, -175, 125,
      53, -4, 0, 1, -258, -335, -213, -94,
      7, 0, -82, -69, 163, -14, 41, 231,
      228, 255, 372, -32, 365, 194, 58, 45,
      142, 173, 283, 521, 303, -184, 221, -23,
      -37, -246, -223, -182, 2, -207, -178, -134,
      -16, -57, -93, 10, 115, 119, 229, 328,
      208, 230, 162, 36, -94])

def stroke409 : Ink :=
  pen "ink-409" "bark" (4284/4, 4620/4)
    (.deltas 7092 [
      -286, -467, -39, -145, -105, -15, 0, 0,
      0, 137, -86, -52, 22, 100, -1, 138,
      145, 7, 1, 18, -106, -337])

def stroke410 : Ink :=
  pen "ink-410" "bark" (4300/4, 4552/4)
    (.deltas 1260 [
      -186, -131, 0, 1, -1, 0, -247, -182,
      2, 0, 0, -159, -366, 10])

def stroke411 : Ink :=
  pen "ink-411" "bark" (4196/4, 4516/4)
    (.deltas 5040 [
      0, 0, 0, 0, 0, 0, 228, -1,
      1, 0, 209, 10, 178, -137, 112, 245,
      302, 362, 633, 368, 151, -35])

def stroke412 : Ink :=
  pen "ink-412" "bark" (4280/4, 4552/4)
    (.deltas 2520 [
      516, 405, 496, 398, 452, 1, -617, -815,
      -599, 98, 1278])

def stroke413 : Ink :=
  pen "ink-413" "bark" (2544/4, 4548/4)
    (.deltas 9612 [
      78, 113, -153, -194, 134, -108, -52, -104,
      -147, -117, -108, -144, -137, -162, -279, -22,
      -153, -51, 1, -1, 1, -1, -110, -110,
      2, 0, -107, -229, -139, -49, -275])

def stroke414 : Ink :=
  pen "ink-414" "bark" (2516/4, 4472/4)
    (.deltas 5040 [
      0, -516, 488, 28, 490, -437, -519, -51,
      1])

def stroke415 : Ink :=
  pen "ink-415" "bark" (2564/4, 4472/4)
    (.deltas 4572 [
      -286, -324, -33, -116, -182, -118, 2, 0,
      125, 17, 0, 0, 114, 199, 77, -2,
      0, 0, 130, 152, 65, -46, 17, 407])

def stroke416 : Ink :=
  pen "ink-416" "bark" (2528/4, 4512/4)
    (.deltas 9137 [
      341, 473, 131, -2, 0, -564, -738, -284,
      570, 366, 464, -130, -465])

def stroke417 : Ink :=
  pen "ink-417" "bark" (1540/4, 4544/4)
    (.deltas 2520 [
      -181, -93, -168, -5, 198, 223, 270, 523,
      389, 460, 263, 198, 215, 226, 227, 3,
      -221, -7, 0, 0, -433, -203, -168, -29,
      0, 0, 0, -7, -110, -157, -229, -332,
      -606, -254])

def stroke418 : Ink :=
  pen "ink-418" "bark" (1552/4, 4572/4)
    (.deltas 9137 [
      341, 86, -518, -807, -546, -140, 7, 0,
      0, 0, 0, 0, 0])

def stroke419 : Ink :=
  pen "ink-419" "bark" (2172/4, 4528/4)
    (.deltas 4097 [
      341, 86, 0, 0, 302, 218, -4, -442,
      -767, -350, 443, 407, 207, -190, -334, -253,
      -242, -322])

def stroke420 : Ink :=
  pen "ink-420" "bark" (4324/4, 4660/4)
    (.deltas 7560 [
      0, 0, 0, 516, 706, 357, -258, -708,
      -523, -93, 431, -310, -124, -739, -213, -103,
      -215, -301, -338])

def stroke421 : Ink :=
  pen "ink-421" "bark" (4104/4, 4600/4)
    (.deltas 943 [
      1, -1, 125, 193, -1, -180, -138, 53,
      338, 255, 422, -6])

def stroke422 : Ink :=
  pen "ink-422" "bark" (1476/4, 4632/4)
    (.deltas 2520 [
      -516, -1346, -788, -324, 397, -524, -382, -276,
      -22, 1, 0, 216, 107, -7])

def stroke423 : Ink :=
  pen "ink-423" "bark" (4324/4, 4700/4)
    (.deltas 7382 [
      -603, -632, -493, -426, -132, 313, 263, 222,
      94, -5, 0, -117, -186, 11, -2, 10,
      299, 533, 367, 486, 214, 200, -34, -267,
      -551, -484, -526, -320, -354, -371, -159, -281])

def stroke424 : Ink :=
  pen "ink-424" "bark" (4268/4, 4644/4)
    (.deltas 516 [
      0, 382, 265, 336, 314, 195, 225, 297])

def stroke425 : Ink :=
  pen "ink-425" "bark" (4188/4, 4616/4)
    (.deltas 0 [
      516, 0, 1, -435, -82, 0, 0, 0,
      0, 436, 421])

def stroke426 : Ink :=
  pen "ink-426" "bark" (1248/4, 4804/4)
    (.deltas 4723 [
      1, 41, 45, 3, 210, 503, 457, 471,
      578, 618, 504, 306, 273, 195, 110, 49,
      -2, 0, -243, -244, -296, -215, -202, -342,
      -493, -447, -255, -396, -712, -242, -203, 2,
      -223, 21, -222, 19, -1, -147, -143, 1,
      80, -150, 14, -1, -80, -68, 7, -1,
      -75, -53, 6, 97, 93, 114, 134, -13,
      1, 0, 1, -1, 0, 0, 0, 0,
      166, 19, -2, -111, -80, 9, -1, 1,
      -1, 0, 0, 0, 0, 0, 8, 193,
      -19, 2, -1, -71, -296, -392, -264, -409,
      -309])

def stroke427 : Ink :=
  pen "ink-427" "bark" (1032/4, 4844/4)
    (.deltas 5040 [
      -181, -305, 35, -179, -170, -33, 1, 64,
      175, 148, 40, 220, 188, -44, -227, -207,
      -185, -176, -143, -112, -46, 0, 0, 102,
      120, 145, 226, 379, 169, 50, 179, -55,
      -183, -110, -399])

def stroke428 : Ink :=
  pen "ink-428" "bark" (1296/4, 4716/4)
    (.deltas 9564 [
      -334, -36, -58, -6, -166, 161, 111, -71,
      -152, -48, -70, -37, 87, -127, 2, 0,
      0, 0, 0, 0, -110, -14, 1, 0,
      232, 28, 25, 142, 91])

def stroke429 : Ink :=
  pen "ink-429" "bark" (1244/4, 4732/4)
    (.deltas 8620 [
      75, 25, -57, 89, 145, 69, -43, -115,
      -135, 143, 4, 0, 48, 134, 172, 164,
      -35, -37, -343])

def stroke430 : Ink :=
  pen "ink-430" "bark" (4188/4, 4656/4)
    (.deltas 943 [
      254, 63, 290, -427, -405, -450, -34, 478])

def stroke431 : Ink :=
  pen "ink-431" "bark" (4196/4, 4776/4)
    (.deltas 7560 [
      0, 516, 405, 496, 398, 452, 262, 252,
      269, -15])

def stroke432 : Ink :=
  pen "ink-432" "bark" (4208/4, 4700/4)
    (.deltas 2520 [
      0, -874, -490, -180, 288, -4, -90, -266,
      -409, -506, 11, 14, 513, -11, 0, -456])

def stroke433 : Ink :=
  pen "ink-433" "bark" (1852/4, 4732/4)
    (.deltas 4524 [
      -334, -234, -180, -317, -104, -2, -1, -95,
      -178, -114, 74, 133, -3, 17, 170, 266,
      134, 101, 47, -1, 0, 0, 0, -5,
      -246, -97, -120, -145, -172, -200, -167, 116,
      324, 332, 205, 153, 113, 7, -101, 3,
      0, 0, 0, 1, -1, 60, 86, -5,
      -117, -128, -24, -232])

def stroke434 : Ink :=
  pen "ink-434" "bark" (1888/4, 4716/4)
    (.deltas 3387 [
      -86, -224, 47, 46, 89, 94, 0, 5,
      158, 213, 137, 142, 179, 111, 48, 135,
      114, -27, -88, 48])

def stroke435 : Ink :=
  pen "ink-435" "bark" (1648/4, 4756/4)
    (.deltas 943 [
      -758, -969, -167, 8, -1, 1, -331, -177,
      -133, 8, -1, 325, 178, 300, 440, 361,
      -196, -378, 34, 73])

def stroke436 : Ink :=
  pen "ink-436" "bark" (1736/4, 4740/4)
    (.deltas 2520 [
      -1000, -926, 121, 239, -34, -423, -1053, 41,
      -1, 447, 72, -3, -450, -682, -418, -319,
      -145])

def stroke437 : Ink :=
  pen "ink-437" "bark" (1652/4, 4764/4)
    (.deltas 3130 [
      1, -66, -257, -238, -50, 0, -207, -641,
      -480, -400, -678, -337, -213, -195, -169, -142,
      -115, -95, -112, -238, -134, -53, -65, -176,
      -200, -162, 57, -67])

def stroke438 : Ink :=
  pen "ink-438" "bark" (1748/4, 4760/4)
    (.deltas 3036 [
      405, 496, 398, 452, 1, -473, -231, 27,
      437, 507, -15, 0, -533, -397, -256, -78,
      4, 0])

def stroke439 : Ink :=
  pen "ink-439" "bark" (1396/4, 4804/4)
    (.deltas 0 [
      -181, -93, -168, -5, -182, -169, -35, 0,
      0, 37, 148, -2, 1, -1, 0, 156,
      48, 150, 69, 151, 229, 76, -1, -1,
      -285, -174, 4, -131, -90, 2, -33, 79,
      87])

def stroke440 : Ink :=
  pen "ink-440" "bark" (1552/4, 4848/4)
    (.deltas 7560 [
      516, 0, 382, 45, 156, 139, -298, -373,
      -51, 0, 308, -100, -214, -206, -317, 14])

def stroke441 : Ink :=
  pen "ink-441" "bark" (1316/4, 4932/4)
    (.deltas 4723 [
      173, 365, 220, 193, 16, -153, -51, 1,
      -138, -366, -174, 4, -1, 0, 1, 128,
      354, 305, 92, -2, -1, 1, -16, -201,
      -218, -228, -225, -215, 6, 1, -1, 1,
      -1, 1, 0, -1, -136, -69, 2, 1,
      40, 179, 226])

def stroke442 : Ink :=
  pen "ink-442" "bark" (1164/4, 4960/4)
    (.deltas 0 [
      -516, -405, -258, 23, 270, 413, 426, -1054,
      -1181, -257, 21, -3, 327, 454])

def stroke443 : Ink :=
  pen "ink-443" "bark" (1312/4, 4912/4)
    (.deltas 8503 [
      1, 188, 337, 303, 63, -265, 7, -324,
      8, 52, 271, -7, 0, -183, -139, 6,
      238, 81, 141, 295, 105])

def stroke444 : Ink :=
  pen "ink-444" "bark" (1264/4, 4892/4)
    (.deltas 0 [
      0, -227, -218, -1, -1, 1, -1, -160,
      -109, -27, -158, -172, -135, -105, -71, 1,
      98, 72, 85, 134, 135, 27, -1, 0,
      0, 0, 0, 0, -85, 31, 386])

def stroke445 : Ink :=
  pen "ink-445" "bark" (1392/4, 4972/4)
    (.deltas 8028 [
      202, 346, 203, 152, 111, 44, -1, 0,
      0, -104, -38, 0, 0, 1, -1, 0,
      0, -102, -21, 0, 0, 0, 0, 0,
      -80, -3, 84, -245, -152])

def stroke446 : Ink :=
  pen "ink-446" "bark" (1048/4, 4940/4)
    (.deltas 8820 [
      186, 131, 77, 354, -5, 1, 0, -417,
      320, -210, -124, -95, -224, 297, 330])

def stroke447 : Ink :=
  pen "ink-447" "bark" (856/4, 4940/4)
    (.deltas 0 [
      0, 0, -516, 0, -382, 251, 132, 303,
      217, -5, 0, -308, -449])

def stroke448 : Ink :=
  pen "ink-448" "bark" (1148/4, 5156/4)
    (.deltas 9564 [
      -334, -232, -33, -132, -198, -156, -88, -27,
      -171, -190, 4, -221, 220, 194, 264, 304,
      316, 213, 40, -1, 212, 16, 0, 0,
      114, 180, -89, -140, -55, -186, -153, -156,
      -218, -134, -54, -45, -76, 3, 114, 6,
      103, 43, -40, -136, -172, -224, -279, -216,
      -178, 243, 208, 191, 177, 238, 257, 252,
      195, 98, 51, 156, -65, -333, -319, -210,
      -226, -12, -106, -172, 11, 177, 6, 0,
      -88, -181, -56, 176, 24, -104, 7])

def stroke449 : Ink :=
  pen "ink-449" "bark" (1168/4, 5144/4)
    (.deltas 8820 [
      0, 54, 264, 414, 12, -1, -345, -276,
      -337, -103, 167, 483, -16, 378, -303, -276,
      -337, -304, -230])

def stroke450 : Ink :=
  pen "ink-450" "bark" (1296/4, 5052/4)
    (.deltas 6300 [
      186, 492, 1108, 972, 87, -22, -335, 35,
      -3, 0, 0, -133, -288, -429, -457, 52])

def stroke451 : Ink :=
  pen "ink-451" "bark" (1532/4, 5128/4)
    (.deltas 3500 [
      -95, -322, -88, -148, -100, 116, 104, 0,
      82, 180, 153, 135, -156, -154, -38, 114,
      71, -1, 16, 118, 150, -3, 1, -1,
      1, -95, -136, -52, 1, 0, -1, -168,
      -184, -208, -224, -50, 182, 219, 48, 141,
      435, 440, 366, 538, 688, 644, 434, 110,
      429])

def stroke452 : Ink :=
  pen "ink-452" "bark" (1652/4, 5120/4)
    (.deltas 8304 [
      -54, 5, 184, 154, 311, 373, 257, 310,
      226, 10, 0, 0, -218, -290, -254, -191,
      -165, -133, -201, -155, -82, -31, -173, -181,
      72, 55, 175, -4, -1, 85, 75, -45,
      116, 215, 310, 119, 50, -117, -207, -387,
      -337, -336, -379, -140, 82, 249, 297, 261,
      415, 295, 103, -2, -295, -285, -209, -274,
      -356, -574, -238, -92, -170, -175, -135, -7])

def stroke453 : Ink :=
  pen "ink-453" "bark" (1748/4, 5300/4)
    (.deltas 2988 [
      72, 169, 105, 121, 166, 160, -1, 143,
      106, 16, 0, 0, 0, -135, -7, 0,
      1, 140, 126, 151, 70, 89, 203, 45,
      -137, 3, -1, 103, 405, 234, 408, 630,
      664, 738, 552, 370, 115, 98, 90, 70,
      -135, 9, 74, 72, 2, 166, -12, -86,
      33, 21])

def stroke454 : Ink :=
  pen "ink-454" "bark" (1588/4, 5272/4)
    (.deltas 5218 [
      603, 495, 299, 759, 746, 517, 564, 143,
      -189, -392, -374, -92, -69, -20, 186, 220,
      134, 108, 94, -7, 0, 0, 0, -254,
      8, 0, 0, 0, -106, -39, -37, -132,
      10, -89, -203, -244])

def stroke455 : Ink :=
  pen "ink-455" "bark" (1500/4, 5276/4)
    (.deltas 8427 [
      72, 157, 26, 14, 123, 1, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 104, 19, 1, -1, 20, 27,
      8])

def stroke456 : Ink :=
  pen "ink-456" "bark" (1740/4, 5024/4)
    (.deltas 7560 [
      -516, 0, -1, 873, 164, 317, 283, 599,
      595, 222])

def stroke457 : Ink :=
  pen "ink-457" "bark" (1732/4, 5052/4)
    (.deltas 0 [
      0, 0, 0, -516, -707, -785, -489, -23,
      0, 0])

def stroke458 : Ink :=
  pen "ink-458" "bark" (1548/4, 5228/4)
    (.deltas 3780 [
      -437, -880, -1040, -540, 68, -9, 312, -156,
      -297])

def stroke459 : Ink :=
  pen "ink-459" "bark" (1644/4, 5316/4)
    (.deltas 5907 [
      0, 38, 119, 194, 230, 171, 216, 272,
      265, 150, -2, 0, 91, 342, 696, 880,
      446, 477, 296, 350, 233, 239, 411, 505,
      404, 287, 222, 306, 425, 173])

def stroke460 : Ink :=
  pen "ink-460" "bark" (1528/4, 5240/4)
    (.deltas 8503 [
      -758, -969, -366, -177, -265, 16, 0, 192,
      132, -8])

def stroke461 : Ink :=
  pen "ink-461" "bark" (1624/4, 5308/4)
    (.deltas 2520 [
      0, 0, 0, 0, 516, 0, 1, -435,
      -802, -1364, -460, 26])

def stroke462 : Ink :=
  pen "ink-462" "bark" (1732/4, 4956/4)
    (.deltas 4060 [
      29, 137, 28, 11, 126, -1, -4, -108,
      -193, -160, 1, -243, -251, -184, -177, -302,
      -483, -603, -487, -222, -240, -214, -204, -94,
      -120, -108, -121, -127, -47, -17])

def stroke463 : Ink :=
  pen "ink-463" "bark" (1728/4, 5072/4)
    (.deltas 943 [
      1, -256, -456, -938, -1098, -535, -202, 23,
      -2])

def stroke464 : Ink :=
  pen "ink-464" "bark" (1616/4, 5348/4)
    (.deltas 3780 [
      0, 54, 264, -2, 1, -360, -439, -593,
      -869, -297, -299])

def stroke465 : Ink :=
  pen "ink-465" "bark" (1656/4, 5284/4)
    (.deltas 0 [
      -181, -305, 35, 5, -1, 1, -1, 164,
      223, 60, -195, -290, -252, -209, -308, -147,
      -246, -41, -99, -85, 2, 81, 217, 65,
      283, 112, -2, -1, -127, -173, -165, -340])

def stroke466 : Ink :=
  pen "ink-466" "bark" (1672/4, 5280/4)
    (.deltas 7560 [
      0, 0, 0, 310, 394, 279, 210, 67,
      88, -83, -196, -75, 1, 0, 0, 64,
      61, -127, 2, -111, -149, -87, 1, 1,
      0, 14, 172, 151, 197, 77, -41, -136,
      -122, 152, -406, -505, -252, -184, 6, -68,
      -366, 11, 427, -4, -1, 0, 1, 217,
      229, -207, 203, 51, 146, 206])

def stroke467 : Ink :=
  pen "ink-467" "bark" (1668/4, 5252/4)
    (.deltas 6177 [
      456, 639, 248, 465, 300, 112, 3, 161,
      -143, -26, -97, -179, -202, -132, -81, -148,
      94, 148, -8, 78, 211, 181, 152, 154,
      -149, -23, 92, 76, -4, 0, 105, 126,
      274, 293, 82, 16, 171])

def stroke468 : Ink :=
  pen "ink-468" "bark" (1676/4, 5004/4)
    (.deltas 3130 [
      1, -66, 76, -113, -62, 127, 77, -91,
      -114, -78, -141, 2, -77, -153, 2, 0,
      0, 77, 152, -73, -159, -85])

def stroke469 : Ink :=
  pen "ink-469" "bark" (1636/4, 5004/4)
    (.deltas 5040 [
      0, 0, 0, 0, 310, 454, 569, 351,
      384, 230, 35, 192, 36, 263, 356, -11,
      188, -4, -130, -55, -69, -190, -217])

def stroke470 : Ink :=
  pen "ink-470" "bark" (784/4, 4964/4)
    (.deltas 0 [
      0, -516, 0, -1, 1, 0, 0, 0,
      0, -243, -29, 277])

def stroke471 : Ink :=
  pen "ink-471" "bark" (944/4, 4996/4)
    (.deltas 4173 [
      0, 62, 13, 30, 58, -102, 146, -174,
      1, 0, 112, 72, 88, 115, 78, 220,
      71, -226, -234, -279, -184, -117, -8, -138,
      131, 18, 180, 194, 174, 124, 136, 391,
      346, 654, 460, 423, 546, 446, 371, 23,
      -1, 0, 0, -24, -186, -430, -212, -223,
      15, -48, 24, 97])

def stroke472 : Ink :=
  pen "ink-472" "bark" (868/4, 5020/4)
    (.deltas 8170 [
      1, -66, 76, 29, 112, 146, 149, 204,
      -1, 216, 49, 57, 106, -1, 0, -146,
      93, -31, -64, 3, -71, 70])

def stroke473 : Ink :=
  pen "ink-473" "bark" (880/4, 4988/4)
    (.deltas 5983 [
      -341, -865, -265, 12, 314, -104, -225, 15,
      0, -167])

def stroke474 : Ink :=
  pen "ink-474" "bark" (772/4, 5080/4)
    (.deltas 9137 [
      -1, 1, -125, -193, 1, 0, 0, 0,
      0, 103, 327])

def stroke475 : Ink :=
  pen "ink-475" "bark" (992/4, 4988/4)
    (.deltas 3780 [
      -766, -511, -130, -224, 53, 363, 361, 506,
      462, 190, 108, 16, -59, -140, -90, -28,
      -117, 162, -11, 145, 118, -51, -238, -236,
      -163, -40, -66, -44, 52, 131, 134, 87,
      28, -2, 121, 94, 118, 144, 144, -15,
      -97, -18, -220, -307, -118, -285, -149, -24,
      -139, -357, -315, -342, -160, 109, 121, -12,
      143, 412, 223, 246, -59])

def stroke476 : Ink :=
  pen "ink-476" "bark" (876/4, 5120/4)
    (.deltas 1260 [
      0, 0, 0, 240, 315, 453, 641, 784,
      733, 104])

def stroke477 : Ink :=
  pen "ink-477" "bark" (1024/4, 4980/4)
    (.deltas 2520 [
      0, -1000, -1198, -341, -258, -464, -305, -231,
      18, -1, 0, 0, 0, 0, 0, 263,
      58, -4])

def stroke478 : Ink :=
  pen "ink-478" "bark" (1100/4, 5020/4)
    (.deltas 9213 [
      0, -38, -119, -143, -202, -273, -242, -262,
      -219, -240, -337, -483, -754, -883, -520, -115,
      -83, -99, -22, -143, 171, 0, 61, -59,
      -38])

def stroke479 : Ink :=
  pen "ink-479" "bark" (1120/4, 5012/4)
    (.deltas 9336 [
      54, 139, 86, 19, -1, 1, -1, 117,
      222, 285, 290, 50, 35, 386, -206, -87,
      -423, 6, -1, 1, -223, -5, 66, 644,
      365, 354, 451, 179])

def stroke480 : Ink :=
  pen "ink-480" "bark" (1216/4, 5008/4)
    (.deltas 7720 [
      254, 405, 275, 393, 384, 431, -10, -42,
      -308, -228, -141, -35, -117, 160, -5, 1,
      0, 201, -10, -158, 151])

def stroke481 : Ink :=
  pen "ink-481" "bark" (748/4, 4968/4)
    (.deltas 2203 [
      173, 365, 220, 193, 170, 322, 262, 140,
      -3, 0, 129, 151, 67, -1, -1, 58,
      202, 219, 176, 115, 397])

def stroke482 : Ink :=
  pen "ink-482" "bark" (688/4, 5020/4)
    (.deltas 3552 [
      261, 343, 175, 501, 211, 9, 219, -11,
      -232, -229, -415, -167, -140, -32, -48, -95,
      1, 100, 43, -1, 1, 164, -144, -21,
      -1, -44, -224, 4, 110, -57, 8, 86,
      -1, 19, 268, 166, 12, -1, 1, 117,
      87, -1, -1, -84, -152, -136, -235, -213,
      -49, -214, -128, 6])

def stroke483 : Ink :=
  pen "ink-483" "bark" (1412/4, 4996/4)
    (.deltas 2004 [
      -490, -550, -403, -629, -440, -252, -141, -100,
      6, 50, 388, 914, 1343, 693, 141, -16,
      128, 374, -51, 44])

def stroke484 : Ink :=
  pen "ink-484" "bark" (1248/4, 5160/4)
    (.deltas 9612 [
      -202, -251, -56, -78, -95, -111, 1, -33,
      -91, -136, -5, -81, -82, 1, -1, 1,
      146, 111, 90, 98, 106, -1, 0, -22,
      -102, -142, -2, -90, -30, -46, -142, -160,
      3, 177, 6, -121, -179, -89, 3, 90,
      43, -137, 3, 17, 86, 63])

def stroke485 : Ink :=
  pen "ink-485" "bark" (1352/4, 5040/4)
    (.deltas 0 [
      0, 0, -516, -405, -258, -82, 1, 292,
      332, 468, -178, -445, -426, -383, 25, -455,
      -2845])

def stroke486 : Ink :=
  pen "ink-486" "bark" (620/4, 5016/4)
    (.deltas 4572 [
      -202, -251, 50, -43, -82, 1, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 160, 2, 0, 96, 89, -2, 53,
      153, 36, 146, -187, -15, -189, -97, -153,
      -360])

def stroke487 : Ink :=
  pen "ink-487" "bark" (1072/4, 5028/4)
    (.deltas 4430 [
      135, 197, 45, 6, -187, -32, -157, -47,
      -108, -75, 0, 0, 0, 0, 1, -112,
      22, 41, -104, 154, -2, -125, 50, 76,
      -39, -125, 166, -99, 49, 137])

def stroke488 : Ink :=
  pen "ink-488" "bark" (1456/4, 5108/4)
    (.deltas 8427 [
      0, -62, -13, 41, 39, 123, 0, 208,
      57, 0, -21, -125, 1, -1, 117, -86,
      68, 144, 115, 53, 0, 0, -104, 9,
      -141, -29])

def stroke489 : Ink :=
  pen "ink-489" "bark" (1472/4, 5076/4)
    (.deltas 4097 [
      341, 473, -260, -130, -276, 38, 82, -282,
      14])

def stroke490 : Ink :=
  pen "ink-490" "bark" (1588/4, 5068/4)
    (.deltas 2520 [
      516, 0, 382, -251, 143, -33, -247, -166,
      -358, 189, 568, 665, 137, -450, -769, -926,
      91, -7, 543])

def stroke491 : Ink :=
  pen "ink-491" "bark" (1520/4, 5096/4)
    (.deltas 0 [
      0, 0, 516, 405, 258, 82, -1, -292,
      -332, -122, 265])

def stroke492 : Ink :=
  pen "ink-492" "bark" (1052/4, 5072/4)
    (.deltas 5040 [
      -516, -405, -258, -82, 1, 292, 25, 220,
      210])

def stroke493 : Ink :=
  pen "ink-493" "bark" (1004/4, 5152/4)
    (.deltas 8904 [
      25, 370, 290, 111, 221, 291, 264, -227,
      -299, -520, -430, -316, -247, -46, 2, 96,
      226, 110, 272, -12, 0, 0, 0, -1,
      -125, 63, 20, -104, 6, -1, 53, 115,
      143, 181, -5, 113, 266, 285])

def stroke494 : Ink :=
  pen "ink-494" "bark" (372/4, 5136/4)
    (.deltas 9470 [
      -1, -92, 29, 24, 1, -87, -39, 126,
      0, -11, -174, 2, -1, 110, 74, -79,
      -55, 135, -2, 1, 125, -88, 2])

def stroke495 : Ink :=
  pen "ink-495" "bark" (996/4, 5108/4)
    (.deltas 4524 [
      -405, -496, -162, 2, 1, -1, -407, -20,
      361])

def stroke496 : Ink :=
  pen "ink-496" "bark" (1384/4, 5116/4)
    (.deltas 2520 [
      516, 405, 22, -232, -197, 2, -197, -326,
      7, 363, 538, -355, 425, -450, -5, -450])

def stroke497 : Ink :=
  pen "ink-497" "bark" (708/4, 5160/4)
    (.deltas 9564 [
      -405, -22, 0, 145, 161, -275, 391, -431,
      370, -272, 160, -45, -215, -26, -295, 249,
      87, 129, 312])

def stroke498 : Ink :=
  pen "ink-498" "bark" (1412/4, 5164/4)
    (.deltas 9137 [
      -1, -188, -337, -303, -236, -175, -347, 10,
      0])

def stroke499 : Ink :=
  pen "ink-499" "bark" (688/4, 5140/4)
    (.deltas 4524 [
      -405, -22, 0, 145, 161, -311, 4, -569,
      -65, 2, 89, 233, 275, 37, -2])

def stroke500 : Ink :=
  pen "ink-500" "bark" (804/4, 5160/4)
    (.deltas 4097 [
      -1, 256, -60, -309, -336, -188, 4, 646,
      335])

def stroke501 : Ink :=
  pen "ink-501" "bark" (948/4, 5164/4)
    (.deltas 7044 [
      -707, -785, -489, -23, -494, -696, -793, -22,
      2, 344, 84])

def stroke502 : Ink :=
  pen "ink-502" "bark" (1620/4, 5156/4)
    (.deltas 5040 [
      0, 0, 0, -516, -707, -785, 4, 384])

def stroke503 : Ink :=
  pen "ink-503" "bark" (1552/4, 5292/4)
    (.deltas 5040 [
      0, -516, 0, -382, 251, -143, 33, 81,
      -277, 10, -321, -181, -137, 6, -1])

def stroke504 : Ink :=
  pen "ink-504" "bark" (1588/4, 5316/4)
    (.deltas 3036 [
      405, 258, 82, -1, -292, -25, 0, 99,
      221, -290, -331, -466])

def strokes0 : List Ink := [stroke000, stroke001, stroke002, stroke003, stroke004, stroke005, stroke006, stroke007, stroke008, stroke009, stroke010, stroke011, stroke012, stroke013, stroke014, stroke015, stroke016, stroke017, stroke018, stroke019, stroke020, stroke021, stroke022, stroke023]
def strokes24 : List Ink := [stroke024, stroke025, stroke026, stroke027, stroke028, stroke029, stroke030, stroke031, stroke032, stroke033, stroke034, stroke035, stroke036, stroke037, stroke038, stroke039, stroke040, stroke041, stroke042, stroke043, stroke044, stroke045, stroke046, stroke047]
def strokes48 : List Ink := [stroke048, stroke049, stroke050, stroke051, stroke052, stroke053, stroke054, stroke055, stroke056, stroke057, stroke058, stroke059, stroke060, stroke061, stroke062, stroke063, stroke064, stroke065, stroke066, stroke067, stroke068, stroke069, stroke070, stroke071]
def strokes72 : List Ink := [stroke072, stroke073, stroke074, stroke075, stroke076, stroke077, stroke078, stroke079, stroke080, stroke081, stroke082, stroke083, stroke084, stroke085, stroke086, stroke087, stroke088, stroke089, stroke090, stroke091, stroke092, stroke093, stroke094, stroke095]
def strokes96 : List Ink := [stroke096, stroke097, stroke098, stroke099, stroke100, stroke101, stroke102, stroke103, stroke104, stroke105, stroke106, stroke107, stroke108, stroke109, stroke110, stroke111, stroke112, stroke113, stroke114, stroke115, stroke116, stroke117, stroke118, stroke119]
def strokes120 : List Ink := [stroke120, stroke121, stroke122, stroke123, stroke124, stroke125, stroke126, stroke127, stroke128, stroke129, stroke130, stroke131, stroke132, stroke133, stroke134, stroke135, stroke136, stroke137, stroke138, stroke139, stroke140, stroke141, stroke142, stroke143]
def strokes144 : List Ink := [stroke144, stroke145, stroke146, stroke147, stroke148, stroke149, stroke150, stroke151, stroke152, stroke153, stroke154, stroke155, stroke156, stroke157, stroke158, stroke159, stroke160, stroke161, stroke162, stroke163, stroke164, stroke165, stroke166, stroke167]
def strokes168 : List Ink := [stroke168, stroke169, stroke170, stroke171, stroke172, stroke173, stroke174, stroke175, stroke176, stroke177, stroke178, stroke179, stroke180, stroke181, stroke182, stroke183, stroke184, stroke185, stroke186, stroke187, stroke188, stroke189, stroke190, stroke191]
def strokes192 : List Ink := [stroke192, stroke193, stroke194, stroke195, stroke196, stroke197, stroke198, stroke199, stroke200, stroke201, stroke202, stroke203, stroke204, stroke205, stroke206, stroke207, stroke208, stroke209, stroke210, stroke211, stroke212, stroke213, stroke214, stroke215]
def strokes216 : List Ink := [stroke216, stroke217, stroke218, stroke219, stroke220, stroke221, stroke222, stroke223, stroke224, stroke225, stroke226, stroke227, stroke228, stroke229, stroke230, stroke231, stroke232, stroke233, stroke234, stroke235, stroke236, stroke237, stroke238, stroke239]
def strokes240 : List Ink := [stroke240, stroke241, stroke242, stroke243, stroke244, stroke245, stroke246, stroke247, stroke248, stroke249, stroke250, stroke251, stroke252, stroke253, stroke254, stroke255, stroke256, stroke257, stroke258, stroke259, stroke260, stroke261, stroke262, stroke263]
def strokes264 : List Ink := [stroke264, stroke265, stroke266, stroke267, stroke268, stroke269, stroke270, stroke271, stroke272, stroke273, stroke274, stroke275, stroke276, stroke277, stroke278, stroke279, stroke280, stroke281, stroke282, stroke283, stroke284, stroke285, stroke286, stroke287]
def strokes288 : List Ink := [stroke288, stroke289, stroke290, stroke291, stroke292, stroke293, stroke294, stroke295, stroke296, stroke297, stroke298, stroke299, stroke300, stroke301, stroke302, stroke303, stroke304, stroke305, stroke306, stroke307, stroke308, stroke309, stroke310, stroke311]
def strokes312 : List Ink := [stroke312, stroke313, stroke314, stroke315, stroke316, stroke317, stroke318, stroke319, stroke320, stroke321, stroke322, stroke323, stroke324, stroke325, stroke326, stroke327, stroke328, stroke329, stroke330, stroke331, stroke332, stroke333, stroke334, stroke335]
def strokes336 : List Ink := [stroke336, stroke337, stroke338, stroke339, stroke340, stroke341, stroke342, stroke343, stroke344, stroke345, stroke346, stroke347, stroke348, stroke349, stroke350, stroke351, stroke352, stroke353, stroke354, stroke355, stroke356, stroke357, stroke358, stroke359]
def strokes360 : List Ink := [stroke360, stroke361, stroke362, stroke363, stroke364, stroke365, stroke366, stroke367, stroke368, stroke369, stroke370, stroke371, stroke372, stroke373, stroke374, stroke375, stroke376, stroke377, stroke378, stroke379, stroke380, stroke381, stroke382, stroke383]
def strokes384 : List Ink := [stroke384, stroke385, stroke386, stroke387, stroke388, stroke389, stroke390, stroke391, stroke392, stroke393, stroke394, stroke395, stroke396, stroke397, stroke398, stroke399, stroke400, stroke401, stroke402, stroke403, stroke404, stroke405, stroke406, stroke407]
def strokes408 : List Ink := [stroke408, stroke409, stroke410, stroke411, stroke412, stroke413, stroke414, stroke415, stroke416, stroke417, stroke418, stroke419, stroke420, stroke421, stroke422, stroke423, stroke424, stroke425, stroke426, stroke427, stroke428, stroke429, stroke430, stroke431]
def strokes432 : List Ink := [stroke432, stroke433, stroke434, stroke435, stroke436, stroke437, stroke438, stroke439, stroke440, stroke441, stroke442, stroke443, stroke444, stroke445, stroke446, stroke447, stroke448, stroke449, stroke450, stroke451, stroke452, stroke453, stroke454, stroke455]
def strokes456 : List Ink := [stroke456, stroke457, stroke458, stroke459, stroke460, stroke461, stroke462, stroke463, stroke464, stroke465, stroke466, stroke467, stroke468, stroke469, stroke470, stroke471, stroke472, stroke473, stroke474, stroke475, stroke476, stroke477, stroke478, stroke479]
def strokes480 : List Ink := [stroke480, stroke481, stroke482, stroke483, stroke484, stroke485, stroke486, stroke487, stroke488, stroke489, stroke490, stroke491, stroke492, stroke493, stroke494, stroke495, stroke496, stroke497, stroke498, stroke499, stroke500, stroke501, stroke502, stroke503]
def strokes504 : List Ink := [stroke504]

def ravenScore : Score where
  title := "Raven · ordered ink score"
  viewport := (0, 0, 1145, 1374)
  streams := strokes0 ++ strokes24 ++ strokes48 ++ strokes72 ++ strokes96 ++ strokes120 ++ strokes144 ++ strokes168 ++ strokes192 ++ strokes216 ++ strokes240 ++ strokes264 ++ strokes288 ++ strokes312 ++ strokes336 ++ strokes360 ++ strokes384 ++ strokes408 ++ strokes432 ++ strokes456 ++ strokes480 ++ strokes504
  audio := ⟨24000, 600, 220, 9/50, 1⟩

structure LayerCue where
  strokes : Nat
  seconds : Nat
  penHeadings : List Int

def toneLayer : LayerCue where
  strokes := 70316
  seconds := 12
  penHeadings := [
    21752, 20702, 19682, 18692, 17732, 16802,
    15902, 15032, 14192, 13382, 12602, 11852,
    11132, 10442, 9782, 9152, 8552, 7982,
    7442, 6932, 6452, 6002, 5582, 5192,
    4832, 4502, 4202, 3932, 3692, 3482,
    3302, 3152, 3032, 2942, 2882, 2852,
    2852, 2882, 2942, 3032, 3152, 3302,
    3482, 3692, 3932, 4202, 4502, 4832,
    5192, 5582, 6002, 6452, 6932, 7442,
    7982, 8552, 9152, 9782, 10442, 11132,
    11852, 12602, 13382, 14192, 15032, 15902,
    16802, 17732, 18692, 19682]

def reserveLayer : LayerCue where
  strokes := 2142
  seconds := 6
  penHeadings := [
    9171, 9151, 9133, 9119, 9107, 9098,
    9092, 9088, 9088, 9090, 9094, 9102,
    9112, 9125, 9141, 9159, 9181, 9205,
    9231, 9261, 9293, 9328, 9366, 9406]

def hatchLayer : LayerCue where
  strokes := 177
  seconds := 3
  penHeadings := [
    3662, 3668, 3673, 3677, 3681, 3684,
    3686, 3688, 3689, 3689, 3688, 3686,
    3684, 3681, 3677, 3673, 3668, 3662,
    3655, 3647, 3639, 3630, 3620, 3610,
    3599, 3587, 3574, 3560, 3546, 3531,
    3515, 3499]

def tipsLayer : LayerCue where
  strokes := 576
  seconds := 3
  penHeadings := [
    8302, 8255, 8216, 8185, 8162, 8147,
    8140, 8141, 8150, 8167, 8192]

def finishingLayers : List LayerCue := [toneLayer, reserveLayer, hatchLayer, tipsLayer]
end Raven.Performance
