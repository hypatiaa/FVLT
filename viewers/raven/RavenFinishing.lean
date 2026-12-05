import Lean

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
