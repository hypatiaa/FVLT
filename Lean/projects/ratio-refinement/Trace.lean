import Init
namespace Replay
structure Cell where
  m : Nat
  i : Nat
  n : Nat
  x : Nat
  y : Nat
  l : Nat
  h : Nat
  deriving DecidableEq
def width (a : Cell) := a.h - a.l
def valid (a : Cell) : Bool :=
  let d := a.m*(2*a.i+1)
  let z := a.m*a.m*a.x+a.i*(a.i+1)*a.y
  let r := a.h / 2
  decide (a.l = 2*((z+d-1)/d) ∧ a.h = 2*r ∧ r*r ≤ a.x*a.y ∧
    a.x*a.y < (r+1)*(r+1) ∧ a.l ≤ a.h)
def before (a b : Cell) : Bool :=
  b.n == 0 || width a*b.n > width b*a.n ||
  (width a*b.n == width b*a.n && (a.m < b.m || (a.m == b.m && a.i ≤ b.i)))
def check (a b c : Cell) (xs : List Cell) : Bool :=
  xs.all (before a) && xs.all valid && valid b && valid c &&
  (xs.map width).sum > 6797 && a.n > 0 && a.n == b.n+c.n &&
  a.x == b.x+c.x && a.y == b.y+c.y && b.m == 2*a.m &&
  c.m == b.m && b.i == 2*a.i && c.i == b.i+1
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def b0 : Cell := ⟨4,0,651,110265,6304240,882120,1667496⟩
def b1 : Cell := ⟨4,1,477,522894,3801368,2661508,2819724⟩
def b2 : Cell := ⟨4,2,463,1103831,2889711,3499958,3571974⟩
def b3 : Cell := ⟨4,3,357,1149695,1516691,2613958,2641008⟩
def b4 : Cell := ⟨8,0,342,17616,3625037,281856,505404⟩
def b5 : Cell := ⟨8,1,309,92649,2679203,940662,996444⟩
def b6 : Cell := ⟨16,0,177,2354,1968888,75328,136158⟩
def b7 : Cell := ⟨16,1,165,15262,1656149,300808,317968⟩
def b8 : Cell := ⟨32,0,63,373,1019461,23872,39000⟩
def b9 : Cell := ⟨32,1,114,1981,949427,81822,86736⟩
def b10 : Cell := ⟨8,2,270,197354,2018281,1237018,1262244⟩
def b11 : Cell := ⟨8,3,207,325540,1783087,1508272,1523766⟩
def b12 : Cell := ⟨64,0,22,40,443345,5120,8422⟩
def b13 : Cell := ⟨64,1,41,333,576116,26212,27700⟩
def b14 : Cell := ⟨16,2,168,35055,1462026,443656,452774⟩
def b15 : Cell := ⟨16,3,141,57594,1217177,524112,529534⟩
def b16 : Cell := ⟨8,4,264,507176,1605917,1793824,1804972⟩
def b17 : Cell := ⟨8,5,199,596655,1283794,1743176,1750408⟩
def b18 : Cell := ⟨128,0,11,11,237158,2816,3230⟩
def b19 : Cell := ⟨128,1,11,29,206187,4624,4890⟩
def b20 : Cell := ⟨32,2,87,4827,807590,122356,124870⟩
def b21 : Cell := ⟨32,3,78,10435,848559,186324,188198⟩
def b22 : Cell := ⟨16,4,144,78756,983997,553354,556760⟩
def b23 : Cell := ⟨16,5,126,118598,1034284,697610,700468⟩
def b24 : Cell := ⟨8,6,201,540955,824734,1331924,1335880⟩
def b25 : Cell := ⟨8,7,156,608740,691957,1295150,1298032⟩
def b26 : Cell := ⟨16,6,127,185577,1125630,911388,914090⟩
def b27 : Cell := ⟨16,7,80,139963,657457,605402,606694⟩
def b28 : Cell := ⟨32,4,91,13380,721945,195418,196566⟩
def b29 : Cell := ⟨32,5,77,21675,740081,252260,253308⟩
def b30 : Cell := ⟨64,2,68,767,560069,40638,41452⟩
def b31 : Cell := ⟨64,3,46,1214,389358,43058,43482⟩
def b32 : Cell := ⟨16,8,142,209149,757008,794462,795806⟩
def b33 : Cell := ⟨16,9,122,298027,848909,1004584,1005976⟩
def b34 : Cell := ⟨32,6,72,25829,628637,254096,254848⟩
def b35 : Cell := ⟨32,7,69,31765,588540,272858,273458⟩
def b36 : Cell := ⟨256,0,0,0,0,0,0⟩
def b37 : Cell := ⟨256,1,11,11,237158,3114,3230⟩
def b38 : Cell := ⟨16,10,116,325476,759876,993502,994628⟩
def b39 : Cell := ⟨16,11,83,271179,523918,753148,753858⟩
def b40 : Cell := ⟨128,2,23,144,340724,13762,14008⟩
def b41 : Cell := ⟨128,3,18,189,235392,13218,13340⟩
def b42 : Cell := ⟨64,4,33,2372,475907,66786,67196⟩
def b43 : Cell := ⟨64,5,54,2455,331683,56836,57070⟩
def b44 : Cell := ⟨256,2,5,5,53536,1014,1034⟩
def b45 : Cell := ⟨256,3,6,24,152651,3800,3828⟩
def b46 : Cell := ⟨64,6,29,3802,357357,73516,73720⟩
def b47 : Cell := ⟨64,7,49,6633,491202,113910,114160⟩
def b48 : Cell := ⟨32,8,78,30071,429536,226910,227302⟩
def b49 : Cell := ⟨32,9,66,48685,554461,328142,328596⟩
def b50 : Cell := ⟨32,10,75,75958,704789,462226,462748⟩
def b51 : Cell := ⟨32,11,51,42640,329495,236840,237062⟩
def b52 : Cell := ⟨32,12,72,81093,537025,417038,417366⟩
def b53 : Cell := ⟨32,13,55,104484,588605,495644,495982⟩
def b54 : Cell := ⟨16,12,99,243924,403378,626858,627354⟩
def b55 : Cell := ⟨16,13,102,297031,421356,707070,707546⟩
def b56 : Cell := ⟨16,14,78,248410,304570,549796,550120⟩
def b57 : Cell := ⟨16,15,78,360330,387387,746846,747226⟩
def b58 : Cell := ⟨32,14,47,79278,393193,352914,353108⟩
def b59 : Cell := ⟨32,15,33,60685,264264,253156,253272⟩
def b60 : Cell := ⟨64,10,38,11624,434440,141966,142124⟩
def b61 : Cell := ⟨64,11,39,10051,305641,110754,110850⟩
def b62 : Cell := ⟨64,8,61,8693,505129,132310,132530⟩
def b63 : Cell := ⟨64,9,30,4687,216816,63672,63756⟩
def b64 : Cell := ⟨128,8,10,1156,254634,34260,34312⟩
def b65 : Cell := ⟨128,9,23,1216,221273,32762,32806⟩
def b66 : Cell := ⟨128,4,25,440,375210,25544,25696⟩
def b67 : Cell := ⟨128,5,43,327,184859,15488,15548⟩
def b68 : Cell := ⟨32,18,61,133122,402922,463036,463196⟩
def b69 : Cell := ⟨32,19,61,164905,445987,542208,542384⟩
def b70 : Cell := ⟨256,4,8,41,121106,4436,4456⟩
def b71 : Cell := ⟨256,5,15,103,219618,9474,9512⟩
def b72 : Cell := ⟨512,2,0,0,0,0,0⟩
def b73 : Cell := ⟨512,3,11,11,237158,3198,3230⟩
def b74 : Cell := ⟨64,12,41,11114,296134,114650,114738⟩
def b75 : Cell := ⟨64,13,31,14715,332503,139802,139896⟩
def b76 : Cell := ⟨32,20,61,140613,341346,438040,438166⟩
def b77 : Cell := ⟨32,21,55,184863,418530,556194,556310⟩
def b78 : Cell := ⟨32,16,86,118901,452412,463658,463862⟩
def b79 : Cell := ⟨32,17,56,90248,304596,331466,331596⟩
def b80 : Cell := ⟨128,6,25,447,169173,17344,17390⟩
def b81 : Cell := ⟨128,7,21,767,220185,25936,25990⟩
def b82 : Cell := ⟨64,14,40,17239,337102,152374,152462⟩
def b83 : Cell := ⟨64,15,29,14526,251438,120812,120868⟩
def b84 : Cell := ⟨32,22,47,123379,251101,351942,352026⟩
def b85 : Cell := ⟨32,23,36,147800,272817,401520,401608⟩
def b86 : Cell := ⟨128,12,14,1259,130511,25618,25636⟩
def b87 : Cell := ⟨128,13,15,2543,226846,48004,48036⟩
def b88 : Cell := ⟨64,20,39,34819,335606,216140,216198⟩
def b89 : Cell := ⟨64,21,36,41139,369183,246416,246476⟩
def b90 : Cell := ⟨64,18,38,24845,294930,171142,171202⟩
def b91 : Cell := ⟨64,19,28,23840,259531,157268,157316⟩
theorem step0 : check b0 b4 b5 [b0,b1,b2,b3] = true := by decide
theorem transition0 : b0 ∈ ([b0,b1,b2,b3] : List Cell) ∧ ([b0,b1,b2,b3] : List Cell).erase b0 ++ [b4,b5] = [b1,b2,b3,b4,b5] := by decide
theorem step1 : check b4 b6 b7 [b1,b2,b3,b4,b5] = true := by decide
theorem transition1 : b4 ∈ ([b1,b2,b3,b4,b5] : List Cell) ∧ ([b1,b2,b3,b4,b5] : List Cell).erase b4 ++ [b6,b7] = [b1,b2,b3,b5,b6,b7] := by decide
theorem step2 : check b6 b8 b9 [b1,b2,b3,b5,b6,b7] = true := by decide
theorem transition2 : b6 ∈ ([b1,b2,b3,b5,b6,b7] : List Cell) ∧ ([b1,b2,b3,b5,b6,b7] : List Cell).erase b6 ++ [b8,b9] = [b1,b2,b3,b5,b7,b8,b9] := by decide
theorem step3 : check b1 b10 b11 [b1,b2,b3,b5,b7,b8,b9] = true := by decide
theorem transition3 : b1 ∈ ([b1,b2,b3,b5,b7,b8,b9] : List Cell) ∧ ([b1,b2,b3,b5,b7,b8,b9] : List Cell).erase b1 ++ [b10,b11] = [b2,b3,b5,b7,b8,b9,b10,b11] := by decide
theorem step4 : check b8 b12 b13 [b2,b3,b5,b7,b8,b9,b10,b11] = true := by decide
theorem transition4 : b8 ∈ ([b2,b3,b5,b7,b8,b9,b10,b11] : List Cell) ∧ ([b2,b3,b5,b7,b8,b9,b10,b11] : List Cell).erase b8 ++ [b12,b13] = [b2,b3,b5,b7,b9,b10,b11,b12,b13] := by decide
theorem step5 : check b5 b14 b15 [b2,b3,b5,b7,b9,b10,b11,b12,b13] = true := by decide
theorem transition5 : b5 ∈ ([b2,b3,b5,b7,b9,b10,b11,b12,b13] : List Cell) ∧ ([b2,b3,b5,b7,b9,b10,b11,b12,b13] : List Cell).erase b5 ++ [b14,b15] = [b2,b3,b7,b9,b10,b11,b12,b13,b14,b15] := by decide
theorem step6 : check b2 b16 b17 [b2,b3,b7,b9,b10,b11,b12,b13,b14,b15] = true := by decide
theorem transition6 : b2 ∈ ([b2,b3,b7,b9,b10,b11,b12,b13,b14,b15] : List Cell) ∧ ([b2,b3,b7,b9,b10,b11,b12,b13,b14,b15] : List Cell).erase b2 ++ [b16,b17] = [b3,b7,b9,b10,b11,b12,b13,b14,b15,b16,b17] := by decide
theorem step7 : check b12 b18 b19 [b3,b7,b9,b10,b11,b12,b13,b14,b15,b16,b17] = true := by decide
theorem transition7 : b12 ∈ ([b3,b7,b9,b10,b11,b12,b13,b14,b15,b16,b17] : List Cell) ∧ ([b3,b7,b9,b10,b11,b12,b13,b14,b15,b16,b17] : List Cell).erase b12 ++ [b18,b19] = [b3,b7,b9,b10,b11,b13,b14,b15,b16,b17,b18,b19] := by decide
theorem step8 : check b7 b20 b21 [b3,b7,b9,b10,b11,b13,b14,b15,b16,b17,b18,b19] = true := by decide
theorem transition8 : b7 ∈ ([b3,b7,b9,b10,b11,b13,b14,b15,b16,b17,b18,b19] : List Cell) ∧ ([b3,b7,b9,b10,b11,b13,b14,b15,b16,b17,b18,b19] : List Cell).erase b7 ++ [b20,b21] = [b3,b9,b10,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21] := by decide
theorem step9 : check b10 b22 b23 [b3,b9,b10,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21] = true := by decide
theorem transition9 : b10 ∈ ([b3,b9,b10,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21] : List Cell) ∧ ([b3,b9,b10,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21] : List Cell).erase b10 ++ [b22,b23] = [b3,b9,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23] := by decide
theorem step10 : check b3 b24 b25 [b3,b9,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23] = true := by decide
theorem transition10 : b3 ∈ ([b3,b9,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23] : List Cell) ∧ ([b3,b9,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23] : List Cell).erase b3 ++ [b24,b25] = [b9,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25] := by decide
theorem step11 : check b11 b26 b27 [b9,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25] = true := by decide
theorem transition11 : b11 ∈ ([b9,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25] : List Cell) ∧ ([b9,b11,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25] : List Cell).erase b11 ++ [b26,b27] = [b9,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27] := by decide
theorem step12 : check b14 b28 b29 [b9,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27] = true := by decide
theorem transition12 : b14 ∈ ([b9,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27] : List Cell) ∧ ([b9,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27] : List Cell).erase b14 ++ [b28,b29] = [b9,b13,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29] := by decide
theorem step13 : check b9 b30 b31 [b9,b13,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29] = true := by decide
theorem transition13 : b9 ∈ ([b9,b13,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29] : List Cell) ∧ ([b9,b13,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29] : List Cell).erase b9 ++ [b30,b31] = [b13,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] := by decide
theorem step14 : check b16 b32 b33 [b13,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] = true := by decide
theorem transition14 : b16 ∈ ([b13,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] : List Cell) ∧ ([b13,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31] : List Cell).erase b16 ++ [b32,b33] = [b13,b15,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33] := by decide
theorem step15 : check b15 b34 b35 [b13,b15,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33] = true := by decide
theorem transition15 : b15 ∈ ([b13,b15,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33] : List Cell) ∧ ([b13,b15,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33] : List Cell).erase b15 ++ [b34,b35] = [b13,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35] := by decide
theorem step16 : check b18 b36 b37 [b13,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35] = true := by decide
theorem transition16 : b18 ∈ ([b13,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35] : List Cell) ∧ ([b13,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35] : List Cell).erase b18 ++ [b36,b37] = [b13,b17,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37] := by decide
theorem step17 : check b17 b38 b39 [b13,b17,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37] = true := by decide
theorem transition17 : b17 ∈ ([b13,b17,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37] : List Cell) ∧ ([b13,b17,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37] : List Cell).erase b17 ++ [b38,b39] = [b13,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39] := by decide
theorem step18 : check b13 b40 b41 [b13,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39] = true := by decide
theorem transition18 : b13 ∈ ([b13,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39] : List Cell) ∧ ([b13,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39] : List Cell).erase b13 ++ [b40,b41] = [b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41] := by decide
theorem step19 : check b20 b42 b43 [b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41] = true := by decide
theorem transition19 : b20 ∈ ([b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41] : List Cell) ∧ ([b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41] : List Cell).erase b20 ++ [b42,b43] = [b19,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43] := by decide
theorem step20 : check b19 b44 b45 [b19,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43] = true := by decide
theorem transition20 : b19 ∈ ([b19,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43] : List Cell) ∧ ([b19,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43] : List Cell).erase b19 ++ [b44,b45] = [b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45] := by decide
theorem step21 : check b21 b46 b47 [b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45] = true := by decide
theorem transition21 : b21 ∈ ([b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45] : List Cell) ∧ ([b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45] : List Cell).erase b21 ++ [b46,b47] = [b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47] := by decide
theorem step22 : check b22 b48 b49 [b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47] = true := by decide
theorem transition22 : b22 ∈ ([b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47] : List Cell) ∧ ([b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47] : List Cell).erase b22 ++ [b48,b49] = [b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49] := by decide
theorem step23 : check b23 b50 b51 [b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49] = true := by decide
theorem transition23 : b23 ∈ ([b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49] : List Cell) ∧ ([b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49] : List Cell).erase b23 ++ [b50,b51] = [b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51] := by decide
theorem step24 : check b26 b52 b53 [b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51] = true := by decide
theorem transition24 : b26 ∈ ([b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51] : List Cell) ∧ ([b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51] : List Cell).erase b26 ++ [b52,b53] = [b24,b25,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53] := by decide
theorem step25 : check b24 b54 b55 [b24,b25,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53] = true := by decide
theorem transition25 : b24 ∈ ([b24,b25,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53] : List Cell) ∧ ([b24,b25,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53] : List Cell).erase b24 ++ [b54,b55] = [b25,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55] := by decide
theorem step26 : check b25 b56 b57 [b25,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55] = true := by decide
theorem transition26 : b25 ∈ ([b25,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55] : List Cell) ∧ ([b25,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55] : List Cell).erase b25 ++ [b56,b57] = [b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57] := by decide
theorem step27 : check b27 b58 b59 [b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57] = true := by decide
theorem transition27 : b27 ∈ ([b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57] : List Cell) ∧ ([b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57] : List Cell).erase b27 ++ [b58,b59] = [b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59] := by decide
theorem step28 : check b29 b60 b61 [b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59] = true := by decide
theorem transition28 : b29 ∈ ([b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59] : List Cell) ∧ ([b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59] : List Cell).erase b29 ++ [b60,b61] = [b28,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61] := by decide
theorem step29 : check b28 b62 b63 [b28,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61] = true := by decide
theorem transition29 : b28 ∈ ([b28,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61] : List Cell) ∧ ([b28,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61] : List Cell).erase b28 ++ [b62,b63] = [b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63] := by decide
theorem step30 : check b42 b64 b65 [b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63] = true := by decide
theorem transition30 : b42 ∈ ([b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63] : List Cell) ∧ ([b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63] : List Cell).erase b42 ++ [b64,b65] = [b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65] := by decide
theorem step31 : check b30 b66 b67 [b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65] = true := by decide
theorem transition31 : b30 ∈ ([b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65] : List Cell) ∧ ([b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65] : List Cell).erase b30 ++ [b66,b67] = [b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67] := by decide
theorem step32 : check b33 b68 b69 [b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67] = true := by decide
theorem transition32 : b33 ∈ ([b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67] : List Cell) ∧ ([b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67] : List Cell).erase b33 ++ [b68,b69] = [b31,b32,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69] := by decide
theorem step33 : check b40 b70 b71 [b31,b32,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69] = true := by decide
theorem transition33 : b40 ∈ ([b31,b32,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69] : List Cell) ∧ ([b31,b32,b34,b35,b36,b37,b38,b39,b40,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69] : List Cell).erase b40 ++ [b70,b71] = [b31,b32,b34,b35,b36,b37,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71] := by decide
theorem step34 : check b37 b72 b73 [b31,b32,b34,b35,b36,b37,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71] = true := by decide
theorem transition34 : b37 ∈ ([b31,b32,b34,b35,b36,b37,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71] : List Cell) ∧ ([b31,b32,b34,b35,b36,b37,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71] : List Cell).erase b37 ++ [b72,b73] = [b31,b32,b34,b35,b36,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73] := by decide
theorem step35 : check b34 b74 b75 [b31,b32,b34,b35,b36,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73] = true := by decide
theorem transition35 : b34 ∈ ([b31,b32,b34,b35,b36,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73] : List Cell) ∧ ([b31,b32,b34,b35,b36,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73] : List Cell).erase b34 ++ [b74,b75] = [b31,b32,b35,b36,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75] := by decide
theorem step36 : check b38 b76 b77 [b31,b32,b35,b36,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75] = true := by decide
theorem transition36 : b38 ∈ ([b31,b32,b35,b36,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75] : List Cell) ∧ ([b31,b32,b35,b36,b38,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75] : List Cell).erase b38 ++ [b76,b77] = [b31,b32,b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77] := by decide
theorem step37 : check b32 b78 b79 [b31,b32,b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77] = true := by decide
theorem transition37 : b32 ∈ ([b31,b32,b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77] : List Cell) ∧ ([b31,b32,b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77] : List Cell).erase b32 ++ [b78,b79] = [b31,b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79] := by decide
theorem step38 : check b31 b80 b81 [b31,b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79] = true := by decide
theorem transition38 : b31 ∈ ([b31,b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79] : List Cell) ∧ ([b31,b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79] : List Cell).erase b31 ++ [b80,b81] = [b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81] := by decide
theorem step39 : check b35 b82 b83 [b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81] = true := by decide
theorem transition39 : b35 ∈ ([b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81] : List Cell) ∧ ([b35,b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81] : List Cell).erase b35 ++ [b82,b83] = [b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83] := by decide
theorem step40 : check b39 b84 b85 [b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83] = true := by decide
theorem transition40 : b39 ∈ ([b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83] : List Cell) ∧ ([b36,b39,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83] : List Cell).erase b39 ++ [b84,b85] = [b36,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85] := by decide
theorem step41 : check b46 b86 b87 [b36,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85] = true := by decide
theorem transition41 : b46 ∈ ([b36,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85] : List Cell) ∧ ([b36,b41,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85] : List Cell).erase b46 ++ [b86,b87] = [b36,b41,b43,b44,b45,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87] := by decide
theorem step42 : check b50 b88 b89 [b36,b41,b43,b44,b45,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87] = true := by decide
theorem transition42 : b50 ∈ ([b36,b41,b43,b44,b45,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87] : List Cell) ∧ ([b36,b41,b43,b44,b45,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87] : List Cell).erase b50 ++ [b88,b89] = [b36,b41,b43,b44,b45,b47,b48,b49,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87,b88,b89] := by decide
theorem step43 : check b49 b90 b91 [b36,b41,b43,b44,b45,b47,b48,b49,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87,b88,b89] = true := by decide
theorem transition43 : b49 ∈ ([b36,b41,b43,b44,b45,b47,b48,b49,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87,b88,b89] : List Cell) ∧ ([b36,b41,b43,b44,b45,b47,b48,b49,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87,b88,b89] : List Cell).erase b49 ++ [b90,b91] = [b36,b41,b43,b44,b45,b47,b48,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87,b88,b89,b90,b91] := by decide
def initial := [b0,b1,b2,b3]
def lastBins := [b36,b41,b43,b44,b45,b47,b48,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87,b88,b89,b90,b91]
def splits := [b0,b4,b6,b1,b8,b5,b2,b12,b7,b10,b3,b11,b14,b9,b16,b15,b18,b17,b13,b20,b19,b21,b22,b23,b26,b24,b25,b27,b29,b28,b42,b30,b33,b40,b37,b34,b38,b32,b31,b35,b39,b46,b50,b49]
def lower (s : List Cell) : Int := (-23159430 : Int) + ((s.map Cell.l).sum : Nat)
def upper (s : List Cell) : Int := (-23159430 : Int) + ((s.map Cell.h).sum : Nat)
theorem excess :
    let n := (initial.map Cell.n).sum
    let cost := n + (splits.map Cell.n).sum
    n = 1948 ∧ splits.length = 44 ∧ cost = 8522 ∧
    6797^2 ≤ (46201627:Nat) ∧ (46201627:Nat) < 6798^2 ∧
    cost^2 > (46201627:Nat) ∧ lower initial = -13501886 ∧ upper initial = -12459228 ∧
    lower lastBins = -12800146 ∧ upper lastBins = -12793484 ∧
    (lastBins.map width).sum = 6662 := by decide
#print axioms excess
#print axioms step43
#print axioms transition43
end Replay
