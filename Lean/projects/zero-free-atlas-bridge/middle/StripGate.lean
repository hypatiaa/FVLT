import Primitive
import FourierMap
open ZeroFreeAtlas
theorem stripGate (h : RightStrip) :
    Ratioque.CrystalBridge.EveryCharacter ↔ PrimitiveMiddle := by
  exact Iff.trans (everyCharacter_iff_middle h) primitive_iff
#print axioms stripGate
