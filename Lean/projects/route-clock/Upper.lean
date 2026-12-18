import Four
namespace RouteWitness
theorem depthStep {n k : Nat} (ne : n ≠ 1)
    (h2 : n % 2 = 0 → depth k (n/2) = true)
    (h3 : n % 3 = 0 → depth k (n/3) = true)
    (h5 : n % 5 = 0 → depth k (n/5) = true)
    (h7 : n % 7 = 0 → depth k (n/7) = true)
    (h11 : n % 11 = 0 → depth k (n/11) = true)
    (h13 : n % 13 = 0 → depth k (n/13) = true) :
    depth (k+1) n = true := by
  rw [depth,Bool.and_eq_true,List.all_eq_true]
  refine ⟨by simp [ne], ?_⟩
  intro p hp
  by_cases h : n%p = 0
  · simp [h]
    simp [ps] at hp
    rcases hp with h'|h'|h'|h'|h'|h' <;> subst p
    · exact h2 h
    · exact h3 h
    · exact h5 h
    · exact h7 h
    · exact h11 h
    · exact h13 h
  · simp [h]

-- Shared subproof per divisor, avoiding a 75,600-leaf proof tree.
private theorem d1 : depth 0 1 = true := rfl
private theorem d2 : depth 1 2 = true :=
  depthStep (by decide) (fun _ => d1) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem d3 : depth 1 3 = true :=
  depthStep (by decide) (by decide) (fun _ => d1) (by decide) (by decide) (by decide) (by decide)
private theorem d4 : depth 2 4 = true :=
  depthStep (by decide) (fun _ => d2) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem d5 : depth 1 5 = true :=
  depthStep (by decide) (by decide) (by decide) (fun _ => d1) (by decide) (by decide) (by decide)
private theorem d6 : depth 2 6 = true :=
  depthStep (by decide) (fun _ => d3) (fun _ => d2) (by decide) (by decide) (by decide) (by decide)
private theorem d7 : depth 1 7 = true :=
  depthStep (by decide) (by decide) (by decide) (by decide) (fun _ => d1) (by decide) (by decide)
private theorem d8 : depth 3 8 = true :=
  depthStep (by decide) (fun _ => d4) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem d9 : depth 2 9 = true :=
  depthStep (by decide) (by decide) (fun _ => d3) (by decide) (by decide) (by decide) (by decide)
private theorem d10 : depth 2 10 = true :=
  depthStep (by decide) (fun _ => d5) (by decide) (fun _ => d2) (by decide) (by decide) (by decide)
private theorem d11 : depth 1 11 = true :=
  depthStep (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => d1) (by decide)
private theorem d12 : depth 3 12 = true :=
  depthStep (by decide) (fun _ => d6) (fun _ => d4) (by decide) (by decide) (by decide) (by decide)
private theorem d13 : depth 1 13 = true :=
  depthStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => d1)
private theorem d14 : depth 2 14 = true :=
  depthStep (by decide) (fun _ => d7) (by decide) (by decide) (fun _ => d2) (by decide) (by decide)
private theorem d15 : depth 2 15 = true :=
  depthStep (by decide) (by decide) (fun _ => d5) (fun _ => d3) (by decide) (by decide) (by decide)
private theorem d16 : depth 4 16 = true :=
  depthStep (by decide) (fun _ => d8) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem d18 : depth 3 18 = true :=
  depthStep (by decide) (fun _ => d9) (fun _ => d6) (by decide) (by decide) (by decide) (by decide)
private theorem d20 : depth 3 20 = true :=
  depthStep (by decide) (fun _ => d10) (by decide) (fun _ => d4) (by decide) (by decide) (by decide)
private theorem d21 : depth 2 21 = true :=
  depthStep (by decide) (by decide) (fun _ => d7) (by decide) (fun _ => d3) (by decide) (by decide)
private theorem d22 : depth 2 22 = true :=
  depthStep (by decide) (fun _ => d11) (by decide) (by decide) (by decide) (fun _ => d2) (by decide)
private theorem d24 : depth 4 24 = true :=
  depthStep (by decide) (fun _ => d12) (fun _ => d8) (by decide) (by decide) (by decide) (by decide)
private theorem d26 : depth 2 26 = true :=
  depthStep (by decide) (fun _ => d13) (by decide) (by decide) (by decide) (by decide) (fun _ => d2)
private theorem d28 : depth 3 28 = true :=
  depthStep (by decide) (fun _ => d14) (by decide) (by decide) (fun _ => d4) (by decide) (by decide)
private theorem d30 : depth 3 30 = true :=
  depthStep (by decide) (fun _ => d15) (fun _ => d10) (fun _ => d6) (by decide) (by decide) (by decide)
private theorem d33 : depth 2 33 = true :=
  depthStep (by decide) (by decide) (fun _ => d11) (by decide) (by decide) (fun _ => d3) (by decide)
private theorem d35 : depth 2 35 = true :=
  depthStep (by decide) (by decide) (by decide) (fun _ => d7) (fun _ => d5) (by decide) (by decide)
private theorem d36 : depth 4 36 = true :=
  depthStep (by decide) (fun _ => d18) (fun _ => d12) (by decide) (by decide) (by decide) (by decide)
private theorem d39 : depth 2 39 = true :=
  depthStep (by decide) (by decide) (fun _ => d13) (by decide) (by decide) (by decide) (fun _ => d3)
private theorem d40 : depth 4 40 = true :=
  depthStep (by decide) (fun _ => d20) (by decide) (fun _ => d8) (by decide) (by decide) (by decide)
private theorem d42 : depth 3 42 = true :=
  depthStep (by decide) (fun _ => d21) (fun _ => d14) (by decide) (fun _ => d6) (by decide) (by decide)
private theorem d44 : depth 3 44 = true :=
  depthStep (by decide) (fun _ => d22) (by decide) (by decide) (by decide) (fun _ => d4) (by decide)
private theorem d45 : depth 3 45 = true :=
  depthStep (by decide) (by decide) (fun _ => d15) (fun _ => d9) (by decide) (by decide) (by decide)
private theorem d48 : depth 5 48 = true :=
  depthStep (by decide) (fun _ => d24) (fun _ => d16) (by decide) (by decide) (by decide) (by decide)
private theorem d52 : depth 3 52 = true :=
  depthStep (by decide) (fun _ => d26) (by decide) (by decide) (by decide) (by decide) (fun _ => d4)
private theorem d55 : depth 2 55 = true :=
  depthStep (by decide) (by decide) (by decide) (fun _ => d11) (by decide) (fun _ => d5) (by decide)
private theorem d56 : depth 4 56 = true :=
  depthStep (by decide) (fun _ => d28) (by decide) (by decide) (fun _ => d8) (by decide) (by decide)
private theorem d60 : depth 4 60 = true :=
  depthStep (by decide) (fun _ => d30) (fun _ => d20) (fun _ => d12) (by decide) (by decide) (by decide)
private theorem d63 : depth 3 63 = true :=
  depthStep (by decide) (by decide) (fun _ => d21) (by decide) (fun _ => d9) (by decide) (by decide)
private theorem d65 : depth 2 65 = true :=
  depthStep (by decide) (by decide) (by decide) (fun _ => d13) (by decide) (by decide) (fun _ => d5)
private theorem d66 : depth 3 66 = true :=
  depthStep (by decide) (fun _ => d33) (fun _ => d22) (by decide) (by decide) (fun _ => d6) (by decide)
private theorem d70 : depth 3 70 = true :=
  depthStep (by decide) (fun _ => d35) (by decide) (fun _ => d14) (fun _ => d10) (by decide) (by decide)
private theorem d72 : depth 5 72 = true :=
  depthStep (by decide) (fun _ => d36) (fun _ => d24) (by decide) (by decide) (by decide) (by decide)
private theorem d77 : depth 2 77 = true :=
  depthStep (by decide) (by decide) (by decide) (by decide) (fun _ => d11) (fun _ => d7) (by decide)
private theorem d78 : depth 3 78 = true :=
  depthStep (by decide) (fun _ => d39) (fun _ => d26) (by decide) (by decide) (by decide) (fun _ => d6)
private theorem d80 : depth 5 80 = true :=
  depthStep (by decide) (fun _ => d40) (by decide) (fun _ => d16) (by decide) (by decide) (by decide)
private theorem d84 : depth 4 84 = true :=
  depthStep (by decide) (fun _ => d42) (fun _ => d28) (by decide) (fun _ => d12) (by decide) (by decide)
private theorem d88 : depth 4 88 = true :=
  depthStep (by decide) (fun _ => d44) (by decide) (by decide) (by decide) (fun _ => d8) (by decide)
private theorem d90 : depth 4 90 = true :=
  depthStep (by decide) (fun _ => d45) (fun _ => d30) (fun _ => d18) (by decide) (by decide) (by decide)
private theorem d91 : depth 2 91 = true :=
  depthStep (by decide) (by decide) (by decide) (by decide) (fun _ => d13) (by decide) (fun _ => d7)
private theorem d99 : depth 3 99 = true :=
  depthStep (by decide) (by decide) (fun _ => d33) (by decide) (by decide) (fun _ => d9) (by decide)
private theorem d104 : depth 4 104 = true :=
  depthStep (by decide) (fun _ => d52) (by decide) (by decide) (by decide) (by decide) (fun _ => d8)
private theorem d105 : depth 3 105 = true :=
  depthStep (by decide) (by decide) (fun _ => d35) (fun _ => d21) (fun _ => d15) (by decide) (by decide)
private theorem d110 : depth 3 110 = true :=
  depthStep (by decide) (fun _ => d55) (by decide) (fun _ => d22) (by decide) (fun _ => d10) (by decide)
private theorem d112 : depth 5 112 = true :=
  depthStep (by decide) (fun _ => d56) (by decide) (by decide) (fun _ => d16) (by decide) (by decide)
private theorem d117 : depth 3 117 = true :=
  depthStep (by decide) (by decide) (fun _ => d39) (by decide) (by decide) (by decide) (fun _ => d9)
private theorem d120 : depth 5 120 = true :=
  depthStep (by decide) (fun _ => d60) (fun _ => d40) (fun _ => d24) (by decide) (by decide) (by decide)
private theorem d126 : depth 4 126 = true :=
  depthStep (by decide) (fun _ => d63) (fun _ => d42) (by decide) (fun _ => d18) (by decide) (by decide)
private theorem d130 : depth 3 130 = true :=
  depthStep (by decide) (fun _ => d65) (by decide) (fun _ => d26) (by decide) (by decide) (fun _ => d10)
private theorem d132 : depth 4 132 = true :=
  depthStep (by decide) (fun _ => d66) (fun _ => d44) (by decide) (by decide) (fun _ => d12) (by decide)
private theorem d140 : depth 4 140 = true :=
  depthStep (by decide) (fun _ => d70) (by decide) (fun _ => d28) (fun _ => d20) (by decide) (by decide)
private theorem d143 : depth 2 143 = true :=
  depthStep (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => d13) (fun _ => d11)
private theorem d144 : depth 6 144 = true :=
  depthStep (by decide) (fun _ => d72) (fun _ => d48) (by decide) (by decide) (by decide) (by decide)
private theorem d154 : depth 3 154 = true :=
  depthStep (by decide) (fun _ => d77) (by decide) (by decide) (fun _ => d22) (fun _ => d14) (by decide)
private theorem d156 : depth 4 156 = true :=
  depthStep (by decide) (fun _ => d78) (fun _ => d52) (by decide) (by decide) (by decide) (fun _ => d12)
private theorem d165 : depth 3 165 = true :=
  depthStep (by decide) (by decide) (fun _ => d55) (fun _ => d33) (by decide) (fun _ => d15) (by decide)
private theorem d168 : depth 5 168 = true :=
  depthStep (by decide) (fun _ => d84) (fun _ => d56) (by decide) (fun _ => d24) (by decide) (by decide)
private theorem d176 : depth 5 176 = true :=
  depthStep (by decide) (fun _ => d88) (by decide) (by decide) (by decide) (fun _ => d16) (by decide)
private theorem d180 : depth 5 180 = true :=
  depthStep (by decide) (fun _ => d90) (fun _ => d60) (fun _ => d36) (by decide) (by decide) (by decide)
private theorem d182 : depth 3 182 = true :=
  depthStep (by decide) (fun _ => d91) (by decide) (by decide) (fun _ => d26) (by decide) (fun _ => d14)
private theorem d195 : depth 3 195 = true :=
  depthStep (by decide) (by decide) (fun _ => d65) (fun _ => d39) (by decide) (by decide) (fun _ => d15)
private theorem d198 : depth 4 198 = true :=
  depthStep (by decide) (fun _ => d99) (fun _ => d66) (by decide) (by decide) (fun _ => d18) (by decide)
private theorem d208 : depth 5 208 = true :=
  depthStep (by decide) (fun _ => d104) (by decide) (by decide) (by decide) (by decide) (fun _ => d16)
private theorem d210 : depth 4 210 = true :=
  depthStep (by decide) (fun _ => d105) (fun _ => d70) (fun _ => d42) (fun _ => d30) (by decide) (by decide)
private theorem d220 : depth 4 220 = true :=
  depthStep (by decide) (fun _ => d110) (by decide) (fun _ => d44) (by decide) (fun _ => d20) (by decide)
private theorem d231 : depth 3 231 = true :=
  depthStep (by decide) (by decide) (fun _ => d77) (by decide) (fun _ => d33) (fun _ => d21) (by decide)
private theorem d234 : depth 4 234 = true :=
  depthStep (by decide) (fun _ => d117) (fun _ => d78) (by decide) (by decide) (by decide) (fun _ => d18)
private theorem d240 : depth 6 240 = true :=
  depthStep (by decide) (fun _ => d120) (fun _ => d80) (fun _ => d48) (by decide) (by decide) (by decide)
private theorem d252 : depth 5 252 = true :=
  depthStep (by decide) (fun _ => d126) (fun _ => d84) (by decide) (fun _ => d36) (by decide) (by decide)
private theorem d260 : depth 4 260 = true :=
  depthStep (by decide) (fun _ => d130) (by decide) (fun _ => d52) (by decide) (by decide) (fun _ => d20)
private theorem d264 : depth 5 264 = true :=
  depthStep (by decide) (fun _ => d132) (fun _ => d88) (by decide) (by decide) (fun _ => d24) (by decide)
private theorem d273 : depth 3 273 = true :=
  depthStep (by decide) (by decide) (fun _ => d91) (by decide) (fun _ => d39) (by decide) (fun _ => d21)
private theorem d280 : depth 5 280 = true :=
  depthStep (by decide) (fun _ => d140) (by decide) (fun _ => d56) (fun _ => d40) (by decide) (by decide)
private theorem d286 : depth 3 286 = true :=
  depthStep (by decide) (fun _ => d143) (by decide) (by decide) (by decide) (fun _ => d26) (fun _ => d22)
private theorem d308 : depth 4 308 = true :=
  depthStep (by decide) (fun _ => d154) (by decide) (by decide) (fun _ => d44) (fun _ => d28) (by decide)
private theorem d312 : depth 5 312 = true :=
  depthStep (by decide) (fun _ => d156) (fun _ => d104) (by decide) (by decide) (by decide) (fun _ => d24)
private theorem d315 : depth 4 315 = true :=
  depthStep (by decide) (by decide) (fun _ => d105) (fun _ => d63) (fun _ => d45) (by decide) (by decide)
private theorem d330 : depth 4 330 = true :=
  depthStep (by decide) (fun _ => d165) (fun _ => d110) (fun _ => d66) (by decide) (fun _ => d30) (by decide)
private theorem d336 : depth 6 336 = true :=
  depthStep (by decide) (fun _ => d168) (fun _ => d112) (by decide) (fun _ => d48) (by decide) (by decide)
private theorem d360 : depth 6 360 = true :=
  depthStep (by decide) (fun _ => d180) (fun _ => d120) (fun _ => d72) (by decide) (by decide) (by decide)
private theorem d364 : depth 4 364 = true :=
  depthStep (by decide) (fun _ => d182) (by decide) (by decide) (fun _ => d52) (by decide) (fun _ => d28)
private theorem d385 : depth 3 385 = true :=
  depthStep (by decide) (by decide) (by decide) (fun _ => d77) (fun _ => d55) (fun _ => d35) (by decide)
private theorem d390 : depth 4 390 = true :=
  depthStep (by decide) (fun _ => d195) (fun _ => d130) (fun _ => d78) (by decide) (by decide) (fun _ => d30)
private theorem d396 : depth 5 396 = true :=
  depthStep (by decide) (fun _ => d198) (fun _ => d132) (by decide) (by decide) (fun _ => d36) (by decide)
private theorem d420 : depth 5 420 = true :=
  depthStep (by decide) (fun _ => d210) (fun _ => d140) (fun _ => d84) (fun _ => d60) (by decide) (by decide)
private theorem d429 : depth 3 429 = true :=
  depthStep (by decide) (by decide) (fun _ => d143) (by decide) (by decide) (fun _ => d39) (fun _ => d33)
private theorem d440 : depth 5 440 = true :=
  depthStep (by decide) (fun _ => d220) (by decide) (fun _ => d88) (by decide) (fun _ => d40) (by decide)
private theorem d455 : depth 3 455 = true :=
  depthStep (by decide) (by decide) (by decide) (fun _ => d91) (fun _ => d65) (by decide) (fun _ => d35)
private theorem d462 : depth 4 462 = true :=
  depthStep (by decide) (fun _ => d231) (fun _ => d154) (by decide) (fun _ => d66) (fun _ => d42) (by decide)
private theorem d468 : depth 5 468 = true :=
  depthStep (by decide) (fun _ => d234) (fun _ => d156) (by decide) (by decide) (by decide) (fun _ => d36)
private theorem d495 : depth 4 495 = true :=
  depthStep (by decide) (by decide) (fun _ => d165) (fun _ => d99) (by decide) (fun _ => d45) (by decide)
private theorem d504 : depth 6 504 = true :=
  depthStep (by decide) (fun _ => d252) (fun _ => d168) (by decide) (fun _ => d72) (by decide) (by decide)
private theorem d520 : depth 5 520 = true :=
  depthStep (by decide) (fun _ => d260) (by decide) (fun _ => d104) (by decide) (by decide) (fun _ => d40)
private theorem d528 : depth 6 528 = true :=
  depthStep (by decide) (fun _ => d264) (fun _ => d176) (by decide) (by decide) (fun _ => d48) (by decide)
private theorem d546 : depth 4 546 = true :=
  depthStep (by decide) (fun _ => d273) (fun _ => d182) (by decide) (fun _ => d78) (by decide) (fun _ => d42)
private theorem d560 : depth 6 560 = true :=
  depthStep (by decide) (fun _ => d280) (by decide) (fun _ => d112) (fun _ => d80) (by decide) (by decide)
private theorem d572 : depth 4 572 = true :=
  depthStep (by decide) (fun _ => d286) (by decide) (by decide) (by decide) (fun _ => d52) (fun _ => d44)
private theorem d585 : depth 4 585 = true :=
  depthStep (by decide) (by decide) (fun _ => d195) (fun _ => d117) (by decide) (by decide) (fun _ => d45)
private theorem d616 : depth 5 616 = true :=
  depthStep (by decide) (fun _ => d308) (by decide) (by decide) (fun _ => d88) (fun _ => d56) (by decide)
private theorem d624 : depth 6 624 = true :=
  depthStep (by decide) (fun _ => d312) (fun _ => d208) (by decide) (by decide) (by decide) (fun _ => d48)
private theorem d630 : depth 5 630 = true :=
  depthStep (by decide) (fun _ => d315) (fun _ => d210) (fun _ => d126) (fun _ => d90) (by decide) (by decide)
private theorem d660 : depth 5 660 = true :=
  depthStep (by decide) (fun _ => d330) (fun _ => d220) (fun _ => d132) (by decide) (fun _ => d60) (by decide)
private theorem d693 : depth 4 693 = true :=
  depthStep (by decide) (by decide) (fun _ => d231) (by decide) (fun _ => d99) (fun _ => d63) (by decide)
private theorem d715 : depth 3 715 = true :=
  depthStep (by decide) (by decide) (by decide) (fun _ => d143) (by decide) (fun _ => d65) (fun _ => d55)
private theorem d720 : depth 7 720 = true :=
  depthStep (by decide) (fun _ => d360) (fun _ => d240) (fun _ => d144) (by decide) (by decide) (by decide)
private theorem d728 : depth 5 728 = true :=
  depthStep (by decide) (fun _ => d364) (by decide) (by decide) (fun _ => d104) (by decide) (fun _ => d56)
private theorem d770 : depth 4 770 = true :=
  depthStep (by decide) (fun _ => d385) (by decide) (fun _ => d154) (fun _ => d110) (fun _ => d70) (by decide)
private theorem d780 : depth 5 780 = true :=
  depthStep (by decide) (fun _ => d390) (fun _ => d260) (fun _ => d156) (by decide) (by decide) (fun _ => d60)
private theorem d792 : depth 6 792 = true :=
  depthStep (by decide) (fun _ => d396) (fun _ => d264) (by decide) (by decide) (fun _ => d72) (by decide)
private theorem d819 : depth 4 819 = true :=
  depthStep (by decide) (by decide) (fun _ => d273) (by decide) (fun _ => d117) (by decide) (fun _ => d63)
private theorem d840 : depth 6 840 = true :=
  depthStep (by decide) (fun _ => d420) (fun _ => d280) (fun _ => d168) (fun _ => d120) (by decide) (by decide)
private theorem d858 : depth 4 858 = true :=
  depthStep (by decide) (fun _ => d429) (fun _ => d286) (by decide) (by decide) (fun _ => d78) (fun _ => d66)
private theorem d880 : depth 6 880 = true :=
  depthStep (by decide) (fun _ => d440) (by decide) (fun _ => d176) (by decide) (fun _ => d80) (by decide)
private theorem d910 : depth 4 910 = true :=
  depthStep (by decide) (fun _ => d455) (by decide) (fun _ => d182) (fun _ => d130) (by decide) (fun _ => d70)
private theorem d924 : depth 5 924 = true :=
  depthStep (by decide) (fun _ => d462) (fun _ => d308) (by decide) (fun _ => d132) (fun _ => d84) (by decide)
private theorem d936 : depth 6 936 = true :=
  depthStep (by decide) (fun _ => d468) (fun _ => d312) (by decide) (by decide) (by decide) (fun _ => d72)
private theorem d990 : depth 5 990 = true :=
  depthStep (by decide) (fun _ => d495) (fun _ => d330) (fun _ => d198) (by decide) (fun _ => d90) (by decide)
private theorem d1001 : depth 3 1001 = true :=
  depthStep (by decide) (by decide) (by decide) (by decide) (fun _ => d143) (fun _ => d91) (fun _ => d77)
private theorem d1008 : depth 7 1008 = true :=
  depthStep (by decide) (fun _ => d504) (fun _ => d336) (by decide) (fun _ => d144) (by decide) (by decide)
private theorem d1040 : depth 6 1040 = true :=
  depthStep (by decide) (fun _ => d520) (by decide) (fun _ => d208) (by decide) (by decide) (fun _ => d80)
private theorem d1092 : depth 5 1092 = true :=
  depthStep (by decide) (fun _ => d546) (fun _ => d364) (by decide) (fun _ => d156) (by decide) (fun _ => d84)
private theorem d1144 : depth 5 1144 = true :=
  depthStep (by decide) (fun _ => d572) (by decide) (by decide) (by decide) (fun _ => d104) (fun _ => d88)
private theorem d1155 : depth 4 1155 = true :=
  depthStep (by decide) (by decide) (fun _ => d385) (fun _ => d231) (fun _ => d165) (fun _ => d105) (by decide)
private theorem d1170 : depth 5 1170 = true :=
  depthStep (by decide) (fun _ => d585) (fun _ => d390) (fun _ => d234) (by decide) (by decide) (fun _ => d90)
private theorem d1232 : depth 6 1232 = true :=
  depthStep (by decide) (fun _ => d616) (by decide) (by decide) (fun _ => d176) (fun _ => d112) (by decide)
private theorem d1260 : depth 6 1260 = true :=
  depthStep (by decide) (fun _ => d630) (fun _ => d420) (fun _ => d252) (fun _ => d180) (by decide) (by decide)
private theorem d1287 : depth 4 1287 = true :=
  depthStep (by decide) (by decide) (fun _ => d429) (by decide) (by decide) (fun _ => d117) (fun _ => d99)
private theorem d1320 : depth 6 1320 = true :=
  depthStep (by decide) (fun _ => d660) (fun _ => d440) (fun _ => d264) (by decide) (fun _ => d120) (by decide)
private theorem d1365 : depth 4 1365 = true :=
  depthStep (by decide) (by decide) (fun _ => d455) (fun _ => d273) (fun _ => d195) (by decide) (fun _ => d105)
private theorem d1386 : depth 5 1386 = true :=
  depthStep (by decide) (fun _ => d693) (fun _ => d462) (by decide) (fun _ => d198) (fun _ => d126) (by decide)
private theorem d1430 : depth 4 1430 = true :=
  depthStep (by decide) (fun _ => d715) (by decide) (fun _ => d286) (by decide) (fun _ => d130) (fun _ => d110)
private theorem d1456 : depth 6 1456 = true :=
  depthStep (by decide) (fun _ => d728) (by decide) (by decide) (fun _ => d208) (by decide) (fun _ => d112)
private theorem d1540 : depth 5 1540 = true :=
  depthStep (by decide) (fun _ => d770) (by decide) (fun _ => d308) (fun _ => d220) (fun _ => d140) (by decide)
private theorem d1560 : depth 6 1560 = true :=
  depthStep (by decide) (fun _ => d780) (fun _ => d520) (fun _ => d312) (by decide) (by decide) (fun _ => d120)
private theorem d1584 : depth 7 1584 = true :=
  depthStep (by decide) (fun _ => d792) (fun _ => d528) (by decide) (by decide) (fun _ => d144) (by decide)
private theorem d1638 : depth 5 1638 = true :=
  depthStep (by decide) (fun _ => d819) (fun _ => d546) (by decide) (fun _ => d234) (by decide) (fun _ => d126)
private theorem d1680 : depth 7 1680 = true :=
  depthStep (by decide) (fun _ => d840) (fun _ => d560) (fun _ => d336) (fun _ => d240) (by decide) (by decide)
private theorem d1716 : depth 5 1716 = true :=
  depthStep (by decide) (fun _ => d858) (fun _ => d572) (by decide) (by decide) (fun _ => d156) (fun _ => d132)
private theorem d1820 : depth 5 1820 = true :=
  depthStep (by decide) (fun _ => d910) (by decide) (fun _ => d364) (fun _ => d260) (by decide) (fun _ => d140)
private theorem d1848 : depth 6 1848 = true :=
  depthStep (by decide) (fun _ => d924) (fun _ => d616) (by decide) (fun _ => d264) (fun _ => d168) (by decide)
private theorem d1872 : depth 7 1872 = true :=
  depthStep (by decide) (fun _ => d936) (fun _ => d624) (by decide) (by decide) (by decide) (fun _ => d144)
private theorem d1980 : depth 6 1980 = true :=
  depthStep (by decide) (fun _ => d990) (fun _ => d660) (fun _ => d396) (by decide) (fun _ => d180) (by decide)
private theorem d2002 : depth 4 2002 = true :=
  depthStep (by decide) (fun _ => d1001) (by decide) (by decide) (fun _ => d286) (fun _ => d182) (fun _ => d154)
private theorem d2145 : depth 4 2145 = true :=
  depthStep (by decide) (by decide) (fun _ => d715) (fun _ => d429) (by decide) (fun _ => d195) (fun _ => d165)
private theorem d2184 : depth 6 2184 = true :=
  depthStep (by decide) (fun _ => d1092) (fun _ => d728) (by decide) (fun _ => d312) (by decide) (fun _ => d168)
private theorem d2288 : depth 6 2288 = true :=
  depthStep (by decide) (fun _ => d1144) (by decide) (by decide) (by decide) (fun _ => d208) (fun _ => d176)
private theorem d2310 : depth 5 2310 = true :=
  depthStep (by decide) (fun _ => d1155) (fun _ => d770) (fun _ => d462) (fun _ => d330) (fun _ => d210) (by decide)
private theorem d2340 : depth 6 2340 = true :=
  depthStep (by decide) (fun _ => d1170) (fun _ => d780) (fun _ => d468) (by decide) (by decide) (fun _ => d180)
private theorem d2520 : depth 7 2520 = true :=
  depthStep (by decide) (fun _ => d1260) (fun _ => d840) (fun _ => d504) (fun _ => d360) (by decide) (by decide)
private theorem d2574 : depth 5 2574 = true :=
  depthStep (by decide) (fun _ => d1287) (fun _ => d858) (by decide) (by decide) (fun _ => d234) (fun _ => d198)
private theorem d2640 : depth 7 2640 = true :=
  depthStep (by decide) (fun _ => d1320) (fun _ => d880) (fun _ => d528) (by decide) (fun _ => d240) (by decide)
private theorem d2730 : depth 5 2730 = true :=
  depthStep (by decide) (fun _ => d1365) (fun _ => d910) (fun _ => d546) (fun _ => d390) (by decide) (fun _ => d210)
private theorem d2772 : depth 6 2772 = true :=
  depthStep (by decide) (fun _ => d1386) (fun _ => d924) (by decide) (fun _ => d396) (fun _ => d252) (by decide)
private theorem d2860 : depth 5 2860 = true :=
  depthStep (by decide) (fun _ => d1430) (by decide) (fun _ => d572) (by decide) (fun _ => d260) (fun _ => d220)
private theorem d3003 : depth 4 3003 = true :=
  depthStep (by decide) (by decide) (fun _ => d1001) (by decide) (fun _ => d429) (fun _ => d273) (fun _ => d231)
private theorem d3080 : depth 6 3080 = true :=
  depthStep (by decide) (fun _ => d1540) (by decide) (fun _ => d616) (fun _ => d440) (fun _ => d280) (by decide)
private theorem d3120 : depth 7 3120 = true :=
  depthStep (by decide) (fun _ => d1560) (fun _ => d1040) (fun _ => d624) (by decide) (by decide) (fun _ => d240)
private theorem d3276 : depth 6 3276 = true :=
  depthStep (by decide) (fun _ => d1638) (fun _ => d1092) (by decide) (fun _ => d468) (by decide) (fun _ => d252)
private theorem d3432 : depth 6 3432 = true :=
  depthStep (by decide) (fun _ => d1716) (fun _ => d1144) (by decide) (by decide) (fun _ => d312) (fun _ => d264)
private theorem d3465 : depth 5 3465 = true :=
  depthStep (by decide) (by decide) (fun _ => d1155) (fun _ => d693) (fun _ => d495) (fun _ => d315) (by decide)
private theorem d3640 : depth 6 3640 = true :=
  depthStep (by decide) (fun _ => d1820) (by decide) (fun _ => d728) (fun _ => d520) (by decide) (fun _ => d280)
private theorem d3696 : depth 7 3696 = true :=
  depthStep (by decide) (fun _ => d1848) (fun _ => d1232) (by decide) (fun _ => d528) (fun _ => d336) (by decide)
private theorem d3960 : depth 7 3960 = true :=
  depthStep (by decide) (fun _ => d1980) (fun _ => d1320) (fun _ => d792) (by decide) (fun _ => d360) (by decide)
private theorem d4004 : depth 5 4004 = true :=
  depthStep (by decide) (fun _ => d2002) (by decide) (by decide) (fun _ => d572) (fun _ => d364) (fun _ => d308)
private theorem d4095 : depth 5 4095 = true :=
  depthStep (by decide) (by decide) (fun _ => d1365) (fun _ => d819) (fun _ => d585) (by decide) (fun _ => d315)
private theorem d4290 : depth 5 4290 = true :=
  depthStep (by decide) (fun _ => d2145) (fun _ => d1430) (fun _ => d858) (by decide) (fun _ => d390) (fun _ => d330)
private theorem d4368 : depth 7 4368 = true :=
  depthStep (by decide) (fun _ => d2184) (fun _ => d1456) (by decide) (fun _ => d624) (by decide) (fun _ => d336)
private theorem d4620 : depth 6 4620 = true :=
  depthStep (by decide) (fun _ => d2310) (fun _ => d1540) (fun _ => d924) (fun _ => d660) (fun _ => d420) (by decide)
private theorem d4680 : depth 7 4680 = true :=
  depthStep (by decide) (fun _ => d2340) (fun _ => d1560) (fun _ => d936) (by decide) (by decide) (fun _ => d360)
private theorem d5005 : depth 4 5005 = true :=
  depthStep (by decide) (by decide) (by decide) (fun _ => d1001) (fun _ => d715) (fun _ => d455) (fun _ => d385)
private theorem d5040 : depth 8 5040 = true :=
  depthStep (by decide) (fun _ => d2520) (fun _ => d1680) (fun _ => d1008) (fun _ => d720) (by decide) (by decide)
private theorem d5148 : depth 6 5148 = true :=
  depthStep (by decide) (fun _ => d2574) (fun _ => d1716) (by decide) (by decide) (fun _ => d468) (fun _ => d396)
private theorem d5460 : depth 6 5460 = true :=
  depthStep (by decide) (fun _ => d2730) (fun _ => d1820) (fun _ => d1092) (fun _ => d780) (by decide) (fun _ => d420)
private theorem d5544 : depth 7 5544 = true :=
  depthStep (by decide) (fun _ => d2772) (fun _ => d1848) (by decide) (fun _ => d792) (fun _ => d504) (by decide)
private theorem d5720 : depth 6 5720 = true :=
  depthStep (by decide) (fun _ => d2860) (by decide) (fun _ => d1144) (by decide) (fun _ => d520) (fun _ => d440)
private theorem d6006 : depth 5 6006 = true :=
  depthStep (by decide) (fun _ => d3003) (fun _ => d2002) (by decide) (fun _ => d858) (fun _ => d546) (fun _ => d462)
private theorem d6160 : depth 7 6160 = true :=
  depthStep (by decide) (fun _ => d3080) (by decide) (fun _ => d1232) (fun _ => d880) (fun _ => d560) (by decide)
private theorem d6435 : depth 5 6435 = true :=
  depthStep (by decide) (by decide) (fun _ => d2145) (fun _ => d1287) (by decide) (fun _ => d585) (fun _ => d495)
private theorem d6552 : depth 7 6552 = true :=
  depthStep (by decide) (fun _ => d3276) (fun _ => d2184) (by decide) (fun _ => d936) (by decide) (fun _ => d504)
private theorem d6864 : depth 7 6864 = true :=
  depthStep (by decide) (fun _ => d3432) (fun _ => d2288) (by decide) (by decide) (fun _ => d624) (fun _ => d528)
private theorem d6930 : depth 6 6930 = true :=
  depthStep (by decide) (fun _ => d3465) (fun _ => d2310) (fun _ => d1386) (fun _ => d990) (fun _ => d630) (by decide)
private theorem d7280 : depth 7 7280 = true :=
  depthStep (by decide) (fun _ => d3640) (by decide) (fun _ => d1456) (fun _ => d1040) (by decide) (fun _ => d560)
private theorem d7920 : depth 8 7920 = true :=
  depthStep (by decide) (fun _ => d3960) (fun _ => d2640) (fun _ => d1584) (by decide) (fun _ => d720) (by decide)
private theorem d8008 : depth 6 8008 = true :=
  depthStep (by decide) (fun _ => d4004) (by decide) (by decide) (fun _ => d1144) (fun _ => d728) (fun _ => d616)
private theorem d8190 : depth 6 8190 = true :=
  depthStep (by decide) (fun _ => d4095) (fun _ => d2730) (fun _ => d1638) (fun _ => d1170) (by decide) (fun _ => d630)
private theorem d8580 : depth 6 8580 = true :=
  depthStep (by decide) (fun _ => d4290) (fun _ => d2860) (fun _ => d1716) (by decide) (fun _ => d780) (fun _ => d660)
private theorem d9009 : depth 5 9009 = true :=
  depthStep (by decide) (by decide) (fun _ => d3003) (by decide) (fun _ => d1287) (fun _ => d819) (fun _ => d693)
private theorem d9240 : depth 7 9240 = true :=
  depthStep (by decide) (fun _ => d4620) (fun _ => d3080) (fun _ => d1848) (fun _ => d1320) (fun _ => d840) (by decide)
private theorem d9360 : depth 8 9360 = true :=
  depthStep (by decide) (fun _ => d4680) (fun _ => d3120) (fun _ => d1872) (by decide) (by decide) (fun _ => d720)
private theorem d10010 : depth 5 10010 = true :=
  depthStep (by decide) (fun _ => d5005) (by decide) (fun _ => d2002) (fun _ => d1430) (fun _ => d910) (fun _ => d770)
private theorem d10296 : depth 7 10296 = true :=
  depthStep (by decide) (fun _ => d5148) (fun _ => d3432) (by decide) (by decide) (fun _ => d936) (fun _ => d792)
private theorem d10920 : depth 7 10920 = true :=
  depthStep (by decide) (fun _ => d5460) (fun _ => d3640) (fun _ => d2184) (fun _ => d1560) (by decide) (fun _ => d840)
private theorem d11088 : depth 8 11088 = true :=
  depthStep (by decide) (fun _ => d5544) (fun _ => d3696) (by decide) (fun _ => d1584) (fun _ => d1008) (by decide)
private theorem d11440 : depth 7 11440 = true :=
  depthStep (by decide) (fun _ => d5720) (by decide) (fun _ => d2288) (by decide) (fun _ => d1040) (fun _ => d880)
private theorem d12012 : depth 6 12012 = true :=
  depthStep (by decide) (fun _ => d6006) (fun _ => d4004) (by decide) (fun _ => d1716) (fun _ => d1092) (fun _ => d924)
private theorem d12870 : depth 6 12870 = true :=
  depthStep (by decide) (fun _ => d6435) (fun _ => d4290) (fun _ => d2574) (by decide) (fun _ => d1170) (fun _ => d990)
private theorem d13104 : depth 8 13104 = true :=
  depthStep (by decide) (fun _ => d6552) (fun _ => d4368) (by decide) (fun _ => d1872) (by decide) (fun _ => d1008)
private theorem d13860 : depth 7 13860 = true :=
  depthStep (by decide) (fun _ => d6930) (fun _ => d4620) (fun _ => d2772) (fun _ => d1980) (fun _ => d1260) (by decide)
private theorem d15015 : depth 5 15015 = true :=
  depthStep (by decide) (by decide) (fun _ => d5005) (fun _ => d3003) (fun _ => d2145) (fun _ => d1365) (fun _ => d1155)
private theorem d16016 : depth 7 16016 = true :=
  depthStep (by decide) (fun _ => d8008) (by decide) (by decide) (fun _ => d2288) (fun _ => d1456) (fun _ => d1232)
private theorem d16380 : depth 7 16380 = true :=
  depthStep (by decide) (fun _ => d8190) (fun _ => d5460) (fun _ => d3276) (fun _ => d2340) (by decide) (fun _ => d1260)
private theorem d17160 : depth 7 17160 = true :=
  depthStep (by decide) (fun _ => d8580) (fun _ => d5720) (fun _ => d3432) (by decide) (fun _ => d1560) (fun _ => d1320)
private theorem d18018 : depth 6 18018 = true :=
  depthStep (by decide) (fun _ => d9009) (fun _ => d6006) (by decide) (fun _ => d2574) (fun _ => d1638) (fun _ => d1386)
private theorem d18480 : depth 8 18480 = true :=
  depthStep (by decide) (fun _ => d9240) (fun _ => d6160) (fun _ => d3696) (fun _ => d2640) (fun _ => d1680) (by decide)
private theorem d20020 : depth 6 20020 = true :=
  depthStep (by decide) (fun _ => d10010) (by decide) (fun _ => d4004) (fun _ => d2860) (fun _ => d1820) (fun _ => d1540)
private theorem d20592 : depth 8 20592 = true :=
  depthStep (by decide) (fun _ => d10296) (fun _ => d6864) (by decide) (by decide) (fun _ => d1872) (fun _ => d1584)
private theorem d21840 : depth 8 21840 = true :=
  depthStep (by decide) (fun _ => d10920) (fun _ => d7280) (fun _ => d4368) (fun _ => d3120) (by decide) (fun _ => d1680)
private theorem d24024 : depth 7 24024 = true :=
  depthStep (by decide) (fun _ => d12012) (fun _ => d8008) (by decide) (fun _ => d3432) (fun _ => d2184) (fun _ => d1848)
private theorem d25740 : depth 7 25740 = true :=
  depthStep (by decide) (fun _ => d12870) (fun _ => d8580) (fun _ => d5148) (by decide) (fun _ => d2340) (fun _ => d1980)
private theorem d27720 : depth 8 27720 = true :=
  depthStep (by decide) (fun _ => d13860) (fun _ => d9240) (fun _ => d5544) (fun _ => d3960) (fun _ => d2520) (by decide)
private theorem d30030 : depth 6 30030 = true :=
  depthStep (by decide) (fun _ => d15015) (fun _ => d10010) (fun _ => d6006) (fun _ => d4290) (fun _ => d2730) (fun _ => d2310)
private theorem d32760 : depth 8 32760 = true :=
  depthStep (by decide) (fun _ => d16380) (fun _ => d10920) (fun _ => d6552) (fun _ => d4680) (by decide) (fun _ => d2520)
private theorem d34320 : depth 8 34320 = true :=
  depthStep (by decide) (fun _ => d17160) (fun _ => d11440) (fun _ => d6864) (by decide) (fun _ => d3120) (fun _ => d2640)
private theorem d36036 : depth 7 36036 = true :=
  depthStep (by decide) (fun _ => d18018) (fun _ => d12012) (by decide) (fun _ => d5148) (fun _ => d3276) (fun _ => d2772)
private theorem d40040 : depth 7 40040 = true :=
  depthStep (by decide) (fun _ => d20020) (by decide) (fun _ => d8008) (fun _ => d5720) (fun _ => d3640) (fun _ => d3080)
private theorem d45045 : depth 6 45045 = true :=
  depthStep (by decide) (by decide) (fun _ => d15015) (fun _ => d9009) (fun _ => d6435) (fun _ => d4095) (fun _ => d3465)
private theorem d48048 : depth 8 48048 = true :=
  depthStep (by decide) (fun _ => d24024) (fun _ => d16016) (by decide) (fun _ => d6864) (fun _ => d4368) (fun _ => d3696)
private theorem d51480 : depth 8 51480 = true :=
  depthStep (by decide) (fun _ => d25740) (fun _ => d17160) (fun _ => d10296) (by decide) (fun _ => d4680) (fun _ => d3960)
private theorem d55440 : depth 9 55440 = true :=
  depthStep (by decide) (fun _ => d27720) (fun _ => d18480) (fun _ => d11088) (fun _ => d7920) (fun _ => d5040) (by decide)
private theorem d60060 : depth 7 60060 = true :=
  depthStep (by decide) (fun _ => d30030) (fun _ => d20020) (fun _ => d12012) (fun _ => d8580) (fun _ => d5460) (fun _ => d4620)
private theorem d65520 : depth 9 65520 = true :=
  depthStep (by decide) (fun _ => d32760) (fun _ => d21840) (fun _ => d13104) (fun _ => d9360) (by decide) (fun _ => d5040)
private theorem d72072 : depth 8 72072 = true :=
  depthStep (by decide) (fun _ => d36036) (fun _ => d24024) (by decide) (fun _ => d10296) (fun _ => d6552) (fun _ => d5544)
private theorem d80080 : depth 8 80080 = true :=
  depthStep (by decide) (fun _ => d40040) (by decide) (fun _ => d16016) (fun _ => d11440) (fun _ => d7280) (fun _ => d6160)
private theorem d90090 : depth 7 90090 = true :=
  depthStep (by decide) (fun _ => d45045) (fun _ => d30030) (fun _ => d18018) (fun _ => d12870) (fun _ => d8190) (fun _ => d6930)
private theorem d102960 : depth 9 102960 = true :=
  depthStep (by decide) (fun _ => d51480) (fun _ => d34320) (fun _ => d20592) (by decide) (fun _ => d9360) (fun _ => d7920)
private theorem d120120 : depth 8 120120 = true :=
  depthStep (by decide) (fun _ => d60060) (fun _ => d40040) (fun _ => d24024) (fun _ => d17160) (fun _ => d10920) (fun _ => d9240)
private theorem d144144 : depth 9 144144 = true :=
  depthStep (by decide) (fun _ => d72072) (fun _ => d48048) (by decide) (fun _ => d20592) (fun _ => d13104) (fun _ => d11088)
private theorem d180180 : depth 8 180180 = true :=
  depthStep (by decide) (fun _ => d90090) (fun _ => d60060) (fun _ => d36036) (fun _ => d25740) (fun _ => d16380) (fun _ => d13860)
private theorem d240240 : depth 9 240240 = true :=
  depthStep (by decide) (fun _ => d120120) (fun _ => d80080) (fun _ => d48048) (fun _ => d34320) (fun _ => d21840) (fun _ => d18480)
private theorem d360360 : depth 9 360360 = true :=
  depthStep (by decide) (fun _ => d180180) (fun _ => d120120) (fun _ => d72072) (fun _ => d51480) (fun _ => d32760) (fun _ => d27720)
private theorem d720720 : depth 10 720720 = true :=
  depthStep (by decide) (fun _ => d360360) (fun _ => d240240) (fun _ => d144144) (fun _ => d102960) (fun _ => d65520) (fun _ => d55440)

theorem unpack {xs : List Nat} (v : valid 720720 xs = true) :
    xs.prod = 720720 ∧ good xs := by
  simpa [valid,good,ps,List.all_eq_true] using v

theorem four_sufficient (a b : List Nat) (va : valid 720720 a = true) (vb : valid 720720 b = true)
    (t2 : readAt a 2 = readAt b 2) (t4 : readAt a 4 = readAt b 4)
    (t6 : readAt a 6 = readAt b 6) (t8 : readAt a 8 = readAt b 8)
    (last : clock 1 a = clock 1 b) : a = b := by
  obtain ⟨ea,ga⟩ := unpack va
  obtain ⟨eb,gb⟩ := unpack vb
  have ha := depth_ok a ga 10 (by rw [ea]; exact d720720)
  have hb := depth_ok b gb 10 (by rw [eb]; exact d720720)
  apply recover 5 a b ga gb ha hb (ea.trans eb.symm) (by omega)
  intro i hi
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact t2
  · exact t4
  · exact t6
  · exact t8
  · change clock 1 (a.take 10) = clock 1 (b.take 10)
    rwa [show a.take 10 = a by rw [← ha,List.take_length],
      show b.take 10 = b by rw [← hb,List.take_length]]
#print axioms four_sufficient
end RouteWitness
