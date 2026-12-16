import CycleDegrees
import Mathlib.Tactic.FinCases

open CycleCertificate CycleDegrees
namespace CycleEnumeration

private def block (q : Fin 128) : Prop :=
  ∀ i : Fin 256, passes (BitVec.ofNat 15 (q.val * 256 + i.val)) →
    recorded (BitVec.ofNat 15 (q.val * 256 + i.val))

private theorem block0 : block 0 := by unfold block; decide +kernel
private theorem block1 : block 1 := by unfold block; decide +kernel
private theorem block2 : block 2 := by unfold block; decide +kernel
private theorem block3 : block 3 := by unfold block; decide +kernel
private theorem block4 : block 4 := by unfold block; decide +kernel
private theorem block5 : block 5 := by unfold block; decide +kernel
private theorem block6 : block 6 := by unfold block; decide +kernel
private theorem block7 : block 7 := by unfold block; decide +kernel
private theorem block8 : block 8 := by unfold block; decide +kernel
private theorem block9 : block 9 := by unfold block; decide +kernel
private theorem block10 : block 10 := by unfold block; decide +kernel
private theorem block11 : block 11 := by unfold block; decide +kernel
private theorem block12 : block 12 := by unfold block; decide +kernel
private theorem block13 : block 13 := by unfold block; decide +kernel
private theorem block14 : block 14 := by unfold block; decide +kernel
private theorem block15 : block 15 := by unfold block; decide +kernel
private theorem block16 : block 16 := by unfold block; decide +kernel
private theorem block17 : block 17 := by unfold block; decide +kernel
private theorem block18 : block 18 := by unfold block; decide +kernel
private theorem block19 : block 19 := by unfold block; decide +kernel
private theorem block20 : block 20 := by unfold block; decide +kernel
private theorem block21 : block 21 := by unfold block; decide +kernel
private theorem block22 : block 22 := by unfold block; decide +kernel
private theorem block23 : block 23 := by unfold block; decide +kernel
private theorem block24 : block 24 := by unfold block; decide +kernel
private theorem block25 : block 25 := by unfold block; decide +kernel
private theorem block26 : block 26 := by unfold block; decide +kernel
private theorem block27 : block 27 := by unfold block; decide +kernel
private theorem block28 : block 28 := by unfold block; decide +kernel
private theorem block29 : block 29 := by unfold block; decide +kernel
private theorem block30 : block 30 := by unfold block; decide +kernel
private theorem block31 : block 31 := by unfold block; decide +kernel
private theorem block32 : block 32 := by unfold block; decide +kernel
private theorem block33 : block 33 := by unfold block; decide +kernel
private theorem block34 : block 34 := by unfold block; decide +kernel
private theorem block35 : block 35 := by unfold block; decide +kernel
private theorem block36 : block 36 := by unfold block; decide +kernel
private theorem block37 : block 37 := by unfold block; decide +kernel
private theorem block38 : block 38 := by unfold block; decide +kernel
private theorem block39 : block 39 := by unfold block; decide +kernel
private theorem block40 : block 40 := by unfold block; decide +kernel
private theorem block41 : block 41 := by unfold block; decide +kernel
private theorem block42 : block 42 := by unfold block; decide +kernel
private theorem block43 : block 43 := by unfold block; decide +kernel
private theorem block44 : block 44 := by unfold block; decide +kernel
private theorem block45 : block 45 := by unfold block; decide +kernel
private theorem block46 : block 46 := by unfold block; decide +kernel
private theorem block47 : block 47 := by unfold block; decide +kernel
private theorem block48 : block 48 := by unfold block; decide +kernel
private theorem block49 : block 49 := by unfold block; decide +kernel
private theorem block50 : block 50 := by unfold block; decide +kernel
private theorem block51 : block 51 := by unfold block; decide +kernel
private theorem block52 : block 52 := by unfold block; decide +kernel
private theorem block53 : block 53 := by unfold block; decide +kernel
private theorem block54 : block 54 := by unfold block; decide +kernel
private theorem block55 : block 55 := by unfold block; decide +kernel
private theorem block56 : block 56 := by unfold block; decide +kernel
private theorem block57 : block 57 := by unfold block; decide +kernel
private theorem block58 : block 58 := by unfold block; decide +kernel
private theorem block59 : block 59 := by unfold block; decide +kernel
private theorem block60 : block 60 := by unfold block; decide +kernel
private theorem block61 : block 61 := by unfold block; decide +kernel
private theorem block62 : block 62 := by unfold block; decide +kernel
private theorem block63 : block 63 := by unfold block; decide +kernel
private theorem block64 : block 64 := by unfold block; decide +kernel
private theorem block65 : block 65 := by unfold block; decide +kernel
private theorem block66 : block 66 := by unfold block; decide +kernel
private theorem block67 : block 67 := by unfold block; decide +kernel
private theorem block68 : block 68 := by unfold block; decide +kernel
private theorem block69 : block 69 := by unfold block; decide +kernel
private theorem block70 : block 70 := by unfold block; decide +kernel
private theorem block71 : block 71 := by unfold block; decide +kernel
private theorem block72 : block 72 := by unfold block; decide +kernel
private theorem block73 : block 73 := by unfold block; decide +kernel
private theorem block74 : block 74 := by unfold block; decide +kernel
private theorem block75 : block 75 := by unfold block; decide +kernel
private theorem block76 : block 76 := by unfold block; decide +kernel
private theorem block77 : block 77 := by unfold block; decide +kernel
private theorem block78 : block 78 := by unfold block; decide +kernel
private theorem block79 : block 79 := by unfold block; decide +kernel
private theorem block80 : block 80 := by unfold block; decide +kernel
private theorem block81 : block 81 := by unfold block; decide +kernel
private theorem block82 : block 82 := by unfold block; decide +kernel
private theorem block83 : block 83 := by unfold block; decide +kernel
private theorem block84 : block 84 := by unfold block; decide +kernel
private theorem block85 : block 85 := by unfold block; decide +kernel
private theorem block86 : block 86 := by unfold block; decide +kernel
private theorem block87 : block 87 := by unfold block; decide +kernel
private theorem block88 : block 88 := by unfold block; decide +kernel
private theorem block89 : block 89 := by unfold block; decide +kernel
private theorem block90 : block 90 := by unfold block; decide +kernel
private theorem block91 : block 91 := by unfold block; decide +kernel
private theorem block92 : block 92 := by unfold block; decide +kernel
private theorem block93 : block 93 := by unfold block; decide +kernel
private theorem block94 : block 94 := by unfold block; decide +kernel
private theorem block95 : block 95 := by unfold block; decide +kernel
private theorem block96 : block 96 := by unfold block; decide +kernel
private theorem block97 : block 97 := by unfold block; decide +kernel
private theorem block98 : block 98 := by unfold block; decide +kernel
private theorem block99 : block 99 := by unfold block; decide +kernel
private theorem block100 : block 100 := by unfold block; decide +kernel
private theorem block101 : block 101 := by unfold block; decide +kernel
private theorem block102 : block 102 := by unfold block; decide +kernel
private theorem block103 : block 103 := by unfold block; decide +kernel
private theorem block104 : block 104 := by unfold block; decide +kernel
private theorem block105 : block 105 := by unfold block; decide +kernel
private theorem block106 : block 106 := by unfold block; decide +kernel
private theorem block107 : block 107 := by unfold block; decide +kernel
private theorem block108 : block 108 := by unfold block; decide +kernel
private theorem block109 : block 109 := by unfold block; decide +kernel
private theorem block110 : block 110 := by unfold block; decide +kernel
private theorem block111 : block 111 := by unfold block; decide +kernel
private theorem block112 : block 112 := by unfold block; decide +kernel
private theorem block113 : block 113 := by unfold block; decide +kernel
private theorem block114 : block 114 := by unfold block; decide +kernel
private theorem block115 : block 115 := by unfold block; decide +kernel
private theorem block116 : block 116 := by unfold block; decide +kernel
private theorem block117 : block 117 := by unfold block; decide +kernel
private theorem block118 : block 118 := by unfold block; decide +kernel
private theorem block119 : block 119 := by unfold block; decide +kernel
private theorem block120 : block 120 := by unfold block; decide +kernel
private theorem block121 : block 121 := by unfold block; decide +kernel
private theorem block122 : block 122 := by unfold block; decide +kernel
private theorem block123 : block 123 := by unfold block; decide +kernel
private theorem block124 : block 124 := by unfold block; decide +kernel
private theorem block125 : block 125 := by unfold block; decide +kernel
private theorem block126 : block 126 := by unfold block; decide +kernel
private theorem block127 : block 127 := by unfold block; decide +kernel

private theorem all_blocks (q : Fin 128) : block q := by
  fin_cases q
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
  · exact block89
  · exact block90
  · exact block91
  · exact block92
  · exact block93
  · exact block94
  · exact block95
  · exact block96
  · exact block97
  · exact block98
  · exact block99
  · exact block100
  · exact block101
  · exact block102
  · exact block103
  · exact block104
  · exact block105
  · exact block106
  · exact block107
  · exact block108
  · exact block109
  · exact block110
  · exact block111
  · exact block112
  · exact block113
  · exact block114
  · exact block115
  · exact block116
  · exact block117
  · exact block118
  · exact block119
  · exact block120
  · exact block121
  · exact block122
  · exact block123
  · exact block124
  · exact block125
  · exact block126
  · exact block127

theorem covers (c : BitVec 15) (h : passes c) : recorded c := by
  let q : Fin 128 := ⟨c.toNat / 256, by
    have hc := c.isLt
    change c.toNat < 32768 at hc
    omega⟩
  let r : Fin 256 := ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩
  have eq : BitVec.ofNat 15 (q.val * 256 + r.val) = c := by
    rw [show q.val * 256 + r.val = c.toNat by dsimp [q, r]; omega]
    simp
  have cert := all_blocks q r
  rw [eq] at cert
  exact cert h

end CycleEnumeration
