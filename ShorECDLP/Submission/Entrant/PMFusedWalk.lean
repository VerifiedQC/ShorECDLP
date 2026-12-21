import ShorECDLP.Submission.Entrant.WideBank8
import ShorECDLP.Submission.Entrant.YBlinding

set_option Elab.async false

section MergePart_Env460Walk
section
set_option maxRecDepth 100000

namespace ShorECDLP.Entrant.Env460Walk

/-- Free-form DP envelope (balanced `if` tree, `O(log S)` lookups). -/
def env460PostW (i : Nat) : Nat :=
  if 455 ≤ i then 2 else
  (if i < 326 then (if i < 134 then (if i < 84 then (if i < 59 then (if i < 47 then (if i < 41 then (if i < 38 then (if i < 37 then 258 else 257) else (if i < 39 then 256 else 255)) else (if i < 44 then (if i < 42 then 254 else 253) else (if i < 45 then 252 else 251))) else (if i < 53 then (if i < 50 then (if i < 49 then 250 else 249) else (if i < 52 then 248 else 247)) else (if i < 56 then (if i < 55 then 246 else 245) else (if i < 58 then 244 else 243)))) else (if i < 72 then (if i < 66 then (if i < 63 then (if i < 61 then 242 else 241) else (if i < 64 then 240 else 239)) else (if i < 69 then (if i < 67 then 238 else 237) else (if i < 70 then 236 else 235))) else (if i < 78 then (if i < 75 then (if i < 74 then 234 else 233) else (if i < 77 then 232 else 231)) else (if i < 81 then (if i < 80 then 230 else 229) else (if i < 83 then 228 else 227))))) else (if i < 109 then (if i < 97 then (if i < 91 then (if i < 88 then (if i < 86 then 226 else 225) else (if i < 89 then 224 else 223)) else (if i < 94 then (if i < 92 then 222 else 221) else (if i < 95 then 220 else 219))) else (if i < 103 then (if i < 100 then (if i < 98 then 218 else 217) else (if i < 102 then 216 else 215)) else (if i < 106 then (if i < 105 then 214 else 213) else (if i < 108 then 212 else 211)))) else (if i < 122 then (if i < 116 then (if i < 112 then (if i < 111 then 210 else 209) else (if i < 114 then 208 else 207)) else (if i < 119 then (if i < 117 then 206 else 205) else (if i < 120 then 204 else 203))) else (if i < 128 then (if i < 125 then (if i < 123 then 202 else 201) else (if i < 126 then 200 else 199)) else (if i < 131 then (if i < 130 then 198 else 197) else (if i < 133 then 196 else 195)))))) else (if i < 184 then (if i < 159 then (if i < 147 then (if i < 140 then (if i < 137 then (if i < 136 then 194 else 193) else (if i < 139 then 192 else 191)) else (if i < 144 then (if i < 142 then 190 else 189) else (if i < 145 then 188 else 187))) else (if i < 153 then (if i < 150 then (if i < 148 then 186 else 185) else (if i < 151 then 184 else 183)) else (if i < 156 then (if i < 154 then 182 else 181) else (if i < 158 then 180 else 179)))) else (if i < 171 then (if i < 165 then (if i < 162 then (if i < 161 then 178 else 177) else (if i < 164 then 176 else 175)) else (if i < 168 then (if i < 167 then 174 else 173) else (if i < 170 then 172 else 171))) else (if i < 178 then (if i < 175 then (if i < 173 then 170 else 169) else (if i < 176 then 168 else 167)) else (if i < 181 then (if i < 179 then 166 else 165) else (if i < 182 then 164 else 163))))) else (if i < 209 then (if i < 196 then (if i < 190 then (if i < 187 then (if i < 185 then 162 else 161) else (if i < 188 then 160 else 159)) else (if i < 193 then (if i < 192 then 158 else 157) else (if i < 195 then 156 else 155))) else (if i < 202 then (if i < 199 then (if i < 198 then 154 else 153) else (if i < 201 then 152 else 151)) else (if i < 205 then (if i < 204 then 150 else 149) else (if i < 207 then 148 else 147)))) else (if i < 318 then (if i < 314 then (if i < 212 then (if i < 210 then 146 else 145) else (if i < 213 then 144 else 143)) else (if i < 316 then (if i < 315 then 142 else 141) else (if i < 317 then 140 else 139))) else (if i < 322 then (if i < 320 then (if i < 319 then 138 else 137) else (if i < 321 then 136 else 135)) else (if i < 324 then (if i < 323 then 134 else 133) else (if i < 325 then 132 else 131))))))) else (if i < 390 then (if i < 358 then (if i < 342 then (if i < 334 then (if i < 330 then (if i < 328 then (if i < 327 then 130 else 129) else (if i < 329 then 128 else 127)) else (if i < 332 then (if i < 331 then 126 else 125) else (if i < 333 then 124 else 123))) else (if i < 338 then (if i < 336 then (if i < 335 then 122 else 121) else (if i < 337 then 120 else 119)) else (if i < 340 then (if i < 339 then 118 else 117) else (if i < 341 then 116 else 115)))) else (if i < 350 then (if i < 346 then (if i < 344 then (if i < 343 then 114 else 113) else (if i < 345 then 112 else 111)) else (if i < 348 then (if i < 347 then 110 else 109) else (if i < 349 then 108 else 107))) else (if i < 354 then (if i < 352 then (if i < 351 then 106 else 105) else (if i < 353 then 104 else 103)) else (if i < 356 then (if i < 355 then 102 else 101) else (if i < 357 then 100 else 99))))) else (if i < 374 then (if i < 366 then (if i < 362 then (if i < 360 then (if i < 359 then 98 else 97) else (if i < 361 then 96 else 95)) else (if i < 364 then (if i < 363 then 94 else 93) else (if i < 365 then 92 else 91))) else (if i < 370 then (if i < 368 then (if i < 367 then 90 else 89) else (if i < 369 then 88 else 87)) else (if i < 372 then (if i < 371 then 86 else 85) else (if i < 373 then 84 else 83)))) else (if i < 382 then (if i < 378 then (if i < 376 then (if i < 375 then 82 else 81) else (if i < 377 then 80 else 79)) else (if i < 380 then (if i < 379 then 78 else 77) else (if i < 381 then 76 else 75))) else (if i < 386 then (if i < 384 then (if i < 383 then 74 else 73) else (if i < 385 then 72 else 71)) else (if i < 388 then (if i < 387 then 70 else 69) else (if i < 389 then 68 else 67)))))) else (if i < 422 then (if i < 406 then (if i < 398 then (if i < 394 then (if i < 392 then (if i < 391 then 66 else 65) else (if i < 393 then 64 else 63)) else (if i < 396 then (if i < 395 then 62 else 61) else (if i < 397 then 60 else 59))) else (if i < 402 then (if i < 400 then (if i < 399 then 58 else 57) else (if i < 401 then 56 else 55)) else (if i < 404 then (if i < 403 then 54 else 53) else (if i < 405 then 52 else 51)))) else (if i < 414 then (if i < 410 then (if i < 408 then (if i < 407 then 50 else 49) else (if i < 409 then 48 else 47)) else (if i < 412 then (if i < 411 then 46 else 45) else (if i < 413 then 44 else 43))) else (if i < 418 then (if i < 416 then (if i < 415 then 42 else 41) else (if i < 417 then 40 else 39)) else (if i < 420 then (if i < 419 then 38 else 37) else (if i < 421 then 36 else 35))))) else (if i < 438 then (if i < 430 then (if i < 426 then (if i < 424 then (if i < 423 then 34 else 33) else (if i < 425 then 32 else 31)) else (if i < 428 then (if i < 427 then 30 else 29) else (if i < 429 then 28 else 27))) else (if i < 434 then (if i < 432 then (if i < 431 then 26 else 25) else (if i < 433 then 24 else 23)) else (if i < 436 then (if i < 435 then 22 else 21) else (if i < 437 then 20 else 19)))) else (if i < 446 then (if i < 442 then (if i < 440 then (if i < 439 then 18 else 17) else (if i < 441 then 16 else 15)) else (if i < 444 then (if i < 443 then 14 else 13) else (if i < 445 then 12 else 11))) else (if i < 450 then (if i < 448 then (if i < 447 then 10 else 9) else (if i < 449 then 8 else 7)) else (if i < 452 then (if i < 451 then 6 else 5) else (if i < 453 then 4 else (if i < 454 then 3 else 2)))))))))

theorem env460PostW_inner : ∀ i < 454, 3 ≤ env460PostW i := by decide +kernel
theorem env460PostW_bounds : ∀ i < 455, 2 ≤ env460PostW i ∧ env460PostW i ≤ 258 ∧ env460PostW i ≤ 455 - i + 1 := by decide +kernel
theorem env460PostW_step : ∀ i < 455, 1 ≤ i → env460PostW i ≤ env460PostW (i - 1) ∧ env460PostW (i - 1) ≤ env460PostW i + 1 := by decide +kernel

end ShorECDLP.Entrant.Env460Walk
end

section
namespace ShorECDLP.Entrant.Env460Walk
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier
open MappedCompressed CompressedFieldSupport ECDSAAdd.Secp256k1 DirectSkywalk
open ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Arithmetic.CompressedPointDialog
open ECDSAAdd.ShorPort ECDSAAdd.Entrant MappedCompressed.LaneA
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

private theorem envClear_counts_aux (a b c : Wire) :
    ECDSAAdd.toffoliCount (skywalkTerminalClear a b c) = 0 ∧
    ECDSAAdd.measurementCount (skywalkTerminalClear a b c) = 0 ∧
    ECDSAAdd.Challenge.gateSlots (skywalkTerminalClear a b c) = 3 :=
  ⟨rfl, rfl, rfl⟩

attribute [local irreducible] Nat.iterate
  ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount ECDSAAdd.renameProgram
  History5.encode History5.decode swapRegisters
  NativeFirstDirect.forward NativeFirstKnown.inverse
  SkywalkTrace.trace SkywalkTrace.next

theorem base_ne (a b : Nat) (h : a ≠ b) : base a ≠ base b :=
  fun e => h (MappedCompressed.base_injective e)

/-! ### 1. Polymorphic early-stopping + bit-width-envelope Skywalk schedule (`EnvWidths` / `EnvSchedule`) -/

structure EnvWidths where
  S : Nat
  hS_lo : 280 ≤ S
  hS_hi : S ≤ 512
  postW : Nat → Nat
  hPost0 : postW 0 = 258
  hPostLast : postW (S - 1) = 2
  hPost_inner : ∀ i, i + 1 < S → 3 ≤ postW i
  hPost_bounds : ∀ i, i < S →
    2 ≤ postW i ∧ postW i ≤ 258 ∧ postW i ≤ S - i + 1
  hPost_step : ∀ i, 1 ≤ i → i < S →
    postW i ≤ postW (i - 1) ∧ postW (i - 1) ≤ postW i + 1

def EnvWidths.stageW (E : EnvWidths) (i : Nat) : Nat :=
  if i = 0 then 258 else E.postW (i - 1)

def EnvWidths.preW (E : EnvWidths) (i : Nat) : Nat := E.stageW i

theorem EnvWidths.S_bounds (E : EnvWidths) : 280 ≤ E.S ∧ E.S ≤ 512 :=
  ⟨E.hS_lo, E.hS_hi⟩

theorem EnvWidths.width_bounds (E : EnvWidths) (i : Nat) (hi : i < E.S) :
    3 ≤ E.preW i ∧ 2 ≤ E.postW i ∧ E.postW i ≤ E.preW i ∧ E.preW i ≤ E.postW i + 1 ∧
    E.preW i ≤ 258 ∧ E.preW i ≤ E.S - i + 2 ∧ E.postW i = E.stageW (i + 1) := by
  have hb := E.hPost_bounds i hi
  have hS := E.S_bounds
  by_cases h0 : i = 0
  · subst h0
    have hp0 := E.hPost0
    have hs1 : E.stageW (0 + 1) = E.postW 0 := by simp [EnvWidths.stageW]
    have hpre0 : E.preW 0 = 258 := by simp [EnvWidths.preW, EnvWidths.stageW]
    omega
  · have hstep := E.hPost_step i (by omega) hi
    have hprev := E.hPost_bounds (i - 1) (by omega)
    have hinner := E.hPost_inner (i - 1) (by omega)
    have hpre : E.preW i = E.postW (i - 1) := by simp [EnvWidths.preW, EnvWidths.stageW, h0]
    have hs1 : E.stageW (i + 1) = E.postW i := by simp [EnvWidths.stageW]
    omega

theorem EnvWidths.stageW_one (E : EnvWidths) : E.stageW 1 = 258 := by
  simp [EnvWidths.stageW, E.hPost0]

theorem EnvWidths.stageW_last (E : EnvWidths) : E.stageW E.S = 2 := by
  have hS := E.S_bounds
  have hne : E.S ≠ 0 := by omega
  simp only [EnvWidths.stageW, hne, if_false]
  exact E.hPostLast

def GoodStackW (E : EnvWidths) (x : Nat) : Prop :=
  (ECDSAAdd.SkywalkNat.step^[E.S] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 ∧
  ∀ i, 1 ≤ i → i < E.S → E.postW i < E.preW i → E.postW i < E.S - i + 1 →
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u +
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (E.postW i - 1)

def GoodStackW512 (E : EnvWidths) (x : Nat) : Prop :=
  (ECDSAAdd.SkywalkNat.step^[E.S] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 ∧
  ∀ i, 1 ≤ i → i < E.S → E.postW i < E.preW i →
    E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1) →
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u +
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (E.postW i - 1)

theorem goodStackW_to_512 {E : EnvWidths} {x : Nat} (h : GoodStackW E x) : GoodStackW512 E x :=
  ⟨h.1, fun i h1 hi hd hlt => h.2 i h1 hi hd (by split_ifs at hlt <;> omega)⟩

structure EnvSchedule where
  nGroups : Nat
  rem : Nat := 0
  hRem : rem < 5 := by decide
  hGroups_pos : 55 ≤ nGroups
  hGroups_le : nGroups + (if rem = 0 then 0 else 1) ≤ 100
  postW : Nat → Nat
  hPost0 : postW 0 = 258
  hPostLast : postW (5 * (nGroups + 1) + rem - 1) = 2
  hPost_inner : ∀ i, i + 1 < 5 * (nGroups + 1) + rem → 3 ≤ postW i
  hPost_bounds : ∀ i, i < 5 * (nGroups + 1) + rem →
    2 ≤ postW i ∧ postW i ≤ 258 ∧ postW i ≤ 5 * (nGroups + 1) + rem - i + 1
  hPost_step : ∀ i, 1 ≤ i → i < 5 * (nGroups + 1) + rem →
    postW i ≤ postW (i - 1) ∧ postW (i - 1) ≤ postW i + 1

def EnvSchedule.S (E : EnvSchedule) : Nat := 5 * (E.nGroups + 1) + E.rem

def EnvSchedule.lastGroup (E : EnvSchedule) : Nat :=
  if E.rem = 0 then E.nGroups else E.nGroups + 1

def EnvSchedule.lastSteps (E : EnvSchedule) : Nat :=
  if E.rem = 0 then 5 else E.rem

def EnvSchedule.Spack (E : EnvSchedule) : Nat := 5 * (E.lastGroup + 1)

def EnvSchedule.stageW (E : EnvSchedule) (i : Nat) : Nat :=
  if i = 0 then 258 else E.postW (i - 1)

def EnvSchedule.preW (E : EnvSchedule) (i : Nat) : Nat := E.stageW i

theorem EnvSchedule.S_bounds (E : EnvSchedule) : 280 ≤ E.S ∧ E.S ≤ 505 := by
  have h1 := E.hGroups_pos; have h2 := E.hGroups_le; have h3 := E.hRem
  unfold EnvSchedule.S; split_ifs at h2 <;> omega

theorem EnvSchedule.lastGroup_bounds (E : EnvSchedule) : 55 ≤ E.lastGroup ∧ E.lastGroup ≤ 100 := by
  have h1 := E.hGroups_pos; have h2 := E.hGroups_le
  unfold EnvSchedule.lastGroup; split_ifs at h2 ⊢ <;> omega

theorem EnvSchedule.lastSteps_bounds (E : EnvSchedule) : 1 ≤ E.lastSteps ∧ E.lastSteps ≤ 5 := by
  have h3 := E.hRem
  unfold EnvSchedule.lastSteps; split_ifs <;> omega

theorem EnvSchedule.S_eq_last (E : EnvSchedule) : E.S = 5 * E.lastGroup + E.lastSteps := by
  unfold EnvSchedule.S EnvSchedule.lastGroup EnvSchedule.lastSteps; split_ifs <;> omega

theorem EnvSchedule.Spack_bounds (E : EnvSchedule) :
    E.S ≤ E.Spack ∧ E.Spack ≤ 505 ∧ E.Spack - E.S = 5 - E.lastSteps := by
  have hg := E.lastGroup_bounds; have hs := E.lastSteps_bounds; have hse := E.S_eq_last
  unfold EnvSchedule.Spack; omega

def EnvSchedule.toWidths (E : EnvSchedule) : EnvWidths where
  S := E.S
  hS_lo := E.S_bounds.1
  hS_hi := E.S_bounds.2.trans (by decide)
  postW := E.postW
  hPost0 := E.hPost0
  hPostLast := E.hPostLast
  hPost_inner := E.hPost_inner
  hPost_bounds := E.hPost_bounds
  hPost_step := E.hPost_step

theorem EnvSchedule.width_bounds (E : EnvSchedule) (i : Nat) (hi : i < E.S) :
    3 ≤ E.preW i ∧ 2 ≤ E.postW i ∧ E.postW i ≤ E.preW i ∧ E.preW i ≤ E.postW i + 1 ∧
    E.preW i ≤ 258 ∧ E.preW i ≤ E.S - i + 2 ∧ E.postW i = E.stageW (i + 1) :=
  E.toWidths.width_bounds i hi

theorem EnvSchedule.stageW_one (E : EnvSchedule) : E.stageW 1 = 258 :=
  E.toWidths.stageW_one

theorem EnvSchedule.stageW_last (E : EnvSchedule) : E.stageW E.S = 2 :=
  E.toWidths.stageW_last

def GoodStack (E : EnvSchedule) (x : Nat) : Prop :=
  (ECDSAAdd.SkywalkNat.step^[E.S] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 ∧
  ∀ i, 1 ≤ i → i < E.S → E.postW i < E.preW i → E.postW i < E.S - i + 1 →
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u +
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (E.postW i - 1)

theorem goodStack_toWidths {E : EnvSchedule} {x : Nat} (h : GoodStack E x) :
    GoodStackW E.toWidths x := h

private theorem skywalk_two_ne : (2 : ECDSAAdd.Fp) ≠ 0 := by decide

private theorem xor_phase_cancel {a b c d e : Bool} (h1 : (b ^^ c) = (d ^^ e)) (h2 : (a ^^ b) = (e ^^ d)) : a = c := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

private theorem xor_phase_eq {a b c d : Bool} (h1 : (a ^^ b) = (c ^^ d)) (h2 : c = d) : a = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem skywalkNat_step_u0 {z : ECDSAAdd.SkywalkNat.State} (h : z.u = 0) :
    ECDSAAdd.SkywalkNat.step z = z := by
  unfold ECDSAAdd.SkywalkNat.step; rw [if_pos h]

private theorem skywalkNat_step_sum_mono (z : ECDSAAdd.SkywalkNat.State) (hv : z.v % 2 = 1) :
    (ECDSAAdd.SkywalkNat.step z).u + (ECDSAAdd.SkywalkNat.step z).v ≤ z.u + z.v ∧
    z.u + z.v ≤ 2 * ((ECDSAAdd.SkywalkNat.step z).u + (ECDSAAdd.SkywalkNat.step z).v) := by
  unfold ECDSAAdd.SkywalkNat.step
  split_ifs with h0 h2 hge <;> (try dsimp only) <;> omega

private theorem skywalkNat_iter_sum_mono {x : Nat} (j i : Nat) (hji : j ≤ i) :
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u +
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v ≤
    (ECDSAAdd.SkywalkNat.step^[j] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u +
    (ECDSAAdd.SkywalkNat.step^[j] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v := by
  have hp0 : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
  clear hji
  induction d with
  | zero => simp
  | succ d ih =>
    have hval := ECDSAAdd.SkywalkNat.iter_valid (j + d) (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
    have hstep := (skywalkNat_step_sum_mono _ hval.2.1).1
    rw [show j + (d + 1) = (j + d) + 1 by omega, Function.iterate_succ_apply']
    exact hstep.trans ih

private theorem skywalkNat_terminal_tail_gen {S x k : Nat} (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hfast : (ECDSAAdd.SkywalkNat.step^[S] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0) (hk : S ≤ k) :
    (ECDSAAdd.SkywalkNat.step^[k] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 ∧
    (ECDSAAdd.SkywalkNat.step^[k] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v = 1 := by
  have hfix : ∀ d, (ECDSAAdd.SkywalkNat.step^[d] (ECDSAAdd.SkywalkNat.step^[S] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p))).u = 0 := by
    intro d; induction d with
    | zero => rw [Function.iterate_zero_apply]; exact hfast
    | succ d ih => rw [Function.iterate_succ_apply', skywalkNat_step_u0 ih]; exact ih
  have hu : (ECDSAAdd.SkywalkNat.step^[k] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 := by
    have hk' : k = (k - S) + S := by omega
    rw [hk', Function.iterate_add_apply]; exact hfix (k - S)
  have hp0 : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  have hval := ECDSAAdd.SkywalkNat.iter_valid k (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hcop : x.Coprime ECDSAAdd.p :=
    (ECDSAAdd.Secp256k1.p_prime.coprime_iff_not_dvd.mpr
      (fun hd => (Nat.not_le_of_lt hx) (Nat.le_of_dvd hx0 hd))).symm
  have hg : (ECDSAAdd.SkywalkNat.step^[k] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u.gcd
      (ECDSAAdd.SkywalkNat.step^[k] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v = 1 :=
    hval.2.2.trans hcop
  rw [hu, Nat.gcd_zero_left] at hg
  exact ⟨hu, hg⟩

private theorem skywalkNat_ramp_sum {S x i : Nat} (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hfast : (ECDSAAdd.SkywalkNat.step^[S] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0) (hi : i ≤ S) :
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u +
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v ≤ 2 ^ (S - i) := by
  have hp0 : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  have hterm := skywalkNat_terminal_tail_gen hx0 hx hfast (le_refl S)
  have hback : ∀ d ≤ S,
      (ECDSAAdd.SkywalkNat.step^[S - d] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u +
      (ECDSAAdd.SkywalkNat.step^[S - d] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v ≤ 2 ^ d := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.sub_zero, hterm.1, hterm.2]; norm_num
    | succ d ih =>
      intro hd
      have hval := ECDSAAdd.SkywalkNat.iter_valid (S - (d + 1)) (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
      have hstep := (skywalkNat_step_sum_mono _ hval.2.1).2
      have hnxt : S - d = (S - (d + 1)) + 1 := by omega
      have hih := ih (by omega)
      rw [hnxt, Function.iterate_succ_apply'] at hih
      rw [pow_succ']; omega
  have heq : S - (S - i) = i := by omega
  have := hback (S - i) (by omega)
  rwa [heq] at this

private theorem env_last_drop (E : EnvWidths) (i : Nat) (hi : i < E.S) (hlt : E.postW i < 258) :
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ E.postW j = E.postW i ∧ E.postW j < E.preW j := by
  induction i with
  | zero => exact absurd hlt (by rw [E.hPost0]; omega)
  | succ i ih =>
    by_cases hdrop : E.postW (i + 1) < E.postW i
    · refine ⟨i + 1, by omega, le_refl _, rfl, ?_⟩
      simpa [EnvWidths.preW, EnvWidths.stageW] using hdrop
    · have hst := E.hPost_step (i + 1) (by omega) hi
      simp only [Nat.add_sub_cancel] at hst
      have heq : E.postW (i + 1) = E.postW i := by omega
      obtain ⟨j, hj1, hji, hjeq, hjdrop⟩ := ih (by omega) (heq ▸ hlt)
      exact ⟨j, hj1, by omega, hjeq.trans heq.symm, hjdrop⟩

private theorem skywalkNat_term511 {x : Nat} (hx0 : 0 < x) (hx : x < ECDSAAdd.p) :
    (ECDSAAdd.SkywalkNat.step^[511] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 := by
  have hp0 : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  have hplt : ECDSAAdd.p < 2 ^ 256 := by norm_num [ECDSAAdd.p]
  have hcop : x.Coprime ECDSAAdd.p :=
    (ECDSAAdd.Secp256k1.p_prime.coprime_iff_not_dvd.mpr
      (fun hd => (Nat.not_le_of_lt hx) (Nat.le_of_dvd hx0 hd))).symm
  exact (ECDSAAdd.SkywalkNat.terminates_511 ECDSAAdd.p x hp0 hx0 hpodd hplt hx hcop).1

private theorem env_sum_bound (E : EnvWidths) {x : Nat} (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgood : GoodStackW512 E x) (i : Nat) (hi1 : 1 ≤ i) (hi : i < E.S) :
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u +
    (ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v ≤ 2 ^ (E.postW i - 1) := by
  have hb := E.width_bounds i hi
  by_cases h258 : E.postW i = 258
  · have hmono := skywalkNat_iter_sum_mono (x := x) 0 i (by omega)
    rw [Function.iterate_zero_apply] at hmono
    have hxp : x + ECDSAAdd.p < 2 ^ 257 := by
      have hp : ECDSAAdd.p < 2 ^ 256 := by norm_num [ECDSAAdd.p]
      omega
    have hinit : (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p).u + (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p).v = x + ECDSAAdd.p := rfl
    rw [h258]; omega
  · by_cases hramp : E.postW i = E.S - i + 1
    · have hr := skywalkNat_ramp_sum hx0 hx hgood.1 (by omega : i ≤ E.S)
      rw [hramp, show E.S - i + 1 - 1 = E.S - i by omega]; exact hr
    · by_cases hramp511 : E.S = 512 ∧ E.postW i = 512 - i
      · have hle509 : i ≤ 509 := by
          by_contra hgt
          have h10_11 : i = 510 ∨ i = 511 := by omega
          rcases h10_11 with rfl | rfl
          · have h3 := E.hPost_inner 510 (by omega); omega
          · have h2 := E.hPostLast; rw [hramp511.1] at h2; omega
        have hr := skywalkNat_ramp_sum (S := 511) (i := i) hx0 hx (skywalkNat_term511 hx0 hx) (by omega)
        rw [hramp511.2, show 512 - i - 1 = 511 - i by omega]; exact hr
      · have hlt_cut : E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1) := by
          have hpb := E.hPost_bounds i hi; split_ifs with h512 <;> omega
        obtain ⟨j, hj1, hji, hjeq, hjdrop⟩ := env_last_drop E i hi (by omega)
        have hjlt : E.postW j < (if E.S = 512 then 512 - j else E.S - j + 1) := by
          split_ifs at hlt_cut ⊢ <;> omega
        have hgd := hgood.2 j hj1 (by omega) hjdrop hjlt
        have hmono := skywalkNat_iter_sum_mono (x := x) j i hji
        rw [← hjeq]; omega

private theorem env_iter_fit (E : EnvWidths) {x : Nat} (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgood : GoodStackW512 E x) (i : Nat) (hi1 : 1 ≤ i) (hi : i < E.S) :
    let ri := SkywalkTrace.next^[i] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int))
    let w := E.postW i
    (ri.a + ri.b) % 2 = 1 ∧
    -((2 ^ (w - 1) : Nat) : Int) ≤ (SkywalkRails.route ri.a ri.b).1 / 2 ∧
    (SkywalkRails.route ri.a ri.b).1 / 2 < ((2 ^ (w - 1) : Nat) : Int) ∧
    -((2 ^ (w - 1) : Nat) : Int) ≤ (SkywalkRails.route ri.a ri.b).2 ∧
    (SkywalkRails.route ri.a ri.b).2 < ((2 ^ (w - 1) : Nat) : Int) ∧
    (ri.a % 2 ≠ 0 → -((2 ^ (w - 1) : Nat) : Int) ≤ ri.a ∧ ri.a < ((2 ^ (w - 1) : Nat) : Int)) ∧
    (ri.a % 2 = 0 → -((2 ^ (w - 1) : Nat) : Int) ≤ ri.b ∧ ri.b < ((2 ^ (w - 1) : Nat) : Int)) ∧
    -((2 ^ (w - 1) : Nat) : Int) ≤ (SkywalkRails.step ri).k ∧
    (SkywalkRails.step ri).k < ((2 ^ (w - 1) : Nat) : Int) := by
  have hp0 : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  have hval := ECDSAAdd.SkywalkNat.iter_valid i (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hsum := env_sum_bound E hx0 hx hgood i hi1 hi
  have hb := E.width_bounds i hi
  obtain ⟨G, S, henc⟩ := SkywalkTrace.iter_encoded i false false (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  set z := ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
  change SkywalkTrace.next^[i] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) =
    SkywalkRails.encode G S (z.u : Int) (z.v : Int) at henc
  dsimp only
  rw [henc]
  have hpar : ((SkywalkRails.encode G S (z.u : Int) (z.v : Int)).a +
      (SkywalkRails.encode G S (z.u : Int) (z.v : Int)).b) % 2 = 1 :=
    SkywalkRails.encode_odd_sum G S (z.u : Int) (z.v : Int) (by exact_mod_cast hval.2.1)
  have hpow2 : 2 ≤ 2 ^ (E.postW i - 1) ∧ 2 ^ (E.postW i - 1) % 2 = 0 := by
    have he : E.postW i - 1 = (E.postW i - 2) + 1 := by omega
    rw [he, pow_succ]
    have hpos : 1 ≤ 2 ^ (E.postW i - 2) := Nat.one_le_two_pow
    omega
  have hstrict_lt : z.u < 2 ^ (E.postW i - 1) ∧ z.v < 2 ^ (E.postW i - 1) := by
    have hv_pos : 1 ≤ z.v := hval.1
    have hu_lt : z.u < 2 ^ (E.postW i - 1) := by omega
    have hv_lt : z.v < 2 ^ (E.postW i - 1) := by
      by_cases hu0 : z.u = 0
      · have hvo := hval.2.1; omega
      · omega
    exact ⟨hu_lt, hv_lt⟩
  have hsum_even : z.u % 2 = 0 → z.u + z.v < 2 ^ (E.postW i - 1) := by
    intro hu2; have hvo := hval.2.1; omega
  have hk_fit : -((2 ^ (E.postW i - 1) : Nat) : Int) ≤ (SkywalkRails.step (SkywalkRails.encode G S (z.u : Int) (z.v : Int))).k ∧
      (SkywalkRails.step (SkywalkRails.encode G S (z.u : Int) (z.v : Int))).k < ((2 ^ (E.postW i - 1) : Nat) : Int) := by
    have hnext_eq : SkywalkTrace.next (SkywalkRails.encode G S (z.u : Int) (z.v : Int)) =
        SkywalkTrace.next^[i + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) := by
      rw [← henc]
      exact (Function.iterate_succ_apply' SkywalkTrace.next i (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int))).symm
    set z' := ECDSAAdd.SkywalkNat.step^[i + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    obtain ⟨G', S', henc'⟩ := SkywalkTrace.iter_encoded (i + 1) false false (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
    change SkywalkTrace.next^[i + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) =
      SkywalkRails.encode G' S' (z'.u : Int) (z'.v : Int) at henc'
    have hsum'_lt : z'.u + z'.v < 2 ^ (E.postW i - 1) := by
      by_cases h258 : E.postW i = 258
      · have hmono : z'.u + z'.v ≤ (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p).u + (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p).v := by
          have hm := skywalkNat_iter_sum_mono (x := x) 0 (i + 1) (by omega)
          rwa [Function.iterate_zero_apply] at hm
        have hxp : x + ECDSAAdd.p < 2 ^ 257 := by
          have hp : ECDSAAdd.p < 2 ^ 256 := by norm_num [ECDSAAdd.p]
          omega
        have hinit : (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p).u + (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p).v = x + ECDSAAdd.p := rfl
        rw [h258]; omega
      · by_cases hramp : E.postW i = E.S - i + 1
        · have hr : z'.u + z'.v ≤ 2 ^ (E.S - (i + 1)) :=
            skywalkNat_ramp_sum hx0 hx hgood.1 (by omega : i + 1 ≤ E.S)
          have hpos : 1 ≤ 2 ^ (E.S - (i + 1)) := Nat.one_le_two_pow
          have hpw : 2 ^ (E.postW i - 1) = 2 * 2 ^ (E.S - (i + 1)) := by
            rw [show E.postW i - 1 = (E.S - (i + 1)) + 1 by omega, pow_succ']
          omega
        · by_cases hramp511 : E.S = 512 ∧ E.postW i = 512 - i
          · have hle509 : i ≤ 509 := by
              by_contra hgt
              have h10_11 : i = 510 ∨ i = 511 := by omega
              rcases h10_11 with rfl | rfl
              · have h3 := E.hPost_inner 510 (by omega); omega
              · have h2 := E.hPostLast; rw [hramp511.1] at h2; omega
            have hr : z'.u + z'.v ≤ 2 ^ (511 - (i + 1)) :=
              skywalkNat_ramp_sum (S := 511) hx0 hx (skywalkNat_term511 hx0 hx) (by omega)
            have hpos : 1 ≤ 2 ^ (511 - (i + 1)) := Nat.one_le_two_pow
            have hpw : 2 ^ (E.postW i - 1) = 2 * 2 ^ (511 - (i + 1)) := by
              rw [hramp511.2, show 512 - i - 1 = (511 - (i + 1)) + 1 by omega, pow_succ']
            omega
          · have hlt_cut : E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1) := by
              have hpb := E.hPost_bounds i hi; split_ifs with h512 <;> omega
            obtain ⟨j, hj1, hji, hjeq, hjdrop⟩ := env_last_drop E i hi (by omega)
            have hjlt : E.postW j < (if E.S = 512 then 512 - j else E.S - j + 1) := by
              split_ifs at hlt_cut ⊢ <;> omega
            have hgd := hgood.2 j hj1 (by omega) hjdrop hjlt
            have hmono : z'.u + z'.v ≤
                (ECDSAAdd.SkywalkNat.step^[j] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u +
                (ECDSAAdd.SkywalkNat.step^[j] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v :=
              skywalkNat_iter_sum_mono (x := x) j (i + 1) (by omega)
            rw [← hjeq]; omega
    have hsum'_int : (z'.u : Int) + (z'.v : Int) < ((2 ^ (E.postW i - 1) : Nat) : Int) := by exact_mod_cast hsum'_lt
    have hkb : (SkywalkRails.step (SkywalkRails.encode G S (z.u : Int) (z.v : Int))).k =
        (SkywalkRails.encode G' S' (z'.u : Int) (z'.v : Int)).b := by
      have h1 : (SkywalkTrace.next (SkywalkRails.encode G S (z.u : Int) (z.v : Int))).b =
          (SkywalkRails.step (SkywalkRails.encode G S (z.u : Int) (z.v : Int))).k := by
        simp only [SkywalkTrace.next, SkywalkRails.railsOf]
      rw [← h1, hnext_eq]; exact congrArg SkywalkRails.State.b henc'
    rw [hkb]
    cases G' <;> cases S' <;> simp only [SkywalkRails.encode, SkywalkRails.signed, if_true, if_false, Bool.false_eq_true] <;> omega
  refine ⟨hpar, ?_⟩
  cases G <;> cases S <;> (
    have hkf := hk_fit
    simp only [SkywalkRails.encode, SkywalkRails.signed, SkywalkRails.route, SkywalkRails.odd,
      if_true, if_false, Bool.false_eq_true, decide_eq_true_eq]
    by_cases hu2 : z.u % 2 = 0
    · have hlt := hsum_even hu2
      have hvo := hval.2.1
      split_ifs <;> refine ⟨by omega, by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩, hkf⟩
    · have hvo := hval.2.1
      split_ifs <;> refine ⟨by omega, by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩, hkf⟩)

/-! ### 2. Envelope tick layouts, forward/reverse stacks, terminal clear, and stage simulation -/

def envTickLayout (E : EnvWidths) (w : Nat → Wire) (i : Nat) : SkywalkIntegerLayout :=
  let n := E.preW i
  { a0 := w i, b0 := w 770, ext := w (i + n), history := w (1028 + i),
    previous := w (skywalkPoolPreviousId i), aSign := w (i + n - 1), bSign := w (770 + n - 1),
    aMid := wireBlock w (i + 1) (n - 2), bMid := wireBlock w 771 (n - 2),
    carry := wireBlock w 1540 (n - 1) }

private theorem env_blockLast (w : Nat → Wire) (start count : Nat) (hc : 0 < count) :
    wireBlock w start (count - 1) ++ [w (start + count - 1)] = wireBlock w start count := by
  have h := wireBlock_append w start (count - 1) 1
  have one : wireBlock w (start + (count - 1)) 1 = [w (start + (count - 1))] := by simp [wireBlock, List.range']
  rw [one] at h
  simpa only [show start + (count - 1) = start + count - 1 by omega, show count - 1 + 1 = count by omega] using h

private theorem env_blockFirst (w : Nat → Wire) (start count : Nat) (hc : 0 < count) :
    w start :: wireBlock w (start + 1) (count - 1) = wireBlock w start count := by
  have h := wireBlock_append w start 1 (count - 1)
  have one : wireBlock w start 1 = [w start] := by simp [wireBlock, List.range']
  rw [one] at h
  simpa only [show 1 + (count - 1) = count by omega, List.singleton_append] using h

private theorem env_blockPrefix (w : Nat → Wire) (start len n : Nat) (hn : n ≤ len) :
    (wireBlock w start len).take n = wireBlock w start n := by
  have h := wireBlock_append w start n (len - n)
  rw [show n + (len - n) = len by omega] at h
  rw [← h]
  simpa only [wireBlock_length] using (List.take_left : (wireBlock w start n ++ wireBlock w (start + n) (len - n)).take (wireBlock w start n).length = wireBlock w start n)

private theorem env_blockDrop (w : Nat → Wire) (start len n : Nat) (hn : n ≤ len) :
    (wireBlock w start len).drop n = wireBlock w (start + n) (len - n) := by
  have h := wireBlock_append w start n (len - n)
  rw [show n + (len - n) = len by omega] at h
  rw [← h]
  simpa only [wireBlock_length] using (List.drop_left : (wireBlock w start n ++ wireBlock w (start + n) (len - n)).drop (wireBlock w start n).length = wireBlock w (start + n) (len - n))

theorem envTickLayout_views (E : EnvWidths) (w : Nat → Wire) (i : Nat) (hi : i < E.S) :
    (envTickLayout E w i).ah = wireBlock w (i + 1) (E.preW i - 1) ∧
    (envTickLayout E w i).bh = wireBlock w 771 (E.preW i - 1) ∧
    (envTickLayout E w i).a = wireBlock w i (E.preW i) ∧
    (envTickLayout E w i).b = wireBlock w 770 (E.preW i) ∧
    (envTickLayout E w i).half = wireBlock w (i + 1) (E.preW i) := by
  have hb := E.width_bounds i hi
  have hah : (envTickLayout E w i).ah = wireBlock w (i + 1) (E.preW i - 1) := by
    have h := env_blockLast w (i + 1) (E.preW i - 1) (by omega)
    change wireBlock w (i + 1) (E.preW i - 2) ++ [w (i + E.preW i - 1)] = _
    simpa only [show (E.preW i - 1) - 1 = E.preW i - 2 by omega,
      show (i + 1) + (E.preW i - 1) - 1 = i + E.preW i - 1 by omega] using h
  have hbh : (envTickLayout E w i).bh = wireBlock w 771 (E.preW i - 1) := by
    have h := env_blockLast w 771 (E.preW i - 1) (by omega)
    change wireBlock w 771 (E.preW i - 2) ++ [w (770 + E.preW i - 1)] = _
    simpa only [show (E.preW i - 1) - 1 = E.preW i - 2 by omega,
      show 771 + (E.preW i - 1) - 1 = 770 + E.preW i - 1 by omega] using h
  have ha : (envTickLayout E w i).a = wireBlock w i (E.preW i) := by
    rw [SkywalkIntegerLayout.a, hah]; exact env_blockFirst w i _ (by omega)
  have hbb : (envTickLayout E w i).b = wireBlock w 770 (E.preW i) := by
    rw [SkywalkIntegerLayout.b, hbh]; exact env_blockFirst w 770 _ (by omega)
  have hhalf : (envTickLayout E w i).half = wireBlock w (i + 1) (E.preW i) := by
    rw [SkywalkIntegerLayout.half, hah]
    have h := env_blockLast w (i + 1) (E.preW i) (by omega)
    simpa only [show (i + 1) + E.preW i - 1 = i + E.preW i by omega] using h
  exact ⟨hah, hbh, ha, hbb, hhalf⟩

theorem envTickLayout_valid (E : EnvWidths) (w : Nat → Wire) (i : Nat) (hi : i < E.S)
    (hn : (skywalkPoolWires w).Nodup) : (envTickLayout E w i).Valid := by
  have hb := E.width_bounds i hi
  have hS := E.S_bounds
  have hv := envTickLayout_views E w i hi
  refine ⟨by simp [envTickLayout, wireBlock_length], ?_, ?_⟩
  · rw [hv.1]; simp [envTickLayout, wireBlock_length]
  · have hids : (envTickLayout E w i).wires =
        ([skywalkPoolPreviousId i, 1028 + i, i + E.preW i, i, 770] ++
         List.range' (i + 1) (E.preW i - 1) ++
         List.range' 771 (E.preW i - 1) ++
         List.range' 1540 (E.preW i - 1)).map w := by
      rw [SkywalkIntegerLayout.wires, hv.1, hv.2.1]
      simp only [envTickLayout, wireBlock,
        List.map_cons, List.map_append, List.cons_append, List.nil_append, List.append_assoc]
    rw [hids]
    have hnd_ids : ([skywalkPoolPreviousId i, 1028 + i, i + E.preW i, i, 770] ++
         List.range' (i + 1) (E.preW i - 1) ++
         List.range' 771 (E.preW i - 1) ++
         List.range' 1540 (E.preW i - 1)).Nodup := by
      have hprev : skywalkPoolPreviousId i = if i = 0 then 1797 else i - 1 := rfl
      simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_append, List.mem_range'_1, not_or, not_false_eq_true, and_true, List.nodup_nil]
      refine ⟨⟨⟨⟨?_, ?_, ?_, ?_⟩, List.nodup_range', ?_⟩, List.nodup_range', ?_⟩, List.nodup_range', ?_⟩
      all_goals (try intro a ha b hb; try simp only [List.mem_cons, List.mem_append, List.mem_range'_1, List.not_mem_nil, or_false] at ha hb)
      all_goals (rw [hprev] at *; split_ifs at * <;> omega)
    have hlt : ∀ k ∈ ([skywalkPoolPreviousId i, 1028 + i, i + E.preW i, i, 770] ++
         List.range' (i + 1) (E.preW i - 1) ++
         List.range' 771 (E.preW i - 1) ++
         List.range' 1540 (E.preW i - 1)), k < 1798 := by
      intro k hk
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hk
      have hprev : skywalkPoolPreviousId i = if i = 0 then 1797 else i - 1 := rfl
      rw [hprev] at hk; split_ifs at hk <;> omega
    exact List.Nodup.map_on (fun a ha b hb he => skywalkPool_index_inj w hn a b (hlt a ha) (hlt b hb) he) hnd_ids

theorem envTickLayout_mem (E : EnvWidths) (w : Nat → Wire) (i : Nat) (hi : i < E.S) (q : Wire)
    (hq : q ∈ (envTickLayout E w i).wires) :
    ∃ k, q = w k ∧
      (k = skywalkPoolPreviousId i ∨ (i ≤ k ∧ k ≤ i + E.preW i) ∨
       (770 ≤ k ∧ k < 770 + E.preW i) ∨ k = 1028 + i ∨ (1540 ≤ k ∧ k < 1540 + (E.preW i - 1))) := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_views E w i hi
  rw [SkywalkIntegerLayout.wires, hv.1, hv.2.1] at hq
  simp only [envTickLayout, wireBlock, List.mem_cons, List.mem_append, List.mem_map, List.mem_range'_1] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · exact ⟨skywalkPoolPreviousId i, rfl, Or.inl rfl⟩
  · exact ⟨1028 + i, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact ⟨i + E.preW i, rfl, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
  · exact ⟨i, rfl, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
  · exact ⟨770, rfl, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
  · exact ⟨k, rfl, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
  · exact ⟨k, rfl, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
  · exact ⟨k, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩

private theorem envTickLayout_half_b_nodup (E : EnvWidths) (w : Nat → Wire) (i : Nat) (hi : i < E.S)
    (hn : (skywalkPoolWires w).Nodup) :
    (envTickLayout E w i).half.Nodup ∧ (envTickLayout E w i).b.Nodup := by
  have hb := E.width_bounds i hi
  have hS := E.S_bounds
  have hviews := envTickLayout_views E w i hi
  rw [hviews.2.2.2.2, hviews.2.2.2.1]
  refine ⟨List.Nodup.map_on (fun a ha b hb' he => ?_) List.nodup_range',
          List.Nodup.map_on (fun a ha b hb' he => ?_) List.nodup_range'⟩
  · simp only [List.mem_range'_1] at ha hb'
    exact skywalkPool_index_inj w hn a b (by omega) (by omega) he
  · simp only [List.mem_range'_1] at ha hb'
    exact skywalkPool_index_inj w hn a b (by omega) (by omega) he

def envTickARelease (E : EnvWidths) (w : Nat → Wire) (i : Nat) : CompactSkywalkSignReleaseLayout :=
  compactSkywalkSignWord (envTickLayout E w i).half (E.postW i)

def envTickBRelease (E : EnvWidths) (w : Nat → Wire) (i : Nat) : CompactSkywalkSignReleaseLayout :=
  compactSkywalkSignWord (envTickLayout E w i).b (E.postW i)

def envTickCleanup (E : EnvWidths) (w : Nat → Wire) (i : Nat) : ECDSAAdd.Program :=
  compactSkywalkSignRelease (envTickARelease E w i) ++ compactSkywalkSignRelease (envTickBRelease E w i)

def envTickExpand (E : EnvWidths) (w : Nat → Wire) (i : Nat) : ECDSAAdd.Program :=
  compactSkywalkSignExpand (envTickBRelease E w i) ++ compactSkywalkSignExpand (envTickARelease E w i)

def envTickF (E : EnvWidths) (w : Nat → Wire) (i : Nat) : ECDSAAdd.Program :=
  let L := envTickLayout E w i
  if E.postW i < E.preW i then
    W.repairedRoute L ++ skywalkSignedHalf L.aSign L.ext ++
      narrowSignedRecord (narrowSkywalkRecordLayout L (E.postW i)) (E.postW i) ++
      [.CX L.previous L.a0] ++ envTickCleanup E w i
  else
    narrowSkywalkTick L (E.postW i) ++ envTickCleanup E w i

def envTickR (E : EnvWidths) (w : Nat → Wire) (i : Nat) : ECDSAAdd.Program :=
  envTickExpand E w i ++ W.ReverseCarry.receiverUntick (envTickLayout E w i) (E.postW i)


/-! ### Pure `par = false` Forward/Reverse OB5 Walk Definitions & Count Sums -/

def envForwardLogical (E : EnvWidths) (w : Nat → Wire) (i : Nat) : Nat → ECDSAAdd.Program
  | 0 => []
  | n + 1 => envTickF E w i ++ History5.packAfter w i ++ envForwardLogical E w (i + 1) n

def envForwardOB5 (E : EnvWidths) (i : Nat) : Nat → ECDSAAdd.Program
  | 0 => []
  | n + 1 => ECDSAAdd.renameProgram (OB5.sig i) (envTickF E base i ++ History5.packAfter base i) ++
      envForwardOB5 E (i + 1) n

def envReverseLogical (E : EnvWidths) (w : Nat → Wire) (i : Nat) : Nat → ECDSAAdd.Program
  | 0 => []
  | n + 1 => envReverseLogical E w (i + 1) n ++ History5.decodeBefore w i ++ envTickR E w i

def envReverseOB5 (E : EnvWidths) (i : Nat) : Nat → ECDSAAdd.Program
  | 0 => []
  | n + 1 => envReverseOB5 E (i + 1) n ++
      ECDSAAdd.renameProgram (OB5.sig i) (History5.decodeBefore base i ++ envTickR E base i)

def envClear (E : EnvSchedule) : ECDSAAdd.Program :=
  skywalkTerminalClear (base (E.S - 1)) (base E.S) (base 770)

def envPackLast (E : EnvSchedule) : ECDSAAdd.Program :=
  ECDSAAdd.renameProgram (OB5.sig (E.Spack - 1)) (History5.encode base (5 * E.lastGroup))

def envDecodeLast (E : EnvSchedule) : ECDSAAdd.Program :=
  ECDSAAdd.renameProgram (OB5.sig (E.Spack - 1)) (History5.decode base (5 * E.lastGroup))

def envTickFTofW (E : EnvWidths) (i : Nat) : Nat :=
  (E.preW i - 1) + (E.postW i - 1) - (if E.postW i < E.preW i then 1 else 0)

def envTickFMeasW (E : EnvWidths) (i : Nat) : Nat :=
  (E.postW i - 1) + (if E.postW i < E.preW i then 1 else 0)

def envTickRTofW (E : EnvWidths) (i : Nat) : Nat :=
  (E.preW i - 1) + (E.postW i - 2)

def envTickRMeasW (E : EnvWidths) (i : Nat) : Nat := E.postW i - 1

def envPackCount (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if History5.packDue i then 1 else 0) + envPackCount (i + 1) n

def envSumRange (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f i + envSumRange f (i + 1) n

theorem envTick_support (E : EnvWidths) (w : Nat → Wire) (i : Nat) (hi : i < E.S)
    (hn : (skywalkPoolWires w).Nodup) :
    ECDSAAdd.wires (envTickF E w i) ⊆ (envTickLayout E w i).wires.toFinset ∧
    ECDSAAdd.wires (envTickR E w i) ⊆ (envTickLayout E w i).wires.toFinset := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E w i hi hn
  have hviews := envTickLayout_views E w i hi
  have hlenH : (envTickLayout E w i).half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hlenB : (envTickLayout E w i).b.length = E.preW i := by rw [hviews.2.2.2.1, wireBlock_length]
  have hsa := compactSkywalkSignWord_support (envTickLayout E w i).half (E.postW i) (by omega) (by omega)
  have hsb := compactSkywalkSignWord_support (envTickLayout E w i).b (E.postW i) (by omega) (by omega)
  have hsubH : (envTickLayout E w i).half.toFinset ⊆ (envTickLayout E w i).wires.toFinset := by
    intro q hq; simp only [SkywalkIntegerLayout.half, SkywalkIntegerLayout.wires, List.mem_toFinset, List.mem_cons, List.mem_append] at hq ⊢; tauto
  have hsubB : (envTickLayout E w i).b.toFinset ⊆ (envTickLayout E w i).wires.toFinset := by
    intro q hq; simp only [SkywalkIntegerLayout.b, SkywalkIntegerLayout.wires, List.mem_toFinset, List.mem_cons, List.mem_append] at hq ⊢; tauto
  have hcl : ECDSAAdd.wires (envTickCleanup E w i) ⊆ (envTickLayout E w i).wires.toFinset := by
    simp only [envTickCleanup, envTickARelease, envTickBRelease, ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨hsa.1.trans hsubH, hsb.1.trans hsubB⟩
  have hex : ECDSAAdd.wires (envTickExpand E w i) ⊆ (envTickLayout E w i).wires.toFinset := by
    simp only [envTickExpand, envTickARelease, envTickBRelease, ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨hsb.2.trans hsubB, hsa.2.trans hsubH⟩
  have hn_sub := (narrowSkywalkTick_wires_subset (envTickLayout E w i) hv (E.postW i) (by omega) (by omega)).1
  have hr_sub := W.ReverseCarry.receiverUntick_support (envTickLayout E w i) (E.postW i) hv (by omega) (by omega)
  constructor
  · by_cases hdrop : E.postW i < E.preW i
    · have hpos : 0 < (envTickLayout E w i).aMid.length := by simp [envTickLayout, wireBlock_length]; omega
      have hrep := W.repairedRoute_support (envTickLayout E w i) hv hpos
      simp only [narrowSkywalkTick, ECDSAAdd.wires_append, Finset.union_subset_iff] at hn_sub
      simp only [envTickF, if_pos hdrop, ECDSAAdd.wires_append, Finset.union_subset_iff]
      tauto
    · simp only [envTickF, if_neg hdrop, ECDSAAdd.wires_append, Finset.union_subset_iff]
      exact ⟨hn_sub, hcl⟩
  · simp only [envTickR, ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨hex, hr_sub⟩

theorem envTick_counts (E : EnvWidths) (w : Nat → Wire) (i : Nat) (hi : i < E.S)
    (hn : (skywalkPoolWires w).Nodup) :
    ECDSAAdd.toffoliCount (envTickF E w i) = envTickFTofW E i ∧
    ECDSAAdd.measurementCount (envTickF E w i) = envTickFMeasW E i ∧
    ECDSAAdd.toffoliCount (envTickR E w i) = envTickRTofW E i ∧
    ECDSAAdd.measurementCount (envTickR E w i) = envTickRMeasW E i := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E w i hi hn
  have hviews := envTickLayout_views E w i hi
  have hlenH : (envTickLayout E w i).half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hlenAh : (envTickLayout E w i).ah.length = E.preW i - 1 := by rw [hviews.1, wireBlock_length]
  have hlenAmid : (envTickLayout E w i).aMid.length = E.preW i - 2 := by simp [envTickLayout, wireBlock_length]
  have hca := compactSkywalkSignRelease_counts (envTickARelease E w i)
  have hcb := compactSkywalkSignRelease_counts (envTickBRelease E w i)
  have hnt := narrowSkywalkTick_counts (envTickLayout E w i) hv (E.postW i) (by omega) (by omega)
  have hru := W.ReverseCarry.receiverUntick_counts (envTickLayout E w i) (E.postW i) hv (by omega) (by omega)
  have hclT : ECDSAAdd.toffoliCount (envTickCleanup E w i) = 0 := by
    simp only [envTickCleanup, ECDSAAdd.toffoliCount_append, hca.1, hcb.1]
  have hclM : ECDSAAdd.measurementCount (envTickCleanup E w i) = 0 := by
    simp only [envTickCleanup, ECDSAAdd.measurementCount_append, hca.2.1, hcb.2.1]
  have hexT : ECDSAAdd.toffoliCount (envTickExpand E w i) = 0 := by
    simp only [envTickExpand, ECDSAAdd.toffoliCount_append, hca.2.2.1, hcb.2.2.1]
  have hexM : ECDSAAdd.measurementCount (envTickExpand E w i) = 0 := by
    simp only [envTickExpand, ECDSAAdd.measurementCount_append, hca.2.2.2, hcb.2.2.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hdrop : E.postW i < E.preW i
    · have hrep := W.repairedRoute_counts (envTickLayout E w i) hv
      have hsr := narrowSignedRecord_counts (narrowSkywalkRecordLayout (envTickLayout E w i) (E.postW i)) (E.postW i)
        (narrowSkywalkRecord_widths (envTickLayout E w i) hv (E.postW i) (by omega) (by omega))
      have hsh := skywalkSignedHalf_counts (envTickLayout E w i).aSign (envTickLayout E w i).ext
      simp only [envTickF, envTickFTofW, if_pos hdrop, ECDSAAdd.toffoliCount_append, hrep.1, hsh.1, hsr.1, hclT, hlenAmid]
      have hcx : ECDSAAdd.toffoliCount [.CX (envTickLayout E w i).previous (envTickLayout E w i).a0] = 0 := by
        simp only [ECDSAAdd.toffoliCount]
      rw [hcx]; omega
    · simp only [envTickF, envTickFTofW, if_neg hdrop, ECDSAAdd.toffoliCount_append, hnt.1, hclT, hlenAh]; omega
  · by_cases hdrop : E.postW i < E.preW i
    · have hrep := W.repairedRoute_counts (envTickLayout E w i) hv
      have hsr := narrowSignedRecord_counts (narrowSkywalkRecordLayout (envTickLayout E w i) (E.postW i)) (E.postW i)
        (narrowSkywalkRecord_widths (envTickLayout E w i) hv (E.postW i) (by omega) (by omega))
      have hsh := skywalkSignedHalf_counts (envTickLayout E w i).aSign (envTickLayout E w i).ext
      simp only [envTickF, envTickFMeasW, if_pos hdrop, ECDSAAdd.measurementCount_append, hrep.2, hsh.2, hsr.2.1, hclM]
      have hcx : ECDSAAdd.measurementCount [.CX (envTickLayout E w i).previous (envTickLayout E w i).a0] = 0 := by
        simp only [ECDSAAdd.measurementCount]
      rw [hcx]; omega
    · simp only [envTickF, envTickFMeasW, if_neg hdrop, ECDSAAdd.measurementCount_append, hnt.2.1, hclM]
  · simp only [envTickR, envTickRTofW, ECDSAAdd.toffoliCount_append, hexT, hru.1, hlenAh]; omega
  · simp only [envTickR, envTickRMeasW, ECDSAAdd.measurementCount_append, hexM, hru.2]; omega

theorem envTick_physical (E : EnvWidths) (w : Nat → Wire) (i : Nat) (hi : i < E.S)
    (hn : (skywalkPoolWires w).Nodup) :
    ECDSAAdd.Arithmetic.GatePhysical (envTickF E w i) ∧
    ECDSAAdd.Arithmetic.GatePhysical (envTickR E w i) := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E w i hi hn
  have hviews := envTickLayout_views E w i hi
  have hlenH : (envTickLayout E w i).half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hlenB : (envTickLayout E w i).b.length = E.preW i := by rw [hviews.2.2.2.1, wireBlock_length]
  obtain ⟨hndH, hndB⟩ := envTickLayout_half_b_nodup E w i hi hn
  have hpa := ECDSAAdd.Arithmetic.compactSigns_physical (envTickARelease E w i)
    (compactSkywalkSignWord_valid _ _ (by omega) (by omega) hndH)
  have hpb := ECDSAAdd.Arithmetic.compactSigns_physical (envTickBRelease E w i)
    (compactSkywalkSignWord_valid _ _ (by omega) (by omega) hndB)
  have hnt := ECDSAAdd.Arithmetic.narrowTicks_physical (envTickLayout E w i) (E.postW i) hv (by omega) (by omega)
  have hru := W.ReverseCarry.receiverUntick_physical (envTickLayout E w i) (E.postW i) hv (by omega) (by omega)
  constructor
  · by_cases hdrop : E.postW i < E.preW i
    · set L := envTickLayout E w i
      let t := L.bMid.getD (L.bMid.length - 1) 0
      have hposB : 0 < L.bMid.length := by simp [L, envTickLayout, wireBlock_length]; omega
      have tmem : t ∈ L.bMid := W.repair_member_getD L.bMid (L.bMid.length - 1) (by omega)
      have ab : L.aSign ≠ L.bSign := by
        intro he; have h := List.nodup_iff_count.mp hv.nodup L.aSign
        simp only [SkywalkIntegerLayout.wires, SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh,
          List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h
        simp [← he] at h; omega
      have hat : L.aSign ≠ t := by
        intro he; have pos := List.count_pos_iff.mpr (he.symm ▸ tmem)
        have h := List.nodup_iff_count.mp hv.nodup L.aSign
        simp only [SkywalkIntegerLayout.wires, SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh,
          List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h; omega
      have bt : L.bSign ≠ t := by
        intro he; have pos := List.count_pos_iff.mpr (he.symm ▸ tmem)
        have h := List.nodup_iff_count.mp hv.nodup L.bSign
        simp only [SkywalkIntegerLayout.wires, SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh,
          List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h; omega
      have hrep : ECDSAAdd.Arithmetic.GatePhysical (W.signRepair L.aSign L.bSign L.previous t) := by
        simp [W.signRepair, ECDSAAdd.Arithmetic.GatePhysical, ECDSAAdd.RecordedQuantum.PhysicalInstr, ProperGate,
          ab, ab.symm, hat, hat.symm, bt, bt.symm]
      have hlow := swapRegisters_physical L.a0 L.aMid L.bMid (W.repair_mid_nodup L hv)
      have hnt1 := hnt.1
      simp only [narrowSkywalkTick, skywalkRoute, gatePhysical_append] at hnt1
      simp only [envTickF, if_pos hdrop, envTickCleanup, W.repairedRoute, W.repairedSwap, gatePhysical_append]
      exact ⟨⟨⟨⟨⟨⟨hlow, hrep⟩, hnt1.1.1.1.2⟩, hnt1.1.1.2⟩, hnt1.1.2⟩, hnt1.2⟩, ⟨hpa.1, hpb.1⟩⟩
    · simp only [envTickF, if_neg hdrop, envTickCleanup, gatePhysical_append]
      exact ⟨hnt.1, hpa.1, hpb.1⟩
  · simp only [envTickR, envTickExpand, gatePhysical_append]
    exact ⟨⟨hpb.2, hpa.2⟩, hru⟩

theorem envTick_gateSlots_le (E : EnvWidths) (w : Nat → Wire) (i : Nat) (hi : i < E.S)
    (hn : (skywalkPoolWires w).Nodup) :
    ECDSAAdd.Challenge.gateSlots (envTickF E w i) ≤ 6004 ∧
    ECDSAAdd.Challenge.gateSlots (envTickR E w i) ≤ 6000 := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E w i hi hn
  have hviews := envTickLayout_views E w i hi
  have hlenAh : (envTickLayout E w i).ah.length = E.preW i - 1 := by rw [hviews.1, wireBlock_length]
  have hlenH : (envTickLayout E w i).half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hlenB : (envTickLayout E w i).b.length = E.preW i := by rw [hviews.2.2.2.1, wireBlock_length]
  have hnt := ECDSAAdd.Baselines.narrowTick_gateSlots_le (envTickLayout E w i) (E.postW i)
  rw [hlenAh, hlenH, hlenB] at hnt
  have hcl : ECDSAAdd.Challenge.gateSlots (envTickCleanup E w i) ≤ 516 := by
    simp only [envTickCleanup, envTickARelease, envTickBRelease, compactSkywalkSignRelease,
      compactSkywalkSignWord, ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.signComplement_gateSlots,
      List.length_drop, hlenH, hlenB]; omega
  have hex : ECDSAAdd.Challenge.gateSlots (envTickExpand E w i) ≤ 516 := by
    simp only [envTickExpand, envTickARelease, envTickBRelease, compactSkywalkSignExpand,
      compactSkywalkSignWord, ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.signComplement_gateSlots,
      List.length_drop, hlenH, hlenB]; omega
  have hru := W.ReverseCarry.receiverUntick_slots (envTickLayout E w i) (E.postW i) hv (by omega) (by omega)
  constructor
  · by_cases hdrop : E.postW i < E.preW i
    · have hrep : ECDSAAdd.Challenge.gateSlots (W.signRepair (envTickLayout E w i).aSign (envTickLayout E w i).bSign
          (envTickLayout E w i).previous ((envTickLayout E w i).bMid.getD ((envTickLayout E w i).bMid.length - 1) 0)) = 7 := rfl
      have hsub : ECDSAAdd.Challenge.gateSlots (envTickF E w i) ≤
          ECDSAAdd.Challenge.gateSlots (narrowSkywalkTick (envTickLayout E w i) (E.postW i) ++ envTickCleanup E w i) + 4 := by
        simp only [envTickF, if_pos hdrop, narrowSkywalkTick, skywalkRoute, W.repairedRoute, W.repairedSwap,
          ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.swapRegisters_gateSlots, hrep]
        simp only [SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh, List.length_append, List.length_singleton,
          hv.mids, Nat.min_self]; omega
      simp only [ECDSAAdd.Challenge.gateSlots_append] at hsub; omega
    · simp only [envTickF, if_neg hdrop, ECDSAAdd.Challenge.gateSlots_append]; omega
  · simp only [envTickR, ECDSAAdd.Challenge.gateSlots_append]; omega

/-! ### 3. Stage invariant (`EnvStage`), forward simulation, and exact reverse roundtrip -/

def EnvStage (E : EnvWidths) (w : Nat → Wire) (r : SkywalkRails.State) (i : Nat) (s : BasisState) : Prop :=
  let ri := SkywalkTrace.next^[i] r
  signedRegValue (wireBlock w i (E.stageW i)) s = ri.a ∧
  signedRegValue (wireBlock w 770 (E.stageW i)) s = ri.b ∧
  s (w (skywalkPoolPreviousId i)) = ri.g ∧
  (∀ j, j < i → s (w j) = (SkywalkTrace.code (SkywalkTrace.next^[j] r)).1 ∧
                s (w (1028 + j)) = (SkywalkTrace.code (SkywalkTrace.next^[j] r)).2) ∧
  (∀ j, i ≤ j → j < 512 → s (w (j + 258)) = false ∧ s (w (1028 + j)) = false) ∧
  ECDSAAdd.regValue (wireBlock w 1540 257) s = 0 ∧
  s (w 1797) = false ∧
  (∀ q ∈ wireBlock w (i + E.stageW i) (258 - E.stageW i), s q = false) ∧
  (∀ q ∈ wireBlock w (770 + E.stageW i) (258 - E.stageW i), s q = false)

theorem envStage_of_first (E : EnvWidths) (w : Nat → Wire) (r : SkywalkRails.State) (s : BasisState)
    (h : SkywalkIntegerStage w r 1 s) : EnvStage E w r 1 s := by
  have h1 := E.stageW_one
  refine ⟨by simpa only [h1, skywalkPoolA] using h.1,
    by simpa only [h1, skywalkPoolB] using h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
    by intro q hq; rw [h1] at hq; simp [wireBlock] at hq,
    by intro q hq; rw [h1] at hq; simp [wireBlock] at hq⟩

private theorem envStage_local_input (E : EnvWidths) (w : Nat → Wire) (r : SkywalkRails.State)
    (i : Nat) (hi1 : 1 ≤ i) (hi : i < E.S) (s : BasisState) (hs : EnvStage E w r i s) :
    SkywalkIntegerInput (envTickLayout E w i)
      (SkywalkTrace.next^[i] r).a (SkywalkTrace.next^[i] r).b (SkywalkTrace.next^[i] r).g s := by
  have hb := E.width_bounds i hi
  have hS := E.S_bounds
  have hviews := envTickLayout_views E w i hi
  refine ⟨by rw [hviews.2.2.1]; exact hs.1, by rw [hviews.2.2.2.1]; exact hs.2.1, hs.2.2.1, ?_, ?_, ?_⟩
  · change s (w (i + E.preW i)) = false
    by_cases h258 : E.preW i = 258
    · rw [h258]; exact (hs.2.2.2.2.1 i (le_refl i) (by omega)).1
    · exact hs.2.2.2.2.2.2.2.1 (w (i + E.preW i)) (List.mem_map.mpr ⟨i + E.preW i, by simp only [List.mem_range'_1]; unfold EnvWidths.preW at *; omega, rfl⟩)
  · exact (hs.2.2.2.2.1 i (le_refl i) (by omega)).2
  · apply (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hk
    exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hs.2.2.2.2.2.1 (w k)
      (List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩)

private theorem envTickF_eq_narrow (E : EnvWidths) (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x i : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p) (hgood : GoodStackW512 E x)
    (hi1 : 1 ≤ i) (hi : i < E.S) (s : ECDSAAdd.State) (m : List Bool)
    (hs : EnvStage E w (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) i s.basis) :
    ∃ m' : List Bool,
      ECDSAAdd.run (envTickF E w i) m s =
        ECDSAAdd.run (narrowSkywalkTick (envTickLayout E w i) (E.postW i) ++ envTickCleanup E w i) m' s := by
  by_cases hdrop : E.postW i < E.preW i
  · let L := envTickLayout E w i
    let r := SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)
    let ri := SkywalkTrace.next^[i] r
    let z := ECDSAAdd.SkywalkNat.step^[i] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    have hb := E.width_bounds i hi
    have hv := envTickLayout_valid E w i hi hn
    have hin := envStage_local_input E w r i hi1 hi s.basis hs
    have hfit := env_iter_fit E hx0 hx hgood i hi1 hi
    have hpos : 0 < L.aMid.length := by simp [L, envTickLayout, wireBlock_length]; omega
    have hposB : 0 < L.bMid.length := by rw [← hv.mids]; exact hpos
    have hlenA : (L.a0 :: L.aMid).length = E.postW i := by simp [L, envTickLayout, wireBlock_length]; omega
    have hlenB : (L.b0 :: L.bMid).length = E.postW i := by simp [L, envTickLayout, wireBlock_length]; omega
    have sa : s.basis L.aSign = SkywalkRails.neg ri.a := by
      have v := signedRegValue_sign (L.a0 :: L.aMid) L.aSign s.basis
      change s.basis L.aSign = SkywalkRails.neg (signedRegValue L.a s.basis) at v
      rw [hin.1] at v; exact v
    have sb : s.basis L.bSign = SkywalkRails.neg ri.b := by
      have v := signedRegValue_sign (L.b0 :: L.bMid) L.bSign s.basis
      change s.basis L.bSign = SkywalkRails.neg (signedRegValue L.b s.basis) at v
      rw [hin.2.1] at v; exact v
    have hp0 : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
    have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
    obtain ⟨G, S, henc⟩ := SkywalkTrace.iter_encoded i false false (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
    change ri = SkywalkRails.encode G S (z.u : Int) (z.v : Int) at henc
    have hprev : s.basis L.previous = G := by
      have h1 : s.basis L.previous = ri.g := hin.2.2.1
      rw [h1, henc]; cases G <;> rfl
    have henc_signs : SkywalkRails.neg ri.a = (G && SkywalkRails.neg (SkywalkRails.signed S (z.u : Int))) ∧
        SkywalkRails.neg ri.b = (!G && SkywalkRails.neg (SkywalkRails.signed S (z.u : Int))) := by
      have hval := ECDSAAdd.SkywalkNat.iter_valid i (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
      have hvp : 0 < (z.v : Int) := by exact_mod_cast hval.1
      have huv_nn : ¬ ((z.u : Int) + (z.v : Int) < 0) := by omega
      rw [henc]; cases G <;> cases S <;> simp [SkywalkRails.encode, SkywalkRails.signed, SkywalkRails.neg, huv_nn]
    have ha_sign : s.basis L.aSign = (s.basis L.previous && SkywalkRails.neg (SkywalkRails.signed S (z.u : Int))) := by
      rw [sa, hprev]; exact henc_signs.1
    have hb_sign : s.basis L.bSign = (!s.basis L.previous && SkywalkRails.neg (SkywalkRails.signed S (z.u : Int))) := by
      rw [sb, hprev]; exact henc_signs.2
    have hpar_a0 : s.basis L.a0 = decide (ri.a % 2 ≠ 0) := by
      have v := hin.1; change signedRegValue (L.a0 :: L.ah) s.basis = ri.a at v
      rw [signedRegValue_cons _ _ _ (by simp [SkywalkIntegerLayout.ah])] at v
      cases ha0 : s.basis L.a0 <;> simp [ha0] at v ⊢ <;> omega
    have htop : (if s.basis L.a0 then s.basis (L.aMid.getD (L.aMid.length - 1) 0)
        else s.basis (L.bMid.getD (L.bMid.length - 1) 0)) =
        (if s.basis L.a0 then s.basis L.aSign else s.basis L.bSign) := by
      have topBit (r0 : Wire) (rm : List Wire) (rs : Wire) (V : Int) (hp : 0 < rm.length)
          (hl : (r0 :: rm).length = E.postW i)
          (hv_eq : signedRegValue ((r0 :: rm) ++ [rs]) s.basis = V)
          (hlo : -((2 ^ (E.postW i - 1) : Nat) : Int) ≤ V)
          (hhi : V < ((2 ^ (E.postW i - 1) : Nat) : Int)) :
          s.basis (rm.getD (rm.length - 1) 0) = s.basis rs := by
        have hrm_len : rm.length = E.postW i - 1 := by simp at hl; omega
        have hlast : (r0 :: rm).getD ((r0 :: rm).length - 1) 0 = rm.getD (rm.length - 1) 0 := by
          have h1 : (r0 :: rm).length - 1 < (r0 :: rm).length := by simp
          have h2 : rm.length - 1 < rm.length := by omega
          rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
          have hidx : (r0 :: rm).length - 1 = (rm.length - 1) + 1 := by simp; omega
          simp only [hidx, List.getElem_cons_succ]
        rw [← hlast]
        have hcopies := compactSkywalkSignWord_copies ((r0 :: rm) ++ [rs]) (E.postW i) (by omega)
          (by simp only [List.length_append, hl, List.length_singleton]; omega) s.basis V hv_eq hlo hhi
        have hsign : (compactSkywalkSignWord ((r0 :: rm) ++ [rs]) (E.postW i)).sign =
            (r0 :: rm).getD ((r0 :: rm).length - 1) 0 := by
          simp only [compactSkywalkSignWord]
          rw [List.getD_eq_getElem _ _ (by simp [hl]; omega),
            List.getD_eq_getElem _ _ (by rw [hl]; omega),
            List.getElem_append_left (by rw [hl]; omega)]
          simp only [hl]
        have hrel : rs ∈ (compactSkywalkSignWord ((r0 :: rm) ++ [rs]) (E.postW i)).released := by
          simp only [compactSkywalkSignWord, ← hl, List.drop_left, List.mem_singleton]
        exact (hsign ▸ hcopies rs hrel).symm
      cases ha0 : s.basis L.a0
      · simp only [Bool.false_eq_true, if_false]
        have heven : ri.a % 2 = 0 := by rw [ha0] at hpar_a0; simpa using hpar_a0.symm
        have hfb := hfit.2.2.2.2.2.2.1 heven
        exact topBit L.b0 L.bMid L.bSign ri.b hposB hlenB
          (by simpa only [SkywalkIntegerLayout.b, SkywalkIntegerLayout.bh, List.cons_append] using hin.2.1) hfb.1 hfb.2
      · simp only [if_true]
        have hodd : ri.a % 2 ≠ 0 := by rw [ha0] at hpar_a0; simpa using hpar_a0.symm
        have hfa := hfit.2.2.2.2.2.1 hodd
        exact topBit L.a0 L.aMid L.aSign ri.a hpos hlenA
          (by simpa only [SkywalkIntegerLayout.a, SkywalkIntegerLayout.ah, List.cons_append] using hin.1) hfa.1 hfa.2
    have hreq := W.repairedRoute_eq L hv hpos s (m.take 1) (SkywalkRails.neg (SkywalkRails.signed S (z.u : Int)))
      ha_sign hb_sign htop
    have hmc_rep : ECDSAAdd.measurementCount (W.repairedRoute L) = 1 := (W.repairedRoute_counts L hv).2
    have hmc_route : ECDSAAdd.measurementCount (skywalkRoute L.a0 L.b0 L.ah L.bh) = 0 :=
      (skywalkRoute_counts L.a0 L.b0 L.ah L.bh (L.high_lengths hv) (L.route_nodup hv)).2
    refine ⟨m.drop 1, ?_⟩
    dsimp only [L] at hreq hmc_rep hmc_route
    simp only [envTickF, if_pos hdrop, narrowSkywalkTick, List.append_assoc, ECDSAAdd.run_append,
      hmc_rep, hmc_route, List.take_zero, List.drop_zero]
    rw [hreq]
  · exact ⟨m, by simp only [envTickF, if_neg hdrop]⟩

private theorem signedRegValue_congr (r : List Wire) (s1 s2 : BasisState) (h : ∀ q ∈ r, s1 q = s2 q) :
    signedRegValue r s1 = signedRegValue r s2 := by
  simp only [signedRegValue, ECDSAAdd.Arithmetic.regValue_congr r s1 s2 h]

theorem envStage_step (E : EnvWidths) (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x i : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p) (hgood : GoodStackW512 E x)
    (hi1 : 1 ≤ i) (hi : i < E.S) :
    Triple (EnvStage E w (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) i)
      (envTickF E w i)
      (EnvStage E w (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) (i + 1)) := by
  intro s m hs
  let r := SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)
  let ri := SkywalkTrace.next^[i] r
  let L := envTickLayout E w i
  have hb := E.width_bounds i hi
  have hS := E.S_bounds
  have hv := envTickLayout_valid E w i hi hn
  have hviews := envTickLayout_views E w i hi
  have hin := envStage_local_input E w r i hi1 hi s.basis hs
  have hfit := env_iter_fit E hx0 hx hgood i hi1 hi
  obtain ⟨m', heqF⟩ := envTickF_eq_narrow E w hn x i hx0 hx hgood hi1 hi s m hs
  rw [heqF, ECDSAAdd.run_append]
  set m1 := m'.take (ECDSAAdd.measurementCount (narrowSkywalkTick L (E.postW i)))
  set m2 := m'.drop (ECDSAAdd.measurementCount (narrowSkywalkTick L (E.postW i)))
  set u := ECDSAAdd.run (narrowSkywalkTick L (E.postW i)) m1 s
  have hlenH : L.half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hlenB : L.b.length = E.preW i := by rw [hviews.2.2.2.1, wireBlock_length]
  have htick := narrowSkywalkTick_spec L hv (E.postW i) (by omega) (by omega) ri.a ri.b ri.g
    hfit.1 hfit.2.1 hfit.2.2.1 hfit.2.2.2.1 hfit.2.2.2.2.1 s m1 hin
  have hu_ph : u.phase = s.phase := htick.1
  have hu_out : SkywalkIntegerOutput L ri.a ri.b ri.g u.basis := htick.2
  obtain ⟨hndH, hndB⟩ := envTickLayout_half_b_nodup E w i hi hn
  have ht_step_h : (SkywalkRails.step ri).h = (SkywalkRails.route ri.a ri.b).1 / 2 := rfl
  have hca_cnt := compactSkywalkSignRelease_counts (envTickARelease E w i)
  have hcb_cnt := compactSkywalkSignRelease_counts (envTickBRelease E w i)
  have hrelA := compactSkywalkSignWord_release L.half (E.postW i) (by omega) (by omega) hndH u
    (m2.take (ECDSAAdd.measurementCount (compactSkywalkSignRelease (envTickARelease E w i))))
    (SkywalkRails.step ri).h hu_out.1 (ht_step_h ▸ hfit.2.1) (ht_step_h ▸ hfit.2.2.1)
  set v := ECDSAAdd.run (compactSkywalkSignRelease (envTickARelease E w i))
    (m2.take (ECDSAAdd.measurementCount (compactSkywalkSignRelease (envTickARelease E w i)))) u
  have hdisj_dropA_B : ∀ q ∈ L.b, q ∉ L.half.drop (E.postW i) := by
    intro q hqb hqa
    have hqa' := List.mem_of_mem_drop hqa
    rw [hviews.2.2.2.1] at hqb; rw [hviews.2.2.2.2] at hqa'
    obtain ⟨j1, hj1, rfl⟩ := List.mem_map.mp hqb; obtain ⟨j2, hj2, he⟩ := List.mem_map.mp hqa'
    simp only [List.mem_range'_1] at hj1 hj2
    have := skywalkPool_index_inj w hn j2 j1 (by omega) (by omega) he; omega
  have hdisj_dropB_H : ∀ q ∈ L.half, q ∉ L.b.drop (E.postW i) := by
    intro q hqa hqb
    have hqb' := List.mem_of_mem_drop hqb
    rw [hviews.2.2.2.2] at hqa; rw [hviews.2.2.2.1] at hqb'
    obtain ⟨j1, hj1, rfl⟩ := List.mem_map.mp hqa; obtain ⟨j2, hj2, he⟩ := List.mem_map.mp hqb'
    simp only [List.mem_range'_1] at hj1 hj2
    have := skywalkPool_index_inj w hn j2 j1 (by omega) (by omega) he; omega
  have hv_b : signedRegValue L.b v.basis = (SkywalkRails.step ri).k := by
    rw [signedRegValue_congr L.b v.basis u.basis (fun q hq => hrelA.2.2.2 q (hdisj_dropA_B q hq))]
    exact hu_out.2.1
  have hrelB := compactSkywalkSignWord_release L.b (E.postW i) (by omega) (by omega) hndB v
    (m2.drop (ECDSAAdd.measurementCount (compactSkywalkSignRelease (envTickARelease E w i))))
    (SkywalkRails.step ri).k hv_b (hfit.2.2.2.2.2.2.2.1) (hfit.2.2.2.2.2.2.2.2)
  set out := ECDSAAdd.run (compactSkywalkSignRelease (envTickBRelease E w i))
    (m2.drop (ECDSAAdd.measurementCount (compactSkywalkSignRelease (envTickARelease E w i)))) v
  have hout_eq : ECDSAAdd.run (envTickCleanup E w i) m2 u = out := by
    simp only [envTickCleanup, ECDSAAdd.run_append, out, v]
  rw [hout_eq]
  -- Wire preservation helper for `out` vs `u` and `s`:
  have hout_u (q : Wire) (ha : q ∉ L.half.drop (E.postW i)) (hb' : q ∉ L.b.drop (E.postW i)) :
      out.basis q = u.basis q :=
    (hrelB.2.2.2 q hb').trans (hrelA.2.2.2 q ha)
  have hdropA_eq : L.half.drop (E.postW i) = wireBlock w (i + 1 + E.postW i) (E.preW i - E.postW i) := by
    rw [hviews.2.2.2.2]; exact env_blockDrop w (i + 1) (E.preW i) (E.postW i) hb.2.2.1
  have hdropB_eq : L.b.drop (E.postW i) = wireBlock w (770 + E.postW i) (E.preW i - E.postW i) := by
    rw [hviews.2.2.2.1]; exact env_blockDrop w 770 (E.preW i) (E.postW i) hb.2.2.1
  have htakeA_eq : L.half.take (E.postW i) = wireBlock w (i + 1) (E.postW i) := by
    rw [hviews.2.2.2.2]; exact env_blockPrefix w (i + 1) (E.preW i) (E.postW i) hb.2.2.1
  have htakeB_eq : L.b.take (E.postW i) = wireBlock w 770 (E.postW i) := by
    rw [hviews.2.2.2.1]; exact env_blockPrefix w 770 (E.preW i) (E.postW i) hb.2.2.1
  have hnot_drop (k : Nat) (hk : k < 1798)
      (h1 : k < i + 1 + E.postW i ∨ i + 1 + E.preW i ≤ k)
      (h2 : k < 770 + E.postW i ∨ 770 + E.preW i ≤ k) :
      w k ∉ L.half.drop (E.postW i) ∧ w k ∉ L.b.drop (E.postW i) := by
    rw [hdropA_eq, hdropB_eq]
    constructor <;> intro hm <;> obtain ⟨j, hj, he⟩ := List.mem_map.mp hm <;> simp only [List.mem_range'_1] at hj
    · have := skywalkPool_index_inj w hn j k (by omega) hk he; omega
    · have := skywalkPool_index_inj w hn j k (by omega) hk he; omega
  have hnot_L (k : Nat) (hk : k < 1798)
      (hprev : k ≠ i - 1) (ha : k < i ∨ i + E.preW i < k)
      (hbb : k < 770 ∨ 770 + E.preW i ≤ k) (hh : k ≠ 1028 + i)
      (hc : k < 1540 ∨ 1540 + (E.preW i - 1) ≤ k) :
      out.basis (w k) = s.basis (w k) := by
    have hnd := hnot_drop k hk (by omega) (by omega)
    rw [hout_u (w k) hnd.1 hnd.2]
    refine ECDSAAdd.run_preserves_outside _ m1 s (w k) (fun hm => ?_)
    have hm' := (narrowSkywalkTick_wires_subset L hv (E.postW i) (by omega) (by omega)).1 hm
    obtain ⟨j, hj, hcases⟩ := envTickLayout_mem E w i hi (w k) (List.mem_toFinset.mp hm')
    have hjk := skywalkPool_index_inj w hn k j hk (by
      have hp : skywalkPoolPreviousId i = i - 1 := by simp [skywalkPoolPreviousId, show i ≠ 0 by omega]
      rw [hp] at hcases; omega) hj
    have hp : skywalkPoolPreviousId i = i - 1 := by simp [skywalkPoolPreviousId, show i ≠ 0 by omega]
    rw [hp] at hcases; omega
  have hnext : SkywalkTrace.next^[i + 1] r = SkywalkRails.railsOf (SkywalkRails.step ri) := by
    simp only [Function.iterate_succ_apply', SkywalkTrace.next, ri]
  refine ⟨hrelB.1.trans (hrelA.1.trans hu_ph), ?_⟩
  dsimp only [EnvStage]
  rw [hnext, ← hb.2.2.2.2.2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- signedRegValue A
    rw [← htakeA_eq, signedRegValue_congr _ out.basis v.basis (fun q hq =>
      hrelB.2.2.2 q (hdisj_dropB_H q (List.mem_of_mem_take hq)))]
    exact hrelA.2.1
  · -- signedRegValue B
    rw [← htakeB_eq]; exact hrelB.2.1
  · -- previous = g_i
    have hp : skywalkPoolPreviousId (i + 1) = i := by simp [skywalkPoolPreviousId]
    rw [hp]
    have hnd := hnot_drop i (by omega) (by omega) (by omega)
    rw [hout_u (w i) hnd.1 hnd.2]; exact hu_out.2.2.1
  · -- past tape j < i + 1
    intro j hj
    by_cases hji : j = i
    · subst hji
      have hnd1 := hnot_drop j (by omega) (by omega) (by omega)
      have hnd2 := hnot_drop (1028 + j) (by omega) (by omega) (by omega)
      rw [hout_u (w j) hnd1.1 hnd1.2, hout_u (w (1028 + j)) hnd2.1 hnd2.2]
      exact ⟨hu_out.2.2.1, hu_out.2.2.2.1⟩
    · have hlt : j < i := by omega
      have hpast := hs.2.2.2.1 j hlt
      have hg : out.basis (w j) = s.basis (w j) := by
        by_cases hlast : j = i - 1
        · subst hlast
          have hnd := hnot_drop (i - 1) (by omega) (by omega) (by omega)
          rw [hout_u (w (i - 1)) hnd.1 hnd.2]
          have hp : L.previous = w (i - 1) := by simp [L, envTickLayout, skywalkPoolPreviousId, show i ≠ 0 by omega]
          rw [← hp, hu_out.2.2.2.2.1, hin.2.2.1]
        · exact hnot_L j (by omega) hlast (by omega) (by omega) (by omega) (by omega)
      have hs' : out.basis (w (1028 + j)) = s.basis (w (1028 + j)) :=
        hnot_L (1028 + j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨hg.trans hpast.1, hs'.trans hpast.2⟩
  · -- future ext and s for i + 1 ≤ j < 512
    intro j hj1 hj2
    have hfut := hs.2.2.2.2.1 j (by omega) hj2
    exact ⟨(hnot_L (j + 258) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hfut.1,
           (hnot_L (1028 + j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hfut.2⟩
  · -- carry clean
    apply (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hk
    by_cases hused : k < 1540 + (E.preW i - 1)
    · have hnd := hnot_drop k (by omega) (by omega) (by omega)
      rw [hout_u (w k) hnd.1 hnd.2]
      exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hu_out.2.2.2.2.2 (w k)
        (List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩)
    · exact (hnot_L k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((ECDSAAdd.Arithmetic.regValue_zero _ _).mp hs.2.2.2.2.2.1 (w k)
          (List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩))
  · -- w 1797 = false
    exact (hnot_L 1797 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hs.2.2.2.2.2.2.1
  · -- cleanA at i + 1
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hk
    by_cases hcur : k < i + 1 + E.preW i
    · have hnb : w k ∉ L.b.drop (E.postW i) :=
        hdisj_dropB_H (w k) (by rw [hviews.2.2.2.2]; exact List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩)
      exact (hrelB.2.2.2 (w k) hnb).trans
        (hrelA.2.2.1 (w k) (by rw [hdropA_eq]; exact List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩))
    · rw [hnot_L k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      by_cases hlast : k = i + 258
      · subst hlast; exact (hs.2.2.2.2.1 i (le_refl i) (by omega)).1
      · exact hs.2.2.2.2.2.2.2.1 (w k) (List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; unfold EnvWidths.preW at *; omega, rfl⟩)
  · -- cleanB at i + 1
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hk
    by_cases hcur : k < 770 + E.preW i
    · exact hrelB.2.2.1 (w k) (by rw [hdropB_eq]; exact List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩)
    · rw [hnot_L k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hs.2.2.2.2.2.2.2.2 (w k) (List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; unfold EnvWidths.preW at *; omega, rfl⟩)

theorem envTickR_roundtrip (E : EnvWidths) (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x i : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p) (hgood : GoodStackW512 E x)
    (hi1 : 1 ≤ i) (hi : i < E.S) (s : ECDSAAdd.State) (m1 m2 : List Bool)
    (hs : EnvStage E w (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) i s.basis) :
    ECDSAAdd.run (envTickR E w i) m2 (ECDSAAdd.run (envTickF E w i) m1 s) = s := by
  let L := envTickLayout E w i
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E w i hi hn
  have hviews := envTickLayout_views E w i hi
  have hlenH : L.half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hlenB : L.b.length = E.preW i := by rw [hviews.2.2.2.1, wireBlock_length]
  obtain ⟨hndH, hndB⟩ := envTickLayout_half_b_nodup E w i hi hn
  obtain ⟨m1', heqF⟩ := envTickF_eq_narrow E w hn x i hx0 hx hgood hi1 hi s m1 hs
  rw [heqF, envTickR, envTickCleanup, envTickExpand]
  have hca := compactSkywalkSignRelease_counts (envTickARelease E w i)
  have hcb := compactSkywalkSignRelease_counts (envTickBRelease E w i)
  have hrtA := fun st ma mb => (compactSkywalkSignRelease_roundtrip (envTickARelease E w i)
    (compactSkywalkSignWord_valid _ _ (by omega) (by rw [hlenH]; omega) hndH) st ma mb).1
  have hrtB := fun st ma mb => (compactSkywalkSignRelease_roundtrip (envTickBRelease E w i)
    (compactSkywalkSignWord_valid _ _ (by omega) (by rw [hlenB]; omega) hndB) st ma mb).1
  have hin := envStage_local_input E w (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) i hi1 hi s.basis hs
  have hmc_ex : ECDSAAdd.measurementCount (compactSkywalkSignExpand (envTickBRelease E w i) ++
      compactSkywalkSignExpand (envTickARelease E w i)) = 0 := by
    simp only [ECDSAAdd.measurementCount_append, hca.2.2.2, hcb.2.2.2]
  rw [ECDSAAdd.run_append, hmc_ex, List.take_zero, List.drop_zero, ECDSAAdd.run_append,
    ECDSAAdd.run_append, ECDSAAdd.run_append]
  rw [hrtB, hrtA]
  exact W.ReverseCarry.receiverTick_roundtrip L hv (E.postW i) (by omega) (by omega) s
    (m1'.take (ECDSAAdd.measurementCount (narrowSkywalkTick L (E.postW i)))) m2 hin.2.2.2.2.1 hin.2.2.2.2.2


/-! ### 4. Pure `par = false` Compressed Stage (`CompressedEnvStage5`), Segment OB5 Simulation & Roundtrip -/

def CompressedEnvStage5 (E : EnvWidths) (w : Nat → Wire) (x i : Nat) (bits : BasisState) : Prop :=
  ∃ raw : ECDSAAdd.State,
    EnvStage E w (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) i raw.basis ∧
    bits = (ECDSAAdd.run (History5.encodePrefix w i) List.nil raw).basis

theorem encodePrefix_mem (n : Nat) (q : Wire) (hq : q ∈ ECDSAAdd.wires (History5.encodePrefix base n)) :
    ∃ m < n, History5.packDue m = true ∧ ∃ r : Fin 10, q = History5.historyMap base (m - 5) r := by
  induction n with
  | zero => simp [History5.encodePrefix, ECDSAAdd.wires] at hq
  | succ n ih =>
    rw [History5.encodePrefix, ECDSAAdd.wires_append, Finset.mem_union] at hq
    rcases hq with h | h
    · obtain ⟨m, hm, hd, r, rfl⟩ := ih h; exact ⟨m, by omega, hd, r, rfl⟩
    · cases hdue : History5.packDue n
      · simp [History5.packAfter, hdue, ECDSAAdd.wires] at h
      · simp only [History5.packAfter, hdue, if_true] at h
        obtain ⟨r, rfl⟩ := History5.history_gate_mem base (n - 5) _ (Or.inl rfl) q h
        exact ⟨n, by omega, hdue, r, rfl⟩

theorem encodePrefix_next_disjoint (i : Nat) (hi : i < 512) (hdue : History5.packDue i = true) (r : Fin 10) :
    History5.historyMap base (i - 5) r ∉ ECDSAAdd.wires (History5.encodePrefix base i) := by
  intro hm
  have hdi := History5.packDue_true i hdue
  obtain ⟨m, hm_lt, hdm, r', he⟩ := encodePrefix_mem i _ hm
  have hdm' := History5.packDue_true m hdm
  have hinj := MappedCompressed.base_injective he
  have hr := r.isLt; have hr' := r'.isLt
  unfold History5.historyId at hinj
  split_ifs at hinj <;> omega

theorem envStage_group_legal (E : EnvWidths) (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x i start : Nat) (hs : start + 5 ≤ i) (hi : i ≤ E.S) (s : BasisState)
    (h : EnvStage E w (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) i s) :
    MeasuredCodec5.legalAt (History5.historyMap w start) s := by
  have hp0 : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  apply (MeasuredCodec5.legalAt_iff _ _).mpr
  intro j
  have htap := h.2.2.2.1 (start + j.val) (by omega)
  have hleg := skywalkRecordedSymbol_legal x ECDSAAdd.p (start + j.val) hp0 hpodd
  have hev : History5.historyId start ⟨2 * j.val, by omega⟩ = start + j.val := by
    change (if (2 * j.val) % 2 = 0 then start + (2 * j.val) / 2 else 1028 + start + (2 * j.val) / 2) = _; split_ifs <;> omega
  have hod : History5.historyId start ⟨2 * j.val + 1, by omega⟩ = 1028 + start + j.val := by
    change (if (2 * j.val + 1) % 2 = 0 then start + (2 * j.val + 1) / 2 else 1028 + start + (2 * j.val + 1) / 2) = _; split_ifs <;> omega
  simpa only [History5.historyMap, hev, hod, Nat.add_assoc, htap.1, htap.2] using hleg

private theorem encodePrefix_disjoint_envTick (E : EnvWidths) (i : Nat) (hi1 : 1 ≤ i) (hi : i < E.S) :
    Disjoint (ECDSAAdd.wires (History5.encodePrefix base i)) (ECDSAAdd.wires (envTickF E base i)) ∧
    Disjoint (ECDSAAdd.wires (History5.encodePrefix base i)) (ECDSAAdd.wires (envTickR E base i)) := by
  have hS := E.S_bounds
  have hb := E.width_bounds i hi
  have hsub := envTick_support E base i hi MappedCompressed.base_pool_nodup
  have hdisj : Disjoint (ECDSAAdd.wires (History5.encodePrefix base i)) (envTickLayout E base i).wires.toFinset := by
    apply Finset.disjoint_left.mpr
    intro q hqp hqt
    obtain ⟨m, hm_lt, hdm, r, rfl⟩ := encodePrefix_mem i q hqp
    have hdm' := History5.packDue_true m hdm
    obtain ⟨k2, hq2, hk2⟩ := envTickLayout_mem E base i hi _ (List.mem_toFinset.mp hqt)
    have hp : skywalkPoolPreviousId i = i - 1 := by simp [skywalkPoolPreviousId, show i ≠ 0 by omega]
    rw [hp] at hk2
    have hkeq := MappedCompressed.base_injective hq2
    have hr := r.isLt; unfold History5.historyId at hkeq; split_ifs at hkeq <;> omega
  exact ⟨Disjoint.mono_right hsub.1 hdisj, Disjoint.mono_right hsub.2 hdisj⟩

theorem envStage5_step (E : EnvWidths)
    (x i : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p) (hgood : GoodStackW E x)
    (hi1 : 1 ≤ i) (hi : i < E.S) :
    Triple (CompressedEnvStage5 E base x i)
      (envTickF E base i ++ History5.packAfter base i) (CompressedEnvStage5 E base x (i + 1)) := by
  intro s m ⟨raw, hraw, hbits⟩
  have hS := E.S_bounds
  let tick := envTickF E base i
  let mt := m.take (ECDSAAdd.measurementCount tick)
  let me := m.drop (ECDSAAdd.measurementCount tick)
  let actual := ECDSAAdd.run tick mt s
  let next := ECDSAAdd.run tick List.nil raw
  have hstep := envStage_step E base MappedCompressed.base_pool_nodup x i hx0 hx (goodStackW_to_512 hgood) hi1 hi
  have hnxt := hstep raw List.nil hraw
  have hmt := hstep raw mt hraw
  have hd := (encodePrefix_disjoint_envTick E i hi1 hi).1
  have hread : ∀ q ∈ ECDSAAdd.wires tick, s.basis q = raw.basis q := fun q hq => by
    rw [hbits]; exact ECDSAAdd.run_preserves_outside _ List.nil raw q (fun he => Finset.disjoint_left.mp hd he hq)
  have hloc := ECDSAAdd.Arithmetic.run_local_increment tick s raw mt hread
  have hph : actual.phase = s.phase := by
    have hh := hloc.1; rw [hmt.1] at hh
    have hne : (actual.phase ^^ s.phase) = false := by simpa only [Bool.xor_self] using hh
    cases ha : actual.phase <;> cases hb : s.phase <;> simp_all
  have hcomm := ECDSAAdd.Arithmetic.run_disjoint_commute (History5.encodePrefix base i) tick hd List.nil List.nil raw
  have hsame := ECDSAAdd.Arithmetic.run_basis_records tick s (ECDSAAdd.run (History5.encodePrefix base i) List.nil raw) mt List.nil hbits
  have hbas : actual.basis = (ECDSAAdd.run (History5.encodePrefix base i) List.nil next).basis :=
    hsame.trans (congrArg ECDSAAdd.State.basis hcomm.symm)
  have hpackPh : (ECDSAAdd.run (History5.packAfter base i) me actual).phase = actual.phase := by
    cases hdue : History5.packDue i
    · simp only [History5.packAfter, hdue, Bool.false_eq_true, if_false, ECDSAAdd.run]
    · have hd5 := History5.packDue_true i hdue
      have hleg := envStage_group_legal E base MappedCompressed.base_pool_nodup x (i + 1) (i - 5) (by omega) (by omega) next.basis hnxt.2
      have hact : MeasuredCodec5.legalAt (History5.historyMap base (i - 5)) actual.basis := by
        apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
        have h1 : actual.basis (History5.historyMap base (i - 5) ⟨2 * j.val, by omega⟩) =
            next.basis (History5.historyMap base (i - 5) ⟨2 * j.val, by omega⟩) := by
          rw [hbas]; exact ECDSAAdd.run_preserves_outside _ List.nil next _ (encodePrefix_next_disjoint i (by omega) hdue _)
        have h2 : actual.basis (History5.historyMap base (i - 5) ⟨2 * j.val + 1, by omega⟩) =
            next.basis (History5.historyMap base (i - 5) ⟨2 * j.val + 1, by omega⟩) := by
          rw [hbas]; exact ECDSAAdd.run_preserves_outside _ List.nil next _ (encodePrefix_next_disjoint i (by omega) hdue _)
        rw [h1, h2]; exact (MeasuredCodec5.legalAt_iff _ _).mp hleg j
      simpa only [History5.packAfter, hdue, if_true] using
        History5.encode_phase base MappedCompressed.base_pool_nodup (i - 5) (by omega) actual me hact
  have hpackBits := ECDSAAdd.Arithmetic.run_basis_records (History5.packAfter base i) actual
    (ECDSAAdd.run (History5.encodePrefix base i) List.nil next) me List.nil hbas
  have hnextBits : (ECDSAAdd.run (History5.packAfter base i) me actual).basis =
      (ECDSAAdd.run (History5.encodePrefix base (i + 1)) List.nil next).basis := by
    rw [History5.encodePrefix, ECDSAAdd.run_append]
    simp only [List.take_nil, List.drop_nil]; exact hpackBits
  rw [ECDSAAdd.run_append]
  exact ⟨hpackPh.trans hph, next, hnxt.2, hnextBits⟩

theorem envForwardLogical_stage (E : EnvWidths) (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgood : GoodStackW E x) (n : Nat) :
    ∀ i, 1 ≤ i → i + n ≤ E.S → ∀ (st : ECDSAAdd.State) (ms : List Bool),
    CompressedEnvStage5 E base x i st.basis →
    (ECDSAAdd.run (envForwardLogical E base i n) ms st).phase = st.phase ∧
    CompressedEnvStage5 E base x (i + n) (ECDSAAdd.run (envForwardLogical E base i n) ms st).basis := by
  induction n with
  | zero => intro i _ _ st _ hst; simpa [envForwardLogical, ECDSAAdd.run] using hst
  | succ n ih =>
    intro i h1 hb st ms hst
    have hstep := envStage5_step E x i hx0 hx hgood h1 (by omega) st
      (ms.take (ECDSAAdd.measurementCount (envTickF E base i ++ History5.packAfter base i))) hst
    have htail := ih (i + 1) (by omega) (by omega) _
      (ms.drop (ECDSAAdd.measurementCount (envTickF E base i ++ History5.packAfter base i))) hstep.2
    have happ : ECDSAAdd.run (envForwardLogical E base i (n + 1)) ms st =
        ECDSAAdd.run (envForwardLogical E base (i + 1) n)
          (ms.drop (ECDSAAdd.measurementCount (envTickF E base i ++ History5.packAfter base i)))
          (ECDSAAdd.run (envTickF E base i ++ History5.packAfter base i)
            (ms.take (ECDSAAdd.measurementCount (envTickF E base i ++ History5.packAfter base i))) st) := by
      simp only [envForwardLogical, List.append_assoc]
      rw [show envTickF E base i ++ (History5.packAfter base i ++ envForwardLogical E base (i + 1) n) =
        (envTickF E base i ++ History5.packAfter base i) ++ envForwardLogical E base (i + 1) n by simp [List.append_assoc],
        ECDSAAdd.run_append]
    rw [happ]
    rw [show i + 1 + n = i + (n + 1) by omega] at htail
    exact ⟨htail.1.trans hstep.1, htail.2⟩

theorem envStage5_zero (E : EnvWidths) (x i : Nat) (hi1 : 1 ≤ i) (hi : i < E.S)
    (s : BasisState) (hs : CompressedEnvStage5 E base x i s) :
    s (base (1028 + i)) = false ∧ (257 ≤ i → s (base (2053 - i)) = false) := by
  obtain ⟨raw, hraw, hbits⟩ := hs
  have hS := E.S_bounds
  have hout (k : Nat) (hk : k < 1798) (h1 : i ≤ k + 1) (h2 : k < 1028 ∨ 1028 + i ≤ k + 1) :
      base k ∉ ECDSAAdd.wires (History5.encodePrefix base i) := by
    intro hm
    obtain ⟨m, hm_lt, hdm, r, he⟩ := encodePrefix_mem i (base k) hm
    have hdm' := History5.packDue_true m hdm
    have := MappedCompressed.base_injective he
    have hr := r.isLt; unfold History5.historyId at this; split_ifs at this <;> omega
  constructor
  · rw [hbits, ECDSAAdd.run_preserves_outside _ List.nil raw _ (hout (1028 + i) (by omega) (by omega) (by omega))]
    exact (hraw.2.2.2.2.1 i (le_refl i) (by omega)).2
  · intro hbig
    rw [hbits, ECDSAAdd.run_preserves_outside _ List.nil raw _ (hout (2053 - i) (by omega) (by omega) (by omega))]
    exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hraw.2.2.2.2.2.1 (base (2053 - i))
      (List.mem_map.mpr ⟨2053 - i, by simp only [List.mem_range'_1]; omega, rfl⟩)

theorem envForwardOB5_gen (E : EnvWidths) (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgood : GoodStackW E x) (n : Nat) :
    ∀ i, 1 ≤ i → i + n ≤ E.S → ∀ (t : ECDSAAdd.State) (m : List Bool),
    CompressedEnvStage5 E base x i t.basis →
    ECDSAAdd.run (envForwardOB5 E i n) m (ECDSAAdd.pullState (OB5.sig (i - 1)) t) =
      ECDSAAdd.pullState (OB5.sig (i + n - 1)) (ECDSAAdd.run (envForwardLogical E base i n) m t) := by
  have hS := E.S_bounds
  induction n with
  | zero => intro i _ _ t m _; simp only [envForwardOB5, envForwardLogical, ECDSAAdd.run, Nat.add_zero]
  | succ n ih =>
    intro i h1 hb t m ht
    have hi : i < E.S := by omega
    have hi511 : i ≤ 511 := by omega
    have hz := envStage5_zero E x i h1 hi t.basis ht
    rw [OB5.pull_step i hi511 t hz.1 hz.2]
    have hcnt := (ECDSAAdd.renameProgram_counts (OB5.sig i) (envTickF E base i ++ History5.packAfter base i)).2
    simp only [envForwardOB5, envForwardLogical, ECDSAAdd.run_append, hcnt]
    rw [OB5.run_rename i hi511]
    have ht' := (envStage5_step E x i hx0 hx hgood h1 hi t
      (m.take (ECDSAAdd.measurementCount (envTickF E base i ++ History5.packAfter base i))) ht).2
    have hstep := ih (i + 1) (by omega) (by omega) _
      (m.drop (ECDSAAdd.measurementCount (envTickF E base i ++ History5.packAfter base i))) ht'
    rw [show i + 1 - 1 = i by omega] at hstep
    rw [hstep, show i + 1 + n - 1 = i + (n + 1) - 1 by omega]
    congr 2; rw [ECDSAAdd.run_append]

theorem envForwardOB5_run (E : EnvWidths) (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgood : GoodStackW E x) (s : ECDSAAdd.State) (m : List Bool)
    (hs : SkywalkIntegerStage base (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) 1 s.basis) :
    ECDSAAdd.run (envForwardOB5 E 1 (E.S - 1)) m s =
      ECDSAAdd.pullState (OB5.sig (E.S - 1)) (ECDSAAdd.run (envForwardLogical E base 1 (E.S - 1)) m s) := by
  have hS := E.S_bounds
  have h1 : CompressedEnvStage5 E base x 1 s.basis :=
    ⟨s, envStage_of_first E base _ s.basis hs, by simp [History5.encodePrefix, History5.packAfter, History5.packDue, ECDSAAdd.run]⟩
  have h := envForwardOB5_gen E x hx0 hx hgood (E.S - 1) 1 (le_refl 1) (by omega) s m h1
  have he0 : ECDSAAdd.pullState (OB5.sig (1 - 1)) s = s := by
    apply ECDSAAdd.State.extensionality
    · rfl
    · funext q; show s.basis (OB5.sig 0 q) = s.basis q; rw [OB5.sig_zero]
  rw [he0, show 1 + (E.S - 1) - 1 = E.S - 1 by omega] at h
  exact h

theorem envReverse_roundtrip_logical (E : EnvWidths) (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgood : GoodStackW E x) (n : Nat) :
    ∀ i, 1 ≤ i → i + n ≤ E.S → ∀ (s : ECDSAAdd.State) (m1 m2 : List Bool),
    CompressedEnvStage5 E base x i s.basis →
    ECDSAAdd.run (envReverseLogical E base i n) m2 (ECDSAAdd.run (envForwardLogical E base i n) m1 s) = s := by
  have hS := E.S_bounds
  induction n with
  | zero => intro i _ _ s m1 m2 _; simp [envReverseLogical, envForwardLogical, ECDSAAdd.run]
  | succ n ih =>
    intro i h1 hb s m1 m2 hs
    have hi : i < E.S := by omega
    let stepF := envTickF E base i ++ History5.packAfter base i
    let m1a := m1.take (ECDSAAdd.measurementCount stepF)
    let m1b := m1.drop (ECDSAAdd.measurementCount stepF)
    let sMid := ECDSAAdd.run stepF m1a s
    have hmid : CompressedEnvStage5 E base x (i + 1) sMid.basis :=
      (envStage5_step E x i hx0 hx hgood h1 hi s m1a hs).2
    let m2a := m2.take (ECDSAAdd.measurementCount (envReverseLogical E base (i + 1) n))
    let m2bc := m2.drop (ECDSAAdd.measurementCount (envReverseLogical E base (i + 1) n))
    let m2b := m2bc.take (ECDSAAdd.measurementCount (History5.decodeBefore base i))
    let m2c := m2bc.drop (ECDSAAdd.measurementCount (History5.decodeBefore base i))
    have hrev_eq : ECDSAAdd.run (envReverseLogical E base i (n + 1)) m2
        (ECDSAAdd.run (envForwardLogical E base i (n + 1)) m1 s) =
      ECDSAAdd.run (envTickR E base i) m2c (ECDSAAdd.run (History5.decodeBefore base i) m2b
        (ECDSAAdd.run (envReverseLogical E base (i + 1) n) m2a
          (ECDSAAdd.run (envForwardLogical E base (i + 1) n) m1b sMid))) := by
      simp only [envForwardLogical, envReverseLogical, List.append_assoc]
      rw [show envTickF E base i ++ (History5.packAfter base i ++ envForwardLogical E base (i + 1) n) =
        stepF ++ envForwardLogical E base (i + 1) n by simp [stepF, List.append_assoc]]
      rw [ECDSAAdd.run_append, ECDSAAdd.run_append, ECDSAAdd.run_append]
    rw [hrev_eq, ih (i + 1) (by omega) (by omega) sMid m1b m2a hmid]
    obtain ⟨raw, hraw, hbits⟩ := hs
    let m1t := m1a.take (ECDSAAdd.measurementCount (envTickF E base i))
    let m1p := m1a.drop (ECDSAAdd.measurementCount (envTickF E base i))
    let u := ECDSAAdd.run (envTickF E base i) m1t s
    have hmid_split : sMid = ECDSAAdd.run (History5.packAfter base i) m1p u := by
      simp only [sMid, stepF, ECDSAAdd.run_append, m1t, m1p, u]
    rw [hmid_split]
    have hd := encodePrefix_disjoint_envTick E i h1 hi
    have hnext_raw := (envStage_step E base MappedCompressed.base_pool_nodup x i hx0 hx (goodStackW_to_512 hgood) h1 hi raw List.nil hraw).2
    have hcomm := ECDSAAdd.Arithmetic.run_disjoint_commute (History5.encodePrefix base i) (envTickF E base i) hd.1 List.nil List.nil raw
    have hsame := ECDSAAdd.Arithmetic.run_basis_records (envTickF E base i) s
      (ECDSAAdd.run (History5.encodePrefix base i) List.nil raw) m1t List.nil hbits
    have hu_bits : u.basis = (ECDSAAdd.run (History5.encodePrefix base i) List.nil (ECDSAAdd.run (envTickF E base i) List.nil raw)).basis :=
      hsame.trans (congrArg ECDSAAdd.State.basis hcomm.symm)
    have hdec_inv : ECDSAAdd.run (History5.decodeBefore base i) m2b
        (ECDSAAdd.run (History5.packAfter base i) m1p u) = u := by
      cases hdue : History5.packDue i
      · simp [History5.packAfter, History5.decodeBefore, hdue, ECDSAAdd.run]
      · have hd5 := History5.packDue_true i hdue
        have hleg := envStage_group_legal E base MappedCompressed.base_pool_nodup x (i + 1) (i - 5) (by omega) (by omega) _ hnext_raw
        have hu_leg : MeasuredCodec5.legalAt (History5.historyMap base (i - 5)) u.basis := by
          apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
          have h1' : u.basis (History5.historyMap base (i - 5) ⟨2 * j.val, by omega⟩) =
              (ECDSAAdd.run (envTickF E base i) List.nil raw).basis (History5.historyMap base (i - 5) ⟨2 * j.val, by omega⟩) := by
            rw [hu_bits]; exact ECDSAAdd.run_preserves_outside _ List.nil _ _ (encodePrefix_next_disjoint i (by omega) hdue _)
          have h2' : u.basis (History5.historyMap base (i - 5) ⟨2 * j.val + 1, by omega⟩) =
              (ECDSAAdd.run (envTickF E base i) List.nil raw).basis (History5.historyMap base (i - 5) ⟨2 * j.val + 1, by omega⟩) := by
            rw [hu_bits]; exact ECDSAAdd.run_preserves_outside _ List.nil _ _ (encodePrefix_next_disjoint i (by omega) hdue _)
          rw [h1', h2']; exact (MeasuredCodec5.legalAt_iff _ _).mp hleg j
        simp only [History5.packAfter, History5.decodeBefore, hdue, if_true]
        rw [History5.decode, History5.encode]
        exact MeasuredCodec5.roundtripAt (History5.historyMap base (i - 5))
          (History5.historyMap_injective base MappedCompressed.base_pool_nodup (i - 5) (by omega)) u m1p m2b hu_leg
    rw [hdec_inv]
    have hreadF : ∀ q ∈ ECDSAAdd.wires (envTickF E base i), s.basis q = raw.basis q := fun q hq => by
      rw [hbits]; exact ECDSAAdd.run_preserves_outside _ List.nil raw q (fun he => Finset.disjoint_left.mp hd.1 he hq)
    have hlocF := ECDSAAdd.Arithmetic.run_local_increment (envTickF E base i) s raw m1t hreadF
    let uRaw := ECDSAAdd.run (envTickF E base i) m1t raw
    have hreadR : ∀ q ∈ ECDSAAdd.wires (envTickR E base i), u.basis q = uRaw.basis q := fun q hq => by
      have hq_not_pref : q ∉ ECDSAAdd.wires (History5.encodePrefix base i) :=
        fun he => Finset.disjoint_left.mp hd.2 he hq
      have huR := ECDSAAdd.Arithmetic.run_basis_records (envTickF E base i) raw raw m1t List.nil rfl
      rw [hu_bits, ECDSAAdd.run_preserves_outside _ List.nil _ q hq_not_pref, huR]
    have hlocR := ECDSAAdd.Arithmetic.run_local_increment (envTickR E base i) u uRaw m2c hreadR
    have hrt_raw := envTickR_roundtrip E base MappedCompressed.base_pool_nodup x i hx0 hx (goodStackW_to_512 hgood) h1 hi raw m1t m2c hraw
    have hrt_ph : (ECDSAAdd.run (envTickR E base i) m2c uRaw).phase = raw.phase := congrArg ECDSAAdd.State.phase hrt_raw
    apply ECDSAAdd.State.extensionality
    · exact xor_phase_cancel hlocF.1 (hrt_ph ▸ hlocR.1)
    · funext q
      by_cases hq : q ∈ ECDSAAdd.wires (envTickF E base i) ∨ q ∈ ECDSAAdd.wires (envTickR E base i)
      · have hq_not_pref : q ∉ ECDSAAdd.wires (History5.encodePrefix base i) := by
          rcases hq with hq | hq
          · exact fun he => Finset.disjoint_left.mp hd.1 he hq
          · exact fun he => Finset.disjoint_left.mp hd.2 he hq
        have hs_raw : s.basis q = raw.basis q := by
          rw [hbits]; exact ECDSAAdd.run_preserves_outside _ List.nil raw q hq_not_pref
        have hu_uRaw : u.basis q = uRaw.basis q := by
          have huR := ECDSAAdd.Arithmetic.run_basis_records (envTickF E base i) raw raw m1t List.nil rfl
          rw [hu_bits, ECDSAAdd.run_preserves_outside _ List.nil _ q hq_not_pref, huR]
        by_cases hqr : q ∈ ECDSAAdd.wires (envTickR E base i)
        · exact (hlocR.2 q hqr).trans ((congrArg (fun st => st.basis q) hrt_raw).trans hs_raw.symm)
        · rw [ECDSAAdd.run_preserves_outside _ m2c u q hqr, hu_uRaw]
          have h3 := ECDSAAdd.run_preserves_outside (envTickR E base i) m2c uRaw q hqr
          rw [hrt_raw] at h3; rw [← h3, hs_raw]
      · push_neg at hq
        rw [ECDSAAdd.run_preserves_outside _ m2c u q hq.2, ECDSAAdd.run_preserves_outside _ m1t s q hq.1]

theorem envReverseOB5_gen (E : EnvWidths) (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgood : GoodStackW E x) (n : Nat) :
    ∀ i, 1 ≤ i → i + n ≤ E.S → ∀ (s t : ECDSAAdd.State) (m1 m2 : List Bool),
    CompressedEnvStage5 E base x i s.basis →
    (∀ q ∈ skywalkPoolWires base, t.basis q = (ECDSAAdd.run (envForwardLogical E base i n) m1 s).basis q) →
    ECDSAAdd.run (envReverseOB5 E i n) m2 (ECDSAAdd.pullState (OB5.sig (i + n - 1)) t) =
      ECDSAAdd.pullState (OB5.sig (i - 1)) (ECDSAAdd.run (envReverseLogical E base i n) m2 t) := by
  have hS := E.S_bounds
  induction n with
  | zero => intro i _ _ s t m1 m2 _ _; simp only [envReverseOB5, envReverseLogical, ECDSAAdd.run, Nat.add_zero]
  | succ n ih =>
    intro i h1 hb s t m1 m2 hs hpool
    have hi : i < E.S := by omega
    have hi511 : i ≤ 511 := by omega
    let stepF := envTickF E base i ++ History5.packAfter base i
    let m1a := m1.take (ECDSAAdd.measurementCount stepF)
    let m1b := m1.drop (ECDSAAdd.measurementCount stepF)
    let sMid := ECDSAAdd.run stepF m1a s
    have hmid : CompressedEnvStage5 E base x (i + 1) sMid.basis :=
      (envStage5_step E x i hx0 hx hgood h1 hi s m1a hs).2
    have hpool_mid : ∀ q ∈ skywalkPoolWires base,
        t.basis q = (ECDSAAdd.run (envForwardLogical E base (i + 1) n) m1b sMid).basis q := by
      intro q hq
      have hf : ECDSAAdd.run (envForwardLogical E base i (n + 1)) m1 s =
          ECDSAAdd.run (envForwardLogical E base (i + 1) n) m1b sMid := by
        simp only [envForwardLogical, List.append_assoc]
        rw [show envTickF E base i ++ (History5.packAfter base i ++ envForwardLogical E base (i + 1) n) =
          stepF ++ envForwardLogical E base (i + 1) n by simp [stepF, List.append_assoc], ECDSAAdd.run_append]
      rw [← hf]; exact hpool q hq
    have hcnt_rev : ECDSAAdd.measurementCount (envReverseOB5 E (i + 1) n) =
        ECDSAAdd.measurementCount (envReverseLogical E base (i + 1) n) := by
      clear ih hpool hpool_mid hs hmid m1 m2 s t sMid m1a m1b
      induction n generalizing i with
      | zero => simp [envReverseOB5, envReverseLogical]
      | succ k ihk =>
        have h1' := ihk (i + 1) (by omega) (by omega)
        have h2' := (ECDSAAdd.renameProgram_counts (OB5.sig (i + 1)) (History5.decodeBefore base (i + 1) ++ envTickR E base (i + 1))).2
        simp only [envReverseOB5, envReverseLogical, ECDSAAdd.measurementCount_append, h2', h1']
        omega
    let m2a := m2.take (ECDSAAdd.measurementCount (envReverseLogical E base (i + 1) n))
    let m2bc := m2.drop (ECDSAAdd.measurementCount (envReverseLogical E base (i + 1) n))
    have hih := ih (i + 1) (by omega) (by omega) sMid t m1b m2a hmid hpool_mid
    rw [show i + 1 + n - 1 = i + (n + 1) - 1 by omega, show i + 1 - 1 = i by omega] at hih
    let tMid := ECDSAAdd.run (envReverseLogical E base (i + 1) n) m2a t
    have hrev_pool_sub : ∀ k, ∀ j, 1 ≤ j → j + k ≤ E.S →
        ECDSAAdd.wires (envReverseLogical E base j k) ⊆ (skywalkPoolWires base).toFinset := by
      intro k; induction k with
      | zero => intro _ _ _ _ hq; simp [envReverseLogical, ECDSAAdd.wires] at hq
      | succ k ihk =>
        intro j hj1 hjb q hq
        simp only [envReverseLogical, ECDSAAdd.wires_append, Finset.mem_union] at hq
        rcases hq with (h | h) | h
        · exact ihk (j + 1) (by omega) (by omega) h
        · cases hdue : History5.packDue j
          · simp [History5.decodeBefore, hdue, ECDSAAdd.wires] at h
          · simp only [History5.decodeBefore, hdue, if_true] at h
            have hd := History5.packDue_true j hdue
            obtain ⟨r, rfl⟩ := History5.history_gate_mem base (j - 5) _ (Or.inr rfl) q h
            exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨History5.historyId (j - 5) r,
              by simp only [List.mem_range'_1]; have := History5.historyId_bound (j - 5) (by omega) r; omega, rfl⟩)
        · have hs' := (envTick_support E base j (by omega) MappedCompressed.base_pool_nodup).2 h
          obtain ⟨l, rfl, hl⟩ := envTickLayout_mem E base j (by omega) q (List.mem_toFinset.mp hs')
          have hp : skywalkPoolPreviousId j = j - 1 := by simp [skywalkPoolPreviousId, show j ≠ 0 by omega]
          rw [hp] at hl; have hwb := E.width_bounds j (by omega)
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, by simp only [List.mem_range'_1]; omega, rfl⟩)
    have hsub_rev := hrev_pool_sub n (i + 1) (by omega) (by omega)
    have htMid_ag : ∀ q ∈ skywalkPoolWires base, tMid.basis q = sMid.basis q := by
      intro q hq
      let t' : ECDSAAdd.State := ⟨(ECDSAAdd.run (envForwardLogical E base (i + 1) n) m1b sMid).phase, t.basis⟩
      have hpa := ECDSAAdd.Arithmetic.pool_run_agrees (envReverseLogical E base (i + 1) n)
        (skywalkPoolWires base).toFinset hsub_rev m2a t'
        (ECDSAAdd.run (envForwardLogical E base (i + 1) n) m1b sMid) rfl
        (fun u hu => hpool_mid u (List.mem_toFinset.mp hu))
      rw [envReverse_roundtrip_logical E x hx0 hx hgood n (i + 1) (by omega) (by omega) sMid m1b m2a hmid] at hpa
      have hbr := ECDSAAdd.Arithmetic.run_basis_records (envReverseLogical E base (i + 1) n) t t' m2a m2a rfl
      exact (congrFun hbr q).trans (hpa.2 q (List.mem_toFinset.mpr hq))
    have htMid_step_ag : ∀ q ∈ skywalkPoolWires base,
        (ECDSAAdd.run (History5.decodeBefore base i ++ envTickR E base i) m2bc tMid).basis q = s.basis q := by
      have hsub_step : ECDSAAdd.wires (History5.decodeBefore base i ++ envTickR E base i) ⊆ (skywalkPoolWires base).toFinset := by
        intro q hq
        rw [ECDSAAdd.wires_append, Finset.mem_union] at hq
        rcases hq with h | h
        · cases hdue : History5.packDue i
          · simp [History5.decodeBefore, hdue, ECDSAAdd.wires] at h
          · simp only [History5.decodeBefore, hdue, if_true] at h
            have hd := History5.packDue_true i hdue
            obtain ⟨r, rfl⟩ := History5.history_gate_mem base (i - 5) _ (Or.inr rfl) q h
            exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨History5.historyId (i - 5) r,
              by simp only [List.mem_range'_1]; have := History5.historyId_bound (i - 5) (by omega) r; omega, rfl⟩)
        · have hs' := (envTick_support E base i hi MappedCompressed.base_pool_nodup).2 h
          obtain ⟨l, rfl, hl⟩ := envTickLayout_mem E base i hi q (List.mem_toFinset.mp hs')
          have hp : skywalkPoolPreviousId i = i - 1 := by simp [skywalkPoolPreviousId, show i ≠ 0 by omega]
          rw [hp] at hl; have hwb := E.width_bounds i hi
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, by simp only [List.mem_range'_1]; omega, rfl⟩)
      let tMid' : ECDSAAdd.State := ⟨sMid.phase, tMid.basis⟩
      have hpa := ECDSAAdd.Arithmetic.pool_run_agrees (History5.decodeBefore base i ++ envTickR E base i)
        (skywalkPoolWires base).toFinset hsub_step m2bc tMid' sMid rfl (fun u hu => htMid_ag u (List.mem_toFinset.mp hu))
      have hrt1 := envReverse_roundtrip_logical E x hx0 hx hgood 1 i h1 (by omega) s m1a m2bc hs
      have hrt1' : ECDSAAdd.run (History5.decodeBefore base i ++ envTickR E base i) m2bc sMid = s := by
        simpa only [envForwardLogical, envReverseLogical, List.append_nil, List.nil_append, List.append_assoc,
          stepF, sMid, m1a, ECDSAAdd.run_append] using hrt1
      rw [hrt1'] at hpa
      have hbr := ECDSAAdd.Arithmetic.run_basis_records (History5.decodeBefore base i ++ envTickR E base i) tMid tMid' m2bc m2bc rfl
      exact fun q hq => (congrFun hbr q).trans (hpa.2 q (List.mem_toFinset.mpr hq))
    have hz := envStage5_zero E x i h1 hi s.basis hs
    have hpool_mem (k : Nat) (hk : k < 1798) : base k ∈ skywalkPoolWires base :=
      List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩
    have hz' : (ECDSAAdd.run (History5.decodeBefore base i ++ envTickR E base i) m2bc tMid).basis (base (1028 + i)) = false ∧
        (257 ≤ i → (ECDSAAdd.run (History5.decodeBefore base i ++ envTickR E base i) m2bc tMid).basis (base (2053 - i)) = false) :=
      ⟨(htMid_step_ag _ (hpool_mem (1028 + i) (by omega))).trans hz.1,
       fun hb' => (htMid_step_ag _ (hpool_mem (2053 - i) (by omega))).trans (hz.2 hb')⟩
    simp only [envReverseOB5, envReverseLogical, List.append_assoc]
    rw [ECDSAAdd.run_append, hcnt_rev, hih, OB5.run_rename i hi511, ← OB5.pull_step i hi511 _ hz'.1 hz'.2]
    have hrev_app : ECDSAAdd.run (History5.decodeBefore base i ++ envTickR E base i) m2bc tMid =
        ECDSAAdd.run (envReverseLogical E base (i + 1) n ++ (History5.decodeBefore base i ++ envTickR E base i)) m2 t := by
      simp only [tMid, m2a, m2bc, ECDSAAdd.run_append]
    rw [hrev_app]

/-! ### 5. Segment Resource Bounds, Clean-Wire Invariants, `env460`, and Terminal Clear/Pack -/

theorem envForwardOB5_counts_seg (E : EnvWidths) (i n : Nat) (h1 : 1 ≤ i) (hb : i + n ≤ E.S) :
    ECDSAAdd.toffoliCount (envForwardOB5 E i n) =
      envSumRange (envTickFTofW E) i n + 9 * envPackCount i n ∧
    ECDSAAdd.measurementCount (envForwardOB5 E i n) =
      envSumRange (envTickFMeasW E) i n + 4 * envPackCount i n := by
  induction n generalizing i with
  | zero => simp [envForwardOB5, envSumRange, envPackCount, ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount]
  | succ n ih =>
    have hrest := ih (i + 1) (by omega) (by omega)
    have ht := envTick_counts E base i (by omega) MappedCompressed.base_pool_nodup
    have hren := ECDSAAdd.renameProgram_counts (OB5.sig i) (envTickF E base i ++ History5.packAfter base i)
    have hpk : ECDSAAdd.toffoliCount (History5.packAfter base i) = (if History5.packDue i then 9 else 0) ∧
        ECDSAAdd.measurementCount (History5.packAfter base i) = (if History5.packDue i then 4 else 0) := by
      cases hdue : History5.packDue i
      · simp [History5.packAfter, hdue, ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount]
      · have hc := History5.encode_counts base (i - 5)
        simp only [History5.packAfter, hdue, if_true, hc.1, hc.2, and_self]
    rw [envForwardOB5, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
      hren.1, hren.2, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
      ht.1, ht.2.1, hpk.1, hpk.2, hrest.1, hrest.2]
    simp only [envSumRange, envPackCount]
    cases History5.packDue i <;> simp <;> constructor <;> omega

theorem envReverseOB5_counts_seg (E : EnvWidths) (i n : Nat) (h1 : 1 ≤ i) (hb : i + n ≤ E.S) :
    ECDSAAdd.toffoliCount (envReverseOB5 E i n) =
      envSumRange (envTickRTofW E) i n + 11 * envPackCount i n ∧
    ECDSAAdd.measurementCount (envReverseOB5 E i n) =
      envSumRange (envTickRMeasW E) i n + 2 * envPackCount i n := by
  induction n generalizing i with
  | zero => simp [envReverseOB5, envSumRange, envPackCount, ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount]
  | succ n ih =>
    have hrest := ih (i + 1) (by omega) (by omega)
    have ht := envTick_counts E base i (by omega) MappedCompressed.base_pool_nodup
    have hren := ECDSAAdd.renameProgram_counts (OB5.sig i) (History5.decodeBefore base i ++ envTickR E base i)
    have hpk : ECDSAAdd.toffoliCount (History5.decodeBefore base i) = (if History5.packDue i then 11 else 0) ∧
        ECDSAAdd.measurementCount (History5.decodeBefore base i) = (if History5.packDue i then 2 else 0) := by
      cases hdue : History5.packDue i
      · simp [History5.decodeBefore, hdue, ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount]
      · have hc := History5.decode_counts base (i - 5)
        simp only [History5.decodeBefore, hdue, if_true, hc.1, hc.2, and_self]
    rw [envReverseOB5, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
      hren.1, hren.2, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
      ht.2.2.1, ht.2.2.2, hpk.1, hpk.2, hrest.1, hrest.2]
    simp only [envSumRange, envPackCount]
    cases History5.packDue i <;> simp <;> constructor <;> omega

theorem envForwardReverseOB5_slots_seg (E : EnvWidths) (i n : Nat) (h1 : 1 ≤ i) (hb : i + n ≤ E.S) :
    ECDSAAdd.Challenge.gateSlots (envForwardOB5 E i n) ≤ n * 6160 ∧
    ECDSAAdd.Challenge.gateSlots (envReverseOB5 E i n) ≤ n * 6160 := by
  induction n generalizing i with
  | zero => simp [envForwardOB5, envReverseOB5, ECDSAAdd.Challenge.gateSlots]
  | succ n ih =>
    have hr := ih (i + 1) (by omega) (by omega)
    have ht := envTick_gateSlots_le E base i (by omega) MappedCompressed.base_pool_nodup
    have hpk : ECDSAAdd.Challenge.gateSlots (History5.packAfter base i) ≤ 144 ∧
        ECDSAAdd.Challenge.gateSlots (History5.decodeBefore base i) ≤ 142 := by
      cases hdue : History5.packDue i
      · simp [History5.packAfter, History5.decodeBefore, hdue, ECDSAAdd.Challenge.gateSlots]
      · have hc := History5.codec_slots base (i - 5)
        simp only [History5.packAfter, History5.decodeBefore, hdue, if_true]; omega
    rw [envForwardOB5, envReverseOB5]
    simp only [ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.rename_gateSlots]
    constructor <;> omega

theorem envForwardReverseOB5_physical_seg (E : EnvWidths) (i n : Nat) (h1 : 1 ≤ i) (hb : i + n ≤ E.S) :
    ECDSAAdd.Arithmetic.GatePhysical (envForwardOB5 E i n) ∧
    ECDSAAdd.Arithmetic.GatePhysical (envReverseOB5 E i n) := by
  have hS := E.S_bounds
  induction n generalizing i with
  | zero =>
    exact ⟨(by rw [envForwardOB5]; intro x hx; cases hx),
           (by rw [envReverseOB5]; intro x hx; cases hx)⟩
  | succ n ih =>
    have hr := ih (i + 1) (by omega) (by omega)
    have hpk : ECDSAAdd.Arithmetic.GatePhysical (History5.packAfter base i) ∧
        ECDSAAdd.Arithmetic.GatePhysical (History5.decodeBefore base i) := by
      cases hdue : History5.packDue i
      · simp [History5.packAfter, History5.decodeBefore, hdue, ECDSAAdd.Arithmetic.GatePhysical]
      · have hd := History5.packDue_true i hdue
        simp only [History5.packAfter, History5.decodeBefore, hdue, if_true]
        exact ⟨History5.encode_physical base MappedCompressed.base_pool_nodup (i - 5) (by omega),
               History5.decode_physical base MappedCompressed.base_pool_nodup (i - 5) (by omega)⟩
    have ht := envTick_physical E base i (by omega) MappedCompressed.base_pool_nodup
    constructor
    · rw [envForwardOB5, gatePhysical_append]
      exact ⟨gatePhysical_rename (OB5.sig i) (OB5.sig_injective i (by omega)) _
        (by rw [gatePhysical_append]; exact ⟨ht.1, hpk.1⟩), hr.1⟩
    · rw [envReverseOB5, gatePhysical_append]
      exact ⟨hr.2, gatePhysical_rename (OB5.sig i) (OB5.sig_injective i (by omega)) _
        (by rw [gatePhysical_append]; exact ⟨hpk.2, ht.2⟩)⟩

/-- Exact per-tick wire membership for `envForwardOB5` and `envReverseOB5` segments! -/
theorem envForwardReverseOB5_wires_seg (E : EnvWidths) (i n : Nat) (h1 : 1 ≤ i) (hb : i + n ≤ E.S) :
    (∀ q ∈ ECDSAAdd.wires (envForwardOB5 E i n), ∃ j, i ≤ j ∧ j < i + n ∧ ∃ l,
      q = OB5.sig j (base l) ∧
      ((j - 1 ≤ l ∧ l ≤ j + E.preW j) ∨ (770 ≤ l ∧ l < 770 + E.preW j) ∨
       l = 1028 + j ∨ (1540 ≤ l ∧ l < 1540 + E.preW j - 1) ∨
       (History5.packDue j = true ∧ ∃ r : Fin 10, l = History5.historyId (j - 5) r))) ∧
    (∀ q ∈ ECDSAAdd.wires (envReverseOB5 E i n), ∃ j, i ≤ j ∧ j < i + n ∧ ∃ l,
      q = OB5.sig j (base l) ∧
      ((j - 1 ≤ l ∧ l ≤ j + E.preW j) ∨ (770 ≤ l ∧ l < 770 + E.preW j) ∨
       l = 1028 + j ∨ (1540 ≤ l ∧ l < 1540 + E.preW j - 1) ∨
       (History5.packDue j = true ∧ ∃ r : Fin 10, l = History5.historyId (j - 5) r))) := by
  have htick (j : Nat) (hj1 : 1 ≤ j) (hj : j < E.S) (u : Wire) (hu : u ∈ (envTickLayout E base j).wires) :
      ∃ l, u = base l ∧ ((j - 1 ≤ l ∧ l ≤ j + E.preW j) ∨ (770 ≤ l ∧ l < 770 + E.preW j) ∨
        l = 1028 + j ∨ (1540 ≤ l ∧ l < 1540 + E.preW j - 1)) := by
    obtain ⟨l, rfl, hl⟩ := envTickLayout_mem E base j hj u hu
    have hp : skywalkPoolPreviousId j = j - 1 := by simp [skywalkPoolPreviousId, show j ≠ 0 by omega]
    rw [hp] at hl; have hwb := E.width_bounds j hj
    exact ⟨l, rfl, by omega⟩
  induction n generalizing i with
  | zero =>
    exact ⟨fun q hq => by rw [envForwardOB5] at hq; simp [ECDSAAdd.wires] at hq,
           fun q hq => by rw [envReverseOB5] at hq; simp [ECDSAAdd.wires] at hq⟩
  | succ n ih =>
    have hrest := ih (i + 1) (by omega) (by omega)
    constructor
    · intro q hq
      rw [envForwardOB5, ECDSAAdd.wires_append, Finset.mem_union] at hq
      rcases hq with h | h
      · rw [ECDSAAdd.renameProgram_support] at h
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        rw [ECDSAAdd.wires_append, Finset.mem_union] at hu
        rcases hu with hu | hu
        · obtain ⟨l, rfl, hl⟩ := htick i h1 (by omega) u
            (List.mem_toFinset.mp ((envTick_support E base i (by omega) MappedCompressed.base_pool_nodup).1 hu))
          exact ⟨i, le_refl i, by omega, l, rfl, hl.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (Or.inl h))))))⟩
        · cases hdue : History5.packDue i
          · simp [History5.packAfter, hdue, ECDSAAdd.wires] at hu
          · simp only [History5.packAfter, hdue, if_true] at hu
            obtain ⟨r, rfl⟩ := History5.history_gate_mem base (i - 5) _ (Or.inl rfl) u hu
            exact ⟨i, le_refl i, by omega, History5.historyId (i - 5) r, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨hdue, r, rfl⟩)))⟩
      · obtain ⟨j, hj1, hj2, l, rfl, hl⟩ := hrest.1 q h
        exact ⟨j, by omega, by omega, l, rfl, hl⟩
    · intro q hq
      rw [envReverseOB5, ECDSAAdd.wires_append, Finset.mem_union] at hq
      rcases hq with h | h
      · obtain ⟨j, hj1, hj2, l, rfl, hl⟩ := hrest.2 q h
        exact ⟨j, by omega, by omega, l, rfl, hl⟩
      · rw [ECDSAAdd.renameProgram_support] at h
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        rw [ECDSAAdd.wires_append, Finset.mem_union] at hu
        rcases hu with hu | hu
        · cases hdue : History5.packDue i
          · simp [History5.decodeBefore, hdue, ECDSAAdd.wires] at hu
          · simp only [History5.decodeBefore, hdue, if_true] at hu
            obtain ⟨r, rfl⟩ := History5.history_gate_mem base (i - 5) _ (Or.inr rfl) u hu
            exact ⟨i, le_refl i, by omega, History5.historyId (i - 5) r, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨hdue, r, rfl⟩)))⟩
        · obtain ⟨l, rfl, hl⟩ := htick i h1 (by omega) u
            (List.mem_toFinset.mp ((envTick_support E base i (by omega) MappedCompressed.base_pool_nodup).2 hu))
          exact ⟨i, le_refl i, by omega, l, rfl, hl.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (Or.inl h))))))⟩

/-- Clean-wire invariants at any `CompressedEnvStage5` checkpoint `t` (`1 ≤ t ≤ E.S`)! -/
theorem envStage5_clean (E : EnvWidths) (x t : Nat) (ht1 : 1 ≤ t) (ht : t ≤ E.S)
    (s : BasisState) (hs : CompressedEnvStage5 E base x t s) :
    (∀ k, t + E.stageW t ≤ k → k < 770 → s (base k) = false) ∧
    (∀ k, 770 + E.stageW t ≤ k → k < 1028 → s (base k) = false) ∧
    (∀ k, 1028 + t ≤ k → k < 1540 → s (base k) = false) ∧
    (∀ k, 1540 ≤ k → k < 1798 → s (base k) = false) ∧
    (∀ g, 5 * g + 5 < t → s (base (1028 + 5 * g + 2)) = false ∧ s (base (1028 + 5 * g + 4)) = false) := by
  obtain ⟨raw, hraw, hbits⟩ := hs
  have hS := E.S_bounds
  have hstW : 2 ≤ E.stageW t ∧ E.stageW t ≤ 258 := by
    by_cases hlt : t < E.S
    · have := E.width_bounds t hlt; unfold EnvWidths.preW at this; omega
    · have heq : t = E.S := by omega
      subst heq; rw [E.stageW_last]; omega
  have hout (k : Nat) (hnot : ∀ m < t, History5.packDue m = true → ∀ r : Fin 10, k ≠ History5.historyId (m - 5) r) :
      base k ∉ ECDSAAdd.wires (History5.encodePrefix base t) := by
    intro hm
    obtain ⟨m, hm_lt, hdm, r, he⟩ := encodePrefix_mem t (base k) hm
    exact hnot m hm_lt hdm r (MappedCompressed.base_injective he)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    rw [hbits, ECDSAAdd.run_preserves_outside _ List.nil raw (base k) (hout k (fun m hm hdm r => by
      have := History5.packDue_true m hdm; have := r.isLt; unfold History5.historyId; split_ifs <;> omega))]
    by_cases hlt : k < t + 258
    · exact hraw.2.2.2.2.2.2.2.1 (base k) (List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩)
    · have := (hraw.2.2.2.2.1 (k - 258) (by omega) (by omega)).1
      rwa [show k - 258 + 258 = k by omega] at this
  · intro k hk1 hk2
    rw [hbits, ECDSAAdd.run_preserves_outside _ List.nil raw (base k) (hout k (fun m hm hdm r => by
      have := History5.packDue_true m hdm; have := r.isLt; unfold History5.historyId; split_ifs <;> omega))]
    exact hraw.2.2.2.2.2.2.2.2 (base k) (List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩)
  · intro k hk1 hk2
    rw [hbits, ECDSAAdd.run_preserves_outside _ List.nil raw (base k) (hout k (fun m hm hdm r => by
      have := History5.packDue_true m hdm; have := r.isLt; unfold History5.historyId; split_ifs <;> omega))]
    have := (hraw.2.2.2.2.1 (k - 1028) (by omega) (by omega)).2
    rwa [show 1028 + (k - 1028) = k by omega] at this
  · intro k hk1 hk2
    rw [hbits, ECDSAAdd.run_preserves_outside _ List.nil raw (base k) (hout k (fun m hm hdm r => by
      have := History5.packDue_true m hdm; have := r.isLt; unfold History5.historyId; split_ifs <;> omega))]
    by_cases h1797 : k = 1797
    · subst h1797; exact hraw.2.2.2.2.2.2.1
    · exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hraw.2.2.2.2.2.1 (base k)
        (List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩)
  · intro g hg
    -- Group `g` was packed at step `m = 5 * g + 5 < t` inside `History5.encodePrefix base t`!
    have hsplit_pref : ∀ n, 5 * g + 5 < n → n ≤ t →
        (ECDSAAdd.run (History5.encodePrefix base n) List.nil raw).basis (base (1028 + 5 * g + 2)) = false ∧
        (ECDSAAdd.run (History5.encodePrefix base n) List.nil raw).basis (base (1028 + 5 * g + 4)) = false := by
      intro n hn1 hn2
      induction n with
      | zero => omega
      | succ n ih =>
        rw [History5.encodePrefix, ECDSAAdd.run_append]
        simp only [List.take_nil, List.drop_nil]
        by_cases heq : n = 5 * g + 5
        · subst heq
          have hdue : History5.packDue (5 * g + 5) = true := by simp [History5.packDue]
          simp only [History5.packAfter, hdue, if_true, show 5 * g + 5 - 5 = 5 * g by omega]
          have hleg_raw := envStage_group_legal E base MappedCompressed.base_pool_nodup x t (5 * g) (by omega) ht raw.basis hraw
          have hleg : MeasuredCodec5.legalAt (History5.historyMap base (5 * g))
              (ECDSAAdd.run (History5.encodePrefix base (5 * g + 5)) List.nil raw).basis := by
            apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
            have ha := ECDSAAdd.run_preserves_outside (History5.encodePrefix base (5 * g + 5)) List.nil raw
              (History5.historyMap base (5 * g) ⟨2 * j.val, by omega⟩) (by
                simpa only [show 5 * g + 5 - 5 = 5 * g by omega] using encodePrefix_next_disjoint (5 * g + 5) (by omega) hdue ⟨2 * j.val, by omega⟩)
            have hb' := ECDSAAdd.run_preserves_outside (History5.encodePrefix base (5 * g + 5)) List.nil raw
              (History5.historyMap base (5 * g) ⟨2 * j.val + 1, by omega⟩) (by
                simpa only [show 5 * g + 5 - 5 = 5 * g by omega] using encodePrefix_next_disjoint (5 * g + 5) (by omega) hdue ⟨2 * j.val + 1, by omega⟩)
            rw [ha, hb']; exact (MeasuredCodec5.legalAt_iff _ _).mp hleg_raw j
          have hcor := MeasuredCodec5.encodeAt_correct (History5.historyMap base (5 * g))
            (History5.historyMap_injective base MappedCompressed.base_pool_nodup (5 * g) (by omega)) _ List.nil hleg
          rw [History5.encode]
          have hf5 : History5.historyMap base (5 * g) 5 = base (1028 + 5 * g + 2) := by
            unfold History5.historyMap History5.historyId; simp
          have hf9 : History5.historyMap base (5 * g) 9 = base (1028 + 5 * g + 4) := by
            unfold History5.historyMap History5.historyId; simp
          exact ⟨hf5 ▸ hcor.2.1, hf9 ▸ hcor.2.2⟩
        · have hprev := ih (by omega) (by omega)
          have hnot_pack (off : Nat) (hoff : off = 2 ∨ off = 4) :
              base (1028 + 5 * g + off) ∉ ECDSAAdd.wires (History5.packAfter base n) := by
            cases hdue : History5.packDue n
            · simp [History5.packAfter, hdue, ECDSAAdd.wires]
            · simp only [History5.packAfter, hdue, if_true]
              intro hm
              have hdm := History5.packDue_true n hdue
              obtain ⟨r, he⟩ := History5.history_gate_mem base (n - 5) _ (Or.inl rfl) _ hm
              have := MappedCompressed.base_injective he
              have hr := r.isLt; unfold History5.historyId at this; split_ifs at this <;> omega
          rw [ECDSAAdd.run_preserves_outside _ List.nil _ _ (hnot_pack 2 (Or.inl rfl)),
              ECDSAAdd.run_preserves_outside _ List.nil _ _ (hnot_pack 4 (Or.inr rfl))]
          exact hprev
    rw [hbits]; exact hsplit_pref t hg (le_refl t)

def env460 : EnvSchedule where
  nGroups := 90
  rem := 0
  hRem := by decide
  hGroups_pos := by decide
  hGroups_le := by decide
  postW := env460PostW
  hPost0 := by decide +kernel
  hPostLast := by decide +kernel
  hPost_inner := fun i hi => env460PostW_inner i (by omega)
  hPost_bounds := fun i hi => env460PostW_bounds i (by omega)
  hPost_step := fun i h1 hi => env460PostW_step i (by omega) h1

theorem encodePrefix_eq_allEncode (E : EnvSchedule) (w : Nat → Wire) :
    History5.encodePrefix w E.S = History5.allEncode w E.lastGroup := by
  have hse := E.S_eq_last
  have hstep (r : Nat) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
      History5.encodePrefix w (5 * E.lastGroup + r) = History5.allEncode w E.lastGroup := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; exact History5.encodePrefix_index w E.lastGroup
      · have hprev := ih (by omega) (by omega)
        have hpd : History5.packDue (5 * E.lastGroup + r) = false := by
          simp only [History5.packDue, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          intro ⟨_, h⟩; omega
        rw [show 5 * E.lastGroup + (r + 1) = (5 * E.lastGroup + r) + 1 by omega]
        simp only [History5.encodePrefix, History5.packAfter, hpd, Bool.false_eq_true, ↓reduceIte, List.append_nil, hprev]
  rw [hse]
  exact hstep E.lastSteps E.lastSteps_bounds.1 E.lastSteps_bounds.2

theorem envClear_rename (E : EnvSchedule) :
    ECDSAAdd.renameProgram (OB5.sig (E.S - 1)) (envClear E) = envClear E := by
  have hS := E.S_bounds
  have hfix (k : Nat) (hk : k < 1285) : OB5.sig (E.S - 1) (base k) = base k := by
    rw [OB5.sig_base (E.S - 1) k (by omega)]; congr 1; split_ifs <;> omega
  simp only [envClear, skywalkTerminalClear, ECDSAAdd.renameProgram, ECDSAAdd.renameInstr,
    List.map_cons, List.map_nil, hfix (E.S - 1) (by omega), hfix E.S (by omega), hfix 770 (by omega)]

theorem envClear_nodup (E : EnvSchedule) : [base (E.S - 1), base E.S, base 770].Nodup := by
  have hS := E.S_bounds
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true, List.nodup_nil]
  exact ⟨⟨base_ne (E.S - 1) E.S (by omega), base_ne (E.S - 1) 770 (by omega)⟩, base_ne E.S 770 (by omega)⟩

theorem envClear_physical (E : EnvSchedule) : ECDSAAdd.Arithmetic.GatePhysical (envClear E) := by
  have hnd := envClear_nodup E
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  simp [envClear, skywalkTerminalClear, ECDSAAdd.Arithmetic.GatePhysical, ECDSAAdd.RecordedQuantum.PhysicalInstr, ProperGate,
    hnd.1.1, hnd.1.2, hnd.2.1]

theorem envClear_counts (E : EnvSchedule) :
    ECDSAAdd.toffoliCount (envClear E) = 0 ∧ ECDSAAdd.measurementCount (envClear E) = 0 ∧
    ECDSAAdd.Challenge.gateSlots (envClear E) = 3 :=
  envClear_counts_aux (base (E.S - 1)) (base E.S) (base 770)

theorem envPackDecodeLast_props (E : EnvSchedule) :
    ECDSAAdd.toffoliCount (envPackLast E) = 9 ∧ ECDSAAdd.measurementCount (envPackLast E) = 4 ∧
    ECDSAAdd.toffoliCount (envDecodeLast E) = 11 ∧ ECDSAAdd.measurementCount (envDecodeLast E) = 2 ∧
    ECDSAAdd.Challenge.gateSlots (envPackLast E) ≤ 144 ∧ ECDSAAdd.Challenge.gateSlots (envDecodeLast E) ≤ 142 ∧
    ECDSAAdd.Arithmetic.GatePhysical (envPackLast E) ∧ ECDSAAdd.Arithmetic.GatePhysical (envDecodeLast E) := by
  have hsp := E.Spack_bounds; have hlg := E.lastGroup_bounds
  have hc1 := History5.encode_counts base (5 * E.lastGroup)
  have hc2 := History5.decode_counts base (5 * E.lastGroup)
  have hsl := History5.codec_slots base (5 * E.lastGroup)
  have hr1 := ECDSAAdd.renameProgram_counts (OB5.sig (E.Spack - 1)) (History5.encode base (5 * E.lastGroup))
  have hr2 := ECDSAAdd.renameProgram_counts (OB5.sig (E.Spack - 1)) (History5.decode base (5 * E.lastGroup))
  refine ⟨by rw [envPackLast, hr1.1, hc1.1], by rw [envPackLast, hr1.2, hc1.2],
    by rw [envDecodeLast, hr2.1, hc2.1], by rw [envDecodeLast, hr2.2, hc2.2],
    by rw [envPackLast, ECDSAAdd.Baselines.rename_gateSlots]; omega,
    by rw [envDecodeLast, ECDSAAdd.Baselines.rename_gateSlots]; omega,
    by rw [envPackLast]; exact gatePhysical_rename _ (OB5.sig_injective _ (by omega)) _
         (History5.encode_physical base MappedCompressed.base_pool_nodup (5 * E.lastGroup) (by omega)),
    by rw [envDecodeLast]; exact gatePhysical_rename _ (OB5.sig_injective _ (by omega)) _
         (History5.decode_physical base MappedCompressed.base_pool_nodup (5 * E.lastGroup) (by omega))⟩

/-- Exact `env460` schedule totals (`S = 455`, `91` groups: `0..90`). -/
theorem env460_S : env460.S = 455 ∧ env460.lastGroup = 90 ∧ env460.Spack = 455 := by
  exact ⟨rfl, rfl, rfl⟩

theorem env460_counts_exact :
    envSumRange (envTickFTofW env460.toWidths) 1 454 = 137392 ∧
    envSumRange (envTickFMeasW env460.toWidths) 1 454 = 68952 ∧
    envSumRange (envTickRTofW env460.toWidths) 1 454 = 137194 ∧
    envSumRange (envTickRMeasW env460.toWidths) 1 454 = 68696 ∧
    envPackCount 1 454 = 90 := by
  decide +kernel

/-- For `env460` (`S = 455, lastGroup = 90`), logical `envClear env460 ++ History5.encode base 450`
    takes `t2` at `CompressedEnvStage5 env460.toWidths base x 455` to `t3` holding ALL `91` packed
    `History5` groups (`History5.allEncode base 91` on `rawCl`) with EVERY wire outside the
    `91 * 8 = 728` live `History5` bits strictly `false`! -/
theorem env460_clear_pack_logical (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p) (hgood : GoodStack env460 x)
    (t2 : ECDSAAdd.State) (m3 m5 : List Bool) (ht2 : CompressedEnvStage5 env460.toWidths base x 455 t2.basis) :
    let t3_cl := ECDSAAdd.run (envClear env460) m3 t2
    let t3 := ECDSAAdd.run (History5.encode base 450) m5 t3_cl
    ∃ rawCl : ECDSAAdd.State,
      t3.phase = t2.phase ∧
      t3.basis = (ECDSAAdd.run (History5.allEncode base 91) List.nil rawCl).basis ∧
      (∀ k < 455,
        rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
        rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2) ∧
      (∀ k, (455 ≤ k ∧ k < 1028) ∨ (1483 ≤ k ∧ k < 1798) → rawCl.basis (base k) = false) ∧
      (∀ g < 91, MeasuredCodec5.legalAt (History5.historyMap base (5 * g)) rawCl.basis) ∧
      (∀ m5' m3', ECDSAAdd.run (envClear env460) m3' (ECDSAAdd.run (History5.decode base 450) m5' t3) = t2) := by
  have hp0 : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  obtain ⟨rawS, hrawS, ht2_bits⟩ := ht2
  have hcl_disj : Disjoint (ECDSAAdd.wires (History5.encodePrefix base 455)) (ECDSAAdd.wires (envClear env460)) := by
    rw [show (455 : Nat) = env460.S from rfl, encodePrefix_eq_allEncode env460 base]
    apply Finset.disjoint_left.mpr
    intro q hqp hqc
    rw [envClear, skywalkTerminalClear_wires] at hqc
    obtain ⟨j, hj, hmem⟩ := History5.allEncode_member base env460.lastGroup q hqp
    obtain ⟨r, rfl⟩ := History5.history_gate_mem base (5 * j) _ (Or.inl rfl) q hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hqc
    have hr := r.isLt; unfold History5.historyMap History5.historyId at hqc
    have hlg : env460.lastGroup = 90 := rfl
    have hS : env460.S = 455 := rfl
    rcases hqc with he | he | he <;> have := MappedCompressed.base_injective he <;> split_ifs at this <;> omega
  set t3_cl := ECDSAAdd.run (envClear env460) m3 t2
  set t3 := ECDSAAdd.run (History5.encode base 450) m5 t3_cl
  have hcl_ph : t3_cl.phase = t2.phase := (skywalkTerminalClear_correct _ _ _ (envClear_nodup env460) t2 m3).1
  obtain ⟨rawCl, hrawCl⟩ : ∃ st, ECDSAAdd.run (envClear env460) List.nil rawS = st := ⟨_, rfl⟩
  have ht3cl_bits : t3_cl.basis = (ECDSAAdd.run (History5.allEncode base 90) List.nil rawCl).basis := by
    have hpref : History5.encodePrefix base 455 = History5.allEncode base 90 := encodePrefix_eq_allEncode env460 base
    rw [← hpref, ← hrawCl]
    have hcomm := ECDSAAdd.Arithmetic.run_disjoint_commute (History5.encodePrefix base 455) (envClear env460) hcl_disj List.nil List.nil rawS
    have hsame := ECDSAAdd.Arithmetic.run_basis_records (envClear env460) t2 (ECDSAAdd.run (History5.encodePrefix base 455) List.nil rawS) m3 List.nil ht2_bits
    exact hsame.trans (congrArg ECDSAAdd.State.basis hcomm.symm)
  have hS455 : env460.S = 455 := rfl
  have hrawCl_g : ∀ k < 455,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2 := by
    intro k hk
    rw [← hrawCl, envClear, hS455]
    have hcc := (skywalkTerminalClear_correct _ _ _ (hS455 ▸ envClear_nodup env460) rawS List.nil).2.1
    have htap := hrawS.2.2.2.1 k hk
    exact ⟨(hcc _ (base_ne _ _ (by omega)) (base_ne _ _ (by omega))).trans htap.1,
           (hcc _ (base_ne _ _ (by omega)) (base_ne _ _ (by omega))).trans htap.2⟩
  have hrawCl_zero : ∀ k, (455 ≤ k ∧ k < 1028) ∨ (1483 ≤ k ∧ k < 1798) → rawCl.basis (base k) = false := by
    have hterm := skywalkNat_terminal_tail_gen hx0 hx hgood.1 (le_refl 455)
    obtain ⟨G, S', henc⟩ := SkywalkTrace.iter_encoded 455 false false (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
    change SkywalkTrace.next^[455] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) =
      SkywalkRails.encode G S' _ _ at henc
    rw [hterm.1, hterm.2] at henc
    have hlast : env460.toWidths.stageW 455 = 2 := env460.toWidths.stageW_last
    have ha_val := hrawS.1; have hb_val := hrawS.2.1; have hg_val := hrawS.2.2.1
    rw [hlast] at ha_val hb_val
    rw [henc] at ha_val hb_val hg_val
    have hprev_eq : skywalkPoolPreviousId 455 = 454 := rfl
    rw [hprev_eq] at hg_val
    have hG_eq : rawS.basis (base 454) = G := by cases G <;> simpa [SkywalkRails.encode] using hg_val
    have ha2 : rawS.basis (base 455) = (!G) ∧ rawS.basis (base 456) = false := by
      have hw : wireBlock base 455 2 = [base 455, base 456] := by simp [wireBlock, List.range']
      rw [hw] at ha_val
      cases G <;> cases h0 : rawS.basis (base 455) <;> cases h1 : rawS.basis (base 456) <;>
        (simp [SkywalkRails.encode, SkywalkRails.zero_sign, signedRegValue, signedDecode, ECDSAAdd.regValue, h0, h1] at ha_val ⊢; try omega)
    have hb2 : rawS.basis (base 770) = G ∧ rawS.basis (base 771) = false := by
      have hw : wireBlock base 770 2 = [base 770, base 771] := by simp [wireBlock, List.range']
      rw [hw] at hb_val
      cases G <;> cases h0 : rawS.basis (base 770) <;> cases h1 : rawS.basis (base 771) <;>
        (simp [SkywalkRails.encode, SkywalkRails.zero_sign, signedRegValue, signedDecode, ECDSAAdd.regValue, h0, h1] at hb_val ⊢; try omega)
    have hcc := skywalkTerminalClear_correct _ _ _ (hS455 ▸ envClear_nodup env460) rawS List.nil
    intro k hk
    rw [← hrawCl, envClear, hS455]
    by_cases hkS : k = 455
    · subst hkS; rw [hcc.2.2.1, ha2.1, hG_eq]; cases G <;> rfl
    by_cases hk770 : k = 770
    · subst hk770; rw [hcc.2.2.2, hb2.1, hG_eq]; cases G <;> rfl
    rw [hcc.2.1 (base k) (base_ne k 455 hkS) (base_ne k 770 hk770)]
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hk1 : k = 456
      · subst hk1; exact ha2.2
      by_cases hkA : k < 455 + 258
      · exact hrawS.2.2.2.2.2.2.2.1 (base k) (by rw [hlast]; exact List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩)
      by_cases hkF : k < 770
      · have := (hrawS.2.2.2.2.1 (k - 258) (by omega) (by omega)).1; rwa [show k - 258 + 258 = k by omega] at this
      by_cases hk771 : k = 771
      · subst hk771; exact hb2.2
      · exact hrawS.2.2.2.2.2.2.2.2 (base k) (by rw [hlast]; exact List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩)
    · by_cases hkF : k < 1540
      · have := (hrawS.2.2.2.2.1 (k - 1028) (by omega) (by omega)).2; rwa [show 1028 + (k - 1028) = k by omega] at this
      by_cases hkC : k < 1797
      · exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hrawS.2.2.2.2.2.1 (base k)
          (List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩)
      · have : k = 1797 := by omega
        subst this; exact hrawS.2.2.2.2.2.2.1
  have hall_leg : ∀ g < 91, MeasuredCodec5.legalAt (History5.historyMap base (5 * g)) rawCl.basis := by
    intro g hg
    apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
    have hev : History5.historyId (5 * g) ⟨2 * j.val, by omega⟩ = 5 * g + j.val := by
      unfold History5.historyId; dsimp only; split_ifs <;> omega
    have hod : History5.historyId (5 * g) ⟨2 * j.val + 1, by omega⟩ = 1028 + 5 * g + j.val := by
      unfold History5.historyId; dsimp only; split_ifs <;> omega
    simp only [History5.historyMap, hev, hod, Nat.add_assoc]
    have hg' := hrawCl_g (5 * g + j.val) (by omega)
    rw [hg'.1, hg'.2]
    exact skywalkRecordedSymbol_legal x ECDSAAdd.p (5 * g + j.val) hp0 hpodd
  have hlast_disj : Disjoint (ECDSAAdd.wires (History5.allEncode base 90)) (ECDSAAdd.wires (History5.encode base 450)) :=
    History5.allEncode_disjoint base MappedCompressed.base_pool_nodup 90 90 (by omega) (le_refl _) (by omega)
  have hlast_leg : MeasuredCodec5.legalAt (History5.historyMap base 450) t3_cl.basis := by
    rw [ht3cl_bits]
    apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
    have hsame (r : Fin 10) : (ECDSAAdd.run (History5.allEncode base 90) List.nil rawCl).basis (History5.historyMap base 450 r) =
        rawCl.basis (History5.historyMap base 450 r) :=
      ECDSAAdd.run_preserves_outside _ List.nil rawCl _ (fun hm => Finset.disjoint_left.mp hlast_disj hm (History5.history_site_mem base 450 r))
    rw [hsame, hsame]; exact (MeasuredCodec5.legalAt_iff _ _).mp (hall_leg 90 (by omega)) j
  have ht3_ph : t3.phase = t3_cl.phase :=
    History5.encode_phase base MappedCompressed.base_pool_nodup 450 (by omega) t3_cl m5 hlast_leg
  have ht3_bits : t3.basis = (ECDSAAdd.run (History5.allEncode base 91) List.nil rawCl).basis := by
    have hrec := ECDSAAdd.Arithmetic.run_basis_records (History5.encode base 450) t3_cl
      (ECDSAAdd.run (History5.allEncode base 90) List.nil rawCl) m5 List.nil ht3cl_bits
    rw [History5.allEncode, ECDSAAdd.run_append]; simp only [List.take_nil, List.drop_nil]; exact hrec
  refine ⟨rawCl, ht3_ph.trans hcl_ph, ht3_bits, hrawCl_g, hrawCl_zero, hall_leg, fun m5' m3' => ?_⟩
  have hdec : ECDSAAdd.run (History5.decode base 450) m5' t3 = t3_cl := by
    dsimp only [t3]
    rw [History5.decode, History5.encode]
    exact MeasuredCodec5.roundtripAt (History5.historyMap base 450)
      (History5.historyMap_injective base MappedCompressed.base_pool_nodup 450 (by omega)) t3_cl m5 m5' hlast_leg
  rw [hdec]
  have hcl_inv := skywalkTerminalClear_correct _ _ _ (hS455 ▸ envClear_nodup env460) t2 m3
  have hcl_inv2 := skywalkTerminalClear_correct _ _ _ (hS455 ▸ envClear_nodup env460) t3_cl m3'
  have ht3cl_eq : t3_cl = ECDSAAdd.run (skywalkTerminalClear (base (455 - 1)) (base 455) (base 770)) m3 t2 := by
    dsimp only [t3_cl]; rw [envClear, hS455]
  rw [envClear, hS455]
  apply ECDSAAdd.State.extensionality
  · exact hcl_inv2.1.trans (by rw [ht3cl_eq]; exact hcl_inv.1)
  · funext q
    by_cases h1 : q = base 455
    · subst h1
      rw [hcl_inv2.2.2.1, ht3cl_eq, hcl_inv.2.2.1, hcl_inv.2.1 (base 454) (base_ne 454 455 (by omega)) (base_ne 454 770 (by omega))]
      cases t2.basis (base 455) <;> cases t2.basis (base 454) <;> decide
    by_cases h2 : q = base 770
    · subst h2
      rw [hcl_inv2.2.2.2, ht3cl_eq, hcl_inv.2.2.2, hcl_inv.2.1 (base 454) (base_ne 454 455 (by omega)) (base_ne 454 770 (by omega))]
      cases t2.basis (base 770) <;> cases t2.basis (base 454) <;> decide
    · exact (hcl_inv2.2.1 q h1 h2).trans (by rw [ht3cl_eq]; exact hcl_inv.2.1 q h1 h2)

/-- For any state `rawCl` with all `91` groups legal, `History5.allEncode base 91` clears `f 5` and `f 9`
    of EVERY group `g < 91` and preserves every wire outside `History5.allEncode base 91`! -/
theorem allEncode91_clean_slots (rawCl : ECDSAAdd.State)
    (hleg : ∀ g < 91, MeasuredCodec5.legalAt (History5.historyMap base (5 * g)) rawCl.basis) :
    let enc := ECDSAAdd.run (History5.allEncode base 91) List.nil rawCl
    (∀ g < 91, enc.basis (History5.historyMap base (5 * g) 5) = false ∧
               enc.basis (History5.historyMap base (5 * g) 9) = false) ∧
    (∀ q, q ∉ ECDSAAdd.wires (History5.allEncode base 91) → enc.basis q = rawCl.basis q) := by
  refine ⟨?_, fun q hq => ECDSAAdd.run_preserves_outside _ List.nil rawCl q hq⟩
  intro g hg
  have hloop : ∀ n, g < n → n ≤ 91 →
      (ECDSAAdd.run (History5.allEncode base n) List.nil rawCl).basis (History5.historyMap base (5 * g) 5) = false ∧
      (ECDSAAdd.run (History5.allEncode base n) List.nil rawCl).basis (History5.historyMap base (5 * g) 9) = false := by
    intro n hgn hn91
    induction n with
    | zero => omega
    | succ n ih =>
      rw [History5.allEncode, ECDSAAdd.run_append]
      simp only [List.take_nil, List.drop_nil]
      by_cases heq : g = n
      · subst heq
        have hdisj := History5.allEncode_disjoint base MappedCompressed.base_pool_nodup g g (by omega) (le_refl _) (by omega)
        have hlg : MeasuredCodec5.legalAt (History5.historyMap base (5 * g))
            (ECDSAAdd.run (History5.allEncode base g) List.nil rawCl).basis := by
          apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
          have hsame (r : Fin 10) : (ECDSAAdd.run (History5.allEncode base g) List.nil rawCl).basis (History5.historyMap base (5 * g) r) =
              rawCl.basis (History5.historyMap base (5 * g) r) :=
            ECDSAAdd.run_preserves_outside _ List.nil rawCl _ (fun hm => Finset.disjoint_left.mp hdisj hm (History5.history_site_mem base (5 * g) r))
          rw [hsame, hsame]; exact (MeasuredCodec5.legalAt_iff _ _).mp (hleg g (by omega)) j
        rw [History5.encode]
        have hcor := MeasuredCodec5.encodeAt_correct (History5.historyMap base (5 * g))
          (History5.historyMap_injective base MappedCompressed.base_pool_nodup (5 * g) (by omega)) _ List.nil hlg
        exact ⟨hcor.2.1, hcor.2.2⟩
      · have hprev := ih (by omega) (by omega)
        have hnot (r : Fin 10) : History5.historyMap base (5 * g) r ∉ ECDSAAdd.wires (History5.encode base (5 * n)) := by
          intro hm
          obtain ⟨r', he⟩ := History5.history_gate_mem base (5 * n) _ (Or.inl rfl) _ hm
          have := MappedCompressed.base_injective he
          have hr := r.isLt; have hr' := r'.isLt; unfold History5.historyId at this; split_ifs at this <;> omega
        rw [ECDSAAdd.run_preserves_outside _ List.nil _ _ (hnot 5),
            ECDSAAdd.run_preserves_outside _ List.nil _ _ (hnot 9)]
        exact hprev
  exact hloop 91 hg (le_refl 91)

end
end ShorECDLP.Entrant.Env460Walk
end
end MergePart_Env460Walk

section MergePart_PMFused
namespace ShorECDLP.Entrant.PMFused
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlinding
noncomputable section

attribute [local instance] Classical.propDecidable

private theorem mul_add_div_eq (q r d : Nat) (hd : 0 < d) (hr : r < d) :
    (q * d + r) / d = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 1. 3-Chunk `[86, 85, 85]` Gidney Ripple Adder (`wChunkedAdd3`) -/

/-- Controlled bitwise complement `tgt[i] ← tgt[i] ⊕ ctrl` (`0` Toffolis, `0` measurements). -/
def ctrlNotReg (ctrl : Wire) : List Wire → Program
  | [] => []
  | w :: ws => [Instr.CX ctrl w] ++ ctrlNotReg ctrl ws

theorem ctrlNotReg_counts (ctrl : Wire) (r : List Wire) :
    toffoliCount (ctrlNotReg ctrl r) = 0 ∧ measurementCount (ctrlNotReg ctrl r) = 0 := by
  induction r with
  | nil => simp [ctrlNotReg, toffoliCount, measurementCount]
  | cons w ws ih =>
    simp only [ctrlNotReg, toffoliCount_append, measurementCount_append, ih]
    exact ⟨rfl, rfl⟩

theorem ctrlNotReg_slots (ctrl : Wire) (r : List Wire) :
    ECDSAAdd.Challenge.gateSlots (ctrlNotReg ctrl r) = r.length := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [ctrlNotReg, ECDSAAdd.Challenge.gateSlots_append, ih, List.length_cons]
    change 1 + ws.length = ws.length + 1; omega

theorem ctrlNotReg_physical (ctrl : Wire) (r : List Wire) (h : ctrl ∉ r) :
    GatePhysical (ctrlNotReg ctrl r) := by
  induction r with
  | nil => intro i hi; cases hi
  | cons w ws ih =>
    have hcw : ctrl ≠ w := fun e => h (e ▸ List.mem_cons_self)
    have hws : ctrl ∉ ws := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [ctrlNotReg, gatePhysical_append]
    refine ⟨?_, ih hws⟩
    intro i hi; simp at hi; subst hi; exact hcw

theorem ctrlNotReg_wires (ctrl : Wire) (r : List Wire) :
    ECDSAAdd.wires (ctrlNotReg ctrl r) ⊆ (ctrl :: r).toFinset := by
  induction r with
  | nil => intro q hq; simp [ctrlNotReg, ECDSAAdd.wires] at hq
  | cons w ws ih =>
    intro q hq
    simp only [ctrlNotReg, ECDSAAdd.wires_append, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · simp [ECDSAAdd.wires, Instr.wires] at h1
      rcases h1 with rfl | rfl <;> simp
    · have hm := ih h2; simp at hm ⊢; tauto

theorem ctrlNotReg_correct (ctrl : Wire) (r : List Wire) (hnd : (ctrl :: r).Nodup)
    (s : State) (m : List Bool) :
    let res := run (ctrlNotReg ctrl r) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ r → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue r res.basis = if s.basis ctrl then 2 ^ r.length - 1 - ECDSAAdd.regValue r s.basis else ECDSAAdd.regValue r s.basis := by
  induction r generalizing s with
  | nil =>
    simp [ctrlNotReg, run, ECDSAAdd.regValue]
  | cons w ws ih =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hcw : ctrl ≠ w := by
      intro e; subst e; have := hcnt ctrl; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    have hw_not : w ∉ ws := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hnd' : (ctrl :: ws).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons] at this ⊢; omega
    simp only [ctrlNotReg, run_append, run_take,
      show measurementCount [Instr.CX ctrl w] = 0 from rfl, List.drop_zero]
    let s1 : State := run [Instr.CX ctrl w] (m.take 0) s
    have hs1_phase : s1.phase = s.phase := rfl
    have hs1_ctrl : s1.basis ctrl = s.basis ctrl := by simp [s1, run, writeBit, hcw]
    have hs1_w : s1.basis w = (s.basis w ^^ s.basis ctrl) := by simp [s1, run, writeBit]
    have hs1_other : ∀ q, q ≠ w → s1.basis q = s.basis q := fun q hq => by simp [s1, run, writeBit, hq]
    have hrec := ih hnd' s1
    have hws_rv : ECDSAAdd.regValue ws s1.basis = ECDSAAdd.regValue ws s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr ws _ _ (fun q hq => hs1_other q (fun e => hw_not (e ▸ hq)))
    refine ⟨hrec.1.trans hs1_phase, ?_, ?_⟩
    · intro q hq
      have hqw : q ≠ w := fun e => hq (e ▸ List.mem_cons_self)
      have hqws : q ∉ ws := fun hm => hq (List.mem_cons_of_mem _ hm)
      exact (hrec.2.1 q hqws).trans (hs1_other q hqw)
    · change (if (run (ctrlNotReg ctrl ws) m s1).basis w then 1 else 0) +
          2 * ECDSAAdd.regValue ws (run (ctrlNotReg ctrl ws) m s1).basis = _
      rw [hrec.2.1 w hw_not, hrec.2.2, hs1_w, hs1_ctrl, hws_rv]
      have hlt : ECDSAAdd.regValue ws s.basis < 2 ^ ws.length := regValue_lt ws s.basis
      have hpos : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by decide)
      have hcons : ECDSAAdd.regValue (w :: ws) s.basis = (if s.basis w then 1 else 0) + 2 * ECDSAAdd.regValue ws s.basis := by
        simp [ECDSAAdd.regValue]
      rw [hcons]
      cases hc : s.basis ctrl <;> cases hw : s.basis w <;>
        simp only [hc, hw, Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ'] <;> omega

/-- 3-chunk `[86, 85, 85]` Gidney ripple adder with top-`ck` windowed boundary carry erase:
    `tgt ++ [ov] ← (src + tgt) mod 2^257`.
    Uses ONLY `86` carry wires (`carry.length = 86`), `256 + 2 * ck` Toffolis, `256 + 2 * ck` measurements. -/
def wChunkedAdd3 (src tgt carry : List Wire) (zpad cin0 bc0 bc1 ov : Wire) (ck : Nat) : Program :=
  let s0 := src.take 86
  let s1 := (src.drop 86).take 85
  let s2 := src.drop 171
  let t0 := tgt.take 86
  let t1 := (tgt.drop 86).take 85
  let t2 := tgt.drop 171
  addInPlace (s0 ++ [zpad]) (t0 ++ [bc0]) carry cin0 ++
  addInPlace (s1 ++ [zpad]) (t1 ++ [bc1]) (carry.take 85) bc0 ++
  compareLt none (t0.drop (86 - ck)) (s0.drop (86 - ck)) (carry.take ck) cin0 bc0 ++
  addInPlace (s2 ++ [zpad]) (t2 ++ [ov]) (carry.take 85) bc1 ++
  compareLt none (t1.drop (85 - ck)) (s1.drop (85 - ck)) (carry.take ck) cin0 bc1

/-- Single-register goodness predicate for `wChunkedAdd3`: depends ONLY on `t0` (NOT on `src`!). -/
def GoodChunkedAdd3 (ck t0 : Nat) : Prop :=
  (t0 % 2 ^ 86) / 2 ^ (86 - ck) < 2 ^ ck - 1 ∧
  ((t0 / 2 ^ 86) % 2 ^ 85) / 2 ^ (85 - ck) < 2 ^ ck - 1

theorem chunk_cmp_exact {w ck a b cin : Nat} (hck : ck ≤ w)
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hcin : cin ≤ 1)
    (hgood : b / 2 ^ (w - ck) < 2 ^ ck - 1) :
    decide (((a + b + cin) % 2 ^ w) / 2 ^ (w - ck) < a / 2 ^ (w - ck)) =
      decide (2 ^ w ≤ a + b + cin) := by
  have hsh_pos : 0 < 2 ^ (w - ck) := Nat.two_pow_pos _
  have hpow_mul : 2 ^ ck * 2 ^ (w - ck) = 2 ^ w := by rw [← pow_add, Nat.add_sub_cancel' hck]
  have hpow_ck : 1 ≤ 2 ^ ck := Nat.one_le_pow _ _ (by decide)
  have hb_ub : b + 2 ^ (w - ck) + 1 ≤ 2 ^ w := by
    have hdiv := Nat.div_add_mod b (2 ^ (w - ck))
    have hmod := Nat.mod_lt b hsh_pos
    have hle : b / 2 ^ (w - ck) + 1 ≤ 2 ^ ck - 1 := hgood
    have hmul : 2 ^ (w - ck) * (b / 2 ^ (w - ck)) + 2 ^ (w - ck) ≤ 2 ^ (w - ck) * (2 ^ ck - 1) := by
      have := Nat.mul_le_mul_left (2 ^ (w - ck)) hle
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have hsub : 2 ^ (w - ck) * (2 ^ ck - 1) + 2 ^ (w - ck) = 2 ^ w := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm, hpow_mul]
      have : 2 ^ (w - ck) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  by_cases hov : 2 ^ w ≤ a + b + cin
  · have hlt2 : a + b + cin < 2 ^ w + 2 ^ w := by omega
    have hsum : (a + b + cin) % 2 ^ w = a + b + cin - 2 ^ w := by
      have heq : a + b + cin = (a + b + cin - 2 ^ w) + 2 ^ w := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hdiff : (a + b + cin) % 2 ^ w + 2 ^ (w - ck) ≤ a := by rw [hsum]; omega
    have hdiv_le := Nat.div_le_div_right (c := 2 ^ (w - ck)) hdiff
    rw [Nat.add_div_right _ hsh_pos] at hdiv_le
    simp only [hov, decide_true, decide_eq_true_iff]; omega
  · have hsum : (a + b + cin) % 2 ^ w = a + b + cin := Nat.mod_eq_of_lt (by omega)
    have hge : a / 2 ^ (w - ck) ≤ (a + b + cin) / 2 ^ (w - ck) := Nat.div_le_div_right (by omega)
    rw [hsum]
    simp only [hov, decide_false, decide_eq_false_iff_not, Nat.not_lt]; exact hge

theorem wChunkedAdd3_counts (src tgt carry : List Wire) (zpad cin0 bc0 bc1 ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86) (hck : ck ≤ 85) :
    toffoliCount (wChunkedAdd3 src tgt carry zpad cin0 bc0 bc1 ov ck) = 256 + 2 * ck ∧
    measurementCount (wChunkedAdd3 src tgt carry zpad cin0 bc0 bc1 ov ck) = 256 + 2 * ck := by
  have ha0 := addInPlace_counts (src.take 86 ++ [zpad]) (tgt.take 86 ++ [bc0]) carry cin0
    (by simp [hs, ht]) (by simp [ht, hc])
  have ha1 := addInPlace_counts ((src.drop 86).take 85 ++ [zpad]) ((tgt.drop 86).take 85 ++ [bc1]) (carry.take 85) bc0
    (by simp [hs, ht]) (by simp [ht, hc])
  have ha2 := addInPlace_counts (src.drop 171 ++ [zpad]) (tgt.drop 171 ++ [ov]) (carry.take 85) bc1
    (by simp [hs, ht]) (by simp [ht, hc])
  have hc0 := compareLt_counts none ((tgt.take 86).drop (86 - ck)) ((src.take 86).drop (86 - ck)) (carry.take ck) cin0 bc0
    (by simp [hs, ht]) (by simp [ht, hc]; omega)
  have hc1 := compareLt_counts none (((tgt.drop 86).take 85).drop (85 - ck)) (((src.drop 86).take 85).drop (85 - ck))
    (carry.take ck) cin0 bc1 (by simp [hs, ht]) (by simp [ht, hc]; omega)
  simp only [wChunkedAdd3, toffoliCount_append, measurementCount_append,
    ha0.1, ha0.2, ha1.1, ha1.2, ha2.1, ha2.2, hc0.1, hc0.2.1, hc1.1, hc1.2.1,
    List.length_append, List.length_singleton, List.length_take, List.length_drop,
    hs, ht, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  omega

theorem wChunkedAdd3_slots (src tgt carry : List Wire) (zpad cin0 bc0 bc1 ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86) (hck : ck ≤ 85) :
    ECDSAAdd.Challenge.gateSlots (wChunkedAdd3 src tgt carry zpad cin0 bc0 bc1 ov ck) ≤
      12 * 259 + 2 * (12 * ck + 4) := by
  have ha0 := ECDSAAdd.Baselines.addInPlace_gateSlots_le (src.take 86 ++ [zpad]) (tgt.take 86 ++ [bc0]) carry cin0
  have ha1 := ECDSAAdd.Baselines.addInPlace_gateSlots_le ((src.drop 86).take 85 ++ [zpad]) ((tgt.drop 86).take 85 ++ [bc1]) (carry.take 85) bc0
  have ha2 := ECDSAAdd.Baselines.addInPlace_gateSlots_le (src.drop 171 ++ [zpad]) (tgt.drop 171 ++ [ov]) (carry.take 85) bc1
  have hc0 := ECDSAAdd.Baselines.compareLt_gateSlots_le none ((tgt.take 86).drop (86 - ck)) ((src.take 86).drop (86 - ck)) (carry.take ck) cin0 bc0
  have hc1 := ECDSAAdd.Baselines.compareLt_gateSlots_le none (((tgt.drop 86).take 85).drop (85 - ck)) (((src.drop 86).take 85).drop (85 - ck)) (carry.take ck) cin0 bc1
  simp only [wChunkedAdd3, ECDSAAdd.Challenge.gateSlots_append]
  simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop, hs, ht, hc] at ha0 ha1 ha2 hc0 hc1
  omega

theorem wChunkedAdd3_physical (src tgt carry : List Wire) (zpad cin0 bc0 bc1 ov : Wire) (ck : Nat)
    (hnd : (zpad :: cin0 :: bc0 :: bc1 :: ov :: (src ++ tgt ++ carry)).Nodup) :
    GatePhysical (wChunkedAdd3 src tgt carry zpad cin0 bc0 bc1 ov ck) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have mk_nd_add (c t_out : Wire) (sL tL cL : List Wire)
      (hsL : ∀ u, sL.count u ≤ src.count u) (htL : ∀ u, tL.count u ≤ tgt.count u)
      (hcL : ∀ u, cL.count u ≤ carry.count u)
      (hct : (c = cin0 ∨ c = bc0 ∨ c = bc1) ∧ (t_out = bc0 ∨ t_out = bc1 ∨ t_out = ov) ∧ c ≠ t_out) :
      (c :: (sL ++ [zpad]) ++ (tL ++ [t_out]) ++ cL).Nodup := by
    apply List.nodup_iff_count.mpr; intro u
    have hu := hcnt u; have h1 := hsL u; have h2 := htL u; have h3 := hcL u
    simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq] at hu ⊢
    rcases hct with ⟨hc_m, ht_m, hne⟩
    have hhead : (if c = u then 1 else 0) + (if zpad = u then 1 else 0) + (if t_out = u then 1 else 0) ≤
        (if zpad = u then 1 else 0) + (if cin0 = u then 1 else 0) + (if bc0 = u then 1 else 0) +
        (if bc1 = u then 1 else 0) + (if ov = u then 1 else 0) := by
      by_cases huc : c = u <;> by_cases hut : t_out = u
      · exact absurd (huc.trans hut.symm) hne
      · subst huc; rcases hc_m with rfl | rfl | rfl <;> simp [hut] <;> omega
      · subst hut; rcases ht_m with rfl | rfl | rfl <;> simp [huc] <;> omega
      · simp [huc, hut]; omega
    omega
  have mk_nd_cmp (t_out : Wire) (tL sL cL : List Wire)
      (htL : ∀ u, tL.count u ≤ tgt.count u) (hsL : ∀ u, sL.count u ≤ src.count u)
      (hcL : ∀ u, cL.count u ≤ carry.count u) (ht_m : t_out = bc0 ∨ t_out = bc1) :
      (t_out :: cin0 :: (tL ++ sL ++ cL)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u
    have hu := hcnt u; have h1 := htL u; have h2 := hsL u; have h3 := hcL u
    simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq] at hu ⊢
    have hhead : (if t_out = u then 1 else 0) + (if cin0 = u then 1 else 0) ≤
        (if zpad = u then 1 else 0) + (if cin0 = u then 1 else 0) + (if bc0 = u then 1 else 0) +
        (if bc1 = u then 1 else 0) + (if ov = u then 1 else 0) := by
      by_cases hut : t_out = u
      · subst hut; rcases ht_m with rfl | rfl <;> simp <;> omega
      · simp [hut]; omega
    omega
  have hcb0 : cin0 ≠ bc0 := by intro e; subst e; have := hcnt cin0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hbb1 : bc0 ≠ bc1 := by intro e; subst e; have := hcnt bc0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hb1o : bc1 ≠ ov := by intro e; subst e; have := hcnt bc1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  simp only [wChunkedAdd3, gatePhysical_append]
  refine ⟨⟨⟨⟨addInPlace_physical _ _ _ _ (mk_nd_add cin0 bc0 _ _ _ (fun u => (List.take_sublist _ _).count_le u)
      (fun u => (List.take_sublist _ _).count_le u) (fun _ => le_rfl) ⟨by simp, by simp, hcb0⟩),
    addInPlace_physical _ _ _ _ (mk_nd_add bc0 bc1 _ _ _ (fun u => ((List.take_sublist _ _).trans (List.drop_sublist _ _)).count_le u)
      (fun u => ((List.take_sublist _ _).trans (List.drop_sublist _ _)).count_le u)
      (fun u => (List.take_sublist _ _).count_le u) ⟨by simp, by simp, hbb1⟩)⟩,
    ECDSAAdd.Arithmetic.compareLt_physical none _ _ _ cin0 bc0 (mk_nd_cmp bc0 _ _ _
      (fun u => ((List.drop_sublist _ _).trans (List.take_sublist _ _)).count_le u)
      (fun u => ((List.drop_sublist _ _).trans (List.take_sublist _ _)).count_le u)
      (fun u => (List.take_sublist _ _).count_le u) (Or.inl rfl)) (by simp)⟩,
    addInPlace_physical _ _ _ _ (mk_nd_add bc1 ov _ _ _ (fun u => (List.drop_sublist _ _).count_le u)
      (fun u => (List.drop_sublist _ _).count_le u)
      (fun u => (List.take_sublist _ _).count_le u) ⟨by simp, by simp, hb1o⟩)⟩,
    ECDSAAdd.Arithmetic.compareLt_physical none _ _ _ cin0 bc1 (mk_nd_cmp bc1 _ _ _
      (fun u => ((List.drop_sublist _ _).trans ((List.take_sublist _ _).trans (List.drop_sublist _ _))).count_le u)
      (fun u => ((List.drop_sublist _ _).trans ((List.take_sublist _ _).trans (List.drop_sublist _ _))).count_le u)
      (fun u => (List.take_sublist _ _).count_le u) (Or.inr rfl)) (by simp)⟩

theorem wChunkedAdd3_wires (src tgt carry : List Wire) (zpad cin0 bc0 bc1 ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86) (hck : ck ≤ 85) :
    ECDSAAdd.wires (wChunkedAdd3 src tgt carry zpad cin0 bc0 bc1 ov ck) ⊆
      (zpad :: cin0 :: bc0 :: bc1 :: ov :: (src ++ tgt ++ carry)).toFinset := by
  intro w hw
  have ha0 := addInPlace_wires (src.take 86 ++ [zpad]) (tgt.take 86 ++ [bc0]) carry cin0 (by simp [hs, ht]) (by simp [ht, hc])
  have ha1 := addInPlace_wires ((src.drop 86).take 85 ++ [zpad]) ((tgt.drop 86).take 85 ++ [bc1]) (carry.take 85) bc0 (by simp [hs, ht]) (by simp [ht, hc])
  have ha2 := addInPlace_wires (src.drop 171 ++ [zpad]) (tgt.drop 171 ++ [ov]) (carry.take 85) bc1 (by simp [hs, ht]) (by simp [ht, hc])
  have hc0 := (compareLt_wires none ((tgt.take 86).drop (86 - ck)) ((src.take 86).drop (86 - ck)) (carry.take ck) cin0 bc0
    (by simp [hs, ht]) (by simp [ht, hc]; omega)).1
  have hc1 := (compareLt_wires none (((tgt.drop 86).take 85).drop (85 - ck)) (((src.drop 86).take 85).drop (85 - ck)) (carry.take ck) cin0 bc1
    (by simp [hs, ht]) (by simp [ht, hc]; omega)).1
  simp only [wChunkedAdd3, ECDSAAdd.wires_append, Finset.mem_union] at hw
  simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
  rcases hw with (((h | h) | h) | h) | h
  · rw [ha0] at h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | (((hm | rfl) | (hm | rfl)) | hm)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_of_mem_take hm)))))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_take hm)))))))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm)))))
  · rw [ha1] at h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | (((hm | rfl) | (hm | rfl)) | hm)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take hm))))))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hm))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take hm))))))
  · rw [hc0] at h; simp only [Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at h
    rcases h with rfl | rfl | ((hm | hm) | hm)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop hm))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop hm))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take hm))))))
  · rw [ha2] at h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | (((hm | rfl) | (hm | rfl)) | hm)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_of_mem_drop hm)))))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop hm)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take hm))))))
  · rw [hc1] at h; simp only [Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at h
    rcases h with rfl | rfl | ((hm | hm) | hm)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop hm)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop hm)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take hm))))))

/-- Helper splitting a 256-bit register into `[0..86)`, `[86..171)`, `[171..256)`. -/
theorem regValue_split3 (r : List Wire) (hr : r.length = 256) (b : BasisState) :
    ECDSAAdd.regValue r b =
      ECDSAAdd.regValue (r.take 86) b +
      2 ^ 86 * ECDSAAdd.regValue ((r.drop 86).take 85) b +
      2 ^ 171 * ECDSAAdd.regValue (r.drop 171) b := by
  have h1 := regValue_take_drop r 86 b (by omega)
  have h2 := regValue_take_drop (r.drop 86) 85 b (by simp [hr])
  have hdrop : (r.drop 86).drop 85 = r.drop 171 := by rw [List.drop_drop]
  rw [hdrop] at h2
  have hd1 := Nat.div_add_mod (ECDSAAdd.regValue r b) (2 ^ 86)
  have hd2 := Nat.div_add_mod (ECDSAAdd.regValue r b / 2 ^ 86) (2 ^ 85)
  rw [h1.1, h2.1, h2.2, h1.2, show (2 ^ 171 : Nat) = 2 ^ 86 * 2 ^ 85 by norm_num]
  linarith

/-- Exact correctness of `wChunkedAdd3` under `GoodChunkedAdd3 ck (ECDSAAdd.regValue tgt s.basis)`:
    computes `tgt ++ [ov] ← ECDSAAdd.regValue src + ECDSAAdd.regValue tgt` (`0` carry-erase errors),
    resets `bc0, bc1, carry` to `false`, and preserves all wires outside `tgt ++ [ov]` and phase! -/
theorem wChunkedAdd3_correct (src tgt carry : List Wire) (zpad cin0 bc0 bc1 ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86) (hck : ck ≤ 85)
    (hnd : (zpad :: cin0 :: bc0 :: bc1 :: ov :: (src ++ tgt ++ carry)).Nodup)
    (st : State) (m : List Bool)
    (hz0 : st.basis zpad = false) (hcin0 : st.basis cin0 = false)
    (hbc0 : st.basis bc0 = false) (hbc1 : st.basis bc1 = false) (hov0 : st.basis ov = false)
    (hcar0 : ∀ w ∈ carry, st.basis w = false)
    (hgood : GoodChunkedAdd3 ck (ECDSAAdd.regValue tgt st.basis)) :
    let res := run (wChunkedAdd3 src tgt carry zpad cin0 bc0 bc1 ov ck) m st
    res.phase = st.phase ∧
    (∀ q, q ∉ tgt ++ [ov] → res.basis q = st.basis q) ∧
    ECDSAAdd.regValue (tgt ++ [ov]) res.basis = ECDSAAdd.regValue src st.basis + ECDSAAdd.regValue tgt st.basis := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hcb0 : cin0 ≠ bc0 := by intro e; subst e; have := hcnt cin0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hbb1 : bc0 ≠ bc1 := by intro e; subst e; have := hcnt bc0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hb1o : bc1 ≠ ov := by intro e; subst e; have := hcnt bc1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  -- Chunk values of `src` and `tgt`
  let s0 := src.take 86; let s1 := (src.drop 86).take 85; let s2 := src.drop 171
  let t0 := tgt.take 86; let t1 := (tgt.drop 86).take 85; let t2 := tgt.drop 171
  have hs0_l : s0.length = 86 := by simp [s0, hs]
  have hs1_l : s1.length = 85 := by simp [s1, hs]
  have hs2_l : s2.length = 85 := by simp [s2, hs]
  have ht0_l : t0.length = 86 := by simp [t0, ht]
  have ht1_l : t1.length = 85 := by simp [t1, ht]
  have ht2_l : t2.length = 85 := by simp [t2, ht]
  -- Disjointness between the 3 slices of `tgt`
  have htgt_nd : tgt.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hdisj_t01 : ∀ q ∈ t0, q ∉ t1 := by
    intro q h0 h1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h0
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp h1
    simp only [t0, List.length_take, ht] at hi
    simp only [t1, List.length_take, List.length_drop, ht] at hj
    simp only [t0, t1, List.getElem_take, List.getElem_drop] at heq
    have hinj := (List.Nodup.getElem_inj_iff htgt_nd).mp heq; omega
  have hdisj_t02 : ∀ q ∈ t0, q ∉ t2 := by
    intro q h0 h2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h0
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp h2
    simp only [t0, List.length_take, ht] at hi
    simp only [t2, List.length_drop, ht] at hj
    simp only [t0, t2, List.getElem_take, List.getElem_drop] at heq
    have hinj := (List.Nodup.getElem_inj_iff htgt_nd).mp heq; omega
  have hdisj_t12 : ∀ q ∈ t1, q ∉ t2 := by
    intro q h1 h2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp h2
    simp only [t1, List.length_take, List.length_drop, ht] at hi
    simp only [t2, List.length_drop, ht] at hj
    simp only [t1, t2, List.getElem_take, List.getElem_drop] at heq
    have hinj := (List.Nodup.getElem_inj_iff htgt_nd).mp heq; omega
  have hnot_tgt : ∀ q ∈ zpad :: cin0 :: bc0 :: bc1 :: ov :: (src ++ carry), q ∉ tgt := fun q hq hmt => by
    have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt q
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  -- Five sequential steps: use `Triple` composition for zero `take`/`drop` boilerplate!
  let P1 := addInPlace (s0 ++ [zpad]) (t0 ++ [bc0]) carry cin0
  let P2 := addInPlace (s1 ++ [zpad]) (t1 ++ [bc1]) (carry.take 85) bc0
  let P3 := compareLt none (t0.drop (86 - ck)) (s0.drop (86 - ck)) (carry.take ck) cin0 bc0
  let P4 := addInPlace (s2 ++ [zpad]) (t2 ++ [ov]) (carry.take 85) bc1
  let P5 := compareLt none (t1.drop (85 - ck)) (s1.drop (85 - ck)) (carry.take ck) cin0 bc1
  have hrun5 : ∀ (A B : Program) (ms : List Bool) (x : State),
      run (A ++ B) ms x = run B (ms.drop (measurementCount A)) (run A (ms.take (measurementCount A)) x) :=
    fun A B ms x => run_append A B ms x
  -- Peel `wChunkedAdd3` left-to-right via `run_append`
  let m1234 := m.take (measurementCount (((P1 ++ P2) ++ P3) ++ P4))
  let m5 := m.drop (measurementCount (((P1 ++ P2) ++ P3) ++ P4))
  let m123 := m1234.take (measurementCount ((P1 ++ P2) ++ P3))
  let m4 := m1234.drop (measurementCount ((P1 ++ P2) ++ P3))
  let m12 := m123.take (measurementCount (P1 ++ P2))
  let m3 := m123.drop (measurementCount (P1 ++ P2))
  let m1 := m12.take (measurementCount P1)
  let m2 := m12.drop (measurementCount P1)
  let st1 := run P1 m1 st
  let st2 := run P2 m2 st1
  let st3 := run P3 m3 st2
  let st4 := run P4 m4 st3
  let st5 := run P5 m5 st4
  have hrun_eq : run (wChunkedAdd3 src tgt carry zpad cin0 bc0 bc1 ov ck) m st = st5 := by
    change run ((((P1 ++ P2) ++ P3) ++ P4) ++ P5) m st = st5
    rw [run_append, run_append, run_append, run_append]
  -- Initial chunk values
  set A0 := ECDSAAdd.regValue s0 st.basis; set A1 := ECDSAAdd.regValue s1 st.basis; set A2 := ECDSAAdd.regValue s2 st.basis
  set B0 := ECDSAAdd.regValue t0 st.basis; set B1 := ECDSAAdd.regValue t1 st.basis; set B2 := ECDSAAdd.regValue t2 st.basis
  have hA0_lt : A0 < 2 ^ 86 := hs0_l ▸ regValue_lt s0 st.basis
  have hA1_lt : A1 < 2 ^ 85 := hs1_l ▸ regValue_lt s1 st.basis
  have hA2_lt : A2 < 2 ^ 85 := hs2_l ▸ regValue_lt s2 st.basis
  have hB0_lt : B0 < 2 ^ 86 := ht0_l ▸ regValue_lt t0 st.basis
  have hB1_lt : B1 < 2 ^ 85 := ht1_l ▸ regValue_lt t1 st.basis
  have hB2_lt : B2 < 2 ^ 85 := ht2_l ▸ regValue_lt t2 st.basis
  have hB0_eq : B0 = ECDSAAdd.regValue tgt st.basis % 2 ^ 86 := (regValue_take_drop tgt 86 st.basis (by omega)).1
  have hB1_eq : B1 = (ECDSAAdd.regValue tgt st.basis / 2 ^ 86) % 2 ^ 85 := by
    have h1 := (regValue_take_drop tgt 86 st.basis (by omega)).2
    have h2 := (regValue_take_drop (tgt.drop 86) 85 st.basis (by simp [ht])).1
    rw [← h1]; exact h2
  -- Nodup helper for the 5 steps
  have mk_nd_add (c t_out : Wire) (sL tL cL : List Wire)
      (hsL : ∀ u, sL.count u ≤ src.count u) (htL : ∀ u, tL.count u ≤ tgt.count u)
      (hcL : ∀ u, cL.count u ≤ carry.count u)
      (hct : (c = cin0 ∨ c = bc0 ∨ c = bc1) ∧ (t_out = bc0 ∨ t_out = bc1 ∨ t_out = ov) ∧ c ≠ t_out) :
      (c :: (sL ++ [zpad]) ++ (tL ++ [t_out]) ++ cL).Nodup := by
    apply List.nodup_iff_count.mpr; intro u
    have hu := hcnt u; have h1 := hsL u; have h2 := htL u; have h3 := hcL u
    simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq] at hu ⊢
    rcases hct with ⟨hc_m, ht_m, hne⟩
    have hhead : (if c = u then 1 else 0) + (if zpad = u then 1 else 0) + (if t_out = u then 1 else 0) ≤
        (if zpad = u then 1 else 0) + (if cin0 = u then 1 else 0) + (if bc0 = u then 1 else 0) +
        (if bc1 = u then 1 else 0) + (if ov = u then 1 else 0) := by
      by_cases huc : c = u <;> by_cases hut : t_out = u
      · exact absurd (huc.trans hut.symm) hne
      · subst huc; rcases hc_m with rfl | rfl | rfl <;> simp [hut] <;> omega
      · subst hut; rcases ht_m with rfl | rfl | rfl <;> simp [huc] <;> omega
      · simp [huc, hut]; omega
    omega
  have mk_nd_cmp (t_out : Wire) (tL sL cL : List Wire)
      (htL : ∀ u, tL.count u ≤ tgt.count u) (hsL : ∀ u, sL.count u ≤ src.count u)
      (hcL : ∀ u, cL.count u ≤ carry.count u) (ht_m : t_out = bc0 ∨ t_out = bc1) :
      (t_out :: cin0 :: (tL ++ sL ++ cL)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u
    have hu := hcnt u; have h1 := htL u; have h2 := hsL u; have h3 := hcL u
    simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq] at hu ⊢
    have hhead : (if t_out = u then 1 else 0) + (if cin0 = u then 1 else 0) ≤
        (if zpad = u then 1 else 0) + (if cin0 = u then 1 else 0) + (if bc0 = u then 1 else 0) +
        (if bc1 = u then 1 else 0) + (if ov = u then 1 else 0) := by
      by_cases hut : t_out = u
      · subst hut; rcases ht_m with rfl | rfl <;> simp <;> omega
      · simp [hut]; omega
    omega
  -- Step 1: Chunk 0 `[0, 86)`
  obtain ⟨hp1, hfr1, hrv1⟩ := addInPlace_correct (s0 ++ [zpad]) (t0 ++ [bc0]) carry cin0
    (mk_nd_add cin0 bc0 s0 t0 carry (fun u => (List.take_sublist _ _).count_le u)
      (fun u => (List.take_sublist _ _).count_le u) (fun _ => le_rfl) ⟨by simp, by simp, hcb0⟩)
    (by simp [hs0_l, ht0_l]) (by simp [ht0_l, hc]) st m1 hcar0
  have hst1_val : ECDSAAdd.regValue t0 st1.basis + 2 ^ 86 * (st1.basis bc0).toNat = A0 + B0 := by
    have hs0z : ECDSAAdd.regValue (s0 ++ [zpad]) st.basis = A0 := by rw [regValue_append]; simp [ECDSAAdd.regValue, hz0, A0]
    have ht0b : ECDSAAdd.regValue (t0 ++ [bc0]) st.basis = B0 := by rw [regValue_append]; simp [ECDSAAdd.regValue, hbc0, B0]
    rw [hs0z, ht0b, hcin0, Bool.toNat_false, Nat.add_zero, List.length_append, List.length_singleton, ht0_l] at hrv1
    have hlt1 : A0 + B0 < 2 ^ (86 + 1) := by rw [pow_succ]; omega
    rw [Nat.mod_eq_of_lt hlt1, regValue_append, ht0_l] at hrv1
    have hbc : ECDSAAdd.regValue [bc0] st1.basis = (st1.basis bc0).toNat := by cases h : st1.basis bc0 <;> simp [ECDSAAdd.regValue, h]
    rw [hbc] at hrv1; exact hrv1
  have hst1_t0 : ECDSAAdd.regValue t0 st1.basis = (A0 + B0) % 2 ^ 86 := by
    have hlt := ht0_l ▸ regValue_lt t0 st1.basis
    rw [← hst1_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hst1_bc0 : st1.basis bc0 = decide (2 ^ 86 ≤ A0 + B0) := by
    have hlt := ht0_l ▸ regValue_lt t0 st1.basis
    cases h : st1.basis bc0 <;> simp [h] at hst1_val ⊢ <;> omega
  -- Step 2: Chunk 1 `[86, 171)` with `cin = bc0`
  have hst1_car : ∀ w ∈ carry.take 85, st1.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hw_not : w ∉ t0 ++ [bc0] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨fun hm => hnot_tgt w (by simp [hwc]) (List.mem_of_mem_take hm), fun e => by
        subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega⟩
    exact (hfr1 w hw_not).trans (hcar0 w hwc)
  obtain ⟨hp2, hfr2, hrv2⟩ := addInPlace_correct (s1 ++ [zpad]) (t1 ++ [bc1]) (carry.take 85) bc0
    (mk_nd_add bc0 bc1 s1 t1 (carry.take 85) (fun u => ((List.take_sublist _ _).trans (List.drop_sublist _ _)).count_le u)
      (fun u => ((List.take_sublist _ _).trans (List.drop_sublist _ _)).count_le u)
      (fun u => (List.take_sublist _ _).count_le u) ⟨by simp, by simp, hbb1⟩)
    (by simp [hs1_l, ht1_l]) (by simp [ht1_l, hc]) st1 m2 hst1_car
  have hst1_s1 : ECDSAAdd.regValue s1 st1.basis = A1 :=
    ECDSAAdd.Arithmetic.regValue_congr s1 _ _ (fun q hq => hfr1 q (by
      have hqs : q ∈ src := List.mem_of_mem_drop (List.mem_of_mem_take hq)
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt q (by simp [hqs]) (List.mem_of_mem_take hm), fun e => by
        subst e; have h1 := List.count_pos_iff.mpr hqs; have h2 := hcnt q
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega⟩))
  have hst1_t1 : ECDSAAdd.regValue t1 st1.basis = B1 :=
    ECDSAAdd.Arithmetic.regValue_congr t1 _ _ (fun q hq => hfr1 q (by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hdisj_t01 q hm hq, fun e => hnot_tgt bc0 (by simp) (e ▸ List.mem_of_mem_drop (List.mem_of_mem_take hq))⟩))
  have hst1_z : st1.basis zpad = false := (hfr1 zpad (by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun hm => hnot_tgt zpad (by simp) (List.mem_of_mem_take hm), fun e => by
      have := hcnt zpad; rw [e] at this; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega⟩)).trans hz0
  have hst1_bc1 : st1.basis bc1 = false := (hfr1 bc1 (by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun hm => hnot_tgt bc1 (by simp) (List.mem_of_mem_take hm), hbb1.symm⟩)).trans hbc1
  have hst2_val : ECDSAAdd.regValue t1 st2.basis + 2 ^ 85 * (st2.basis bc1).toNat = A1 + B1 + (st1.basis bc0).toNat := by
    have hs1z : ECDSAAdd.regValue (s1 ++ [zpad]) st1.basis = A1 := by rw [regValue_append, hst1_s1]; simp [ECDSAAdd.regValue, hst1_z]
    have ht1b : ECDSAAdd.regValue (t1 ++ [bc1]) st1.basis = B1 := by rw [regValue_append, hst1_t1]; simp [ECDSAAdd.regValue, hst1_bc1]
    rw [hs1z, ht1b, List.length_append, List.length_singleton, ht1_l] at hrv2
    have hlt2 : A1 + B1 + (st1.basis bc0).toNat < 2 ^ (85 + 1) := by
      have : (st1.basis bc0).toNat ≤ 1 := by cases st1.basis bc0 <;> decide
      rw [pow_succ]; omega
    rw [Nat.mod_eq_of_lt hlt2, regValue_append, ht1_l] at hrv2
    have hbc : ECDSAAdd.regValue [bc1] st2.basis = (st2.basis bc1).toNat := by cases h : st2.basis bc1 <;> simp [ECDSAAdd.regValue, h]
    rw [hbc] at hrv2; exact hrv2
  have hst2_t1 : ECDSAAdd.regValue t1 st2.basis = (A1 + B1 + (st1.basis bc0).toNat) % 2 ^ 85 := by
    have hlt := ht1_l ▸ regValue_lt t1 st2.basis
    rw [← hst2_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hst2_bc1 : st2.basis bc1 = decide (2 ^ 85 ≤ A1 + B1 + (st1.basis bc0).toNat) := by
    have hlt := ht1_l ▸ regValue_lt t1 st2.basis
    cases h : st2.basis bc1 <;> simp [h] at hst2_val ⊢ <;> omega
  -- Step 3: Erase `bc0` via top-`ck` compare on `(t0, s0)`
  have hst2_not_t1b : ∀ q, q ∉ t1 ++ [bc1] → st2.basis q = st1.basis q := hfr2
  have hst2_t0_same : ECDSAAdd.regValue t0 st2.basis = (A0 + B0) % 2 ^ 86 := by
    rw [← hst1_t0]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hfr2 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hdisj_t01 q hq, fun e => hnot_tgt bc1 (by simp) (e ▸ List.mem_of_mem_take hq)⟩)
  have hst2_s0_same : ECDSAAdd.regValue s0 st2.basis = A0 := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hqs : q ∈ src := List.mem_of_mem_take hq
    have hn2 : q ∉ t1 ++ [bc1] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt q (by simp [hqs]) (List.mem_of_mem_drop (List.mem_of_mem_take hm)), fun e => by
        subst e; have h1 := List.count_pos_iff.mpr hqs; have h2 := hcnt q
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega⟩
    have hn1 : q ∉ t0 ++ [bc0] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt q (by simp [hqs]) (List.mem_of_mem_take hm), fun e => by
        subst e; have h1 := List.count_pos_iff.mpr hqs; have h2 := hcnt q
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega⟩
    exact (hfr2 q hn2).trans (hfr1 q hn1)
  have hst2_car : ∀ w ∈ carry.take ck, st2.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have h85 : w ∈ carry.take 85 := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      simp only [List.length_take, hc] at hi
      rw [List.getElem_take]; exact List.mem_iff_getElem.mpr ⟨i, by simp [hc]; omega, by simp⟩
    have hn2 : w ∉ t1 ++ [bc1] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt w (by simp [hwc]) (List.mem_of_mem_drop (List.mem_of_mem_take hm)), fun e => by
        subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega⟩
    exact (hfr2 w hn2).trans (hst1_car w h85)
  have hst2_cin0 : st2.basis cin0 = false := by
    have hn2 : cin0 ∉ t1 ++ [bc1] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt cin0 (by simp) (List.mem_of_mem_drop (List.mem_of_mem_take hm)), fun e => by
        subst e; have := hcnt cin0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega⟩
    have hn1 : cin0 ∉ t0 ++ [bc0] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt cin0 (by simp) (List.mem_of_mem_take hm), hcb0⟩
    exact (hfr2 cin0 hn2).trans ((hfr1 cin0 hn1).trans hcin0)
  obtain ⟨hp3, hfr3, htg3⟩ := compareLt_correct none (t0.drop (86 - ck)) (s0.drop (86 - ck)) (carry.take ck) cin0 bc0
    (mk_nd_cmp bc0 _ _ _ (fun u => ((List.drop_sublist _ _).trans (List.take_sublist _ _)).count_le u)
      (fun u => ((List.drop_sublist _ _).trans (List.take_sublist _ _)).count_le u)
      (fun u => (List.take_sublist _ _).count_le u) (Or.inl rfl))
    (by simp) (by simp [ht0_l, hs0_l]) (by simp [ht0_l, hc]; omega) st2 m3 hst2_cin0 hst2_car
  have hst3_bc0 : st3.basis bc0 = false := by
    have hbc0_2 : st2.basis bc0 = st1.basis bc0 := hfr2 bc0 (by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt bc0 (by simp) (List.mem_of_mem_drop (List.mem_of_mem_take hm)), hbb1⟩)
    have htd : ECDSAAdd.regValue (t0.drop (86 - ck)) st2.basis = ((A0 + B0) % 2 ^ 86) / 2 ^ (86 - ck) := by
      rw [← hst2_t0_same]; exact (regValue_take_drop t0 (86 - ck) st2.basis (by omega)).2
    have hsd : ECDSAAdd.regValue (s0.drop (86 - ck)) st2.basis = A0 / 2 ^ (86 - ck) := by
      rw [← hst2_s0_same]; exact (regValue_take_drop s0 (86 - ck) st2.basis (by omega)).2
    have hcmp := chunk_cmp_exact (w := 86) (ck := ck) (a := A0) (b := B0) (cin := 0) (by omega) hA0_lt hB0_lt (by omega)
      (hB0_eq ▸ hgood.1)
    simp only [Nat.add_zero] at hcmp
    rw [htg3, hbc0_2, hst1_bc0, htd, hsd]; simp only [controlValue, Bool.true_and, hcmp, Bool.xor_self]
  -- Step 4: Chunk 2 `[171, 256)` with `cin = bc1`
  have hst3_car : ∀ w ∈ carry.take 85, st3.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hw_ne0 : w ≠ bc0 := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    have hn2 : w ∉ t1 ++ [bc1] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt w (by simp [hwc]) (List.mem_of_mem_drop (List.mem_of_mem_take hm)), fun e => by
        subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega⟩
    exact (hfr3 w hw_ne0).trans ((hfr2 w hn2).trans (hst1_car w hw))
  obtain ⟨hp4, hfr4, hrv4⟩ := addInPlace_correct (s2 ++ [zpad]) (t2 ++ [ov]) (carry.take 85) bc1
    (mk_nd_add bc1 ov s2 t2 (carry.take 85) (fun u => (List.drop_sublist _ _).count_le u)
      (fun u => (List.drop_sublist _ _).count_le u)
      (fun u => (List.take_sublist _ _).count_le u) ⟨by simp, by simp, hb1o⟩)
    (by simp [hs2_l, ht2_l]) (by simp [ht2_l, hc]) st3 m4 hst3_car
  have hst3_s2 : ECDSAAdd.regValue s2 st3.basis = A2 :=
    ECDSAAdd.Arithmetic.regValue_congr s2 _ _ (fun q hq => by
      have hqs : q ∈ src := List.mem_of_mem_drop hq
      have hnb0 : q ≠ bc0 := fun e => by subst e; have h1 := List.count_pos_iff.mpr hqs; have h2 := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
      have hnb1 : q ≠ bc1 := fun e => by subst e; have h1 := List.count_pos_iff.mpr hqs; have h2 := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
      have hnt : q ∉ tgt := fun hm => hnot_tgt q (by simp [hqs]) hm
      exact (hfr3 q hnb0).trans ((hfr2 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnt (List.mem_of_mem_drop (List.mem_of_mem_take hm)), hnb1⟩)).trans
        (hfr1 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnt (List.mem_of_mem_take hm), hnb0⟩))))
  have hst3_t2 : ECDSAAdd.regValue t2 st3.basis = B2 :=
    ECDSAAdd.Arithmetic.regValue_congr t2 _ _ (fun q hq => by
      have hnb0 : q ≠ bc0 := fun e => hnot_tgt bc0 (by simp) (e ▸ List.mem_of_mem_drop hq)
      have hnb1 : q ≠ bc1 := fun e => hnot_tgt bc1 (by simp) (e ▸ List.mem_of_mem_drop hq)
      exact (hfr3 q hnb0).trans ((hfr2 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hdisj_t12 q hm hq, hnb1⟩)).trans
        (hfr1 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hdisj_t02 q hm hq, hnb0⟩))))
  have hst3_z : st3.basis zpad = false := by
    have hzb0 : zpad ≠ bc0 := fun e => by subst e; have := hcnt zpad; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    have hzb1 : zpad ≠ bc1 := fun e => by subst e; have := hcnt zpad; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    exact (hfr3 zpad hzb0).trans ((hfr2 zpad (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnot_tgt zpad (by simp) (List.mem_of_mem_drop (List.mem_of_mem_take hm)), hzb1⟩)).trans hst1_z)
  have hst3_ov : st3.basis ov = false := by
    have hob0 : ov ≠ bc0 := fun e => by subst e; have := hcnt ov; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    exact (hfr3 ov hob0).trans ((hfr2 ov (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnot_tgt ov (by simp) (List.mem_of_mem_drop (List.mem_of_mem_take hm)), hb1o.symm⟩)).trans
      ((hfr1 ov (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnot_tgt ov (by simp) (List.mem_of_mem_take hm), hob0⟩)).trans hov0))
  have hst3_bc1 : st3.basis bc1 = st2.basis bc1 := hfr3 bc1 hbb1.symm
  have hst4_val : ECDSAAdd.regValue t2 st4.basis + 2 ^ 85 * (st4.basis ov).toNat = A2 + B2 + (st2.basis bc1).toNat := by
    have hs2z : ECDSAAdd.regValue (s2 ++ [zpad]) st3.basis = A2 := by rw [regValue_append, hst3_s2]; simp [ECDSAAdd.regValue, hst3_z]
    have ht2o : ECDSAAdd.regValue (t2 ++ [ov]) st3.basis = B2 := by rw [regValue_append, hst3_t2]; simp [ECDSAAdd.regValue, hst3_ov]
    rw [hs2z, ht2o, hst3_bc1, List.length_append, List.length_singleton, ht2_l] at hrv4
    have hlt3 : A2 + B2 + (st2.basis bc1).toNat < 2 ^ (85 + 1) := by
      have : (st2.basis bc1).toNat ≤ 1 := by cases st2.basis bc1 <;> decide
      rw [pow_succ]; omega
    rw [Nat.mod_eq_of_lt hlt3, regValue_append, ht2_l] at hrv4
    have hov_rv : ECDSAAdd.regValue [ov] st4.basis = (st4.basis ov).toNat := by cases h : st4.basis ov <;> simp [ECDSAAdd.regValue, h]
    rw [hov_rv] at hrv4; exact hrv4
  -- Step 5: Erase `bc1` via top-`ck` compare on `(t1, s1)`
  have hst4_cin0 : st4.basis cin0 = false := by
    have hc4 : cin0 ∉ t2 ++ [ov] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt cin0 (by simp) (List.mem_of_mem_drop hm), fun e => by
        subst e; have := hcnt cin0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega⟩
    exact (hfr4 cin0 hc4).trans ((hfr3 cin0 hcb0).trans hst2_cin0)
  have hst4_car : ∀ w ∈ carry.take ck, st4.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have h85 : w ∈ carry.take 85 := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      simp only [List.length_take, hc] at hi
      rw [List.getElem_take]; exact List.mem_iff_getElem.mpr ⟨i, by simp [hc]; omega, by simp⟩
    have hn4 : w ∉ t2 ++ [ov] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt w (by simp [hwc]) (List.mem_of_mem_drop hm), fun e => by
        subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega⟩
    exact (hfr4 w hn4).trans (hst3_car w h85)
  obtain ⟨hp5, hfr5, htg5⟩ := compareLt_correct none (t1.drop (85 - ck)) (s1.drop (85 - ck)) (carry.take ck) cin0 bc1
    (mk_nd_cmp bc1 _ _ _
      (fun u => ((List.drop_sublist _ _).trans ((List.take_sublist _ _).trans (List.drop_sublist _ _))).count_le u)
      (fun u => ((List.drop_sublist _ _).trans ((List.take_sublist _ _).trans (List.drop_sublist _ _))).count_le u)
      (fun u => (List.take_sublist _ _).count_le u) (Or.inr rfl))
    (by simp) (by simp [ht1_l, hs1_l]) (by simp [ht1_l, hc]; omega) st4 m5 hst4_cin0 hst4_car
  have hst4_t1 : ECDSAAdd.regValue t1 st4.basis = (A1 + B1 + (st1.basis bc0).toNat) % 2 ^ 85 := by
    rw [← hst2_t1]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hnb0 : q ≠ bc0 := fun e => hnot_tgt bc0 (by simp) (e ▸ List.mem_of_mem_drop (List.mem_of_mem_take hq))
    have hn4 : q ∉ t2 ++ [ov] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hdisj_t12 q hq, fun e => hnot_tgt ov (by simp) (e ▸ List.mem_of_mem_drop (List.mem_of_mem_take hq))⟩
    exact (hfr4 q hn4).trans (hfr3 q hnb0)
  have hst4_s1 : ECDSAAdd.regValue s1 st4.basis = A1 := by
    rw [← hst1_s1]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hqs : q ∈ src := List.mem_of_mem_drop (List.mem_of_mem_take hq)
    have hnt : q ∉ tgt := fun hm => hnot_tgt q (by simp [hqs]) hm
    have hnb0 : q ≠ bc0 := fun e => by subst e; have h1 := List.count_pos_iff.mpr hqs; have h2 := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    have hnb1 : q ≠ bc1 := fun e => by subst e; have h1 := List.count_pos_iff.mpr hqs; have h2 := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    have hno : q ≠ ov := fun e => by subst e; have h1 := List.count_pos_iff.mpr hqs; have h2 := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    exact (hfr4 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnt (List.mem_of_mem_drop hm), hno⟩)).trans
      ((hfr3 q hnb0).trans (hfr2 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnt (List.mem_of_mem_drop (List.mem_of_mem_take hm)), hnb1⟩)))
  have hst5_bc1 : st5.basis bc1 = false := by
    have hbc1_4 : st4.basis bc1 = st2.basis bc1 := (hfr4 bc1 (by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt bc1 (by simp) (List.mem_of_mem_drop hm), hb1o⟩)).trans hst3_bc1
    have htd : ECDSAAdd.regValue (t1.drop (85 - ck)) st4.basis = ((A1 + B1 + (st1.basis bc0).toNat) % 2 ^ 85) / 2 ^ (85 - ck) := by
      rw [← hst4_t1]; exact (regValue_take_drop t1 (85 - ck) st4.basis (by omega)).2
    have hsd : ECDSAAdd.regValue (s1.drop (85 - ck)) st4.basis = A1 / 2 ^ (85 - ck) := by
      rw [← hst4_s1]; exact (regValue_take_drop s1 (85 - ck) st4.basis (by omega)).2
    have hcmp := chunk_cmp_exact (w := 85) (ck := ck) (a := A1) (b := B1) (cin := (st1.basis bc0).toNat)
      (by omega) hA1_lt hB1_lt (by cases st1.basis bc0 <;> decide) (hB1_eq ▸ hgood.2)
    rw [htg5, hbc1_4, hst2_bc1, htd, hsd]; simp only [controlValue, Bool.true_and, hcmp, Bool.xor_self]
  -- Combine all 5 steps!
  rw [hrun_eq]
  refine ⟨hp5.trans (hp4.trans (hp3.trans (hp2.trans hp1))), ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_singleton, not_or] at hq
    by_cases hqb0 : q = bc0
    · have hb0_ne_ov : bc0 ≠ ov := fun e => by subst e; have := hcnt bc0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
      rw [hqb0, hfr5 bc0 hbb1, hfr4 bc0 (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnot_tgt bc0 (by simp) (List.mem_of_mem_drop hm), hb0_ne_ov⟩), hst3_bc0, hbc0]
    · by_cases hqb1 : q = bc1
      · rw [hqb1, hst5_bc1, hbc1]
      · exact (hfr5 q hqb1).trans ((hfr4 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hq.1 (List.mem_of_mem_drop hm), hq.2⟩)).trans
          ((hfr3 q hqb0).trans ((hfr2 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hq.1 (List.mem_of_mem_drop (List.mem_of_mem_take hm)), hqb1⟩)).trans
            (hfr1 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hq.1 (List.mem_of_mem_take hm), hqb0⟩)))))
  · -- Final arithmetic: `t0 + 2^86 * t1 + 2^171 * t2 + 2^256 * ov = (A0 + B0) + 2^86*(A1 + B1) + 2^171*(A2 + B2)`
    have h5_t0 : ECDSAAdd.regValue t0 st5.basis = ECDSAAdd.regValue t0 st1.basis := by
      apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      have hqt : q ∈ tgt := List.mem_of_mem_take hq
      have hnb0 : q ≠ bc0 := fun e => hnot_tgt bc0 (by simp) (e ▸ hqt)
      have hnb1 : q ≠ bc1 := fun e => hnot_tgt bc1 (by simp) (e ▸ hqt)
      have hno : q ≠ ov := fun e => hnot_tgt ov (by simp) (e ▸ hqt)
      exact (hfr5 q hnb1).trans ((hfr4 q (by simp [hno, hdisj_t02 q hq])).trans
        ((hfr3 q hnb0).trans (hfr2 q (by simp [hnb1, hdisj_t01 q hq]))))
    have h5_t1 : ECDSAAdd.regValue t1 st5.basis = ECDSAAdd.regValue t1 st2.basis := by
      apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      have hqt : q ∈ tgt := List.mem_of_mem_drop (List.mem_of_mem_take hq)
      have hnb0 : q ≠ bc0 := fun e => hnot_tgt bc0 (by simp) (e ▸ hqt)
      have hnb1 : q ≠ bc1 := fun e => hnot_tgt bc1 (by simp) (e ▸ hqt)
      have hno : q ≠ ov := fun e => hnot_tgt ov (by simp) (e ▸ hqt)
      exact (hfr5 q hnb1).trans ((hfr4 q (by simp [hno, hdisj_t12 q hq])).trans (hfr3 q hnb0))
    have h5_t2 : ECDSAAdd.regValue t2 st5.basis = ECDSAAdd.regValue t2 st4.basis :=
      ECDSAAdd.Arithmetic.regValue_congr t2 _ _ (fun q hq => hfr5 q (fun e => hnot_tgt bc1 (by simp) (e ▸ List.mem_of_mem_drop hq)))
    have h5_ov : st5.basis ov = st4.basis ov := hfr5 ov hb1o.symm
    rw [regValue_append, ht, regValue_split3 tgt ht st5.basis, regValue_split3 src hs st.basis, regValue_split3 tgt ht st.basis]
    change ECDSAAdd.regValue t0 st5.basis + 2 ^ 86 * ECDSAAdd.regValue t1 st5.basis + 2 ^ 171 * ECDSAAdd.regValue t2 st5.basis +
        2 ^ 256 * ECDSAAdd.regValue [ov] st5.basis = A0 + 2 ^ 86 * A1 + 2 ^ 171 * A2 + (B0 + 2 ^ 86 * B1 + 2 ^ 171 * B2)
    have hov_rv : ECDSAAdd.regValue [ov] st5.basis = (st4.basis ov).toNat := by
      rw [show ECDSAAdd.regValue [ov] st5.basis = (st5.basis ov).toNat by cases h : st5.basis ov <;> simp [ECDSAAdd.regValue, h], h5_ov]
    rw [h5_t0, h5_t1, h5_t2, hov_rv]
    have hp171 : (2 ^ 256 : Nat) = 2 ^ 171 * 2 ^ 85 := by norm_num
    have hp86 : (2 ^ 171 : Nat) = 2 ^ 86 * 2 ^ 85 := by norm_num
    linarith

/-- Cardinality of `z : Fp` violating `GoodChunkedAdd3 ck z.val`: `≤ 2 * 2 ^ (256 - ck)`! -/
theorem goodChunkedAdd3_bad_card {ck : Nat} (hck : ck ≤ 85) :
    (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodChunkedAdd3 ck z.val)).card ≤ 2 * 2 ^ (256 - ck) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  let S0 := Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ ((z.val % 2 ^ 86) / 2 ^ (86 - ck) < 2 ^ ck - 1))
  let S1 := Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ (((z.val / 2 ^ 86) % 2 ^ 85) / 2 ^ (85 - ck) < 2 ^ ck - 1))
  have hsub : Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodChunkedAdd3 ck z.val) ⊆ S0 ∪ S1 := by
    intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodChunkedAdd3, not_and_or,
      Finset.mem_union, S0, S1] at hz ⊢; exact hz
  have hc0 : S0.card ≤ 2 ^ (256 - ck) := by
    -- Map `z ↦ (z / 2^86) * 2^(86 - ck) + (z % 2^(86 - ck)) ∈ Fin (2^(256 - ck))`
    let f0 : ECDSAAdd.Fp → Fin (2 ^ (256 - ck)) := fun z =>
      ⟨(z.val / 2 ^ 86) * 2 ^ (86 - ck) + z.val % 2 ^ (86 - ck), by
        have hz : z.val < 2 ^ 256 := z.isLt.trans p_lt_two256
        have hq : z.val / 2 ^ 86 < 2 ^ 170 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 86)]; exact hz.trans_eq (by norm_num)
        have hr : z.val % 2 ^ (86 - ck) < 2 ^ (86 - ck) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hpow : 2 ^ 170 * 2 ^ (86 - ck) = 2 ^ (256 - ck) := by rw [← pow_add]; congr 1; omega
        have hle : (z.val / 2 ^ 86 + 1) * 2 ^ (86 - ck) ≤ 2 ^ 170 * 2 ^ (86 - ck) :=
          Nat.mul_le_mul_right _ hq
        rw [Nat.add_mul, Nat.one_mul, hpow] at hle; omega⟩
    have hinj0 : Set.InjOn f0 (S0 : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hb
      simp only [f0, Fin.mk.injEq] at heq
      have hpos := Nat.two_pow_pos (86 - ck)
      have ha_r := Nat.mod_lt a.val hpos; have hb_r := Nat.mod_lt b.val hpos
      have hq_eq : a.val / 2 ^ 86 = b.val / 2 ^ 86 := by
        have h1 := congrArg (· / 2 ^ (86 - ck)) heq
        dsimp only at h1
        rw [mul_add_div_eq _ _ _ hpos ha_r, mul_add_div_eq _ _ _ hpos hb_r] at h1
        exact h1
      have hr_eq : a.val % 2 ^ (86 - ck) = b.val % 2 ^ (86 - ck) := by rw [hq_eq] at heq; omega
      have htop_eq (x : Nat) (hx : 2 ^ ck - 1 ≤ (x % 2 ^ 86) / 2 ^ (86 - ck)) :
          (x % 2 ^ 86) / 2 ^ (86 - ck) = 2 ^ ck - 1 := by
        have hlt : (x % 2 ^ 86) / 2 ^ (86 - ck) < 2 ^ ck := by
          rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, show ck + (86 - ck) = 86 by omega]
          exact Nat.mod_lt _ (Nat.two_pow_pos 86)
        omega
      have hmod_mod (x : Nat) : (x % 2 ^ 86) % 2 ^ (86 - ck) = x % 2 ^ (86 - ck) :=
        Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega))
      have hlo_eq : a.val % 2 ^ 86 = b.val % 2 ^ 86 := by
        have ha1 := Nat.div_add_mod (a.val % 2 ^ 86) (2 ^ (86 - ck))
        have hb1 := Nat.div_add_mod (b.val % 2 ^ 86) (2 ^ (86 - ck))
        rw [htop_eq a.val ha, hmod_mod] at ha1
        rw [htop_eq b.val hb, hmod_mod] at hb1
        omega
      have ha_full := Nat.div_add_mod a.val (2 ^ 86)
      have hb_full := Nat.div_add_mod b.val (2 ^ 86)
      exact (ZMod.val_injective ECDSAAdd.p) (by omega)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn f0 (fun _ _ => Finset.mem_univ _) hinj0
  have hc1 : S1.card ≤ 2 ^ (256 - ck) := by
    -- Map `z ↦ ((z / 2^171) * 2^(85 - ck) + ((z / 2^86) % 2^(85 - ck))) * 2^86 + (z % 2^86) ∈ Fin (2^(256 - ck))`
    let f1 : ECDSAAdd.Fp → Fin (2 ^ (256 - ck)) := fun z =>
      ⟨((z.val / 2 ^ 171) * 2 ^ (85 - ck) + (z.val / 2 ^ 86) % 2 ^ (85 - ck)) * 2 ^ 86 + z.val % 2 ^ 86, by
        have hz : z.val < 2 ^ 256 := z.isLt.trans p_lt_two256
        have hq2 : z.val / 2 ^ 171 < 2 ^ 85 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 171)]; exact hz.trans_eq (by norm_num)
        have hr1 : (z.val / 2 ^ 86) % 2 ^ (85 - ck) < 2 ^ (85 - ck) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hr0 : z.val % 2 ^ 86 < 2 ^ 86 := Nat.mod_lt _ (Nat.two_pow_pos 86)
        have hmid_lt : (z.val / 2 ^ 171) * 2 ^ (85 - ck) + (z.val / 2 ^ 86) % 2 ^ (85 - ck) < 2 ^ (170 - ck) := by
          have hpow : 2 ^ 85 * 2 ^ (85 - ck) = 2 ^ (170 - ck) := by rw [← pow_add]; congr 1; omega
          have hle : (z.val / 2 ^ 171 + 1) * 2 ^ (85 - ck) ≤ 2 ^ 85 * 2 ^ (85 - ck) :=
            Nat.mul_le_mul_right _ hq2
          rw [Nat.add_mul, Nat.one_mul, hpow] at hle; omega
        have hpow2 : 2 ^ (170 - ck) * 2 ^ 86 = 2 ^ (256 - ck) := by rw [← pow_add]; congr 1; omega
        have hle2 : (((z.val / 2 ^ 171) * 2 ^ (85 - ck) + (z.val / 2 ^ 86) % 2 ^ (85 - ck)) + 1) * 2 ^ 86 ≤ 2 ^ (170 - ck) * 2 ^ 86 :=
          Nat.mul_le_mul_right _ hmid_lt
        rw [Nat.add_mul, Nat.one_mul, hpow2] at hle2; omega⟩
    have hinj1 : Set.InjOn f1 (S1 : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hb
      simp only [f1, Fin.mk.injEq] at heq
      have hp86 := Nat.two_pow_pos 86
      have hp85 := Nat.two_pow_pos (85 - ck)
      have ha0 := Nat.mod_lt a.val hp86; have hb0 := Nat.mod_lt b.val hp86
      have hmid_eq : (a.val / 2 ^ 171) * 2 ^ (85 - ck) + (a.val / 2 ^ 86) % 2 ^ (85 - ck) =
          (b.val / 2 ^ 171) * 2 ^ (85 - ck) + (b.val / 2 ^ 86) % 2 ^ (85 - ck) := by
        have h1 := congrArg (· / 2 ^ 86) heq
        dsimp only at h1
        rw [mul_add_div_eq _ _ _ hp86 ha0, mul_add_div_eq _ _ _ hp86 hb0] at h1
        exact h1
      have hr0_eq : a.val % 2 ^ 86 = b.val % 2 ^ 86 := by rw [hmid_eq] at heq; omega
      have ha1 := Nat.mod_lt (a.val / 2 ^ 86) hp85; have hb1 := Nat.mod_lt (b.val / 2 ^ 86) hp85
      have hq2_eq : a.val / 2 ^ 171 = b.val / 2 ^ 171 := by
        have h1 := congrArg (· / 2 ^ (85 - ck)) hmid_eq
        dsimp only at h1
        rw [mul_add_div_eq _ _ _ hp85 ha1, mul_add_div_eq _ _ _ hp85 hb1] at h1
        exact h1
      have hr1_eq : (a.val / 2 ^ 86) % 2 ^ (85 - ck) = (b.val / 2 ^ 86) % 2 ^ (85 - ck) := by rw [hq2_eq] at hmid_eq; omega
      have htop_eq (x : Nat) (hx : 2 ^ ck - 1 ≤ ((x / 2 ^ 86) % 2 ^ 85) / 2 ^ (85 - ck)) :
          ((x / 2 ^ 86) % 2 ^ 85) / 2 ^ (85 - ck) = 2 ^ ck - 1 := by
        have hlt : ((x / 2 ^ 86) % 2 ^ 85) / 2 ^ (85 - ck) < 2 ^ ck := by
          rw [Nat.div_lt_iff_lt_mul hp85, ← pow_add, show ck + (85 - ck) = 85 by omega]
          exact Nat.mod_lt _ (Nat.two_pow_pos 85)
        omega
      have hmod_mod (x : Nat) : ((x / 2 ^ 86) % 2 ^ 85) % 2 ^ (85 - ck) = (x / 2 ^ 86) % 2 ^ (85 - ck) :=
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
      have hchunk1_eq : (a.val / 2 ^ 86) % 2 ^ 85 = (b.val / 2 ^ 86) % 2 ^ 85 := by
        have h1 := Nat.div_add_mod ((a.val / 2 ^ 86) % 2 ^ 85) (2 ^ (85 - ck))
        have h2 := Nat.div_add_mod ((b.val / 2 ^ 86) % 2 ^ 85) (2 ^ (85 - ck))
        rw [htop_eq a.val ha, hmod_mod] at h1; rw [htop_eq b.val hb, hmod_mod] at h2; omega
      have hdiv171 (x : Nat) : (x / 2 ^ 86) / 2 ^ 85 = x / 2 ^ 171 := by
        rw [Nat.div_div_eq_div_mul]; congr 1
      have hq86_eq : a.val / 2 ^ 86 = b.val / 2 ^ 86 := by
        have h1 := Nat.div_add_mod (a.val / 2 ^ 86) (2 ^ 85)
        have h2 := Nat.div_add_mod (b.val / 2 ^ 86) (2 ^ 85)
        rw [hdiv171] at h1 h2; omega
      have ha_full := Nat.div_add_mod a.val (2 ^ 86)
      have hb_full := Nat.div_add_mod b.val (2 ^ 86)
      exact (ZMod.val_injective ECDSAAdd.p) (by omega)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn f1 (fun _ _ => Finset.mem_univ _) hinj1
  have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le S0 S1).trans (Nat.add_le_add hc0 hc1))
  omega

/-- Identical `≤ 2 * 2^(256 - ck)` bound for bitwise complement `~z = 2^256 - 1 - z.val` (`sign = 1`)! -/
theorem goodChunkedAdd3_not_bad_card {ck : Nat} (hck : ck ≤ 85) :
    (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodChunkedAdd3 ck (2 ^ 256 - 1 - z.val))).card ≤
      2 * 2 ^ (256 - ck) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hnot_mod (x : Nat) (hx : x < 2 ^ 256) :
      (2 ^ 256 - 1 - x) % 2 ^ 86 = 2 ^ 86 - 1 - x % 2 ^ 86 ∧
      ((2 ^ 256 - 1 - x) / 2 ^ 86) % 2 ^ 85 = 2 ^ 85 - 1 - (x / 2 ^ 86) % 2 ^ 85 := by
    have hp86 := Nat.two_pow_pos 86
    have hd1 := Nat.div_add_mod x (2 ^ 86)
    have hr1 := Nat.mod_lt x hp86
    have hq1 : x / 2 ^ 86 < 2 ^ 170 := by rw [Nat.div_lt_iff_lt_mul hp86]; exact hx.trans_eq (by norm_num)
    have hsplit : 2 ^ 256 - 1 - x = (2 ^ 86 - 1 - x % 2 ^ 86) + 2 ^ 86 * (2 ^ 170 - 1 - x / 2 ^ 86) := by
      have hp : (2 ^ 256 : Nat) = 2 ^ 86 * 2 ^ 170 := by norm_num
      omega
    have hm1 : (2 ^ 256 - 1 - x) % 2 ^ 86 = 2 ^ 86 - 1 - x % 2 ^ 86 := by
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hq_eq : (2 ^ 256 - 1 - x) / 2 ^ 86 = 2 ^ 170 - 1 - x / 2 ^ 86 := by
      rw [hsplit, Nat.add_mul_div_left _ _ hp86, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hp85 := Nat.two_pow_pos 85
    have hd2 := Nat.div_add_mod (x / 2 ^ 86) (2 ^ 85)
    have hr2 := Nat.mod_lt (x / 2 ^ 86) hp85
    have hq2 : (x / 2 ^ 86) / 2 ^ 85 < 2 ^ 85 := by rw [Nat.div_lt_iff_lt_mul hp85]; exact hq1.trans_eq (by norm_num)
    have hsplit2 : 2 ^ 170 - 1 - x / 2 ^ 86 = (2 ^ 85 - 1 - (x / 2 ^ 86) % 2 ^ 85) + 2 ^ 85 * (2 ^ 85 - 1 - (x / 2 ^ 86) / 2 ^ 85) := by
      have hp : (2 ^ 170 : Nat) = 2 ^ 85 * 2 ^ 85 := by norm_num
      omega
    have hm2 : (2 ^ 170 - 1 - x / 2 ^ 86) % 2 ^ 85 = 2 ^ 85 - 1 - (x / 2 ^ 86) % 2 ^ 85 := by
      rw [hsplit2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hm1, hq_eq ▸ hm2⟩
  -- For `w`-bit complement: `(2^w - 1 - y) / 2^(w - ck) ≥ 2^ck - 1 ↔ y / 2^(w - ck) = 0`!
  have hcomp_top (w y : Nat) (hckw : ck ≤ w) (hy : y < 2 ^ w) :
      2 ^ ck - 1 ≤ (2 ^ w - 1 - y) / 2 ^ (w - ck) ↔ y < 2 ^ (w - ck) := by
    have hpos := Nat.two_pow_pos (w - ck)
    have hmul : 2 ^ ck * 2 ^ (w - ck) = 2 ^ w := by rw [← pow_add, Nat.add_sub_cancel' hckw]
    have hpck : 1 ≤ 2 ^ ck := Nat.one_le_pow _ _ (by decide)
    have hsub : (2 ^ ck - 1) * 2 ^ (w - ck) = 2 ^ w - 2 ^ (w - ck) := by
      rw [Nat.sub_mul, Nat.one_mul, hmul]
    rw [Nat.le_div_iff_mul_le hpos, hsub]; omega
  let S0 := Finset.univ.filter (fun z : ECDSAAdd.Fp => z.val % 2 ^ 86 < 2 ^ (86 - ck))
  let S1 := Finset.univ.filter (fun z : ECDSAAdd.Fp => (z.val / 2 ^ 86) % 2 ^ 85 < 2 ^ (85 - ck))
  have hsub : Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodChunkedAdd3 ck (2 ^ 256 - 1 - z.val)) ⊆ S0 ∪ S1 := by
    intro z hz
    have hz_lt : z.val < 2 ^ 256 := z.isLt.trans p_lt_two256
    obtain ⟨hm0, hm1⟩ := hnot_mod z.val hz_lt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodChunkedAdd3, hm0, hm1,
      not_and_or, not_lt, Finset.mem_union, S0, S1] at hz ⊢
    rcases hz with h0 | h1
    · exact Or.inl ((hcomp_top 86 (z.val % 2 ^ 86) (by omega) (Nat.mod_lt _ (Nat.two_pow_pos 86))).mp h0)
    · exact Or.inr ((hcomp_top 85 ((z.val / 2 ^ 86) % 2 ^ 85) hck (Nat.mod_lt _ (Nat.two_pow_pos 85))).mp h1)
  have hc0 : S0.card ≤ 2 ^ (256 - ck) := by
    let f0 : ECDSAAdd.Fp → Fin (2 ^ (256 - ck)) := fun z =>
      ⟨(z.val / 2 ^ 86) * 2 ^ (86 - ck) + z.val % 2 ^ (86 - ck), by
        have hz : z.val < 2 ^ 256 := z.isLt.trans p_lt_two256
        have hq : z.val / 2 ^ 86 < 2 ^ 170 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 86)]; exact hz.trans_eq (by norm_num)
        have hr : z.val % 2 ^ (86 - ck) < 2 ^ (86 - ck) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hpow : 2 ^ 170 * 2 ^ (86 - ck) = 2 ^ (256 - ck) := by rw [← pow_add]; congr 1; omega
        have hle : (z.val / 2 ^ 86 + 1) * 2 ^ (86 - ck) ≤ 2 ^ 170 * 2 ^ (86 - ck) :=
          Nat.mul_le_mul_right _ hq
        rw [Nat.add_mul, Nat.one_mul, hpow] at hle; omega⟩
    have hinj0 : Set.InjOn f0 (S0 : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S0, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [f0, Fin.mk.injEq] at heq
      have hpos := Nat.two_pow_pos (86 - ck)
      have ha_r := Nat.mod_lt a.val hpos; have hb_r := Nat.mod_lt b.val hpos
      have hq_eq : a.val / 2 ^ 86 = b.val / 2 ^ 86 := by
        have h1 := congrArg (· / 2 ^ (86 - ck)) heq
        dsimp only at h1
        rw [mul_add_div_eq _ _ _ hpos ha_r, mul_add_div_eq _ _ _ hpos hb_r] at h1; exact h1
      have hr_eq : a.val % 2 ^ (86 - ck) = b.val % 2 ^ (86 - ck) := by rw [hq_eq] at heq; omega
      have hlo_a : a.val % 2 ^ 86 = a.val % 2 ^ (86 - ck) := by
        rw [← Nat.mod_mod_of_dvd a.val (Nat.pow_dvd_pow 2 (by omega : 86 - ck ≤ 86)), Nat.mod_eq_of_lt ha]
      have hlo_b : b.val % 2 ^ 86 = b.val % 2 ^ (86 - ck) := by
        rw [← Nat.mod_mod_of_dvd b.val (Nat.pow_dvd_pow 2 (by omega : 86 - ck ≤ 86)), Nat.mod_eq_of_lt hb]
      have ha_full := Nat.div_add_mod a.val (2 ^ 86); have hb_full := Nat.div_add_mod b.val (2 ^ 86)
      exact (ZMod.val_injective ECDSAAdd.p) (by omega)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn f0 (fun _ _ => Finset.mem_univ _) hinj0
  have hc1 : S1.card ≤ 2 ^ (256 - ck) := by
    let f1 : ECDSAAdd.Fp → Fin (2 ^ (256 - ck)) := fun z =>
      ⟨((z.val / 2 ^ 171) * 2 ^ (85 - ck) + (z.val / 2 ^ 86) % 2 ^ (85 - ck)) * 2 ^ 86 + z.val % 2 ^ 86, by
        have hz : z.val < 2 ^ 256 := z.isLt.trans p_lt_two256
        have hq2 : z.val / 2 ^ 171 < 2 ^ 85 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 171)]; exact hz.trans_eq (by norm_num)
        have hr1 := Nat.mod_lt (z.val / 2 ^ 86) (Nat.two_pow_pos (85 - ck))
        have hr0 := Nat.mod_lt z.val (Nat.two_pow_pos 86)
        have hmid_lt : (z.val / 2 ^ 171) * 2 ^ (85 - ck) + (z.val / 2 ^ 86) % 2 ^ (85 - ck) < 2 ^ (170 - ck) := by
          have hpow : 2 ^ 85 * 2 ^ (85 - ck) = 2 ^ (170 - ck) := by rw [← pow_add]; congr 1; omega
          have hle : (z.val / 2 ^ 171 + 1) * 2 ^ (85 - ck) ≤ 2 ^ 85 * 2 ^ (85 - ck) :=
            Nat.mul_le_mul_right _ hq2
          rw [Nat.add_mul, Nat.one_mul, hpow] at hle; omega
        have hpow2 : 2 ^ (170 - ck) * 2 ^ 86 = 2 ^ (256 - ck) := by rw [← pow_add]; congr 1; omega
        have hle2 : (((z.val / 2 ^ 171) * 2 ^ (85 - ck) + (z.val / 2 ^ 86) % 2 ^ (85 - ck)) + 1) * 2 ^ 86 ≤ 2 ^ (170 - ck) * 2 ^ 86 :=
          Nat.mul_le_mul_right _ hmid_lt
        rw [Nat.add_mul, Nat.one_mul, hpow2] at hle2; omega⟩
    have hinj1 : Set.InjOn f1 (S1 : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [f1, Fin.mk.injEq] at heq
      have hp86 := Nat.two_pow_pos 86; have hp85 := Nat.two_pow_pos (85 - ck)
      have ha0 := Nat.mod_lt a.val hp86; have hb0 := Nat.mod_lt b.val hp86
      have hmid_eq : (a.val / 2 ^ 171) * 2 ^ (85 - ck) + (a.val / 2 ^ 86) % 2 ^ (85 - ck) =
          (b.val / 2 ^ 171) * 2 ^ (85 - ck) + (b.val / 2 ^ 86) % 2 ^ (85 - ck) := by
        have h1 := congrArg (· / 2 ^ 86) heq
        dsimp only at h1
        rw [mul_add_div_eq _ _ _ hp86 ha0, mul_add_div_eq _ _ _ hp86 hb0] at h1; exact h1
      have hr0_eq : a.val % 2 ^ 86 = b.val % 2 ^ 86 := by rw [hmid_eq] at heq; omega
      have ha1 := Nat.mod_lt (a.val / 2 ^ 86) hp85; have hb1 := Nat.mod_lt (b.val / 2 ^ 86) hp85
      have hq2_eq : a.val / 2 ^ 171 = b.val / 2 ^ 171 := by
        have h1 := congrArg (· / 2 ^ (85 - ck)) hmid_eq
        dsimp only at h1
        rw [mul_add_div_eq _ _ _ hp85 ha1, mul_add_div_eq _ _ _ hp85 hb1] at h1; exact h1
      have hr1_eq : (a.val / 2 ^ 86) % 2 ^ (85 - ck) = (b.val / 2 ^ 86) % 2 ^ (85 - ck) := by rw [hq2_eq] at hmid_eq; omega
      have hch_a : (a.val / 2 ^ 86) % 2 ^ 85 = (a.val / 2 ^ 86) % 2 ^ (85 - ck) := by
        rw [← Nat.mod_mod_of_dvd (a.val / 2 ^ 86) (Nat.pow_dvd_pow 2 (by omega : 85 - ck ≤ 85)), Nat.mod_eq_of_lt ha]
      have hch_b : (b.val / 2 ^ 86) % 2 ^ 85 = (b.val / 2 ^ 86) % 2 ^ (85 - ck) := by
        rw [← Nat.mod_mod_of_dvd (b.val / 2 ^ 86) (Nat.pow_dvd_pow 2 (by omega : 85 - ck ≤ 85)), Nat.mod_eq_of_lt hb]
      have hdiv171 (x : Nat) : (x / 2 ^ 86) / 2 ^ 85 = x / 2 ^ 171 := by rw [Nat.div_div_eq_div_mul]; congr 1
      have hq86_eq : a.val / 2 ^ 86 = b.val / 2 ^ 86 := by
        have h1 := Nat.div_add_mod (a.val / 2 ^ 86) (2 ^ 85)
        have h2 := Nat.div_add_mod (b.val / 2 ^ 86) (2 ^ 85)
        rw [hdiv171] at h1 h2; omega
      have ha_full := Nat.div_add_mod a.val (2 ^ 86); have hb_full := Nat.div_add_mod b.val (2 ^ 86)
      exact (ZMod.val_injective ECDSAAdd.p) (by omega)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn f1 (fun _ _ => Finset.mem_univ _) hinj1
  have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le S0 S1).trans (Nat.add_le_add hc0 hc1))
  omega

/-! ## Section 2. One-Hot Selected Solinas Fold (`pmFoldSelected`, `fw - 2` Toffolis, `fw - 3` Carries) -/

def xorOpt (extra : Option Wire) (op : Wire) : Program :=
  match extra with
  | none => []
  | some e => [Instr.CX e op]

def pmFoldStep (op : Wire) (extra : Option Wire) (b cin c : Wire) : Program :=
  xorOpt extra op ++ majority op b cin c ++ xorOpt extra op

def pmFoldErase (op : Wire) (extra : Option Wire) (b cin c : Wire) : Program :=
  xorOpt extra op ++ eraseCarry op b cin c ++ xorOpt extra op

def pmFoldSum (op : Wire) (extra : Option Wire) (b cin : Wire) : Program :=
  [Instr.CX op b, Instr.CX cin b] ++ match extra with | none => [] | some e => [Instr.CX e b]

/-- Recursive fold ripple chain over bits `i, i+1, ..., fw-1` (starting at `i = 1`, `cin = firstCarry`).
    Because `cNat = 2^32 + 977` is ODD, for every `i ≥ 1` bit `i` of `2^fw - cNat` is `!(cNat.testBit i)`,
    so `op := if cNat.testBit i then plusF else minusF` is ALWAYS active with optional `extra = plus2F`! -/
def pmFoldChain (plusF plus2F minusF : Wire) : List Wire → List Wire → Wire → Nat → Program
  | [b], _, cin, i =>
      let op := if cNat.testBit i then plusF else minusF
      let extra := if cNat.testBit (i - 1) then some plus2F else none
      pmFoldSum op extra b cin
  | b :: b' :: bs, c :: cs, cin, i =>
      let op := if cNat.testBit i then plusF else minusF
      let extra := if cNat.testBit (i - 1) then some plus2F else none
      pmFoldStep op extra b cin c ++
      pmFoldChain plusF plus2F minusF (b' :: bs) cs c (i + 1) ++
      pmFoldErase op extra b cin c ++
      pmFoldSum op extra b cin
  | _, _, _, _ => []

/-- Full one-hot selected Solinas fold `acc ← (acc + Δ) mod 2^acc.length` where
    `Δ = plusF * cNat + plus2F * 2 * cNat - minusF * cNat`, given `firstCarry = (acc[0] && (plusF ^^ minusF))`.
    Costs `acc.length - 2` Toffolis, `acc.length - 2` measurements, `acc.length - 3` clean carries! -/
def pmFoldSelected (acc carry : List Wire) (plusF plus2F minusF firstCarry : Wire) : Program :=
  match acc with
  | [] => []
  | b0 :: bs => [Instr.CX plusF b0, Instr.CX minusF b0] ++ pmFoldChain plusF plus2F minusF bs carry firstCarry 1

/-- Selected fold addend value `Δ ∈ {0, cNat, 2*cNat, 2^fw - cNat}` for one-hot `(pF, p2F, mF)`. -/
def foldDelta (fw : Nat) (pF p2F mF : Bool) : Nat :=
  if pF then cNat else if p2F then 2 * cNat else if mF then 2 ^ fw - cNat else 0

/-- Bit `i ≥ 1` of `foldDelta fw pF p2F mF` equals `op ^^ extra` under one-hot `(pF, p2F, mF)`! -/
theorem foldDelta_testBit (fw i : Nat) (hfw : 35 ≤ fw) (hi1 : 1 ≤ i) (hi : i < fw)
    (pF p2F mF : Bool) (hoh : (pF.toNat + p2F.toNat + mF.toNat) ≤ 1) :
    (foldDelta fw pF p2F mF).testBit i =
      ((if cNat.testBit i then pF else mF) ^^ (if cNat.testBit (i - 1) then p2F else false)) := by
  have hc_odd : cNat % 2 = 1 := by unfold cNat; decide
  have hc_lt : 2 * cNat < 2 ^ fw := by
    have h35 : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
    exact h35.trans_le (Nat.pow_le_pow_right (by decide) hfw)
  cases pF <;> cases p2F <;> cases mF <;> simp only [Bool.toNat_false, Bool.toNat_true] at hoh
  · simp [foldDelta]
  · -- mF = true: `(2^fw - cNat).testBit i = !cNat.testBit i` for `1 ≤ i < fw` since `cNat` is odd!
    simp only [foldDelta, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    -- `2^fw - cNat = (2^fw - 1 - cNat) + 1`, and since `cNat` is odd, bit 0 of `2^fw - 1 - cNat` is 0, so `+ 1` ONLY flips bit 0!
    have hcomp : ∀ (k : Nat) (hk : 1 ≤ k) (hklt : k < fw), (2 ^ fw - cNat).testBit k = !cNat.testBit k := by
      intro k hk hklt
      have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
      have hdiv : (2 ^ fw - cNat) / 2 ^ k = 2 ^ (fw - k) - 1 - cNat / 2 ^ k := by
        have hpow : 2 ^ fw = 2 ^ k * 2 ^ (fw - k) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have hmod_pos : 0 < cNat % 2 ^ k := by
          have hdvd : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by rw [← pow_succ', Nat.sub_add_cancel hk]⟩
          have hpar := Nat.mod_mod_of_dvd cNat hdvd
          omega
        have hd := Nat.div_add_mod cNat (2 ^ k)
        have hlt := Nat.mod_lt cNat h2k
        have hq_lt : cNat / 2 ^ k < 2 ^ (fw - k) := by
          rw [Nat.div_lt_iff_lt_mul h2k, Nat.mul_comm, ← hpow]; omega
        have heq : 2 ^ fw - cNat = (2 ^ k - cNat % 2 ^ k) + 2 ^ k * (2 ^ (fw - k) - 1 - cNat / 2 ^ k) := by
          have h1 : 2 ^ k * (2 ^ (fw - k) - 1) = 2 ^ fw - 2 ^ k := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow]
          have h2 : 2 ^ k * (2 ^ (fw - k) - 1 - cNat / 2 ^ k) = 2 ^ fw - 2 ^ k - 2 ^ k * (cNat / 2 ^ k) := by
            rw [Nat.mul_sub_left_distrib, h1]
          have h3 : 2 ^ k ≤ 2 ^ fw := Nat.pow_le_pow_right (by decide) (by omega)
          have h4 : 2 ^ k * (cNat / 2 ^ k) + 2 ^ k ≤ 2 ^ fw := by
            have hle : 2 ^ k * (cNat / 2 ^ k + 1) ≤ 2 ^ k * 2 ^ (fw - k) := Nat.mul_le_mul_left (2 ^ k) hq_lt
            rw [Nat.mul_add, Nat.mul_one, ← hpow] at hle; exact hle
          omega
        rw [heq, Nat.add_mul_div_left _ _ h2k, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
      have hq_lt : cNat / 2 ^ k < 2 ^ (fw - k) := by
        rw [Nat.div_lt_iff_lt_mul h2k, Nat.mul_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]; omega
      have hpow_even : 2 ^ (fw - k) % 2 = 0 := by
        have : 1 ≤ fw - k := by omega
        rw [← Nat.sub_add_cancel this, pow_succ]; omega
      cases hcb : decide (cNat / 2 ^ k % 2 = 1) with
      | false =>
        have : cNat / 2 ^ k % 2 = 0 := by simp at hcb; omega
        have hodd : (2 ^ (fw - k) - 1 - cNat / 2 ^ k) % 2 = 1 := by omega
        simp [Nat.and_one_is_mod, this, hodd]
      | true =>
        have : cNat / 2 ^ k % 2 = 1 := by simp at hcb; omega
        have hev : (2 ^ (fw - k) - 1 - cNat / 2 ^ k) % 2 = 0 := by omega
        simp [Nat.and_one_is_mod, this, hev]
    rw [hcomp i hi1 hi]
    cases cNat.testBit i <;> simp
  · -- p2F = true: `(2 * cNat).testBit i = cNat.testBit (i - 1)`
    simp only [foldDelta, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    have hmul : (2 * cNat).testBit i = cNat.testBit (i - 1) := by
      have hdiv : 2 * cNat / 2 ^ i = cNat / 2 ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hmul]; cases cNat.testBit (i - 1) <;> simp
  · omega
  · -- pF = true: `cNat.testBit i`
    simp only [foldDelta, ↓reduceIte, Bool.false_eq_true, Bool.xor_false]
    cases cNat.testBit i <;> simp
  · omega
  · omega
  · omega

theorem pmFoldChain_counts (plusF plus2F minusF : Wire) :
    ∀ (bs cs : List Wire) (cin : Wire) (i : Nat), cs.length + 1 = bs.length →
      toffoliCount (pmFoldChain plusF plus2F minusF bs cs cin i) = cs.length ∧
      measurementCount (pmFoldChain plusF plus2F minusF bs cs cin i) = cs.length := by
  intro bs; induction bs with
  | nil => intro cs _ _ h; simp at h
  | cons b bs ih =>
    intro cs cin i hlen
    cases bs with
    | nil =>
      cases cs with
      | nil =>
        simp only [pmFoldChain, pmFoldSum, toffoliCount_append, measurementCount_append]
        cases cNat.testBit (i - 1) <;> exact ⟨rfl, rfl⟩
      | cons _ _ => simp at hlen
    | cons b' bs' =>
      cases cs with
      | nil => simp at hlen
      | cons c cs' =>
        have hrec := ih cs' c (i + 1) (by simpa using hlen)
        have hstep : ∀ (op : Wire) (ex : Option Wire),
            toffoliCount (pmFoldStep op ex b cin c) = 1 ∧ measurementCount (pmFoldStep op ex b cin c) = 0 := by
          intro op ex; cases ex <;> exact ⟨rfl, rfl⟩
        have herase : ∀ (op : Wire) (ex : Option Wire),
            toffoliCount (pmFoldErase op ex b cin c) = 0 ∧ measurementCount (pmFoldErase op ex b cin c) = 1 := by
          intro op ex; cases ex <;> exact ⟨rfl, rfl⟩
        have hsum : ∀ (op : Wire) (ex : Option Wire),
            toffoliCount (pmFoldSum op ex b cin) = 0 ∧ measurementCount (pmFoldSum op ex b cin) = 0 := by
          intro op ex; cases ex <;> exact ⟨rfl, rfl⟩
        simp only [pmFoldChain, toffoliCount_append, measurementCount_append,
          (hstep _ _).1, (hstep _ _).2, (herase _ _).1, (herase _ _).2,
          (hsum _ _).1, (hsum _ _).2, hrec.1, hrec.2, List.length_cons]
        omega

theorem pmFoldSelected_counts (acc carry : List Wire) (plusF plus2F minusF firstCarry : Wire)
    (hlen : 2 ≤ acc.length) (hc : carry.length + 2 = acc.length) :
    toffoliCount (pmFoldSelected acc carry plusF plus2F minusF firstCarry) = acc.length - 2 ∧
    measurementCount (pmFoldSelected acc carry plusF plus2F minusF firstCarry) = acc.length - 2 := by
  cases acc with
  | nil => simp at hlen
  | cons b0 bs =>
    have hch := pmFoldChain_counts plusF plus2F minusF bs carry firstCarry 1 (by simp only [List.length_cons] at hc; omega)
    simp only [pmFoldSelected, toffoliCount_append, measurementCount_append, hch.1, hch.2]
    change 0 + carry.length = (b0 :: bs).length - 2 ∧ 0 + carry.length = (b0 :: bs).length - 2
    simp only [List.length_cons] at hc ⊢; omega

theorem pmFoldChain_slots (plusF plus2F minusF : Wire) :
    ∀ (bs cs : List Wire) (cin : Wire) (i : Nat), cs.length + 1 = bs.length →
      ECDSAAdd.Challenge.gateSlots (pmFoldChain plusF plus2F minusF bs cs cin i) ≤ 17 * bs.length := by
  intro bs; induction bs with
  | nil => intro cs _ _ h; simp at h
  | cons b bs ih =>
    intro cs cin i hlen
    cases bs with
    | nil =>
      cases cs with
      | nil =>
        simp only [pmFoldChain, pmFoldSum, ECDSAAdd.Challenge.gateSlots_append, List.length_singleton]
        cases cNat.testBit (i - 1) <;> simp [ECDSAAdd.Challenge.gateSlots, ECDSAAdd.Challenge.instructionSlots]
      | cons _ _ => simp at hlen
    | cons b' bs' =>
      cases cs with
      | nil => simp at hlen
      | cons c cs' =>
        have hrec := ih cs' c (i + 1) (by simpa using hlen)
        have hstep : ∀ (op : Wire) (ex : Option Wire), ECDSAAdd.Challenge.gateSlots (pmFoldStep op ex b cin c) ≤ 8 := by
          intro op ex; cases ex <;> simp [pmFoldStep, xorOpt, majority, ECDSAAdd.Challenge.gateSlots, ECDSAAdd.Challenge.instructionSlots]
        have herase : ∀ (op : Wire) (ex : Option Wire), ECDSAAdd.Challenge.gateSlots (pmFoldErase op ex b cin c) ≤ 6 := by
          intro op ex; cases ex <;> simp [pmFoldErase, xorOpt, eraseCarry, ECDSAAdd.Challenge.gateSlots, ECDSAAdd.Challenge.instructionSlots]
        have hsum : ∀ (op : Wire) (ex : Option Wire), ECDSAAdd.Challenge.gateSlots (pmFoldSum op ex b cin) ≤ 3 := by
          intro op ex; cases ex <;> simp [pmFoldSum, ECDSAAdd.Challenge.gateSlots, ECDSAAdd.Challenge.instructionSlots]
        simp only [pmFoldChain, ECDSAAdd.Challenge.gateSlots_append, List.length_cons] at hrec ⊢
        have h1 := hstep (if cNat.testBit i then plusF else minusF) (if cNat.testBit (i - 1) then some plus2F else none)
        have h2 := herase (if cNat.testBit i then plusF else minusF) (if cNat.testBit (i - 1) then some plus2F else none)
        have h3 := hsum (if cNat.testBit i then plusF else minusF) (if cNat.testBit (i - 1) then some plus2F else none)
        omega

theorem pmFoldSelected_slots (acc carry : List Wire) (plusF plus2F minusF firstCarry : Wire)
    (hc : carry.length + 2 = acc.length) :
    ECDSAAdd.Challenge.gateSlots (pmFoldSelected acc carry plusF plus2F minusF firstCarry) ≤ 17 * acc.length := by
  cases acc with
  | nil => simp [pmFoldSelected]
  | cons b0 bs =>
    have hch := pmFoldChain_slots plusF plus2F minusF bs carry firstCarry 1 (by simp only [List.length_cons] at hc; omega)
    simp only [pmFoldSelected, ECDSAAdd.Challenge.gateSlots_append, List.length_cons]
    have h2 : ECDSAAdd.Challenge.gateSlots [Instr.CX plusF b0, Instr.CX minusF b0] = 2 := rfl
    omega

theorem pmFoldChain_physical (plusF plus2F minusF : Wire) :
    ∀ (bs cs : List Wire) (cin : Wire) (i : Nat),
      (plusF :: plus2F :: minusF :: cin :: (bs ++ cs)).Nodup →
      GatePhysical (pmFoldChain plusF plus2F minusF bs cs cin i) := by
  intro bs; induction bs with
  | nil => intro cs cin i _; simp [pmFoldChain, GatePhysical]
  | cons b bs ih =>
    intro cs cin i hnd
    have hcnt := List.nodup_iff_count.mp hnd
    have hne_sel : ∀ (op : Wire), (op = plusF ∨ op = minusF) →
        op ≠ plus2F ∧ op ≠ b ∧ op ≠ cin := fun op hop => by
      rcases hop with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
        (intro e; subst e; have := hcnt op; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
    have h2b : plus2F ≠ b := by intro e; subst e; have := hcnt plus2F; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have hcb : cin ≠ b := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    cases bs with
    | nil =>
      simp only [pmFoldChain, pmFoldSum]
      have hop : (if cNat.testBit i then plusF else minusF) = plusF ∨ (if cNat.testBit i then plusF else minusF) = minusF := by
        split_ifs <;> simp
      obtain ⟨_, hob, _⟩ := hne_sel _ hop
      cases htb : cNat.testBit (i - 1) <;>
        (intro g hg; simp only [htb, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hg;
         rcases hg with rfl | rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hob, hcb, h2b])
    | cons b' bs' =>
      cases cs with
      | nil => simp [pmFoldChain, GatePhysical]
      | cons c cs' =>
        have hnd' : (plusF :: plus2F :: minusF :: c :: ((b' :: bs') ++ cs')).Nodup := by
          apply List.nodup_iff_count.mpr; intro u; have := hcnt u
          simp only [List.count_cons, List.count_append] at this ⊢; omega
        have hop : (if cNat.testBit i then plusF else minusF) = plusF ∨ (if cNat.testBit i then plusF else minusF) = minusF := by
          split_ifs <;> simp
        obtain ⟨ho2, hob, hoc⟩ := hne_sel _ hop
        have hoc_c : (if cNat.testBit i then plusF else minusF) ≠ c := by
          rcases hop with h | h <;> rw [h] <;>
            (intro e; have := hcnt c; rw [← e] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
        have hbc : b ≠ c := by intro e; subst e; have := hcnt b; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
        have hcc : cin ≠ c := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
        have h4 : [if cNat.testBit i then plusF else minusF, b, cin, c].Nodup := by
          simp [hob, hoc, hoc_c, hcb.symm, hbc, hcc]
        have hxo : ∀ ex : Option Wire, (ex = none ∨ ex = some plus2F) →
            GatePhysical (xorOpt ex (if cNat.testBit i then plusF else minusF)) := fun ex hex => by
          rcases hex with rfl | rfl
          · intro g hg; cases hg
          · intro g hg; simp [xorOpt] at hg; subst hg; exact ho2.symm
        have hex_m : (if cNat.testBit (i - 1) then some plus2F else none) = none ∨
            (if cNat.testBit (i - 1) then some plus2F else none) = some plus2F := by split_ifs <;> simp
        simp only [pmFoldChain, pmFoldStep, pmFoldErase, gatePhysical_append]
        refine ⟨⟨⟨⟨⟨hxo _ hex_m, majority_physical _ b cin c h4⟩, hxo _ hex_m⟩, ih cs' c (i + 1) hnd'⟩,
          ⟨⟨hxo _ hex_m, eraseCarry_physical _ b cin c⟩, hxo _ hex_m⟩⟩, ?_⟩
        simp only [pmFoldSum]; cases htb : cNat.testBit (i - 1) <;>
          (intro g hg; simp only [htb, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hg;
           rcases hg with rfl | rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hob, hcb, h2b])

theorem pmFoldSelected_physical (acc carry : List Wire) (plusF plus2F minusF firstCarry : Wire)
    (hnd : (plusF :: plus2F :: minusF :: firstCarry :: (acc ++ carry)).Nodup) :
    GatePhysical (pmFoldSelected acc carry plusF plus2F minusF firstCarry) := by
  cases acc with
  | nil => intro g hg; cases hg
  | cons b0 bs =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hp0 : plusF ≠ b0 := by intro e; subst e; have := hcnt plusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have hm0 : minusF ≠ b0 := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have hnd' : (plusF :: plus2F :: minusF :: firstCarry :: (bs ++ carry)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    simp only [pmFoldSelected, gatePhysical_append]
    refine ⟨?_, pmFoldChain_physical plusF plus2F minusF bs carry firstCarry 1 hnd'⟩
    intro g hg; simp at hg; rcases hg with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hp0, hm0]

theorem pmFoldChain_wires (plusF plus2F minusF : Wire) :
    ∀ (bs cs : List Wire) (cin : Wire) (i : Nat),
      ECDSAAdd.wires (pmFoldChain plusF plus2F minusF bs cs cin i) ⊆
        (plusF :: plus2F :: minusF :: cin :: (bs ++ cs)).toFinset := by
  intro bs; induction bs with
  | nil => intro cs cin i q hq; simp [pmFoldChain, ECDSAAdd.wires] at hq
  | cons b bs ih =>
    intro cs cin i q hq
    have hxo_w : ∀ (op : Wire) (ex : Option Wire),
        (op = plusF ∨ op = minusF) → (ex = none ∨ ex = some plus2F) →
        ECDSAAdd.wires (xorOpt ex op) ⊆ ({plusF, plus2F, minusF} : Finset Wire) := by
      intro op ex hop hex w hw
      rcases hex with rfl | rfl
      · simp [xorOpt, ECDSAAdd.wires] at hw
      · simp [xorOpt, ECDSAAdd.wires, Instr.wires] at hw
        rcases hw with rfl | rfl
        · simp
        · rcases hop with rfl | rfl <;> simp
    have hop : (if cNat.testBit i then plusF else minusF) = plusF ∨ (if cNat.testBit i then plusF else minusF) = minusF := by
      split_ifs <;> simp
    have hex : (if cNat.testBit (i - 1) then some plus2F else none) = none ∨
        (if cNat.testBit (i - 1) then some plus2F else none) = some plus2F := by split_ifs <;> simp
    cases bs with
    | nil =>
      simp only [pmFoldChain, pmFoldSum, ECDSAAdd.wires_append, Finset.mem_union] at hq
      rcases hq with h1 | h2
      · simp [ECDSAAdd.wires, Instr.wires] at h1
        rcases h1 with rfl | rfl | rfl
        · simp
        · rcases hop with h | h <;> simp [h]
        · simp
      · rcases hex with he | he <;> rw [he] at h2
        · simp [ECDSAAdd.wires] at h2
        · simp [ECDSAAdd.wires, Instr.wires] at h2; rcases h2 with rfl | rfl <;> simp
    | cons b' bs' =>
      cases cs with
      | nil => simp [pmFoldChain, ECDSAAdd.wires] at hq
      | cons c cs' =>
        simp only [pmFoldChain, pmFoldStep, pmFoldErase, pmFoldSum, ECDSAAdd.wires_append, Finset.mem_union] at hq
        have hmaj : ECDSAAdd.wires (majority (if cNat.testBit i then plusF else minusF) b cin c) =
            {if cNat.testBit i then plusF else minusF, b, cin, c} := by
          ext w; simp [majority, ECDSAAdd.wires, Instr.wires]; tauto
        have her := eraseCarry_wires (if cNat.testBit i then plusF else minusF) b cin c
        rcases hq with (((((h | h) | h) | h) | ((h | h) | h)) | (h | h))
        · have := hxo_w _ _ hop hex h; simp at this ⊢; rcases this with rfl | rfl | rfl <;> simp
        · rw [hmaj] at h; simp at h; rcases h with rfl | rfl | rfl | rfl
          · rcases hop with h | h <;> simp [h]
          · simp
          · simp
          · simp
        · have := hxo_w _ _ hop hex h; simp at this ⊢; rcases this with rfl | rfl | rfl <;> simp
        · have hm := ih cs' c (i + 1) h
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | (rfl | hm) | hm <;> simp [*]
        · have := hxo_w _ _ hop hex h; simp at this ⊢; rcases this with rfl | rfl | rfl <;> simp
        · rw [her] at h; simp at h; rcases h with rfl | rfl | rfl | rfl
          · rcases hop with h | h <;> simp [h]
          · simp
          · simp
          · simp
        · have := hxo_w _ _ hop hex h; simp at this ⊢; rcases this with rfl | rfl | rfl <;> simp
        · simp [ECDSAAdd.wires, Instr.wires] at h
          rcases h with rfl | rfl | rfl
          · simp
          · rcases hop with h | h <;> simp [h]
          · simp
        · rcases hex with he | he <;> rw [he] at h
          · simp [ECDSAAdd.wires] at h
          · simp [ECDSAAdd.wires, Instr.wires] at h; rcases h with rfl | rfl <;> simp

theorem pmFoldSelected_wires (acc carry : List Wire) (plusF plus2F minusF firstCarry : Wire) :
    ECDSAAdd.wires (pmFoldSelected acc carry plusF plus2F minusF firstCarry) ⊆
      (plusF :: plus2F :: minusF :: firstCarry :: (acc ++ carry)).toFinset := by
  cases acc with
  | nil => intro q hq; simp [pmFoldSelected, ECDSAAdd.wires] at hq
  | cons b0 bs =>
    intro q hq
    simp only [pmFoldSelected, ECDSAAdd.wires_append, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · simp [ECDSAAdd.wires, Instr.wires] at h1
      rcases h1 with (rfl | rfl) | (rfl | rfl) <;> simp
    · have hm := pmFoldChain_wires plusF plus2F minusF bs carry firstCarry 1 h2
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | hm | hm <;> simp [*]

def optBit (b : BasisState) : Option Wire → Bool
  | none => false
  | some e => b e

/-- Exactness of `pmFoldStep`, `pmFoldErase`, `pmFoldSum`, and `pmFoldChain`! -/
theorem pmFoldStep_correct (op : Wire) (extra : Option Wire) (b cin c : Wire)
    (h4 : [op, b, cin, c].Nodup) (hex : ∀ e ∈ extra, e ≠ op ∧ e ≠ b ∧ e ≠ cin ∧ e ≠ c)
    (s : State) (m : List Bool) :
    run (pmFoldStep op extra b cin c) m s =
      ⟨s.phase, writeBit s.basis c (s.basis c ^^ carryBit (s.basis op ^^ optBit s.basis extra) (s.basis b) (s.basis cin))⟩ := by
  cases extra with
  | none =>
    simp only [pmFoldStep, xorOpt, optBit, List.nil_append, List.append_nil, Bool.xor_false]
    exact majority_correct op b cin c h4 s m
  | some e =>
    obtain ⟨heo, heb, heci, hec⟩ := hex e rfl
    have hcnt := List.nodup_iff_count.mp h4
    have hoc : op ≠ c := by intro h; subst h; have := hcnt op; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    have hob : op ≠ b := by intro h; subst h; have := hcnt op; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    have hoci : op ≠ cin := by intro h; subst h; have := hcnt op; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    have hbc : b ≠ c := by intro h; subst h; have := hcnt b; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    have hcc : cin ≠ c := by intro h; subst h; have := hcnt cin; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    simp only [pmFoldStep, xorOpt, optBit, run_append,
      show measurementCount [Instr.CX e op] = 0 from rfl,
      show measurementCount (majority op b cin c) = 0 from rfl, List.drop_zero]
    rw [majority_correct op b cin c h4]
    simp only [run, writeBit]
    apply congrArg (State.mk s.phase)
    funext w
    by_cases hwc : w = c
    · subst hwc
      simp only [Function.update, dif_pos rfl, dif_pos trivial, dif_neg hoc.symm, dif_neg hoc, dif_neg hob.symm,
        dif_neg hoci.symm, dif_neg hbc, dif_neg hcc, dif_neg hec, dif_neg heo]
    · by_cases hwo : w = op
      · subst hwo
        simp only [Function.update, dif_pos rfl, dif_pos trivial, dif_neg hwc, dif_neg heo, dif_neg hec, dif_neg (Ne.symm hwc)]
        cases s.basis w <;> cases s.basis e <;> rfl
      · simp only [Function.update, dif_neg hwc, dif_neg hwo]

theorem pmFoldErase_correct (op : Wire) (extra : Option Wire) (b cin c : Wire)
    (h4 : [op, b, cin, c].Nodup) (hex : ∀ e ∈ extra, e ≠ op ∧ e ≠ b ∧ e ≠ cin ∧ e ≠ c)
    (s : State) (m : List Bool)
    (hcar : s.basis c = carryBit (s.basis op ^^ optBit s.basis extra) (s.basis b) (s.basis cin)) :
    run (pmFoldErase op extra b cin c) m s = ⟨s.phase, writeBit s.basis c false⟩ := by
  have hcnt := List.nodup_iff_count.mp h4
  have hoc : op ≠ c := by intro h; subst h; have := hcnt op; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hbc : b ≠ c := by intro h; subst h; have := hcnt b; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcc : cin ≠ c := by intro h; subst h; have := hcnt cin; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  cases extra with
  | none =>
    simp only [pmFoldErase, xorOpt, optBit, List.nil_append, List.append_nil]
    simp only [optBit, Bool.xor_false] at hcar
    exact eraseCarry_correct op b cin c hoc hbc hcc s hcar m
  | some e =>
    obtain ⟨heo, heb, heci, hec⟩ := hex e rfl
    simp only [pmFoldErase, xorOpt, run_append,
      show measurementCount [Instr.CX e op] = 0 from rfl, List.drop_zero]
    have hcar1 : (run [Instr.CX e op] (m.take 0) s).basis c =
        carryBit ((run [Instr.CX e op] (m.take 0) s).basis op)
          ((run [Instr.CX e op] (m.take 0) s).basis b)
          ((run [Instr.CX e op] (m.take 0) s).basis cin) := by
      have hob : op ≠ b := by intro h; subst h; have := hcnt op; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
      have hoci : op ≠ cin := by intro h; subst h; have := hcnt op; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
      simp only [run, writeBit, Function.update_self, Function.update_of_ne hoc.symm,
        Function.update_of_ne hob.symm, Function.update_of_ne hoci.symm]
      exact hcar
    have hm_take : (m.take (measurementCount ([Instr.CX e op] ++ eraseCarry op b cin c))).take 0 = [] := rfl
    have hcar1' : (run [Instr.CX e op] ((m.take (measurementCount ([Instr.CX e op] ++ eraseCarry op b cin c))).take 0) s).basis c =
        carryBit ((run [Instr.CX e op] ((m.take (measurementCount ([Instr.CX e op] ++ eraseCarry op b cin c))).take 0) s).basis op)
          ((run [Instr.CX e op] ((m.take (measurementCount ([Instr.CX e op] ++ eraseCarry op b cin c))).take 0) s).basis b)
          ((run [Instr.CX e op] ((m.take (measurementCount ([Instr.CX e op] ++ eraseCarry op b cin c))).take 0) s).basis cin) := by
      simpa only [hm_take] using hcar1
    rw [eraseCarry_correct op b cin c hoc hbc hcc _ hcar1']
    simp only [run, writeBit]
    apply congrArg (State.mk s.phase)
    funext w
    by_cases hwc : w = c
    · subst hwc; simp only [Function.update, dif_pos rfl, dif_neg hoc.symm]
    · by_cases hwo : w = op
      · subst hwo; simp only [Function.update, dif_pos rfl, dif_neg hwc, dif_neg heo, dif_neg hec]
        cases s.basis w <;> cases s.basis e <;> rfl
      · simp only [Function.update, dif_neg hwc, dif_neg hwo]

theorem pmFoldSum_correct (op : Wire) (extra : Option Wire) (b cin : Wire)
    (hob : op ≠ b) (hcb : cin ≠ b) (hex : ∀ e ∈ extra, e ≠ b) (s : State) (m : List Bool) :
    run (pmFoldSum op extra b cin) m s =
      ⟨s.phase, writeBit s.basis b (s.basis b ^^ (s.basis op ^^ optBit s.basis extra) ^^ s.basis cin)⟩ := by
  cases extra with
  | none =>
    simp only [pmFoldSum, optBit, List.append_nil, run, writeBit, Bool.xor_false]
    apply congrArg (State.mk s.phase); funext w
    by_cases hwb : w = b
    · subst hwb; simp [Function.update, hcb, hcb.symm]
    · simp [Function.update, hwb]
  | some e =>
    have heb := hex e rfl
    simp only [pmFoldSum, optBit, List.cons_append, List.nil_append, run, writeBit]
    apply congrArg (State.mk s.phase); funext w
    by_cases hwb : w = b
    · subst hwb; simp [Function.update, hcb, heb, hcb.symm, heb.symm]
      cases s.basis w <;> cases s.basis op <;> cases s.basis cin <;> cases s.basis e <;> rfl
    · simp [Function.update, hwb]

theorem pmFoldChain_correct (plusF plus2F minusF : Wire) (fw : Nat) (hfw : 35 ≤ fw) :
    ∀ (bs cs : List Wire) (cin : Wire) (i : Nat),
      1 ≤ i → i + bs.length = fw → cs.length + 1 = bs.length →
      (plusF :: plus2F :: minusF :: cin :: (bs ++ cs)).Nodup →
      ∀ (s : State) (m : List Bool),
        ((s.basis plusF).toNat + (s.basis plus2F).toNat + (s.basis minusF).toNat) ≤ 1 →
        (∀ w ∈ cs, s.basis w = false) →
        let res := run (pmFoldChain plusF plus2F minusF bs cs cin i) m s
        let delta := foldDelta fw (s.basis plusF) (s.basis plus2F) (s.basis minusF)
        res.phase = s.phase ∧
        (∀ q, q ∉ bs → res.basis q = s.basis q) ∧
        ECDSAAdd.regValue bs res.basis = (ECDSAAdd.regValue bs s.basis + (delta / 2 ^ i) + (s.basis cin).toNat) % 2 ^ bs.length := by
  intro bs; induction bs with
  | nil => intro cs _ _ _ _ hlen; simp at hlen
  | cons b bs ih =>
    intro cs cin i hi1 hsum hlen hnd s m hoh hclean
    have hcnt := List.nodup_iff_count.mp hnd
    let op := if cNat.testBit i then plusF else minusF
    let extra := if cNat.testBit (i - 1) then some plus2F else none
    have hop_m : op = plusF ∨ op = minusF := by dsimp only [op]; split_ifs <;> simp
    have hbit_eq : (s.basis op ^^ optBit s.basis extra) =
        (foldDelta fw (s.basis plusF) (s.basis plus2F) (s.basis minusF)).testBit i := by
      have ht := foldDelta_testBit fw i hfw hi1 (by simp at hsum; omega)
        (s.basis plusF) (s.basis plus2F) (s.basis minusF) hoh
      rw [ht]; dsimp only [op, extra]
      cases cNat.testBit i <;> cases cNat.testBit (i - 1) <;> rfl
    have hob : op ≠ b := by rcases hop_m with h | h <;> rw [h] <;> (intro e; have := hcnt b; rw [← e] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
    have hcb : cin ≠ b := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have h2b : plus2F ≠ b := by intro e; subst e; have := hcnt plus2F; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    cases bs with
    | nil =>
      cases cs with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [pmFoldChain]
        rw [pmFoldSum_correct op extra b cin hob hcb (fun e he => by
          have : e = plus2F := by dsimp only [extra] at he; split_ifs at he <;> simp_all
          exact this ▸ h2b) s m]
        refine ⟨rfl, fun q hq => by simp [writeBit, show q ≠ b by intro e; exact hq (by simp [e])], ?_⟩
        simp only [ECDSAAdd.regValue, List.foldr_cons, List.foldr_nil, writeBit, Function.update_self,
          List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero]
        rw [hbit_eq, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        set d := foldDelta fw (s.basis plusF) (s.basis plus2F) (s.basis minusF) / 2 ^ i
        rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
          cases hb : s.basis b <;> cases hc : s.basis cin <;> simp [hd] <;> omega
    | cons b' bs' =>
      cases cs with
      | nil => simp at hlen
      | cons c cs' =>
        have hbc : b ≠ c := by intro e; subst e; have := hcnt b; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
        have hcc : cin ≠ c := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
        have hoci : op ≠ cin := by rcases hop_m with h | h <;> rw [h] <;> (intro e; have := hcnt cin; rw [← e] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
        have hoc : op ≠ c := by rcases hop_m with h | h <;> rw [h] <;> (intro e; have := hcnt c; rw [← e] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
        have h4 : [op, b, cin, c].Nodup := by simp [hob, hoci, hoc, hcb.symm, hbc, hcc]
        have hex_nd : ∀ e ∈ extra, e ≠ op ∧ e ≠ b ∧ e ≠ cin ∧ e ≠ c := fun e he => by
          have he_eq : e = plus2F := by dsimp only [extra] at he; split_ifs at he <;> simp_all
          rw [he_eq]
          refine ⟨?_, h2b, ?_, ?_⟩
          · rcases hop_m with h | h <;> rw [h] <;> (intro e; have := hcnt plus2F; rw [e] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
          · intro e; have := hcnt plus2F; rw [e] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
          · intro e; have := hcnt plus2F; rw [e] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
        have hnd' : (plusF :: plus2F :: minusF :: c :: ((b' :: bs') ++ cs')).Nodup := by
          apply List.nodup_iff_count.mpr; intro u; have := hcnt u
          simp only [List.count_cons, List.count_append] at this ⊢; omega
        let Pstep := pmFoldStep op extra b cin c
        let Prec := pmFoldChain plusF plus2F minusF (b' :: bs') cs' c (i + 1)
        let Per := pmFoldErase op extra b cin c
        let Psum := pmFoldSum op extra b cin
        change let res := run (((Pstep ++ Prec) ++ Per) ++ Psum) m s; _
        have hms : measurementCount Pstep = 0 := by dsimp only [Pstep, extra]; split_ifs <;> rfl
        have hmsum : measurementCount Psum = 0 := by dsimp only [Psum, extra]; split_ifs <;> rfl
        have hrun : run (((Pstep ++ Prec) ++ Per) ++ Psum) m s =
            run Psum (m.drop (measurementCount ((Pstep ++ Prec) ++ Per)))
              (run Per ((m.take (measurementCount ((Pstep ++ Prec) ++ Per))).drop (measurementCount (Pstep ++ Prec)))
                (run Prec ((m.take (measurementCount ((Pstep ++ Prec) ++ Per))).take (measurementCount (Pstep ++ Prec)))
                  (run Pstep List.nil s))) := by
          rw [run_append, run_append, run_append]
          simp only [measurementCount_append, hms, Nat.zero_add, List.drop_zero, List.take_zero]
        set s1 := run Pstep List.nil s
        set mRec := (m.take (measurementCount ((Pstep ++ Prec) ++ Per))).take (measurementCount (Pstep ++ Prec))
        set mEr := (m.take (measurementCount ((Pstep ++ Prec) ++ Per))).drop (measurementCount (Pstep ++ Prec))
        set mSum := m.drop (measurementCount ((Pstep ++ Prec) ++ Per))
        set s2 := run Prec mRec s1
        set s3 := run Per mEr s2
        set s4 := run Psum mSum s3
        have hs1_eq : s1 = ⟨s.phase, writeBit s.basis c (carryBit (s.basis op ^^ optBit s.basis extra) (s.basis b) (s.basis cin))⟩ := by
          have hstep := pmFoldStep_correct op extra b cin c h4 hex_nd s List.nil
          rw [hclean c List.mem_cons_self, Bool.false_xor] at hstep
          exact hstep
        have hs1_c_ne (u : Wire) (hu : u ∈ [plusF, plus2F, minusF, b, cin]) : u ≠ c := by
          intro e; subst e
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl <;>
            (have := hcnt u; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
        have hs1_sel : s1.basis plusF = s.basis plusF ∧ s1.basis plus2F = s.basis plus2F ∧ s1.basis minusF = s.basis minusF := by
          rw [hs1_eq]; exact ⟨by simp [writeBit, hs1_c_ne plusF (by simp)], by simp [writeBit, hs1_c_ne plus2F (by simp)], by simp [writeBit, hs1_c_ne minusF (by simp)]⟩
        have hs1_clean : ∀ w ∈ cs', s1.basis w = false := fun w hw => by
          have hwc : w ≠ c := fun e => by subst e; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
          rw [hs1_eq]; simp [writeBit, hwc, hclean w (List.mem_cons_of_mem _ hw)]
        obtain ⟨hp2, hfr2, hrv2⟩ := ih cs' c (i + 1) (by omega) (by simp at hsum ⊢; omega) (by simpa using hlen) hnd' s1 mRec
          (by rw [hs1_sel.1, hs1_sel.2.1, hs1_sel.2.2]; exact hoh) hs1_clean
        change s2.phase = s1.phase at hp2
        change ∀ q, q ∉ b' :: bs' → s2.basis q = s1.basis q at hfr2
        change ECDSAAdd.regValue (b' :: bs') s2.basis = _ at hrv2
        have hnot_bs' (u : Wire) (hu : u ∈ [plusF, plus2F, minusF, b, cin, c]) : u ∉ b' :: bs' := fun hm => by
          have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt u
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega)
        have hs2_keep (u : Wire) (hu : u ∈ [plusF, plus2F, minusF, b, cin]) : s2.basis u = s.basis u := by
          rw [hfr2 u (hnot_bs' u (by simp at hu ⊢; tauto)), hs1_eq]
          simp only [writeBit, Function.update_of_ne (hs1_c_ne u hu)]
        have hs2_c : s2.basis c = carryBit (s2.basis op ^^ optBit s2.basis extra) (s2.basis b) (s2.basis cin) := by
          rw [hfr2 c (hnot_bs' c (by simp)), hs1_eq]
          simp only [writeBit, Function.update_self]
          have hop_k : s2.basis op = s.basis op := hs2_keep op (by rcases hop_m with h | h <;> simp [h])
          have hex_k : optBit s2.basis extra = optBit s.basis extra := by
            dsimp only [extra]; split_ifs
            · exact hs2_keep plus2F (by simp)
            · rfl
          rw [hop_k, hex_k, hs2_keep b (by simp), hs2_keep cin (by simp)]
        have hs3_eq : s3 = ⟨s2.phase, writeBit s2.basis c false⟩ :=
          pmFoldErase_correct op extra b cin c h4 hex_nd s2 mEr hs2_c
        have hs4_eq : s4 = ⟨s3.phase, writeBit s3.basis b (s3.basis b ^^ (s3.basis op ^^ optBit s3.basis extra) ^^ s3.basis cin)⟩ :=
          pmFoldSum_correct op extra b cin hob hcb (fun e he => (hex_nd e he).2.1) s3 mSum
        have hph_tot : s4.phase = s.phase := by rw [hs4_eq, hs3_eq, hp2, hs1_eq]
        have hres_eq : run (pmFoldChain plusF plus2F minusF (b :: b' :: bs') (c :: cs') cin i) m s = s4 := hrun
        dsimp only
        rw [hres_eq]
        refine ⟨hph_tot, ?_, ?_⟩
        · intro q hq
          have hqb : q ≠ b := fun e => hq (e ▸ List.mem_cons_self)
          have hqbs' : q ∉ b' :: bs' := fun hm => hq (List.mem_cons_of_mem _ hm)
          simp only [hs4_eq, writeBit, Function.update_of_ne hqb, hs3_eq]
          by_cases hqc : q = c
          · rw [hqc, Function.update_self, hclean c List.mem_cons_self]
          · rw [Function.update_of_ne hqc, hfr2 q hqbs', hs1_eq]
            simp only [writeBit, Function.update_of_ne hqc]
        · -- Arithmetic combine bit `i` with upper bits `i + 1 .. fw - 1`
          have hs4_tail : ECDSAAdd.regValue (b' :: bs') s4.basis = ECDSAAdd.regValue (b' :: bs') s2.basis :=
            ECDSAAdd.Arithmetic.regValue_congr (b' :: bs') _ _ (fun q hq => by
              have hqb : q ≠ b := fun e => hnot_bs' b (by simp) (e ▸ hq)
              have hqc : q ≠ c := fun e => hnot_bs' c (by simp) (e ▸ hq)
              simp only [hs4_eq, writeBit, Function.update_of_ne hqb, hs3_eq, Function.update_of_ne hqc])
          have hs1_tail : ECDSAAdd.regValue (b' :: bs') s1.basis = ECDSAAdd.regValue (b' :: bs') s.basis :=
            ECDSAAdd.Arithmetic.regValue_congr (b' :: bs') _ _ (fun q hq => by
              have hqc : q ≠ c := fun e => hnot_bs' c (by simp) (e ▸ hq)
              simp only [hs1_eq, writeBit, Function.update_of_ne hqc])
          have hs3_k (u : Wire) (hu : u ∈ [plusF, plus2F, minusF, b, cin]) : s3.basis u = s.basis u := by
            simp only [hs3_eq, writeBit, Function.update_of_ne (hs1_c_ne u hu), hs2_keep u hu]
          have hs4_b : s4.basis b = (s.basis b ^^ (foldDelta fw (s.basis plusF) (s.basis plus2F) (s.basis minusF)).testBit i ^^ s.basis cin) := by
            simp only [hs4_eq, writeBit, Function.update_self, hs3_k b (by simp), hs3_k cin (by simp)]
            have hop_k : s3.basis op = s.basis op := hs3_k op (by rcases hop_m with h | h <;> simp [h])
            have hex_k : optBit s3.basis extra = optBit s.basis extra := by
              dsimp only [extra]; split_ifs
              · exact hs3_k plus2F (by simp)
              · rfl
            rw [hop_k, hex_k, hbit_eq]
          have hs1_c_val : s1.basis c = carryBit ((foldDelta fw (s.basis plusF) (s.basis plus2F) (s.basis minusF)).testBit i) (s.basis b) (s.basis cin) := by
            simp only [hs1_eq, writeBit, Function.update_self, hbit_eq]
          change (if s4.basis b then 1 else 0) + 2 * ECDSAAdd.regValue (b' :: bs') s4.basis = _
          rw [hs4_b, hs4_tail, hrv2, hs1_sel.1, hs1_sel.2.1, hs1_sel.2.2, hs1_tail, hs1_c_val]
          set d := foldDelta fw (s.basis plusF) (s.basis plus2F) (s.basis minusF)
          have hd_div : d / 2 ^ i = 2 * (d / 2 ^ (i + 1)) + (d.testBit i).toNat := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, pow_succ, ← Nat.div_div_eq_div_mul]
            have h := Nat.div_add_mod (d / 2 ^ i) 2
            rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ i) with hm | hm <;> (simp [hm]; omega)
          have hbit_arith : ((if (s.basis b ^^ d.testBit i ^^ s.basis cin) then 1 else 0) +
              2 * (carryBit (d.testBit i) (s.basis b) (s.basis cin)).toNat) =
              (if s.basis b then 1 else 0) + (d.testBit i).toNat + (s.basis cin).toNat := by
            cases s.basis b <;> cases d.testBit i <;> cases s.basis cin <;> decide
          have hlen_c : (b :: b' :: bs').length = (b' :: bs').length + 1 := rfl
          rw [hlen_c, pow_succ']
          set B_hi := ECDSAAdd.regValue (b' :: bs') s.basis
          set lo := if (s.basis b ^^ d.testBit i ^^ s.basis cin) then 1 else 0
          set co := (carryBit (d.testBit i) (s.basis b) (s.basis cin)).toNat
          have hmod2 : ∀ (x y k : Nat), x < 2 → x + 2 * (y % 2 ^ k) = (x + 2 * y) % (2 * 2 ^ k) := by
            intro x y k hx
            have hdiv := Nat.div_add_mod y (2 ^ k)
            have hlt : x + 2 * (y % 2 ^ k) < 2 * 2 ^ k := by have := Nat.mod_lt y (Nat.two_pow_pos k); omega
            have heq : x + 2 * y = (x + 2 * (y % 2 ^ k)) + 2 * 2 ^ k * (y / 2 ^ k) := by
              calc x + 2 * y = x + 2 * (2 ^ k * (y / 2 ^ k) + y % 2 ^ k) := by rw [hdiv]
                _ = (x + 2 * (y % 2 ^ k)) + 2 * 2 ^ k * (y / 2 ^ k) := by ring
            rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          have hlo_lt : lo < 2 := by dsimp only [lo]; split_ifs <;> decide
          rw [hmod2 lo _ (b' :: bs').length hlo_lt]
          congr 1
          · rw [show d / (2 * 2 ^ i) = d / 2 ^ (i + 1) by rw [pow_succ']]
            change lo + 2 * (B_hi + d / 2 ^ (i + 1) + co) =
              (if s.basis b then 1 else 0) + 2 * B_hi + d / 2 ^ i + (s.basis cin).toNat
            omega
          · rw [pow_succ']

theorem pmFoldSelected_correct (acc carry : List Wire) (plusF plus2F minusF firstCarry : Wire)
    (hfw : 35 ≤ acc.length) (hc : carry.length + 2 = acc.length)
    (hnd : (plusF :: plus2F :: minusF :: firstCarry :: (acc ++ carry)).Nodup)
    (s : State) (m : List Bool)
    (hoh : ((s.basis plusF).toNat + (s.basis plus2F).toNat + (s.basis minusF).toNat) ≤ 1)
    (hclean : ∀ w ∈ carry, s.basis w = false)
    (hfc : s.basis firstCarry = (s.basis (acc.headD 0) && (s.basis plusF ^^ s.basis minusF))) :
    let res := run (pmFoldSelected acc carry plusF plus2F minusF firstCarry) m s
    let delta := foldDelta acc.length (s.basis plusF) (s.basis plus2F) (s.basis minusF)
    res.phase = s.phase ∧
    (∀ q, q ∉ acc → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue acc res.basis = (ECDSAAdd.regValue acc s.basis + delta) % 2 ^ acc.length := by
  cases acc with
  | nil => simp at hfw
  | cons b0 bs =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hnd' : (plusF :: plus2F :: minusF :: firstCarry :: (bs ++ carry)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hb0_not_bs : b0 ∉ bs := fun hm => by
      have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt b0
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
    have hb0_ne (u : Wire) (hu : u ∈ [plusF, plus2F, minusF, firstCarry]) : u ≠ b0 := by
      intro e; subst e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;>
        (have := hcnt u; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
    simp only [pmFoldSelected, run_append, show measurementCount [Instr.CX plusF b0, Instr.CX minusF b0] = 0 from rfl, List.drop_zero]
    set s1 := run [Instr.CX plusF b0, Instr.CX minusF b0] (m.take 0) s
    have hs1_other : ∀ q, q ≠ b0 → s1.basis q = s.basis q := fun q hq => by
      simp [s1, run, writeBit, hq]
    have hs1_b0 : s1.basis b0 = (s.basis b0 ^^ (s.basis plusF ^^ s.basis minusF)) := by
      have hm0 := hb0_ne minusF (by simp)
      simp [s1, run, writeBit, hm0, hm0.symm]
    have hs1_clean : ∀ w ∈ carry, s1.basis w = false := fun w hw => by
      have hwb : w ≠ b0 := fun e => by subst e; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
      exact (hs1_other w hwb).trans (hclean w hw)
    obtain ⟨hp, hfr, hrv⟩ := pmFoldChain_correct plusF plus2F minusF (b0 :: bs).length hfw bs carry firstCarry 1
      le_rfl (by simp; omega) (by simp at hc ⊢; omega) hnd' s1 m
      (by rw [hs1_other plusF (hb0_ne plusF (by simp)), hs1_other plus2F (hb0_ne plus2F (by simp)),
              hs1_other minusF (hb0_ne minusF (by simp))]; exact hoh) hs1_clean
    have hsel_eq : s1.basis plusF = s.basis plusF ∧ s1.basis plus2F = s.basis plus2F ∧
        s1.basis minusF = s.basis minusF ∧ s1.basis firstCarry = s.basis firstCarry :=
      ⟨hs1_other _ (hb0_ne plusF (by simp)), hs1_other _ (hb0_ne plus2F (by simp)),
       hs1_other _ (hb0_ne minusF (by simp)), hs1_other _ (hb0_ne firstCarry (by simp))⟩
    have hst1_bs : ECDSAAdd.regValue bs s1.basis = ECDSAAdd.regValue bs s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr bs _ _ (fun q hq => hs1_other q (fun e => hb0_not_bs (e ▸ hq)))
    refine ⟨hp, ?_, ?_⟩
    · intro q hq
      have hqb0 : q ≠ b0 := fun e => hq (e ▸ List.mem_cons_self)
      have hqbs : q ∉ bs := fun hm => hq (List.mem_cons_of_mem _ hm)
      exact (hfr q hqbs).trans (hs1_other q hqb0)
    · change (if (run (pmFoldChain plusF plus2F minusF bs carry firstCarry 1) m s1).basis b0 then 1 else 0) +
          2 * ECDSAAdd.regValue bs (run (pmFoldChain plusF plus2F minusF bs carry firstCarry 1) m s1).basis = _
      rw [hfr b0 hb0_not_bs, hs1_b0, hrv, hsel_eq.1, hsel_eq.2.1, hsel_eq.2.2.1, hsel_eq.2.2.2, hst1_bs, hfc]
      simp only [List.headD_cons, pow_one, List.length_cons, pow_succ']
      set d := foldDelta (bs.length + 1) (s.basis plusF) (s.basis plus2F) (s.basis minusF)
      have hd_bit0 : d % 2 = (s.basis plusF ^^ s.basis minusF).toNat := by
        have hc_odd : cNat % 2 = 1 := by unfold cNat; decide
        have hpow_even : 2 ^ (bs.length + 1) % 2 = 0 := by rw [pow_succ]; omega
        have hc_lt : cNat < 2 ^ (bs.length + 1) := by
          have : cNat < 2 ^ 35 := by unfold cNat; decide
          exact this.trans_le (Nat.pow_le_pow_right (by decide) (by simpa using hfw))
        dsimp only [d, foldDelta]
        cases hp : s.basis plusF <;> cases hp2 : s.basis plus2F <;> cases hm : s.basis minusF <;>
          simp only [hp, hp2, hm, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte,
            Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] at hoh ⊢ <;> omega
      have hbit0_arith : (if (s.basis b0 ^^ (s.basis plusF ^^ s.basis minusF)) then 1 else 0) +
          2 * (s.basis b0 && (s.basis plusF ^^ s.basis minusF)).toNat =
          (if s.basis b0 then 1 else 0) + d % 2 := by
        rw [hd_bit0]; cases s.basis b0 <;> cases s.basis plusF <;> cases s.basis minusF <;> decide
      have hmod2 : ∀ (x y k : Nat), x < 2 → x + 2 * (y % 2 ^ k) = (x + 2 * y) % (2 * 2 ^ k) := by
        intro x y k hx
        have hdiv := Nat.div_add_mod y (2 ^ k)
        have hlt : x + 2 * (y % 2 ^ k) < 2 * 2 ^ k := by have := Nat.mod_lt y (Nat.two_pow_pos k); omega
        have heq : x + 2 * y = (x + 2 * (y % 2 ^ k)) + 2 * 2 ^ k * (y / 2 ^ k) := by
          calc x + 2 * y = x + 2 * (2 ^ k * (y / 2 ^ k) + y % 2 ^ k) := by rw [hdiv]
            _ = (x + 2 * (y % 2 ^ k)) + 2 * 2 ^ k * (y / 2 ^ k) := by ring
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      set lo := if (s.basis b0 ^^ (s.basis plusF ^^ s.basis minusF)) then 1 else 0
      have hlo_lt : lo < 2 := by dsimp only [lo]; split_ifs <;> decide
      rw [hmod2 lo _ bs.length hlo_lt]
      congr 1
      have hd_div := Nat.div_add_mod d 2
      change lo + 2 * (ECDSAAdd.regValue bs s.basis + d / 2 + (s.basis b0 && (s.basis plusF ^^ s.basis minusF)).toNat) =
        ((if s.basis b0 then 1 else 0) + 2 * ECDSAAdd.regValue bs s.basis) + d
      omega

end
end ShorECDLP.Entrant.PMFused
end MergePart_PMFused

section MergePart_PMFusedCells
namespace ShorECDLP.Entrant.PMFusedCells
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.PMFused
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

/-! ## Section 1. Gidney AND Compute / Measurement-Uncompute & Bit Rotations -/

/-- Compute `t ← t ⊕ (a ∧ b)` (`1` Toffoli, `0` measurements). -/
def andCompute (a b t : Wire) : Program := [Instr.CCX a b t]

/-- Measurement-based AND uncompute: given `t = a ∧ b`, resets `t ← false` with `0` Toffolis, `1` measurement. -/
def andUncompute (a b t : Wire) : Program := [Instr.measureX t ([] : List Correction) ([Correction.CZ a b])]

theorem andCompute_counts (a b t : Wire) :
    toffoliCount (andCompute a b t) = 1 ∧ measurementCount (andCompute a b t) = 0 := ⟨rfl, rfl⟩

theorem andUncompute_counts (a b t : Wire) :
    toffoliCount (andUncompute a b t) = 0 ∧ measurementCount (andUncompute a b t) = 1 := ⟨rfl, rfl⟩

theorem andCompute_slots (a b t : Wire) : ECDSAAdd.Challenge.gateSlots (andCompute a b t) = 1 := rfl

theorem andUncompute_slots (a b t : Wire) : ECDSAAdd.Challenge.gateSlots (andUncompute a b t) = 2 := rfl

theorem andCompute_physical (a b t : Wire) (h : [a, b, t].Nodup) : GatePhysical (andCompute a b t) := by
  intro i hi; simp [andCompute] at hi; subst hi
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.2, h.2.1⟩

theorem andUncompute_physical (a b t : Wire) (h : [a, b, t].Nodup) : GatePhysical (andUncompute a b t) := by
  intro i hi; simp [andUncompute] at hi; subst hi
  trivial

theorem andCompute_wires (a b t : Wire) : ECDSAAdd.wires (andCompute a b t) ⊆ ({a, b, t} : Finset Wire) := by
  intro q hq; simp [andCompute, ECDSAAdd.wires, Instr.wires] at hq ⊢; exact hq

theorem andUncompute_wires (a b t : Wire) : ECDSAAdd.wires (andUncompute a b t) ⊆ ({a, b, t} : Finset Wire) := by
  intro q hq; simp [andUncompute, ECDSAAdd.wires, Instr.wires, correctionWires] at hq ⊢; tauto

theorem andCompute_correct (a b t : Wire) (s : State) (m : List Bool) :
    run (andCompute a b t) m s = ⟨s.phase, writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))⟩ := rfl

theorem andUncompute_correct (a b t : Wire) (h : [a, b, t].Nodup) (s : State) (m : List Bool)
    (ht : s.basis t = (s.basis a && s.basis b)) :
    run (andUncompute a b t) m s = ⟨s.phase, writeBit s.basis t false⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  have hat : a ≠ t := h.1.2
  have hbt : b ≠ t := h.2.1
  cases m with
  | nil =>
    simp [andUncompute, run, measureAndCorrect, correct, writeBit]
  | cons mb ms =>
    cases mb with
    | false =>
      simp [andUncompute, run, measureAndCorrect, correct, writeBit]
    | true =>
      simp only [andUncompute, run, measureAndCorrect, correct, writeBit, List.headD_cons, ↓reduceIte,
        Bool.true_and, Function.update_of_ne hat, Function.update_of_ne hbt, ht]
      cases s.phase <;> cases (s.basis a && s.basis b) <;> rfl

/-- Helper: `gateSlots (rotateRight r) ≤ 3 * r.length` and `gateSlots (rotateLeft r) ≤ 3 * r.length`. -/
theorem rotate_slots (r : List Wire) :
    ECDSAAdd.Challenge.gateSlots (rotateRight r) ≤ 3 * r.length ∧
    ECDSAAdd.Challenge.gateSlots (rotateLeft r) ≤ 3 * r.length := by
  induction r with
  | nil => simp [rotateRight, rotateLeft, ECDSAAdd.Challenge.gateSlots]
  | cons a tl ih =>
    cases tl with
    | nil => simp [rotateRight, rotateLeft, ECDSAAdd.Challenge.gateSlots]
    | cons b bs =>
      have hsw : ECDSAAdd.Challenge.gateSlots (swapBits a b) = 3 := rfl
      simp only [rotateRight, rotateLeft, ECDSAAdd.Challenge.gateSlots_append, hsw, List.length_cons] at ih ⊢
      omega

theorem rotate_physical (r : List Wire) (hnd : r.Nodup) :
    GatePhysical (rotateRight r) ∧ GatePhysical (rotateLeft r) := by
  induction r with
  | nil => constructor <;> (intro _ h; cases h)
  | cons a tl ih =>
    cases tl with
    | nil => constructor <;> (intro _ h; cases h)
    | cons b bs =>
      have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self)
      have htl := ih (List.nodup_cons.mp hnd).2
      have hsw : GatePhysical (swapBits a b) := by
        intro i hi; simp [swapBits] at hi
        rcases hi with rfl | rfl | rfl
        · exact hab.symm
        · exact hab
        · exact hab.symm
      exact ⟨by simp [rotateRight, gatePhysical_append, hsw, htl.1],
             by simp [rotateLeft, gatePhysical_append, hsw, htl.2]⟩

theorem rotate_wires (r : List Wire) :
    ECDSAAdd.wires (rotateRight r) ⊆ r.toFinset ∧ ECDSAAdd.wires (rotateLeft r) ⊆ r.toFinset := by
  induction r with
  | nil => simp [rotateRight, rotateLeft, ECDSAAdd.wires]
  | cons a tl ih =>
    cases tl with
    | nil => simp [rotateRight, rotateLeft, ECDSAAdd.wires]
    | cons b bs =>
      have hsw : ECDSAAdd.wires (swapBits a b) ⊆ ({a, b} : Finset Wire) := by
        intro q hq; simp [swapBits, ECDSAAdd.wires, Instr.wires] at hq ⊢; tauto
      constructor
      · intro q hq; simp only [rotateRight, ECDSAAdd.wires_append, Finset.mem_union] at hq
        rcases hq with h | h
        · have := hsw h; simp at this ⊢; tauto
        · have := ih.1 h; simp at this ⊢; tauto
      · intro q hq; simp only [rotateLeft, ECDSAAdd.wires_append, Finset.mem_union] at hq
        rcases hq with h | h
        · have := ih.2 h; simp at this ⊢; tauto
        · have := hsw h; simp at this ⊢; tauto

/-- Finish halving: given `tgt` holding an EVEN `2 * Q` and `par` holding `top_bit`,
    `rotateRight (tgt ++ [par])` sets `tgt ← Q + 2^255 * top_bit` and clears `par ← false` (`0` Tof, `0` meas)! -/
theorem finishHalving_correct (tgt : List Wire) (par : Wire) (hlen : tgt.length = 256)
    (hnd : (par :: tgt).Nodup) (s : State) (m : List Bool)
    (heven : ECDSAAdd.regValue tgt s.basis % 2 = 0) :
    let res := run (rotateRight (tgt ++ [par])) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ tgt → q ≠ par → res.basis q = s.basis q) ∧
    res.basis par = false ∧
    ECDSAAdd.regValue tgt res.basis = ECDSAAdd.regValue tgt s.basis / 2 + 2 ^ 255 * (s.basis par).toNat := by
  have hnd' : (tgt ++ [par]).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := List.nodup_iff_count.mp hnd u
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hrv_in : ECDSAAdd.regValue (tgt ++ [par]) s.basis =
      ECDSAAdd.regValue tgt s.basis + 2 ^ 256 * (s.basis par).toNat := by
    rw [regValue_append, hlen]; cases h : s.basis par <;> simp [ECDSAAdd.regValue, h]
  have htot_even : (ECDSAAdd.regValue (tgt ++ [par]) s.basis) % 2 = 0 := by rw [hrv_in]; omega
  have hspec := rotateRight_spec (tgt ++ [par]) hnd' (ECDSAAdd.regValue (tgt ++ [par]) s.basis) htot_even s m rfl
  have hfr := rotate_frame (tgt ++ [par]) s m
  set res := run (rotateRight (tgt ++ [par])) m s
  have hrv_out : ECDSAAdd.regValue tgt res.basis + 2 ^ 256 * (res.basis par).toNat =
      ECDSAAdd.regValue tgt s.basis / 2 + 2 ^ 255 * (s.basis par).toNat := by
    have h1 : ECDSAAdd.regValue (tgt ++ [par]) res.basis =
        ECDSAAdd.regValue tgt res.basis + 2 ^ 256 * (res.basis par).toNat := by
      rw [regValue_append, hlen]; cases h : res.basis par <;> simp [ECDSAAdd.regValue, h]
    have h2 : ECDSAAdd.regValue (tgt ++ [par]) res.basis = ECDSAAdd.regValue (tgt ++ [par]) s.basis / 2 := hspec.2
    rw [h1, hrv_in] at h2
    cases hpar : s.basis par <;> simp [hpar] at h2 ⊢ <;> omega
  have ht_lt : ECDSAAdd.regValue tgt s.basis < 2 ^ 256 := hlen ▸ regValue_lt tgt s.basis
  have hres_lt : ECDSAAdd.regValue tgt res.basis < 2 ^ 256 := hlen ▸ regValue_lt tgt res.basis
  have hpar0 : res.basis par = false := by
    cases h : res.basis par with
    | false => rfl
    | true =>
      simp only [h, Bool.toNat_true, Nat.mul_one] at hrv_out
      have : (s.basis par).toNat ≤ 1 := by cases s.basis par <;> decide
      omega
  refine ⟨hfr.1, fun q hqt hqp => hfr.2.1 q (by simp [hqt, hqp]), hpar0, ?_⟩
  rw [hpar0, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hrv_out
  exact hrv_out

/-- Start doubling: given `tgt` holding `T < 2^256` and clean `dOut = false`,
    `rotateLeft (tgt ++ [dOut])` sets `tgt ← (2 * T) % 2^256` and `dOut ← decide (2^255 ≤ T)` (`0` Tof, `0` meas)! -/
theorem startDoubling_correct (tgt : List Wire) (dOut : Wire) (hlen : tgt.length = 256)
    (hnd : (dOut :: tgt).Nodup) (s : State) (m : List Bool) (hd0 : s.basis dOut = false) :
    let res := run (rotateLeft (tgt ++ [dOut])) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ tgt → q ≠ dOut → res.basis q = s.basis q) ∧
    res.basis dOut = decide (2 ^ 255 ≤ ECDSAAdd.regValue tgt s.basis) ∧
    ECDSAAdd.regValue tgt res.basis = (2 * ECDSAAdd.regValue tgt s.basis) % 2 ^ 256 := by
  have hnd' : (tgt ++ [dOut]).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := List.nodup_iff_count.mp hnd u
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have ht_lt : ECDSAAdd.regValue tgt s.basis < 2 ^ 256 := hlen ▸ regValue_lt tgt s.basis
  have hrv_in : ECDSAAdd.regValue (tgt ++ [dOut]) s.basis = ECDSAAdd.regValue tgt s.basis := by
    rw [regValue_append, hlen]; simp [ECDSAAdd.regValue, hd0]
  have hfit : 2 * ECDSAAdd.regValue (tgt ++ [dOut]) s.basis < 2 ^ (tgt ++ [dOut]).length := by
    rw [hrv_in, List.length_append, List.length_singleton, hlen, pow_succ]; omega
  have hspec := rotateLeft_spec (tgt ++ [dOut]) hnd' (ECDSAAdd.regValue (tgt ++ [dOut]) s.basis) hfit s m rfl
  have hfr := rotate_frame (tgt ++ [dOut]) s m
  set res := run (rotateLeft (tgt ++ [dOut])) m s
  have hrv_out : ECDSAAdd.regValue tgt res.basis + 2 ^ 256 * (res.basis dOut).toNat =
      2 * ECDSAAdd.regValue tgt s.basis := by
    have h1 : ECDSAAdd.regValue (tgt ++ [dOut]) res.basis =
        ECDSAAdd.regValue tgt res.basis + 2 ^ 256 * (res.basis dOut).toNat := by
      rw [regValue_append, hlen]; cases h : res.basis dOut <;> simp [ECDSAAdd.regValue, h]
    have h2 : ECDSAAdd.regValue (tgt ++ [dOut]) res.basis = 2 * ECDSAAdd.regValue (tgt ++ [dOut]) s.basis := hspec.2
    rw [h1, hrv_in] at h2; exact h2
  have hres_lt : ECDSAAdd.regValue tgt res.basis < 2 ^ 256 := hlen ▸ regValue_lt tgt res.basis
  refine ⟨hfr.2.2.1, fun q hqt hqd => hfr.2.2.2 q (by simp [hqt, hqd]), ?_, ?_⟩
  · cases h : res.basis dOut <;> simp [h] at hrv_out ⊢ <;> omega
  · rw [← hrv_out, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hres_lt]

/-- Parity of `regValue r b` equals `b (r.headD 0)` for any nonempty register `r`. -/
theorem regValue_headD_parity (r : List Wire) (b : BasisState) (hr : 0 < r.length) :
    b (r.headD 0) = decide (ECDSAAdd.regValue r b % 2 = 1) := by
  cases r with
  | nil => simp at hr
  | cons w ws =>
    simp only [List.headD_cons, ECDSAAdd.regValue]
    cases h : b w <;> simp [h]

/-- Extract `(tgt, ov)` values from `regValue (tgt ++ [ov]) b = v` (`v < 2 * 2^256`). -/
theorem regValue_snoc_split (tgt : List Wire) (ov : Wire) (b : BasisState) (ht : tgt.length = 256)
    (v : Nat) (hv : v < 2 * 2 ^ 256) (h : ECDSAAdd.regValue (tgt ++ [ov]) b = v) :
    ECDSAAdd.regValue tgt b = v % 2 ^ 256 ∧ b ov = decide (2 ^ 256 ≤ v) := by
  have h1 : ECDSAAdd.regValue tgt b + 2 ^ 256 * (b ov).toNat = v := by
    rw [← h, regValue_append, ht]; cases hb : b ov <;> simp [ECDSAAdd.regValue, hb]
  have hlt : ECDSAAdd.regValue tgt b < 2 ^ 256 := ht ▸ regValue_lt tgt b
  constructor
  · rw [← h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · cases hb : b ov <;> simp [hb] at h1 ⊢ <;> omega

/-- For any nonempty list `l`, `l.headD default ∈ l`. -/
theorem headD_mem_of_pos {α : Type*} [Inhabited α] (l : List α) (h : 0 < l.length) :
    l.headD default ∈ l := by
  cases l with
  | nil => simp at h
  | cons x _ => exact List.mem_cons_self

/-- Abstract fold-delta recombination (`O(1)` proof, avoids expanding 256-bit `decide` terms in `omega`). -/
theorem foldDelta_recombine (sumLo fw : Nat) (p1 p2 m1 : Bool)
    (hlo : cNat ≤ sumLo % 2 ^ fw) (hhi : sumLo % 2 ^ fw + 2 * cNat < 2 ^ fw)
    (hc_lt : 2 * cNat < 2 ^ fw) :
    (sumLo % 2 ^ fw + foldDelta fw p1 p2 m1) % 2 ^ fw + 2 ^ fw * (sumLo / 2 ^ fw) =
      if p1 then sumLo + cNat else if p2 then sumLo + 2 * cNat else if m1 then sumLo - cNat else sumLo := by
  have hdiv := Nat.div_add_mod sumLo (2 ^ fw)
  have hmod := Nat.mod_lt sumLo (Nat.two_pow_pos fw)
  cases p1 <;> cases p2 <;> cases m1 <;>
    simp only [foldDelta, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  · rw [Nat.mod_eq_of_lt hmod]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), show sumLo % 2 ^ fw + (2 ^ fw - cNat) - 2 ^ fw = sumLo % 2 ^ fw - cNat by omega,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Trailing `false` measurement bits never change `run p m s`! -/
theorem run_append_false (p : Program) (m : List Bool) (s : State) :
    run p (m ++ [false]) s = run p m s := by
  induction p generalizing m s with
  | nil => rfl
  | cons i ps ih =>
    cases i with
    | X t => exact ih m _
    | CX c t => exact ih m _
    | CCX a b t => exact ih m _
    | measureX t c0 c1 =>
      cases m with
      | nil => rfl
      | cons b bs => exact ih bs _

/-- For any program with `≤ 3` measurements, `run p m s` depends only on the first 3 bits of `m`. -/
theorem run_pad3 (p : Program) (hm : measurementCount p ≤ 3) (m : List Bool) (s : State) :
    run p m s = run p ([m.getD 0 false, m.getD 1 false, m.getD 2 false] : List Bool) s := by
  have h1 : run p m s = run p (m.take 3) s := by
    rw [← run_take p m s, ← run_take p (m.take 3) s, List.take_take, Nat.min_eq_left hm]
  rw [h1]
  rcases m with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, bs⟩⟩⟩
  · simp only [List.take_nil, List.getD_nil]
    rw [show ([false, false, false] : List Bool) = ([] ++ [false]) ++ [false] ++ [false] from rfl,
      run_append_false, run_append_false, run_append_false]
  · simp only [List.take_succ_cons, List.take_nil, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    rw [show ([b0, false, false] : List Bool) = ([b0] ++ [false]) ++ [false] from rfl, run_append_false, run_append_false]
  · simp only [List.take_succ_cons, List.take_nil, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    rw [show ([b0, b1, false] : List Bool) = [b0, b1] ++ [false] from rfl, run_append_false]
  · rfl

private def pmSelSetup0 : Program :=
  [Instr.CX 0 3, Instr.X 1] ++ andCompute 1 3 4 ++
  [Instr.X 1, Instr.CX 3 5, Instr.CX 4 5, Instr.X 2] ++ andCompute 2 4 6 ++
  [Instr.X 2] ++ andCompute 2 5 7 ++
  [Instr.CX 4 5, Instr.CX 3 5, Instr.CX 1 3, Instr.CX 6 3]

private theorem pmSelSetup0_wires : ECDSAAdd.wires pmSelSetup0 ⊆ Finset.range 8 := by decide

private def pmSelSetup0_state (ph sg ovB parB : Bool) : State :=
  ⟨ph, fun w => if w = 0 then parB else if w = 1 then sg else if w = 2 then ovB else false⟩

private theorem pmSelSetup0_eval (ph sg ovB parB : Bool) :
    let res := run pmSelSetup0 ([] : List Bool) (pmSelSetup0_state ph sg ovB parB)
    let nsPB := (!sg) && parB
    let sPB := parB ^^ nsPB
    let mFB := (!ovB) && nsPB
    let p2FB := ovB && sPB
    let pFB := parB ^^ sg ^^ mFB
    res.phase = ph ∧ res.basis 0 = parB ∧ res.basis 1 = sg ∧ res.basis 2 = ovB ∧
    res.basis 3 = pFB ∧ res.basis 4 = nsPB ∧ res.basis 5 = false ∧
    res.basis 6 = mFB ∧ res.basis 7 = p2FB := by
  cases ph <;> cases sg <;> cases ovB <;> cases parB <;> decide

/-- Pure selector-setup phase of `pmAddHalve` (`0` measurements), via `run_rename_pool` on 8 wires! -/
private theorem pmAddHalve_selSetup_spec (t0 sign ov par nsP sP minusF plus2F : Wire)
    (hnd : [t0, sign, ov, par, nsP, sP, minusF, plus2F].Nodup)
    (s : State) (m : List Bool) (sg ovB parB : Bool)
    (ht0 : s.basis t0 = parB) (hsg : s.basis sign = sg) (hov : s.basis ov = ovB)
    (hpar : s.basis par = false) (hns : s.basis nsP = false) (hsp : s.basis sP = false)
    (hmf : s.basis minusF = false) (hp2 : s.basis plus2F = false) :
    let P3 := [Instr.CX t0 par, Instr.X sign] ++ andCompute sign par nsP ++
      [Instr.X sign, Instr.CX par sP, Instr.CX nsP sP, Instr.X ov] ++ andCompute ov nsP minusF ++
      [Instr.X ov] ++ andCompute ov sP plus2F ++
      [Instr.CX nsP sP, Instr.CX par sP, Instr.CX sign par, Instr.CX minusF par]
    let nsPB := (!sg) && parB
    let sPB := parB ^^ nsPB
    let mFB := (!ovB) && nsPB
    let p2FB := ovB && sPB
    let pFB := parB ^^ sg ^^ mFB
    let res := run P3 m s
    res.phase = s.phase ∧
    (∀ q, q ≠ par → q ≠ nsP → q ≠ sP → q ≠ minusF → q ≠ plus2F → res.basis q = s.basis q) ∧
    res.basis par = pFB ∧ res.basis nsP = nsPB ∧ res.basis sP = false ∧
    res.basis minusF = mFB ∧ res.basis plus2F = p2FB := by
  let f : Wire → Wire := fun i => match i with
    | 0 => t0 | 1 => sign | 2 => ov | 3 => par | 4 => nsP | 5 => sP | 6 => minusF | 7 => plus2F | _ => 0
  have hren : ECDSAAdd.renameProgram f pmSelSetup0 =
      [Instr.CX t0 par, Instr.X sign] ++ andCompute sign par nsP ++
      [Instr.X sign, Instr.CX par sP, Instr.CX nsP sP, Instr.X ov] ++ andCompute ov nsP minusF ++
      [Instr.X ov] ++ andCompute ov sP plus2F ++
      [Instr.CX nsP sP, Instr.CX par sP, Instr.CX sign par, Instr.CX minusF par] := rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  rcases hnd with ⟨⟨h0s, h0o, h0p, h0n, h0sp, h0m, h0p2⟩, ⟨hso, hsp', hsn, hss, hsm, hsp2⟩,
    ⟨hop, hon, hos, hom, hop2⟩, ⟨hpn, hps, hpm, hpp2⟩, ⟨hns', hnm, hnp2⟩, ⟨hsm2, hsp2'⟩, hmp2, _⟩
  have hfinj : ∀ a ∈ Finset.range 8, ∀ b ∈ Finset.range 8, f a = f b → a = b := by
    intro a ha b hb heq
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
      first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
  have hb : ∀ q ∈ Finset.range 8, (pmSelSetup0_state s.phase sg ovB parB).basis q = s.basis (f q) := by
    intro q hq; have hq' := Finset.mem_range.mp hq
    interval_cases q <;> simp [pmSelSetup0_state, f, ht0, hsg, hov, hpar, hns, hsp, hmf, hp2]
  have hpool := ECDSAAdd.run_rename_pool f (Finset.range 8) hfinj pmSelSetup0 pmSelSetup0_wires m
    (pmSelSetup0_state s.phase sg ovB parB) s rfl hb
  have hrun0 : run pmSelSetup0 m (pmSelSetup0_state s.phase sg ovB parB) =
      run pmSelSetup0 ([] : List Bool) (pmSelSetup0_state s.phase sg ovB parB) := by
    rw [← run_take]; rfl
  rw [hrun0] at hpool
  have hev := pmSelSetup0_eval s.phase sg ovB parB
  dsimp only
  rw [← hren]
  refine ⟨hpool.1.trans hev.1, ?_,
    (hpool.2 3 (by decide)).trans hev.2.2.2.2.1,
    (hpool.2 4 (by decide)).trans hev.2.2.2.2.2.1,
    (hpool.2 5 (by decide)).trans hev.2.2.2.2.2.2.1,
    (hpool.2 6 (by decide)).trans hev.2.2.2.2.2.2.2.1,
    (hpool.2 7 (by decide)).trans hev.2.2.2.2.2.2.2.2⟩
  intro q hqp hqn hqs hqm hqp2
  by_cases hq0 : q = t0
  · subst hq0; exact (hpool.2 0 (by decide)).trans (hev.2.1.trans ht0.symm)
  · by_cases hq1 : q = sign
    · subst hq1; exact (hpool.2 1 (by decide)).trans (hev.2.2.1.trans hsg.symm)
    · by_cases hq2 : q = ov
      · subst hq2; exact (hpool.2 2 (by decide)).trans (hev.2.2.2.1.trans hov.symm)
      · apply ECDSAAdd.run_rename_pool_outside f (Finset.range 8) pmSelSetup0 pmSelSetup0_wires m s q
        intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
        have hi' := Finset.mem_range.mp hi
        interval_cases i <;> dsimp only [f] at heq <;> exact absurd heq.symm (by assumption)

private def pmSelUncomp0 : Program :=
  [Instr.CX 5 2, Instr.CX 0 2, Instr.CX 2 4, Instr.CX 3 4] ++
  andUncompute 1 4 6 ++ [Instr.X 1] ++ andUncompute 1 3 5 ++
  [Instr.X 1, Instr.CX 2 4, Instr.CX 3 4, Instr.X 0] ++ andUncompute 0 2 3 ++
  [Instr.X 0, Instr.CX 1 2, Instr.CX 0 2]

private theorem pmSelUncomp0_wires : ECDSAAdd.wires pmSelUncomp0 ⊆ Finset.range 7 := by decide

private def pmSelUncomp0_state (ph sg ovB parB : Bool) : State :=
  let nsPB := (!sg) && parB
  let sPB := parB ^^ nsPB
  let mFB := (!ovB) && nsPB
  let p2FB := ovB && sPB
  let pFB := parB ^^ sg ^^ mFB
  ⟨ph, fun w => if w = 0 then sg else if w = 1 then ovB else if w = 2 then pFB
    else if w = 3 then nsPB else if w = 4 then false else if w = 5 then mFB else if w = 6 then p2FB else false⟩

private theorem pmSelUncomp0_eval (ph sg ovB parB b0 b1 b2 : Bool) :
    let res := run pmSelUncomp0 ([b0, b1, b2] : List Bool) (pmSelUncomp0_state ph sg ovB parB)
    res.phase = ph ∧ res.basis 0 = sg ∧ res.basis 1 = ovB ∧
    res.basis 2 = (parB ^^ ovB ^^ sg) ∧ res.basis 3 = false ∧ res.basis 4 = false ∧
    res.basis 5 = false ∧ res.basis 6 = false := by
  cases ph <;> cases sg <;> cases ovB <;> cases parB <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Pure selector-uncompute phase of `pmAddHalve` (`3` measurements, `0` Toffolis), via `run_rename_pool` on 7 wires! -/
private theorem pmAddHalve_selUncomp_spec (sign ov par nsP sP minusF plus2F : Wire)
    (hnd : [sign, ov, par, nsP, sP, minusF, plus2F].Nodup)
    (s : State) (m : List Bool) (sg ovB parB : Bool)
    (hsg : s.basis sign = sg) (hov : s.basis ov = ovB)
    (hpar : s.basis par = (parB ^^ sg ^^ ((!ovB) && ((!sg) && parB))))
    (hns : s.basis nsP = ((!sg) && parB)) (hsp : s.basis sP = false)
    (hmf : s.basis minusF = ((!ovB) && ((!sg) && parB)))
    (hp2 : s.basis plus2F = (ovB && (parB ^^ ((!sg) && parB)))) :
    let P5 := [Instr.CX minusF par, Instr.CX sign par, Instr.CX par sP, Instr.CX nsP sP] ++
      andUncompute ov sP plus2F ++ [Instr.X ov] ++ andUncompute ov nsP minusF ++
      [Instr.X ov, Instr.CX par sP, Instr.CX nsP sP, Instr.X sign] ++ andUncompute sign par nsP ++
      [Instr.X sign, Instr.CX ov par, Instr.CX sign par]
    let res := run P5 m s
    res.phase = s.phase ∧
    (∀ q, q ≠ par → q ≠ nsP → q ≠ sP → q ≠ minusF → q ≠ plus2F → res.basis q = s.basis q) ∧
    res.basis par = (parB ^^ ovB ^^ sg) ∧ res.basis nsP = false ∧ res.basis sP = false ∧
    res.basis minusF = false ∧ res.basis plus2F = false := by
  let f : Wire → Wire := fun i => match i with
    | 0 => sign | 1 => ov | 2 => par | 3 => nsP | 4 => sP | 5 => minusF | 6 => plus2F | _ => 0
  have hren : ECDSAAdd.renameProgram f pmSelUncomp0 =
      [Instr.CX minusF par, Instr.CX sign par, Instr.CX par sP, Instr.CX nsP sP] ++
      andUncompute ov sP plus2F ++ [Instr.X ov] ++ andUncompute ov nsP minusF ++
      [Instr.X ov, Instr.CX par sP, Instr.CX nsP sP, Instr.X sign] ++ andUncompute sign par nsP ++
      [Instr.X sign, Instr.CX ov par, Instr.CX sign par] := rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  rcases hnd with ⟨⟨hso, hsp', hsn, hss, hsm, hsp2⟩, ⟨hop, hon, hos, hom, hop2⟩,
    ⟨hpn, hps, hpm, hpp2⟩, ⟨hns', hnm, hnp2⟩, ⟨hsm2, hsp2'⟩, hmp2, _⟩
  have hfinj : ∀ a ∈ Finset.range 7, ∀ b ∈ Finset.range 7, f a = f b → a = b := by
    intro a ha b hb heq
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
      first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
  have hb : ∀ q ∈ Finset.range 7, (pmSelUncomp0_state s.phase sg ovB parB).basis q = s.basis (f q) := by
    intro q hq; have hq' := Finset.mem_range.mp hq
    interval_cases q <;> simp [pmSelUncomp0_state, f, hsg, hov, hpar, hns, hsp, hmf, hp2]
  have hpool := ECDSAAdd.run_rename_pool f (Finset.range 7) hfinj pmSelUncomp0 pmSelUncomp0_wires m
    (pmSelUncomp0_state s.phase sg ovB parB) s rfl hb
  rw [run_pad3 pmSelUncomp0 (by decide) m] at hpool
  have hev := pmSelUncomp0_eval s.phase sg ovB parB (m.getD 0 false) (m.getD 1 false) (m.getD 2 false)
  dsimp only
  rw [← hren]
  refine ⟨hpool.1.trans hev.1, ?_,
    (hpool.2 2 (by decide)).trans hev.2.2.2.1,
    (hpool.2 3 (by decide)).trans hev.2.2.2.2.1,
    (hpool.2 4 (by decide)).trans hev.2.2.2.2.2.1,
    (hpool.2 5 (by decide)).trans hev.2.2.2.2.2.2.1,
    (hpool.2 6 (by decide)).trans hev.2.2.2.2.2.2.2⟩
  intro q hqp hqn hqs hqm hqp2
  by_cases hq0 : q = sign
  · subst hq0; exact (hpool.2 0 (by decide)).trans (hev.2.1.trans hsg.symm)
  · by_cases hq1 : q = ov
    · subst hq1; exact (hpool.2 1 (by decide)).trans (hev.2.2.1.trans hov.symm)
    · apply ECDSAAdd.run_rename_pool_outside f (Finset.range 7) pmSelUncomp0 pmSelUncomp0_wires m s q
      intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
      have hi' := Finset.mem_range.mp hi
      interval_cases i <;> dsimp only [f] at heq <;> exact absurd heq.symm (by assumption)

/-! ## Section 2. Fused Pseudo-Mersenne Add-Halve Cell (`pmAddHalve`, `435` Tof at `ck=36, fk=36, fw=70`) -/

/-- Exact fused pseudo-Mersenne division cell (`pingpong-gcd.lsp:1030-1084`):
    `tgt ← (tgt + (-1)^sign * src) / 2 (mod p)`.
    Uses ONLY `86` carry wires (`carry.length = 86`) and `6` clean scalar ancillas (`a0..a5`) = `92` ancillas!
    Toffoli count: `(256 + 2*ck) + 3 + (fw - 2) + fk = 435` at `ck=36, fk=36, fw=70`. -/
def pmAddHalve (ck fk fw : Nat) (sign : Wire) (src tgt carry : List Wire)
    (ov par nsP sP minusF plus2F : Wire) : Program :=
  -- Reuses `par, nsP, sP, minusF` as `(zpad, cin0, bc0, bc1)` during `wChunkedAdd3` (all cleaned by `wChunkedAdd3`!)
  ctrlNotReg sign tgt ++
  wChunkedAdd3 src tgt carry par nsP sP minusF ov ck ++
  -- Copy `tgt[0]` into `par`, build one-hot selectors `(plusF on par, plus2F, minusF)` with `firstCarry = nsP`
  [Instr.CX (tgt.headD 0) par, Instr.X sign] ++
  andCompute sign par nsP ++
  [Instr.X sign, Instr.CX par sP, Instr.CX nsP sP, Instr.X ov] ++
  andCompute ov nsP minusF ++
  [Instr.X ov] ++
  andCompute ov sP plus2F ++
  [Instr.CX nsP sP, Instr.CX par sP, Instr.CX sign par, Instr.CX minusF par] ++
  -- Single fused Solinas fold on low `fw` bits (uses `carry.take (fw - 2)`)
  pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP ++
  -- Restore `par` & measurement-uncompute selectors (`0` Toffolis!)
  [Instr.CX minusF par, Instr.CX sign par, Instr.CX par sP, Instr.CX nsP sP] ++
  andUncompute ov sP plus2F ++
  [Instr.X ov] ++
  andUncompute ov nsP minusF ++
  [Instr.X ov, Instr.CX par sP, Instr.CX nsP sP, Instr.X sign] ++
  andUncompute sign par nsP ++
  [Instr.X sign, Instr.CX ov par, Instr.CX sign par] ++
  -- Erase `ov` via top-`fk` compare `(tgt, src)` (uses `nsP` as clean `cin = false`)
  compareLt none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov ++
  -- Undo complement and rotate right with `top_bit = par`
  ctrlNotReg sign tgt ++
  rotateRight (tgt ++ [par])

theorem pmAddHalve_counts (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 86) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 88)
    (sign : Wire) (src tgt carry : List Wire) (ov par nsP sP minusF plus2F : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86) :
    toffoliCount (pmAddHalve ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) =
      256 + 2 * ck + 3 + (fw - 2) + fk ∧
    measurementCount (pmAddHalve ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) =
      256 + 2 * ck + 3 + (fw - 2) + fk := by
  have hnot := ctrlNotReg_counts sign tgt
  have hadd := wChunkedAdd3_counts src tgt carry par nsP sP minusF ov ck hs ht hc hck
  have hfold := pmFoldSelected_counts (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
    (by simp [ht]; omega) (by simp [ht, hc]; omega)
  have hcmp := compareLt_counts none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov
    (by simp [ht, hs]) (by simp [hs, hc]; omega)
  have hrot := rotate_counts (tgt ++ [par])
  have hc1 := andCompute_counts sign par nsP
  have hc2 := andCompute_counts ov nsP minusF
  have hc3 := andCompute_counts ov sP plus2F
  have hu1 := andUncompute_counts ov sP plus2F
  have hu2 := andUncompute_counts ov nsP minusF
  have hu3 := andUncompute_counts sign par nsP
  simp only [pmAddHalve, toffoliCount_append, measurementCount_append,
    hnot.1, hnot.2, hadd.1, hadd.2, hfold.1, hfold.2, hcmp.1, hcmp.2.1, hrot.1, hrot.2.1,
    hc1.1, hc1.2, hc2.1, hc2.2, hc3.1, hc3.2, hu1.1, hu1.2, hu2.1, hu2.2, hu3.1, hu3.2,
    toffoliCount, measurementCount, List.length_take, List.length_drop, hs, ht, hc,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Nat.min_eq_left (show fw ≤ 256 by omega), Nat.min_eq_left (show fk ≤ 256 by omega),
    Nat.min_eq_left (show fw - 2 ≤ 86 by omega), Nat.min_eq_left (show fk ≤ 86 by omega)]
  omega

theorem pmAddHalve_slots (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 86) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 88)
    (sign : Wire) (src tgt carry : List Wire) (ov par nsP sP minusF plus2F : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86) :
    ECDSAAdd.Challenge.gateSlots (pmAddHalve ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) ≤
      1286 + 24 * ck + 17 * fw + 12 * fk + 3088 + 771 + 40 := by
  have hnot := ctrlNotReg_slots sign tgt
  have hadd := wChunkedAdd3_slots src tgt carry par nsP sP minusF ov ck hs ht hc hck
  have hfold := pmFoldSelected_slots (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
    (by simp [ht, hc]; omega)
  have hcmp := ECDSAAdd.Baselines.compareLt_gateSlots_le none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov
  have hrot := (rotate_slots (tgt ++ [par])).1
  simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton, ht, hs, hc,
    Nat.min_eq_left (show fw ≤ 256 by omega), Nat.min_eq_left (show fk ≤ 256 by omega),
    Nat.min_eq_left (show fw - 2 ≤ 86 by omega)] at hnot hfold hcmp hrot
  simp only [pmAddHalve, ECDSAAdd.Challenge.gateSlots_append, hnot, andCompute_slots, andUncompute_slots]
  have hx1 : ECDSAAdd.Challenge.gateSlots [Instr.CX (tgt.headD 0) par, Instr.X sign] = 2 := rfl
  have hx2 : ECDSAAdd.Challenge.gateSlots [Instr.X sign, Instr.CX par sP, Instr.CX nsP sP, Instr.X ov] = 4 := rfl
  have hx3 : ECDSAAdd.Challenge.gateSlots [Instr.X ov] = 1 := rfl
  have hx4 : ECDSAAdd.Challenge.gateSlots [Instr.CX nsP sP, Instr.CX par sP, Instr.CX sign par, Instr.CX minusF par] = 4 := rfl
  have hx5 : ECDSAAdd.Challenge.gateSlots [Instr.CX minusF par, Instr.CX sign par, Instr.CX par sP, Instr.CX nsP sP] = 4 := rfl
  have hx6 : ECDSAAdd.Challenge.gateSlots [Instr.X ov, Instr.CX par sP, Instr.CX nsP sP, Instr.X sign] = 4 := rfl
  have hx7 : ECDSAAdd.Challenge.gateSlots [Instr.X sign, Instr.CX ov par, Instr.CX sign par] = 3 := rfl
  rw [hx1, hx2, hx3, hx4, hx5, hx6, hx7]
  omega

theorem pmAddHalve_physical (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 86) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 88)
    (sign : Wire) (src tgt carry : List Wire) (ov par nsP sP minusF plus2F : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86)
    (hnd : (sign :: ov :: par :: nsP :: sP :: minusF :: plus2F :: (src ++ tgt ++ carry)).Nodup) :
    GatePhysical (pmAddHalve ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have h0_mem : tgt.headD 0 ∈ tgt := by
    cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
  have h0_ne_par : tgt.headD 0 ≠ par := fun e => by
    have h1 := List.count_pos_iff.mpr h0_mem; rw [e] at h1; have h2 := hcnt par
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsign_not_tgt : sign ∉ tgt := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt sign
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd_add : (par :: nsP :: sP :: minusF :: ov :: (src ++ tgt ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_fold : (par :: plus2F :: minusF :: nsP :: (tgt.take fw ++ carry.take (fw - 2))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.take_sublist fw tgt).count_le u
    have hc1 := (List.take_sublist (fw - 2) carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_cmp : (ov :: nsP :: (tgt.drop (256 - fk) ++ src.drop (256 - fk) ++ carry.take fk)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.drop_sublist (256 - fk) tgt).count_le u
    have hs1 := (List.drop_sublist (256 - fk) src).count_le u
    have hc1 := (List.take_sublist fk carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_rot : (tgt ++ [par]).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hd_sp : sign ≠ par := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sn : sign ≠ nsP := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_pn : par ≠ nsP := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ps : par ≠ sP := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ns : nsP ≠ sP := by intro e; subst e; have := hcnt nsP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_on : ov ≠ nsP := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_om : ov ≠ minusF := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_nm : nsP ≠ minusF := by intro e; subst e; have := hcnt nsP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_os : ov ≠ sP := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_op2 : ov ≠ plus2F := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sp2 : sP ≠ plus2F := by intro e; subst e; have := hcnt sP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_mp : minusF ≠ par := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_op : ov ≠ par := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  simp only [pmAddHalve, gatePhysical_append, and_assoc]
  refine ⟨
    ctrlNotReg_physical sign tgt hsign_not_tgt,
    wChunkedAdd3_physical src tgt carry par nsP sP minusF ov ck hnd_add,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact h0_ne_par; trivial,
    andCompute_physical sign par nsP (by simp [hd_sp, hd_sn, hd_pn]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; trivial; exact hd_ps; exact hd_ns; trivial,
    andCompute_physical ov nsP minusF (by simp [hd_on, hd_om, hd_nm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial,
    andCompute_physical ov sP plus2F (by simp [hd_os, hd_op2, hd_sp2]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; exact hd_ns; exact hd_ps; exact hd_sp; exact hd_mp,
    pmFoldSelected_physical (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP hnd_fold,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; exact hd_mp; exact hd_sp; exact hd_ps; exact hd_ns,
    andUncompute_physical ov sP plus2F (by simp [hd_os, hd_op2, hd_sp2]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial,
    andUncompute_physical ov nsP minusF (by simp [hd_on, hd_om, hd_nm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; trivial; exact hd_ps; exact hd_ns; trivial,
    andUncompute_physical sign par nsP (by simp [hd_sp, hd_sn, hd_pn]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl; trivial; exact hd_op; exact hd_sp,
    YBlinding.compareLt_physical none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov hnd_cmp (by simp),
    ctrlNotReg_physical sign tgt hsign_not_tgt,
    (rotate_physical (tgt ++ [par]) hnd_rot).1⟩

theorem pmAddHalve_wires (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 86) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 88)
    (sign : Wire) (src tgt carry : List Wire) (ov par nsP sP minusF plus2F : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86) :
    ECDSAAdd.wires (pmAddHalve ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) ⊆
      (sign :: ov :: par :: nsP :: sP :: minusF :: plus2F :: (src ++ tgt ++ carry)).toFinset := by
  have h0_mem : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
  have hnot := ctrlNotReg_wires sign tgt
  have hadd := wChunkedAdd3_wires src tgt carry par nsP sP minusF ov ck hs ht hc hck
  have hfold := pmFoldSelected_wires (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
  have hcmp := (ECDSAAdd.Arithmetic.compareLt_wires none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov
    (by simp [ht, hs]) (by simp [hs, hc]; omega)).1
  have hrot := (rotate_wires (tgt ++ [par])).1
  intro u hu
  simp only [pmAddHalve, ECDSAAdd.wires_append, Finset.mem_union, or_assoc] at hu
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have := hnot h; simp at this ⊢; tauto
  · have := hadd h; simp at this ⊢; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, h0_mem, true_or, or_true]
  · have := andCompute_wires sign par nsP h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := andCompute_wires ov nsP minusF h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := andCompute_wires ov sP plus2F h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := hfold h
    have ht1 : u ∈ tgt.take fw → u ∈ tgt := List.mem_of_mem_take
    have hc1 : u ∈ carry.take (fw - 2) → u ∈ carry := List.mem_of_mem_take
    simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := andUncompute_wires ov sP plus2F h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := andUncompute_wires ov nsP minusF h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := andUncompute_wires sign par nsP h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · rw [hcmp] at h
    have ht1 : u ∈ tgt.drop (256 - fk) → u ∈ tgt := List.mem_of_mem_drop
    have hs1 : u ∈ src.drop (256 - fk) → u ∈ src := List.mem_of_mem_drop
    have hc1 : u ∈ carry.take fk → u ∈ carry := List.mem_of_mem_take
    simp at h ⊢; tauto
  · have := hnot h; simp at this ⊢; tauto
  · have := hrot h; simp at this ⊢; tauto

/-- Goodness predicate for `pmAddHalve` on `(T, S) ∈ [0, p)^2` with sign bit `sign`:
    1. `GoodChunkedAdd3 ck T1` (where `T1 = if sign then 2^256 - 1 - T else T`),
    2. Fold window safety on `sum_lo = (T1 + S) % 2^256` (no wrap mod `2^fw` and no wrap mod `2^256`),
    3. `compareLt` top-`fk` safety on `T1` (`cNat ≤ T1` and `T1 + 2^(256 - fk) + 2*cNat < 2^256`).
    Crucially, conditions (1) & (3) depend ONLY on `T`, and condition (2) depends ONLY on `(T + (-1)^sign * S) mod p`! -/
def GoodPMAddHalve (ck fk fw : Nat) (sign : Bool) (T S : Nat) : Prop :=
  let T1 := if sign then 2 ^ 256 - 1 - T else T
  let sumLo := (T1 + S) % 2 ^ 256
  GoodChunkedAdd3 ck T1 ∧
  cNat ≤ sumLo % 2 ^ fw ∧ sumLo % 2 ^ fw + 2 * cNat < 2 ^ fw ∧
  cNat ≤ sumLo ∧ sumLo + 2 * cNat < 2 ^ 256 ∧
  cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256

/-- Parametric integer arithmetic theorem for all 8 `(sign, ov, par)` cases of `pmAddHalve`
    (abstracted over `(pMod, cMod, M)` to avoid kernel reduction of `2^256`!). -/
private theorem pmAddHalve_mod_exact_gen (pMod cMod M : Nat)
    (hM : pMod + cMod = 2 * M) (hc_odd : cMod % 2 = 1) (hc_pos : 0 < cMod) (hM_lo : 2 * cMod < M)
    (sign : Bool) (T S : Nat) (hT : T < pMod) (hS : S < pMod)
    (hsum_lo : cMod ≤ ((if sign then 2 * M - 1 - T else T) + S) % (2 * M))
    (hsum_hi : ((if sign then 2 * M - 1 - T else T) + S) % (2 * M) + 2 * cMod < 2 * M) :
    let T1 := if sign then 2 * M - 1 - T else T
    let sumLo := (T1 + S) % (2 * M)
    let ov := decide (2 * M ≤ T1 + S)
    let par := decide (sumLo % 2 = 1)
    let nsP := (!sign) && par
    let sP := par ^^ nsP
    let minusF := (!ov) && nsP
    let plus2F := ov && sP
    let plusF := par ^^ sign ^^ minusF
    let xFold := if plusF then sumLo + cMod else if plus2F then sumLo + 2 * cMod else if minusF then sumLo - cMod else sumLo
    let topBit := par ^^ ov ^^ sign
    let xUn := if sign then 2 * M - 1 - xFold else xFold
    (plusF.toNat + plus2F.toNat + minusF.toNat ≤ 1) ∧
    (xFold < 2 * M) ∧
    (xUn % 2 = 0) ∧
    (xUn / 2 + M * topBit.toNat =
      halveMod pMod (skywalkSignedNat pMod (!sign) T S)) := by
  have hp_odd : pMod % 2 = 1 := by omega
  have h2M_pos : 0 < 2 * M := by omega
  dsimp only
  set T1 := if sign then 2 * M - 1 - T else T
  set sumLo := (T1 + S) % (2 * M)
  set ov := decide (2 * M ≤ T1 + S)
  set par := decide (sumLo % 2 = 1)
  have hT1_lt : T1 < 2 * M := by dsimp only [T1]; split_ifs <;> omega
  have hS_lt : S < 2 * M := by omega
  have hsum_eq : T1 + S = sumLo + 2 * M * ov.toNat := by
    cases hov : ov
    · simp only [ov, decide_eq_false_iff_not, not_le] at hov
      simp [sumLo, Nat.mod_eq_of_lt hov]
    · simp only [ov, decide_eq_true_eq] at hov
      have hsub : (T1 + S) % (2 * M) = T1 + S - 2 * M := by
        rw [Nat.mod_eq_sub_mod hov, Nat.mod_eq_of_lt (by omega)]
      simp only [sumLo, hsub, Bool.toNat_true, Nat.mul_one]; omega
  have hhalve (x : Nat) (hx : x < pMod) (y : Nat) (hy : y < pMod)
      (h2y : 2 * y = x ∨ 2 * y = x + pMod) : y = halveMod pMod x := by
    unfold halveMod
    rcases h2y with h | h
    · have hev : x % 2 = 0 := by omega
      simp [hev]; omega
    · have hodd : x % 2 ≠ 0 := by omega
      simp [hodd]; omega
  cases hsi : sign <;> cases hov : ov <;> cases hpa : par
  · simp only [hsi, hov, hpa, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero] at hsum_eq ⊢
    have hT1_def : T1 = T := by simp [T1, hsi]
    have hmod_par : sumLo % 2 = 0 := by simp [par] at hpa; omega
    have hts : T + S = sumLo := by omega
    refine ⟨by omega, Nat.mod_lt _ h2M_pos, hmod_par, ?_⟩
    by_cases hlt : T + S < pMod
    · have hsn : skywalkSignedNat pMod true T S = T + S := by simp [skywalkSignedNat, Nat.mod_eq_of_lt hlt]
      rw [hsn]; exact hhalve _ hlt _ (by omega) (Or.inl (by omega))
    · omega
  · simp only [hsi, hov, hpa, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hsum_eq ⊢
    have hT1_def : T1 = T := by simp [T1, hsi]
    have hmod_par : sumLo % 2 = 1 := by simp [par] at hpa; exact hpa
    have hts : T + S = sumLo := by omega
    have hlt : T + S < pMod := by omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hsn : skywalkSignedNat pMod true T S = T + S := by simp [skywalkSignedNat, Nat.mod_eq_of_lt hlt]
    rw [hsn]; exact hhalve _ hlt _ (by omega) (Or.inr (by omega))
  · simp only [hsi, hov, hpa, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hsum_eq ⊢
    have hT1_def : T1 = T := by simp [T1, hsi]
    have hmod_par : sumLo % 2 = 0 := by simp [par] at hpa; omega
    have hts : T + S = sumLo + 2 * M := by omega
    have hsn : skywalkSignedNat pMod true T S = sumLo + cMod := by
      simp only [skywalkSignedNat, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega), show T + S - pMod = sumLo + cMod by omega, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, Nat.mod_lt _ h2M_pos, hmod_par, ?_⟩
    rw [hsn]; exact hhalve _ (by omega) _ (by omega) (Or.inr (by omega))
  · simp only [hsi, hov, hpa, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hsum_eq ⊢
    have hT1_def : T1 = T := by simp [T1, hsi]
    have hmod_par : sumLo % 2 = 1 := by simp [par] at hpa; exact hpa
    have hts : T + S = sumLo + 2 * M := by omega
    have hsn : skywalkSignedNat pMod true T S = sumLo + cMod := by
      simp only [skywalkSignedNat, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega), show T + S - pMod = sumLo + cMod by omega, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hsn]; exact hhalve _ (by omega) _ (by omega) (Or.inl (by omega))
  · simp only [hsi, hov, hpa, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hsum_eq ⊢
    have hT1_def : T1 = 2 * M - 1 - T := by simp [T1, hsi]
    have hmod_par : sumLo % 2 = 0 := by simp [par] at hpa; omega
    have hts : S ≤ T ∧ sumLo = 2 * M - 1 - (T - S) := by omega
    have hsn : skywalkSignedNat pMod false T S = T - S := by
      simp only [skywalkSignedNat, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega), show T + pMod - S - pMod = T - S by omega, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hsn]; exact hhalve _ (by omega) _ (by omega) (Or.inr (by omega))
  · simp only [hsi, hov, hpa, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hsum_eq ⊢
    have hT1_def : T1 = 2 * M - 1 - T := by simp [T1, hsi]
    have hmod_par : sumLo % 2 = 1 := by simp [par] at hpa; exact hpa
    have hts : S ≤ T ∧ sumLo = 2 * M - 1 - (T - S) := by omega
    have hsn : skywalkSignedNat pMod false T S = T - S := by
      simp only [skywalkSignedNat, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega), show T + pMod - S - pMod = T - S by omega, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, Nat.mod_lt _ h2M_pos, by omega, ?_⟩
    rw [hsn]; exact hhalve _ (by omega) _ (by omega) (Or.inl (by omega))
  · simp only [hsi, hov, hpa, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hsum_eq ⊢
    have hT1_def : T1 = 2 * M - 1 - T := by simp [T1, hsi]
    have hmod_par : sumLo % 2 = 0 := by simp [par] at hpa; omega
    have hts : T < S ∧ sumLo = S - T - 1 := by omega
    have hsn : skywalkSignedNat pMod false T S = pMod - (S - T) := by
      simp only [skywalkSignedNat, Bool.false_eq_true, ↓reduceIte]
      rw [show T + pMod - S = pMod - (S - T) by omega, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hsn]; exact hhalve _ (by omega) _ (by omega) (Or.inl (by omega))
  · simp only [hsi, hov, hpa, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hsum_eq ⊢
    have hT1_def : T1 = 2 * M - 1 - T := by simp [T1, hsi]
    have hmod_par : sumLo % 2 = 1 := by simp [par] at hpa; exact hpa
    have hts : T < S ∧ sumLo = S - T - 1 := by omega
    have hsn : skywalkSignedNat pMod false T S = pMod - (S - T) := by
      simp only [skywalkSignedNat, Bool.false_eq_true, ↓reduceIte]
      rw [show T + pMod - S = pMod - (S - T) by omega, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hsn]; exact hhalve _ (by omega) _ (by omega) (Or.inr (by omega))

/-- Exact integer arithmetic theorem for all 8 `(sign, ov, par)` cases of `pmAddHalve`! -/
theorem pmAddHalve_mod_exact (sign : Bool) (T S : Nat) (hT : T < ECDSAAdd.p) (hS : S < ECDSAAdd.p)
    (hsum_lo : cNat ≤ ((if sign then 2 ^ 256 - 1 - T else T) + S) % 2 ^ 256)
    (hsum_hi : ((if sign then 2 ^ 256 - 1 - T else T) + S) % 2 ^ 256 + 2 * cNat < 2 ^ 256) :
    let T1 := if sign then 2 ^ 256 - 1 - T else T
    let sumLo := (T1 + S) % 2 ^ 256
    let ov := decide (2 ^ 256 ≤ T1 + S)
    let par := decide (sumLo % 2 = 1)
    let nsP := (!sign) && par
    let sP := par ^^ nsP
    let minusF := (!ov) && nsP
    let plus2F := ov && sP
    let plusF := par ^^ sign ^^ minusF
    let xFold := if plusF then sumLo + cNat else if plus2F then sumLo + 2 * cNat else if minusF then sumLo - cNat else sumLo
    let topBit := par ^^ ov ^^ sign
    let xUn := if sign then 2 ^ 256 - 1 - xFold else xFold
    (plusF.toNat + plus2F.toNat + minusF.toNat ≤ 1) ∧
    (xFold < 2 ^ 256) ∧
    (xUn % 2 = 0) ∧
    (xUn / 2 + 2 ^ 255 * topBit.toNat =
      halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p (!sign) T S)) := by
  have h256 : 2 * 2 ^ 255 = 2 ^ 256 := by rw [← pow_succ']
  have hM_lo : 2 * cNat < 2 ^ 255 := by
    have h35 : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
    exact h35.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  simpa only [h256] using pmAddHalve_mod_exact_gen ECDSAAdd.p cNat (2 ^ 255)
    (h256.symm ▸ p_add_cNat) (by unfold cNat; decide) (by unfold cNat; decide) hM_lo
    sign T S hT hS (h256.symm ▸ hsum_lo) (h256.symm ▸ hsum_hi)

/-- Exact `ov` recovery via top-`fk` compare AFTER `pmFoldSelected` shifts `sumLo` by `Δ ∈ [-cNat, +2*cNat]`! -/
theorem pmAddHalve_cmp_exact {fk : Nat} (hfk : fk ≤ 256) (T1 S xFold : Nat)
    (hT1_lt : T1 < 2 ^ 256) (hS_lt : S < 2 ^ 256)
    (hT1_lo : cNat ≤ T1) (hT1_hi : T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256)
    (hdiff_lo : (T1 + S) % 2 ^ 256 ≤ xFold + cNat)
    (hdiff_hi : xFold ≤ (T1 + S) % 2 ^ 256 + 2 * cNat) :
    decide (xFold / 2 ^ (256 - fk) < S / 2 ^ (256 - fk)) = decide (2 ^ 256 ≤ T1 + S) := by
  have hsh_pos : 0 < 2 ^ (256 - fk) := Nat.two_pow_pos _
  by_cases hov : 2 ^ 256 ≤ T1 + S
  · rw [decide_eq_true hov]
    have hmod : (T1 + S) % 2 ^ 256 = T1 + S - 2 ^ 256 := by
      rw [Nat.mod_eq_sub_mod hov, Nat.mod_eq_of_lt (by omega)]
    have hgap : xFold + 2 ^ (256 - fk) ≤ S := by omega
    have hlt : xFold / 2 ^ (256 - fk) < S / 2 ^ (256 - fk) := by
      have h1 := Nat.div_le_div_right (c := 2 ^ (256 - fk)) hgap
      rw [Nat.add_div_right _ hsh_pos] at h1; omega
    exact decide_eq_true hlt
  · rw [decide_eq_false hov]
    have hmod : (T1 + S) % 2 ^ 256 = T1 + S := Nat.mod_eq_of_lt (by omega)
    have hge : S ≤ xFold := by omega
    have hdiv : S / 2 ^ (256 - fk) ≤ xFold / 2 ^ (256 - fk) := Nat.div_le_div_right hge
    exact decide_eq_false (by omega)

attribute [local irreducible] ECDSAAdd.run

/-- Exact functional specification of `pmAddHalve` under `GoodPMAddHalve`! -/
theorem pmAddHalve_correct (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 86) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 88)
    (sign : Wire) (src tgt carry : List Wire) (ov par nsP sP minusF plus2F : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86)
    (hnd : (sign :: ov :: par :: nsP :: sP :: minusF :: plus2F :: (src ++ tgt ++ carry)).Nodup)
    (s : State) (m : List Bool)
    (hS_lt : ECDSAAdd.regValue src s.basis < ECDSAAdd.p)
    (hT_lt : ECDSAAdd.regValue tgt s.basis < ECDSAAdd.p)
    (hov0 : s.basis ov = false) (hpar0 : s.basis par = false) (hns0 : s.basis nsP = false)
    (hsp0 : s.basis sP = false) (hmf0 : s.basis minusF = false) (hp20 : s.basis plus2F = false)
    (hcar0 : ∀ w ∈ carry, s.basis w = false)
    (hgood : GoodPMAddHalve ck fk fw (s.basis sign) (ECDSAAdd.regValue tgt s.basis) (ECDSAAdd.regValue src s.basis)) :
    let res := run (pmAddHalve ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ tgt → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue tgt res.basis =
      halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p (!s.basis sign) (ECDSAAdd.regValue tgt s.basis) (ECDSAAdd.regValue src s.basis)) := by
  have hcnt := List.nodup_iff_count.mp hnd
  set T := ECDSAAdd.regValue tgt s.basis
  set S := ECDSAAdd.regValue src s.basis
  set sg := s.basis sign
  set T1 := if sg then 2 ^ 256 - 1 - T else T
  set sumLo := (T1 + S) % 2 ^ 256
  set ovB := decide (2 ^ 256 ≤ T1 + S)
  set parB := decide (sumLo % 2 = 1)
  set nsPB := (!sg) && parB
  set sPB := parB ^^ nsPB
  set mFB := (!ovB) && nsPB
  set p2FB := ovB && sPB
  set pFB := parB ^^ sg ^^ mFB
  set topB := parB ^^ ovB ^^ sg
  have hnot_tgt (u : Wire) (hu : u ∈ [sign, ov, par, nsP, sP, minusF, plus2F] ∨ u ∈ src ∨ u ∈ carry) : u ∉ tgt := fun hmt => by
    have h1 := List.count_pos_iff.mpr hmt; have h2 := hcnt u
    rcases hu with hu | hu | hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
  have hdisj7 (u v : Wire) (hu : u ∈ [sign, ov, par, nsP, sP, minusF, plus2F])
      (hv : v ∈ [sign, ov, par, nsP, sP, minusF, plus2F]) :
      u = v ∨ u ≠ v := eq_or_ne u v
  have hd_sp : sign ≠ par := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sn : sign ≠ nsP := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ss : sign ≠ sP := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sm : sign ≠ minusF := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sp2 : sign ≠ plus2F := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_so : sign ≠ ov := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_op : ov ≠ par := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_on : ov ≠ nsP := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_os : ov ≠ sP := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_om : ov ≠ minusF := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_op2 : ov ≠ plus2F := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_pn : par ≠ nsP := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ps : par ≠ sP := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_pm : par ≠ minusF := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_pp2 : par ≠ plus2F := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ns : nsP ≠ sP := by intro e; subst e; have := hcnt nsP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_nm : nsP ≠ minusF := by intro e; subst e; have := hcnt nsP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_np2 : nsP ≠ plus2F := by intro e; subst e; have := hcnt nsP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sm2 : sP ≠ minusF := by intro e; subst e; have := hcnt sP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sp2' : sP ≠ plus2F := by intro e; subst e; have := hcnt sP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_mp2 : minusF ≠ plus2F := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  -- Split `pmAddHalve` into 6 clean phases:
  -- P1 = ctrlNotReg sign tgt
  -- P2 = wChunkedAdd3 src tgt carry par nsP sP minusF ov ck
  -- P3 = selector setup (ending with plusF hosted on par)
  -- P4 = pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
  -- P5 = selector uncompute + par ← topBit
  -- P6 = compareLt (erase ov)
  -- P7 = ctrlNotReg sign tgt
  -- P8 = rotateRight (tgt ++ [par])
  let P1 := ctrlNotReg sign tgt
  let P2 := wChunkedAdd3 src tgt carry par nsP sP minusF ov ck
  let P3 := [Instr.CX (tgt.headD 0) par, Instr.X sign] ++ andCompute sign par nsP ++
    [Instr.X sign, Instr.CX par sP, Instr.CX nsP sP, Instr.X ov] ++ andCompute ov nsP minusF ++
    [Instr.X ov] ++ andCompute ov sP plus2F ++
    [Instr.CX nsP sP, Instr.CX par sP, Instr.CX sign par, Instr.CX minusF par]
  let P4 := pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
  let P5 := [Instr.CX minusF par, Instr.CX sign par, Instr.CX par sP, Instr.CX nsP sP] ++
    andUncompute ov sP plus2F ++ [Instr.X ov] ++ andUncompute ov nsP minusF ++
    [Instr.X ov, Instr.CX par sP, Instr.CX nsP sP, Instr.X sign] ++ andUncompute sign par nsP ++
    [Instr.X sign, Instr.CX ov par, Instr.CX sign par]
  let P6 := compareLt none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov
  let P7 := ctrlNotReg sign tgt
  let P8 := rotateRight (tgt ++ [par])
  have hpm_eq : pmAddHalve ck fk fw sign src tgt carry ov par nsP sP minusF plus2F =
      ((((((P1 ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) ++ P7) ++ P8 := by
    simp only [pmAddHalve, P1, P2, P3, P4, P5, P6, P7, P8, List.append_assoc]
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, run (p ++ q) r st = run q r2 (run p r1 st) := ⟨_, _, run_append p q r st⟩
  dsimp only
  rw [hpm_eq]
  obtain ⟨m17, m8, hr⟩ := hsplit _ _ m s; rw [hr]; clear hr
  obtain ⟨m16, m7, hr⟩ := hsplit _ _ m17 s; rw [hr]; clear hr
  obtain ⟨m15, m6, hr⟩ := hsplit _ _ m16 s; rw [hr]; clear hr
  obtain ⟨m14, m5, hr⟩ := hsplit _ _ m15 s; rw [hr]; clear hr
  obtain ⟨m13, m4, hr⟩ := hsplit _ _ m14 s; rw [hr]; clear hr
  obtain ⟨m12, m3, hr⟩ := hsplit _ _ m13 s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := hsplit _ _ m12 s; rw [hr]; clear hr
  obtain ⟨s1, hs1⟩ : ∃ st, run P1 m1 s = st := ⟨_, rfl⟩; rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ st, run P2 m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
  obtain ⟨s3, hs3⟩ : ∃ st, run P3 m3 s2 = st := ⟨_, rfl⟩; rw [hs3]
  obtain ⟨s4, hs4⟩ : ∃ st, run P4 m4 s3 = st := ⟨_, rfl⟩; rw [hs4]
  obtain ⟨s5, hs5⟩ : ∃ st, run P5 m5 s4 = st := ⟨_, rfl⟩; rw [hs5]
  obtain ⟨s6, hs6⟩ : ∃ st, run P6 m6 s5 = st := ⟨_, rfl⟩; rw [hs6]
  obtain ⟨s7, hs7⟩ : ∃ st, run P7 m7 s6 = st := ⟨_, rfl⟩; rw [hs7]
  obtain ⟨s8, hs8⟩ : ∃ st, run P8 m8 s7 = st := ⟨_, rfl⟩; rw [hs8]
  -- Phase 1: `P1 = ctrlNotReg sign tgt`
  have hnd_not : (sign :: tgt).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  obtain ⟨hp1, hfr1, hrv1⟩ := ctrlNotReg_correct sign tgt hnd_not s m1
  rw [hs1] at hp1 hfr1 hrv1
  rw [ht] at hrv1
  have hs1_tgt : ECDSAAdd.regValue tgt s1.basis = T1 := hrv1
  have hs1_src : ECDSAAdd.regValue src s1.basis = S :=
    ECDSAAdd.Arithmetic.regValue_congr src _ _ (fun q hq => hfr1 q (hnot_tgt q (Or.inr (Or.inl hq))))
  -- Phase 2: `P2 = wChunkedAdd3`
  have hnd_add : (par :: nsP :: sP :: minusF :: ov :: (src ++ tgt ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  obtain ⟨hp2, hfr2, hrv2_snoc⟩ := wChunkedAdd3_correct src tgt carry par nsP sP minusF ov ck hs ht hc hck hnd_add s1 m2
    ((hfr1 par (hnot_tgt par (by simp))).trans hpar0)
    ((hfr1 nsP (hnot_tgt nsP (by simp))).trans hns0)
    ((hfr1 sP (hnot_tgt sP (by simp))).trans hsp0)
    ((hfr1 minusF (hnot_tgt minusF (by simp))).trans hmf0)
    ((hfr1 ov (hnot_tgt ov (by simp))).trans hov0)
    (fun w hw => (hfr1 w (hnot_tgt w (Or.inr (Or.inr hw)))).trans (hcar0 w hw))
    (hs1_tgt.symm ▸ hgood.1)
  rw [hs2] at hp2 hfr2 hrv2_snoc
  rw [hs1_src, hs1_tgt, Nat.add_comm S T1] at hrv2_snoc
  have hT1_lt_256 : T1 < 2 ^ 256 := by dsimp only [T1]; split_ifs <;> (have := hT_lt.trans p_lt_two256; omega)
  have hS_lt_256 : S < 2 ^ 256 := hS_lt.trans p_lt_two256
  obtain ⟨hrv2, hov2⟩ := regValue_snoc_split tgt ov s2.basis ht (T1 + S) (by omega) hrv2_snoc
  have hs2_out (q : Wire) (hqt : q ∉ tgt) (hqo : q ≠ ov) : s2.basis q = s.basis q :=
    (hfr2 q (by simp [hqt, hqo])).trans (hfr1 q hqt)
  have hs2_b0 : s2.basis (tgt.headD 0) = parB := by
    rw [regValue_headD_parity tgt s2.basis (by omega), hrv2]
  -- Phase 3: `P3` selector setup via standalone `pmAddHalve_selSetup_spec`
  have hnd8 : [tgt.headD 0, sign, ov, par, nsP, sP, minusF, plus2F].Nodup := by
    have h0m : tgt.headD 0 ∈ tgt := headD_mem_of_pos tgt (by omega)
    have h0_ne (u : Wire) (hu : u ∈ [sign, ov, par, nsP, sP, minusF, plus2F]) : tgt.headD 0 ≠ u := fun e =>
      hnot_tgt u (Or.inl hu) (e ▸ h0m)
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, true_and, and_true, ← ne_eq,
      h0_ne sign (by simp), h0_ne ov (by simp), h0_ne par (by simp), h0_ne nsP (by simp),
      h0_ne sP (by simp), h0_ne minusF (by simp), h0_ne plus2F (by simp),
      hd_so, hd_sp, hd_sn, hd_ss, hd_sm, hd_sp2,
      hd_op, hd_on, hd_os, hd_om, hd_op2, hd_pn, hd_ps, hd_pm, hd_pp2,
      hd_ns, hd_nm, hd_np2, hd_sm2, hd_sp2', hd_mp2]
  have hs3_eval : s3.phase = s2.phase ∧
      (∀ q, q ≠ par → q ≠ nsP → q ≠ sP → q ≠ minusF → q ≠ plus2F → s3.basis q = s2.basis q) ∧
      s3.basis par = pFB ∧ s3.basis nsP = nsPB ∧ s3.basis sP = false ∧
      s3.basis minusF = mFB ∧ s3.basis plus2F = p2FB := by
    have h := pmAddHalve_selSetup_spec (tgt.headD 0) sign ov par nsP sP minusF plus2F hnd8 s2 m3 sg ovB parB
      hs2_b0 (hs2_out sign (hnot_tgt sign (by simp)) hd_so) hov2
      ((hs2_out par (hnot_tgt par (by simp)) hd_op.symm).trans hpar0)
      ((hs2_out nsP (hnot_tgt nsP (by simp)) hd_on.symm).trans hns0)
      ((hs2_out sP (hnot_tgt sP (by simp)) hd_os.symm).trans hsp0)
      ((hs2_out minusF (hnot_tgt minusF (by simp)) hd_om.symm).trans hmf0)
      ((hs2_out plus2F (hnot_tgt plus2F (by simp)) hd_op2.symm).trans hp20)
    dsimp only at h; rw [show run _ m3 s2 = s3 from hs3] at h; exact h
  -- Phase 4: `P4 = pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP`
  have hnd_fold : (par :: plus2F :: minusF :: nsP :: (tgt.take fw ++ carry.take (fw - 2))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.take_sublist fw tgt).count_le u
    have hc1 := (List.take_sublist (fw - 2) carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have harith := pmAddHalve_mod_exact sg T S hT_lt hS_lt hgood.2.2.2.1 hgood.2.2.2.2.1
  have hs3_b0 : s3.basis ((tgt.take fw).headD 0) = parB := by
    have hhead : (tgt.take fw).headD 0 = tgt.headD 0 := by cases tgt with | nil => simp at ht | cons b _ => cases fw with | zero => omega | succ _ => rfl
    rw [hhead]
    have h0m : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
    have hne5 : tgt.headD 0 ≠ par ∧ tgt.headD 0 ≠ nsP ∧ tgt.headD 0 ≠ sP ∧ tgt.headD 0 ≠ minusF ∧ tgt.headD 0 ≠ plus2F :=
      ⟨fun e => hnot_tgt par (by simp) (e ▸ h0m), fun e => hnot_tgt nsP (by simp) (e ▸ h0m),
       fun e => hnot_tgt sP (by simp) (e ▸ h0m), fun e => hnot_tgt minusF (by simp) (e ▸ h0m),
       fun e => hnot_tgt plus2F (by simp) (e ▸ h0m)⟩
    exact (hs3_eval.2.1 _ hne5.1 hne5.2.1 hne5.2.2.1 hne5.2.2.2.1 hne5.2.2.2.2).trans hs2_b0
  have hs3_car : ∀ w ∈ carry.take (fw - 2), s3.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne (u : Wire) (hu : u ∈ [ov, par, nsP, sP, minusF, plus2F]) : w ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs3_eval.2.1 w (hne par (by simp)) (hne nsP (by simp)) (hne sP (by simp)) (hne minusF (by simp)) (hne plus2F (by simp))).trans
      ((hs2_out w (hnot_tgt w (Or.inr (Or.inr hwc))) (hne ov (by simp))).trans (hcar0 w hwc))
  have hs3_fc : s3.basis nsP = (s3.basis ((tgt.take fw).headD 0) && (s3.basis par ^^ s3.basis minusF)) := by
    rw [hs3_eval.2.2.2.1, hs3_b0, hs3_eval.2.2.1, hs3_eval.2.2.2.2.2.1]
    dsimp only [nsPB, pFB, mFB]
    cases sg <;> cases ovB <;> cases parB <;> rfl
  obtain ⟨hp4, hfr4, hrv4⟩ := pmFoldSelected_correct (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
    (by simp [ht]; omega) (by simp [ht, hc]; omega) hnd_fold s3 m4
    (by rw [hs3_eval.2.2.1, hs3_eval.2.2.2.2.2.2, hs3_eval.2.2.2.2.2.1]; exact harith.1)
    hs3_car hs3_fc
  rw [hs4] at hp4 hfr4 hrv4
  -- Compute exact `regValue tgt s4.basis = xFold`!
  set xFold := if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo
  have hs3_tgt : ECDSAAdd.regValue tgt s3.basis = sumLo := by
    dsimp only [sumLo]; rw [← hrv2]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hs3_eval.2.1 q (fun e => hnot_tgt par (by simp) (e ▸ hq)) (fun e => hnot_tgt nsP (by simp) (e ▸ hq))
      (fun e => hnot_tgt sP (by simp) (e ▸ hq)) (fun e => hnot_tgt minusF (by simp) (e ▸ hq))
      (fun e => hnot_tgt plus2F (by simp) (e ▸ hq))
  have hnd_tgt : tgt.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs4_tgt : ECDSAAdd.regValue tgt s4.basis = xFold := by
    have hsp4 := regValue_take_drop tgt fw s4.basis (by omega)
    have hsp3 := regValue_take_drop tgt fw s3.basis (by omega)
    have hhi_same : ECDSAAdd.regValue (tgt.drop fw) s4.basis = ECDSAAdd.regValue (tgt.drop fw) s3.basis := by
      apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      apply hfr4 q; intro hmt
      have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hmt
      have h3 := List.nodup_iff_count.mp hnd_tgt q
      have h4 : tgt.count q = (tgt.take fw).count q + (tgt.drop fw).count q := by
        conv_lhs => rw [← List.take_append_drop fw tgt]
        rw [List.count_append]
      omega
    have hlo_val : ECDSAAdd.regValue (tgt.take fw) s4.basis =
        (sumLo % 2 ^ fw + foldDelta fw pFB p2FB mFB) % 2 ^ fw := by
      rw [hrv4, hsp3.1, hs3_tgt, hs3_eval.2.2.1, hs3_eval.2.2.2.2.2.2, hs3_eval.2.2.2.2.2.1,
        List.length_take, ht, Nat.min_eq_left (by omega)]
    have hhi_val : ECDSAAdd.regValue (tgt.drop fw) s4.basis = sumLo / 2 ^ fw := by
      rw [hhi_same, hsp3.2, hs3_tgt]
    have hrec_full : ECDSAAdd.regValue tgt s4.basis =
        ECDSAAdd.regValue (tgt.take fw) s4.basis + 2 ^ fw * ECDSAAdd.regValue (tgt.drop fw) s4.basis := by
      conv_lhs => rw [← List.take_append_drop fw tgt]
      rw [regValue_append, List.length_take, ht, Nat.min_eq_left (by omega)]
    rw [hrec_full, hlo_val, hhi_val]
    have hc_lt_fw : 2 * cNat < 2 ^ fw := by
      have h35 : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
      exact h35.trans_le (Nat.pow_le_pow_right (by decide) hfw_lo)
    exact foldDelta_recombine sumLo fw pFB p2FB mFB hgood.2.1 hgood.2.2.1 hc_lt_fw
  -- Phase 5: `P5` uncomputes `plus2F, minusF, nsP` and sets `par ← topB` via standalone `pmAddHalve_selUncomp_spec`!
  have hs4_not_tgt (u : Wire) (hu : u ∈ [sign, ov, par, nsP, sP, minusF, plus2F]) : s4.basis u = s3.basis u :=
    hfr4 u (fun hm => hnot_tgt u (Or.inl hu) (List.mem_of_mem_take hm))
  have hs5_eval : s5.phase = s4.phase ∧
      (∀ q, q ≠ par → q ≠ nsP → q ≠ sP → q ≠ minusF → q ≠ plus2F → s5.basis q = s4.basis q) ∧
      s5.basis par = topB ∧ s5.basis nsP = false ∧ s5.basis sP = false ∧
      s5.basis minusF = false ∧ s5.basis plus2F = false := by
    have h := pmAddHalve_selUncomp_spec sign ov par nsP sP minusF plus2F (List.nodup_cons.mp hnd8).2 s4 m5 sg ovB parB
      ((hs4_not_tgt sign (by simp)).trans ((hs3_eval.2.1 sign hd_sp hd_sn hd_ss hd_sm hd_sp2).trans (hs2_out sign (hnot_tgt sign (by simp)) hd_so)))
      ((hs4_not_tgt ov (by simp)).trans ((hs3_eval.2.1 ov hd_op hd_on hd_os hd_om hd_op2).trans hov2))
      ((hs4_not_tgt par (by simp)).trans hs3_eval.2.2.1)
      ((hs4_not_tgt nsP (by simp)).trans hs3_eval.2.2.2.1)
      ((hs4_not_tgt sP (by simp)).trans hs3_eval.2.2.2.2.1)
      ((hs4_not_tgt minusF (by simp)).trans hs3_eval.2.2.2.2.2.1)
      ((hs4_not_tgt plus2F (by simp)).trans hs3_eval.2.2.2.2.2.2)
    dsimp only at h; rw [show run _ m5 s4 = s5 from hs5] at h; exact h
  -- Phase 6: `P6 = compareLt` erases `ov ← false`!
  have hnd_cmp : (ov :: nsP :: (tgt.drop (256 - fk) ++ src.drop (256 - fk) ++ carry.take fk)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.drop_sublist (256 - fk) tgt).count_le u
    have hs1 := (List.drop_sublist (256 - fk) src).count_le u
    have hc1 := (List.take_sublist fk carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs5_car : ∀ w ∈ carry.take fk, s5.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne (u : Wire) (hu : u ∈ [ov, par, nsP, sP, minusF, plus2F]) : w ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs5_eval.2.1 w (hne par (by simp)) (hne nsP (by simp)) (hne sP (by simp)) (hne minusF (by simp)) (hne plus2F (by simp))).trans
      ((hfr4 w (fun hm => hnot_tgt w (Or.inr (Or.inr hwc)) (List.mem_of_mem_take hm))).trans
        ((hs3_eval.2.1 w (hne par (by simp)) (hne nsP (by simp)) (hne sP (by simp)) (hne minusF (by simp)) (hne plus2F (by simp))).trans
          ((hs2_out w (hnot_tgt w (Or.inr (Or.inr hwc))) (hne ov (by simp))).trans (hcar0 w hwc))))
  obtain ⟨hs6_ph', hs6_other, hs6_ov'⟩ := compareLt_correct none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov
    hnd_cmp (by simp) (by simp [ht, hs]) (by simp [hs, hc]; omega) s5 m6 hs5_eval.2.2.2.1 hs5_car
  rw [hs6] at hs6_ph' hs6_other hs6_ov'
  have hs5_tgt : ECDSAAdd.regValue tgt s5.basis = xFold := by
    rw [← hs4_tgt]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hs5_eval.2.1 q (fun e => hnot_tgt par (by simp) (e ▸ hq)) (fun e => hnot_tgt nsP (by simp) (e ▸ hq))
      (fun e => hnot_tgt sP (by simp) (e ▸ hq)) (fun e => hnot_tgt minusF (by simp) (e ▸ hq))
      (fun e => hnot_tgt plus2F (by simp) (e ▸ hq))
  have hs5_src : ECDSAAdd.regValue src s5.basis = S := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hne (u : Wire) (hu : u ∈ [ov, par, nsP, sP, minusF, plus2F]) : q ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs5_eval.2.1 q (hne par (by simp)) (hne nsP (by simp)) (hne sP (by simp)) (hne minusF (by simp)) (hne plus2F (by simp))).trans
      ((hfr4 q (fun hm => hnot_tgt q (Or.inr (Or.inl hq)) (List.mem_of_mem_take hm))).trans
        ((hs3_eval.2.1 q (hne par (by simp)) (hne nsP (by simp)) (hne sP (by simp)) (hne minusF (by simp)) (hne plus2F (by simp))).trans
          (hs2_out q (hnot_tgt q (Or.inr (Or.inl hq))) (hne ov (by simp)))))
  have hs5_ov : s5.basis ov = ovB :=
    (hs5_eval.2.1 ov hd_op hd_on hd_os hd_om hd_op2).trans
      ((hfr4 ov (fun hm => hnot_tgt ov (by simp) (List.mem_of_mem_take hm))).trans
        ((hs3_eval.2.1 ov hd_op hd_on hd_os hd_om hd_op2).trans hov2))
  have hcmp_match : decide (ECDSAAdd.regValue (tgt.drop (256 - fk)) s5.basis < ECDSAAdd.regValue (src.drop (256 - fk)) s5.basis) = ovB := by
    rw [(regValue_take_drop tgt (256 - fk) s5.basis (by omega)).2,
        (regValue_take_drop src (256 - fk) s5.basis (by omega)).2, hs5_tgt, hs5_src]
    have hd_lo : sumLo ≤ xFold + cNat := by dsimp only [xFold]; split_ifs <;> omega
    have hd_hi : xFold ≤ sumLo + 2 * cNat := by dsimp only [xFold]; split_ifs <;> omega
    exact pmAddHalve_cmp_exact (by omega) T1 S xFold hT1_lt_256 hS_lt_256 hgood.2.2.2.2.2.1 hgood.2.2.2.2.2.2 hd_lo hd_hi
  have hs6_ov : s6.basis ov = false := by
    rw [hs6_ov']; simp only [controlValue, hs5_ov, hcmp_match, Bool.true_and, Bool.xor_self]
  have hs6_ph : s6.phase = s.phase :=
    hs6_ph'.trans (hs5_eval.1.trans (hp4.trans (hs3_eval.1.trans (hp2.trans hp1))))
  -- Phase 7: `P7 = ctrlNotReg sign tgt`
  obtain ⟨hp7, hfr7, hrv7⟩ := ctrlNotReg_correct sign tgt hnd_not s6 m7
  rw [hs7] at hp7 hfr7 hrv7
  have hs6_sg : s6.basis sign = sg :=
    (hs6_other sign hd_so).trans ((hs5_eval.2.1 sign hd_sp hd_sn hd_ss hd_sm hd_sp2).trans
      ((hfr4 sign (fun hm => hnot_tgt sign (by simp) (List.mem_of_mem_take hm))).trans
        ((hs3_eval.2.1 sign hd_sp hd_sn hd_ss hd_sm hd_sp2).trans (hs2_out sign (hnot_tgt sign (by simp)) hd_so))))
  have hs6_tgt : ECDSAAdd.regValue tgt s6.basis = xFold :=
    (ECDSAAdd.Arithmetic.regValue_congr tgt _ _ (fun q hq => hs6_other q (fun e => hnot_tgt ov (by simp) (e ▸ hq)))).trans hs5_tgt
  rw [ht, hs6_sg, hs6_tgt] at hrv7
  -- Phase 8: `P8 = rotateRight (tgt ++ [par])`
  have hnd_rot : (par :: tgt).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs7_par : s7.basis par = topB :=
    (hfr7 par (hnot_tgt par (by simp))).trans ((hs6_other par hd_op.symm).trans hs5_eval.2.2.1)
  obtain ⟨hp8, hfr8, hpar8, hrv8⟩ := finishHalving_correct tgt par ht hnd_rot s7 m8 (hrv7.symm ▸ harith.2.2.1)
  rw [hs8] at hp8 hfr8 hpar8 hrv8
  refine ⟨hp8.trans (hp7.trans hs6_ph), ?_, ?_⟩
  · intro q hq
    by_cases hqp : q = par
    · rw [hqp, hpar8, hpar0]
    · rw [hfr8 q hq hqp, hfr7 q hq]
      by_cases hqo : q = ov
      · rw [hqo, hs6_ov, hov0]
      · rw [hs6_other q hqo]
        by_cases hqn : q = nsP
        · rw [hqn, hs5_eval.2.2.2.1, hns0]
        · by_cases hqs : q = sP
          · rw [hqs, hs5_eval.2.2.2.2.1, hsp0]
          · by_cases hqm : q = minusF
            · rw [hqm, hs5_eval.2.2.2.2.2.1, hmf0]
            · by_cases hqp2 : q = plus2F
              · rw [hqp2, hs5_eval.2.2.2.2.2.2, hp20]
              · exact (hs5_eval.2.1 q hqp hqn hqs hqm hqp2).trans
                  ((hfr4 q (fun hm => hq (List.mem_of_mem_take hm))).trans
                    ((hs3_eval.2.1 q hqp hqn hqs hqm hqp2).trans (hs2_out q hq hqo)))
  · rw [hrv8, hrv7, hs7_par]
    exact harith.2.2.2

/-- Single-scalar failure cardinality for `pmAddHalve` along a linear Skywalk ray
    `T = α * κ`, `S = β * κ` with `α ≠ 0` and `γ := α + (-1)^sign * β ≠ 0` in `Fp`!
    Total bad `κ ∈ Fp`: `≤ 2 * 2^(256 - ck) + 2^(256 - fk) + 6 * cNat * 2^(256 - fw) + 9 * cNat`! -/
theorem pmAddHalve_bad_card {ck fk fw : Nat} (hck : ck ≤ 85) (hfk : fk ≤ 256) (hfw : 35 ≤ fw) (hfw_hi : fw ≤ 256)
    (sign : Bool) (α β : ECDSAAdd.Fp)
    (hα : α ≠ 0) (hγ : (if sign then α - β else α + β) ≠ 0) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
      ¬ GoodPMAddHalve ck fk fw sign (α * κ).val (β * κ).val)).card ≤
      2 * 2 ^ (256 - ck) + 2 ^ (256 - fk) + 6 * cNat * 2 ^ (256 - fw) + 9 * cNat := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  let γ : ECDSAAdd.Fp := if sign then α - β else α + β
  -- Split failure into 3 pure single-coordinate sets:
  -- B1 (in T = α * κ): `¬ GoodChunkedAdd3 ck T1` (`≤ 2 * 2^(256 - ck)`)
  -- B2 (in T = α * κ): `¬ (cNat ≤ T1 ∧ T1 + 2^(256 - fk) + 2*cNat < 2^256)` (`≤ 2^(256 - fk) + 3 * cNat`)
  -- B3 (in U = γ * κ): `U < 3 * cNat ∨ p - 3 * cNat ≤ U ∨ U % 2^fw < 3 * cNat ∨ 2^fw - 3 * cNat ≤ U % 2^fw`
  let B1 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    ¬ GoodChunkedAdd3 ck (if sign then 2 ^ 256 - 1 - (α * κ).val else (α * κ).val))
  let B2 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let T1 := if sign then 2 ^ 256 - 1 - (α * κ).val else (α * κ).val
    ¬ (cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256))
  let B3 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let U := (γ * κ).val
    U < 3 * cNat ∨ ECDSAAdd.p ≤ U + 3 * cNat ∨ U % 2 ^ fw < 3 * cNat ∨ 2 ^ fw ≤ U % 2 ^ fw + 3 * cNat)
  have hsub : Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
      ¬ GoodPMAddHalve ck fk fw sign (α * κ).val (β * κ).val) ⊆ B1 ∪ B2 ∪ B3 := by
    intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, B3] at hκ ⊢
    by_contra hnot
    push_neg at hnot
    obtain ⟨⟨h1, h2a, h2b⟩, h3a, h3b, h3c, h3d⟩ := hnot
    apply hκ
    have h4 :
        let sumLo := ((if sign then 2 ^ 256 - 1 - (α * κ).val else (α * κ).val) + (β * κ).val) % 2 ^ 256
        cNat ≤ sumLo % 2 ^ fw ∧ sumLo % 2 ^ fw + 2 * cNat < 2 ^ fw ∧
        cNat ≤ sumLo ∧ sumLo + 2 * cNat < 2 ^ 256 := by
      dsimp only
      have hp := p_add_cNat
      have hT : (α * κ).val < ECDSAAdd.p := (α * κ).isLt
      have hS : (β * κ).val < ECDSAAdd.p := (β * κ).isLt
      have hc_fw : 3 * cNat < 2 ^ fw := by
        have : 3 * cNat < 2 ^ 35 := by unfold cNat; decide
        exact this.trans_le (Nat.pow_le_pow_right (by decide) hfw)
      cases hsi : sign
      · -- sign = false: `γ = α + β`, `U = (T + S) % p`, `sumLo = (T + S) % 2^256`
        have hU_eq : (γ * κ).val = ((α * κ).val + (β * κ).val) % ECDSAAdd.p := by
          have : γ * κ = α * κ + β * κ := by dsimp only [γ]; rw [hsi]; simp only [Bool.false_eq_true, ↓reduceIte, add_mul]
          rw [this, ZMod.val_add]
        simp only [hsi, Bool.false_eq_true, ↓reduceIte] at h3a h3b h3c h3d ⊢
        by_cases hsum_p : (α * κ).val + (β * κ).val < ECDSAAdd.p
        · have hU : (γ * κ).val = (α * κ).val + (β * κ).val := by rw [hU_eq, Nat.mod_eq_of_lt hsum_p]
          have hlo : ((α * κ).val + (β * κ).val) % 2 ^ 256 = (γ * κ).val := by rw [Nat.mod_eq_of_lt (by omega), hU]
          rw [hlo]; exact ⟨by omega, by omega, by omega, by omega⟩
        · by_cases hsum_256 : (α * κ).val + (β * κ).val < 2 ^ 256
          · have hU : (γ * κ).val = (α * κ).val + (β * κ).val - ECDSAAdd.p := by
              rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          · have hU : (γ * κ).val = (α * κ).val + (β * κ).val - ECDSAAdd.p := by
              rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hlo : ((α * κ).val + (β * κ).val) % 2 ^ 256 = (γ * κ).val - cNat := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [hlo]
            have hmod_sub : ((γ * κ).val - cNat) % 2 ^ fw = (γ * κ).val % 2 ^ fw - cNat := by
              have hdiv := Nat.div_add_mod (γ * κ).val (2 ^ fw)
              have heq : (γ * κ).val - cNat = ((γ * κ).val % 2 ^ fw - cNat) + 2 ^ fw * ((γ * κ).val / 2 ^ fw) := by omega
              rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (γ * κ).val (Nat.two_pow_pos fw); omega)]
            rw [hmod_sub]
            exact ⟨by omega, by omega, by omega, by omega⟩
      · -- sign = true: `γ = α - β`, `U = (T + p - S) % p`, `sumLo = (2^256 - 1 - T + S) % 2^256`
        have hU_eq : (γ * κ).val = ((α * κ).val + ECDSAAdd.p - (β * κ).val) % ECDSAAdd.p := by
          have h1 : γ * κ = α * κ - β * κ := by dsimp only [γ]; rw [hsi]; simp only [↓reduceIte, sub_mul]
          have h2 : α * κ - β * κ = (((α * κ).val + ECDSAAdd.p - (β * κ).val : Nat) : ECDSAAdd.Fp) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero]
          rw [h1, h2, ZMod.val_natCast]
        simp only [hsi, ↓reduceIte] at h3a h3b h3c h3d ⊢
        by_cases hST : (β * κ).val ≤ (α * κ).val
        · have hU : (γ * κ).val = (α * κ).val - (β * κ).val := by
            rw [hU_eq, Nat.mod_eq_sub_mod (by omega), show (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p = (α * κ).val - (β * κ).val by omega,
              Nat.mod_eq_of_lt (by omega)]
          have hlo : (2 ^ 256 - 1 - (α * κ).val + (β * κ).val) % 2 ^ 256 = 2 ^ 256 - 1 - (γ * κ).val := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hlo]
          have hmod_comp : (2 ^ 256 - 1 - (γ * κ).val) % 2 ^ fw = 2 ^ fw - 1 - (γ * κ).val % 2 ^ fw := by
            have hq_lt : (γ * κ).val / 2 ^ fw < 2 ^ (256 - fw) := by
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]; omega
            have hpow : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by rw [← pow_add, Nat.add_sub_cancel' hfw_hi]
            have hdiv := Nat.div_add_mod (γ * κ).val (2 ^ fw)
            have hmul : 2 ^ fw * (2 ^ (256 - fw) - 1 - (γ * κ).val / 2 ^ fw) = 2 ^ 256 - 2 ^ fw - 2 ^ fw * ((γ * κ).val / 2 ^ fw) := by
              have h1 : 2 ^ fw * (2 ^ (256 - fw) - 1) = 2 ^ 256 - 2 ^ fw := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow]
              rw [Nat.mul_sub_left_distrib, h1]
            have hle : 2 ^ fw * ((γ * κ).val / 2 ^ fw) + 2 ^ fw ≤ 2 ^ 256 := by
              have := Nat.mul_le_mul_left (2 ^ fw) (Nat.succ_le_of_lt hq_lt); rw [Nat.mul_succ, hpow] at this; exact this
            have heq : 2 ^ 256 - 1 - (γ * κ).val = (2 ^ fw - 1 - (γ * κ).val % 2 ^ fw) + 2 ^ fw * (2 ^ (256 - fw) - 1 - (γ * κ).val / 2 ^ fw) := by
              have := Nat.mod_lt (γ * κ).val (Nat.two_pow_pos fw); omega
            rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (γ * κ).val (Nat.two_pow_pos fw); omega)]
          rw [hmod_comp]
          exact ⟨by omega, by omega, by omega, by omega⟩
        · have hU : (γ * κ).val = ECDSAAdd.p - ((β * κ).val - (α * κ).val) := by
            rw [hU_eq, show (α * κ).val + ECDSAAdd.p - (β * κ).val = ECDSAAdd.p - ((β * κ).val - (α * κ).val) by omega,
              Nat.mod_eq_of_lt (by omega)]
          have hlo : (2 ^ 256 - 1 - (α * κ).val + (β * κ).val) % 2 ^ 256 = ECDSAAdd.p - 1 - (γ * κ).val := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rw [hlo]
          have hmod_comp : (ECDSAAdd.p - 1 - (γ * κ).val) % 2 ^ fw = 2 ^ fw - 1 - cNat - (γ * κ).val % 2 ^ fw := by
            have hq_lt : (γ * κ).val / 2 ^ fw < 2 ^ (256 - fw) := by
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]; omega
            have hpow : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by rw [← pow_add, Nat.add_sub_cancel' hfw_hi]
            have hdiv := Nat.div_add_mod (γ * κ).val (2 ^ fw)
            have hmul : 2 ^ fw * (2 ^ (256 - fw) - 1 - (γ * κ).val / 2 ^ fw) = 2 ^ 256 - 2 ^ fw - 2 ^ fw * ((γ * κ).val / 2 ^ fw) := by
              have h1 : 2 ^ fw * (2 ^ (256 - fw) - 1) = 2 ^ 256 - 2 ^ fw := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow]
              rw [Nat.mul_sub_left_distrib, h1]
            have hle : 2 ^ fw * ((γ * κ).val / 2 ^ fw) + 2 ^ fw ≤ 2 ^ 256 := by
              have := Nat.mul_le_mul_left (2 ^ fw) (Nat.succ_le_of_lt hq_lt); rw [Nat.mul_succ, hpow] at this; exact this
            have heq : ECDSAAdd.p - 1 - (γ * κ).val = (2 ^ fw - 1 - cNat - (γ * κ).val % 2 ^ fw) + 2 ^ fw * (2 ^ (256 - fw) - 1 - (γ * κ).val / 2 ^ fw) := by
              have := Nat.mod_lt (γ * κ).val (Nat.two_pow_pos fw); omega
            rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (γ * κ).val (Nat.two_pow_pos fw); omega)]
          rw [hmod_comp]
          exact ⟨by omega, by omega, by omega, by omega⟩
    exact ⟨h1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h2a, h2b⟩
  -- Now bound `B1.card`, `B2.card`, `B3.card` via bijections `κ ↦ α * κ` and `κ ↦ γ * κ`!
  have hB1 : B1.card ≤ 2 * 2 ^ (256 - ck) := by
    have hinj : Set.InjOn (fun κ : ECDSAAdd.Fp => α * κ) (B1 : Set ECDSAAdd.Fp) :=
      fun a _ b _ heq => mul_left_cancel₀ hα heq
    cases hsi : sign
    · have hmaps : Set.MapsTo (fun κ : ECDSAAdd.Fp => α * κ) (B1 : Set ECDSAAdd.Fp)
          (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodChunkedAdd3 ck z.val) : Set ECDSAAdd.Fp) := by
        intro κ hκ; simp only [Finset.mem_coe, B1, hsi, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢; exact hκ
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodChunkedAdd3_bad_card hck)
    · have hmaps : Set.MapsTo (fun κ : ECDSAAdd.Fp => α * κ) (B1 : Set ECDSAAdd.Fp)
          (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodChunkedAdd3 ck (2 ^ 256 - 1 - z.val)) : Set ECDSAAdd.Fp) := by
        intro κ hκ; simp only [Finset.mem_coe, B1, hsi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢; exact hκ
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodChunkedAdd3_not_bad_card hck)
  have hB2 : B2.card ≤ 2 ^ (256 - fk) + 3 * cNat := by
    let f : ECDSAAdd.Fp → ECDSAAdd.Fp := fun κ => α * κ
    have hinj : Set.InjOn f (B2 : Set ECDSAAdd.Fp) := fun a _ b _ heq => mul_left_cancel₀ hα heq
    let S2 := Finset.univ.filter (fun z : ECDSAAdd.Fp =>
      let T1 := if sign then 2 ^ 256 - 1 - z.val else z.val
      ¬ (cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256))
    have hmaps : Set.MapsTo f (B2 : Set ECDSAAdd.Fp) (S2 : Set ECDSAAdd.Fp) := by
      intro κ hκ; simpa [B2, S2, f] using hκ
    have hS2 : S2.card ≤ 2 ^ (256 - fk) + 3 * cNat := by
      have hp := p_add_cNat
      have hpow_pos : 0 < 2 ^ (256 - fk) := Nat.two_pow_pos (256 - fk)
      cases hsi : sign
      · -- `z.val < cNat ∨ 2^256 ≤ z.val + 2^(256-fk) + 2*cNat`
        let g : ECDSAAdd.Fp → Fin (2 ^ (256 - fk) + 3 * cNat) := fun z =>
          if h1 : z.val < cNat then ⟨z.val, by omega⟩
          else ⟨cNat + (2 ^ 256 - 1 - z.val) % (2 ^ (256 - fk) + 2 * cNat), by
            have := Nat.mod_lt (2 ^ 256 - 1 - z.val) (by omega : 0 < 2 ^ (256 - fk) + 2 * cNat); omega⟩
        have hginj : Set.InjOn g (S2 : Set ECDSAAdd.Fp) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, S2, hsi, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at ha hb
          have ha_lt : a.val < 2 ^ 256 := a.isLt.trans p_lt_two256
          have hb_lt : b.val < 2 ^ 256 := b.isLt.trans p_lt_two256
          dsimp only [g] at heq
          split_ifs at heq with h1 h2 h2
          · simp only [Fin.mk.injEq] at heq; exact ZMod.val_injective _ heq
          · simp only [Fin.mk.injEq] at heq; omega
          · simp only [Fin.mk.injEq] at heq; omega
          · simp only [Fin.mk.injEq] at heq
            have ha2 : 2 ^ 256 ≤ a.val + 2 ^ (256 - fk) + 2 * cNat := by rcases ha with h | h; omega; exact h
            have hb2 : 2 ^ 256 ≤ b.val + 2 ^ (256 - fk) + 2 * cNat := by rcases hb with h | h; omega; exact h
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
            exact ZMod.val_injective _ (by omega)
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
      · -- `z.val < 2^(256 - fk) + 2 * cNat` (since `2^256 - 1 - z.val ≥ cNat` always for `z.val < p`)
        let g : ECDSAAdd.Fp → Fin (2 ^ (256 - fk) + 3 * cNat) := fun z =>
          ⟨z.val % (2 ^ (256 - fk) + 3 * cNat), Nat.mod_lt _ (by have := Nat.two_pow_pos (256 - fk); omega)⟩
        have hginj : Set.InjOn g (S2 : Set ECDSAAdd.Fp) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, S2, hsi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at ha hb
          have ha_lt : a.val < ECDSAAdd.p := a.isLt; have hb_lt : b.val < ECDSAAdd.p := b.isLt
          have ha2 : a.val < 2 ^ (256 - fk) + 3 * cNat := by rcases ha with h | h <;> omega
          have hb2 : b.val < 2 ^ (256 - fk) + 3 * cNat := by rcases hb with h | h <;> omega
          simp only [g, Fin.mk.injEq, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at heq
          exact ZMod.val_injective _ heq
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hS2
  have hB3 : B3.card ≤ 6 * cNat * 2 ^ (256 - fw) + 6 * cNat := by
    let f : ECDSAAdd.Fp → ECDSAAdd.Fp := fun κ => γ * κ
    have hinj : Set.InjOn f (B3 : Set ECDSAAdd.Fp) := fun a _ b _ heq => mul_left_cancel₀ hγ heq
    let S3a := Finset.univ.filter (fun z : ECDSAAdd.Fp => z.val < 3 * cNat ∨ ECDSAAdd.p ≤ z.val + 3 * cNat)
    let S3b := Finset.univ.filter (fun z : ECDSAAdd.Fp => z.val % 2 ^ fw < 3 * cNat ∨ 2 ^ fw ≤ z.val % 2 ^ fw + 3 * cNat)
    have hmaps : Set.MapsTo f (B3 : Set ECDSAAdd.Fp) ((S3a ∪ S3b : Finset ECDSAAdd.Fp) : Set ECDSAAdd.Fp) := by
      intro κ hκ; simp only [Finset.mem_coe, B3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S3a, S3b, f] at hκ ⊢
      rcases hκ with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hc3a : S3a.card ≤ 6 * cNat := by
      have hc_pos : 0 < 3 * cNat := by unfold cNat; decide
      let g : ECDSAAdd.Fp → Fin (6 * cNat) := fun z =>
        if h1 : z.val < 3 * cNat then ⟨z.val, by omega⟩
        else ⟨3 * cNat + (ECDSAAdd.p - 1 - z.val) % (3 * cNat), by
          have := Nat.mod_lt (ECDSAAdd.p - 1 - z.val) hc_pos; omega⟩
      have hginj : Set.InjOn g (S3a : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, S3a, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha_lt : a.val < ECDSAAdd.p := ZMod.val_lt a
        have hb_lt : b.val < ECDSAAdd.p := ZMod.val_lt b
        dsimp only [g] at heq
        split_ifs at heq with h1 h2 h2
        · simp only [Fin.mk.injEq] at heq; exact ZMod.val_injective _ heq
        · simp only [Fin.mk.injEq] at heq; omega
        · simp only [Fin.mk.injEq] at heq; omega
        · simp only [Fin.mk.injEq] at heq
          have ha2 : ECDSAAdd.p ≤ a.val + 3 * cNat := by rcases ha with h | h; omega; exact h
          have hb2 : ECDSAAdd.p ≤ b.val + 3 * cNat := by rcases hb with h | h; omega; exact h
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
          exact ZMod.val_injective _ (by omega)
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
    have hc3b : S3b.card ≤ 6 * cNat * 2 ^ (256 - fw) := by
      have hc_pos : 0 < 3 * cNat := by unfold cNat; decide
      let g : ECDSAAdd.Fp → Fin (2 ^ (256 - fw)) × Fin (6 * cNat) := fun z =>
        (⟨z.val / 2 ^ fw, by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]
            exact z.isLt.trans p_lt_two256⟩,
         if h1 : z.val % 2 ^ fw < 3 * cNat then ⟨z.val % 2 ^ fw, by omega⟩
         else ⟨3 * cNat + (2 ^ fw - 1 - z.val % 2 ^ fw) % (3 * cNat), by
           have := Nat.mod_lt (2 ^ fw - 1 - z.val % 2 ^ fw) hc_pos; omega⟩)
      have hginj : Set.InjOn g (S3b : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, S3b, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hq : ZMod.val a / 2 ^ fw = ZMod.val b / 2 ^ fw := congrArg (fun x => x.1.val) heq
        have hr := congrArg (fun x => x.2.val) heq
        dsimp only [g] at hr
        have ham : ZMod.val a % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
        have hbm : ZMod.val b % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
        have hmod_eq : ZMod.val a % 2 ^ fw = ZMod.val b % 2 ^ fw := by
          split_ifs at hr with h1 h2 h2
          · exact hr
          · dsimp only at hr; omega
          · dsimp only at hr; omega
          · dsimp only at hr
            have ha2 : 2 ^ fw ≤ ZMod.val a % 2 ^ fw + 3 * cNat := by rcases ha with h | h; omega; exact h
            have hb2 : 2 ^ fw ≤ ZMod.val b % 2 ^ fw + 3 * cNat := by rcases hb with h | h; omega; exact h
            have hma : (2 ^ fw - 1 - ZMod.val a % 2 ^ fw) % (3 * cNat) = 2 ^ fw - 1 - ZMod.val a % 2 ^ fw := Nat.mod_eq_of_lt (by omega)
            have hmb : (2 ^ fw - 1 - ZMod.val b % 2 ^ fw) % (3 * cNat) = 2 ^ fw - 1 - ZMod.val b % 2 ^ fw := Nat.mod_eq_of_lt (by omega)
            rw [hma, hmb] at hr; omega
        exact ZMod.val_injective _ (by rw [← Nat.div_add_mod (ZMod.val a) (2 ^ fw), ← Nat.div_add_mod (ZMod.val b) (2 ^ fw), hq, hmod_eq])
      have hcard := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
      rw [Nat.mul_comm] at hcard; exact hcard
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans ((Finset.card_union_le S3a S3b).trans (by omega))
  have htot := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hB1 hB2)) hB3))
  omega

end
end ShorECDLP.Entrant.PMFusedCells
end MergePart_PMFusedCells

section MergePart_PMFusedDouble
namespace ShorECDLP.Entrant.PMFusedDouble
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.PMFused
open ShorECDLP.Entrant.PMFusedCells
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

/-! ## Fused Pseudo-Mersenne Double-Add Cell (`pmDoubleAdd`, `435` Tof at `ck=36, fk=36, fw=70`) -/

private def dblSelSetup0 : Program :=
  [Instr.CX 2 1, Instr.CX 3 1] ++ andCompute 4 1 5 ++
  [Instr.CX 3 1, Instr.CX 2 1] ++ andCompute 5 2 6 ++
  [Instr.CX 5 7, Instr.CX 6 7, Instr.CX 4 1, Instr.CX 3 1] ++
  andCompute 0 1 8 ++
  [Instr.CX 3 1, Instr.CX 4 1, Instr.CX 4 3, Instr.CX 6 3]

private theorem dblSelSetup0_wires : ECDSAAdd.wires dblSelSetup0 ⊆ Finset.range 9 := by decide

private def dblSelSetup0_state (ph sg dB aB b0B : Bool) : State :=
  ⟨ph, fun w => if w = 0 then b0B else if w = 2 then sg else if w = 3 then aB else if w = 4 then dB else false⟩

private theorem dblSelSetup0_eval (ph sg dB aB b0B : Bool) :
    let res := run dblSelSetup0 ([] : List Bool) (dblSelSetup0_state ph sg dB aB b0B)
    let rB := dB && (sg ^^ aB)
    let mFB := rB && sg
    let p2FB := rB ^^ mFB
    let pFB := aB ^^ dB ^^ mFB
    let fcB := b0B && (dB ^^ aB)
    res.phase = ph ∧ res.basis 0 = b0B ∧ res.basis 1 = false ∧ res.basis 2 = sg ∧ res.basis 4 = dB ∧
    res.basis 3 = pFB ∧ res.basis 5 = rB ∧ res.basis 6 = mFB ∧ res.basis 7 = p2FB ∧ res.basis 8 = fcB := by
  cases ph <;> cases sg <;> cases dB <;> cases aB <;> cases b0B <;> decide

/-- Pure selector-setup phase of `pmDoubleAdd` (`0` measurements), via `run_rename_pool` on 9 wires! -/
private theorem pmDoubleAdd_selSetup_spec (t0 tmpBit sign addOut dOut routed minusF plus2F firstC : Wire)
    (hnd : [t0, tmpBit, sign, addOut, dOut, routed, minusF, plus2F, firstC].Nodup)
    (s : State) (m : List Bool) (sg dB aB b0B : Bool)
    (ht0 : s.basis t0 = b0B) (htmp : s.basis tmpBit = false) (hsg : s.basis sign = sg)
    (hao : s.basis addOut = aB) (hdo : s.basis dOut = dB) (hro : s.basis routed = false)
    (hmf : s.basis minusF = false) (hp2 : s.basis plus2F = false) (hfc : s.basis firstC = false) :
    let P4 := [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++ andCompute dOut tmpBit routed ++
      [Instr.CX addOut tmpBit, Instr.CX sign tmpBit] ++ andCompute routed sign minusF ++
      [Instr.CX routed plus2F, Instr.CX minusF plus2F, Instr.CX dOut tmpBit, Instr.CX addOut tmpBit] ++
      andCompute t0 tmpBit firstC ++
      [Instr.CX addOut tmpBit, Instr.CX dOut tmpBit, Instr.CX dOut addOut, Instr.CX minusF addOut]
    let rB := dB && (sg ^^ aB)
    let mFB := rB && sg
    let p2FB := rB ^^ mFB
    let pFB := aB ^^ dB ^^ mFB
    let fcB := b0B && (dB ^^ aB)
    let res := run P4 m s
    res.phase = s.phase ∧
    (∀ q, q ≠ addOut → q ≠ routed → q ≠ minusF → q ≠ plus2F → q ≠ firstC → res.basis q = s.basis q) ∧
    res.basis addOut = pFB ∧ res.basis routed = rB ∧ res.basis minusF = mFB ∧
    res.basis plus2F = p2FB ∧ res.basis firstC = fcB := by
  let f : Wire → Wire := fun i => match i with
    | 0 => t0 | 1 => tmpBit | 2 => sign | 3 => addOut | 4 => dOut | 5 => routed | 6 => minusF | 7 => plus2F | 8 => firstC | _ => 0
  have hren : ECDSAAdd.renameProgram f dblSelSetup0 =
      [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++ andCompute dOut tmpBit routed ++
      [Instr.CX addOut tmpBit, Instr.CX sign tmpBit] ++ andCompute routed sign minusF ++
      [Instr.CX routed plus2F, Instr.CX minusF plus2F, Instr.CX dOut tmpBit, Instr.CX addOut tmpBit] ++
      andCompute t0 tmpBit firstC ++
      [Instr.CX addOut tmpBit, Instr.CX dOut tmpBit, Instr.CX dOut addOut, Instr.CX minusF addOut] := rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  rcases hnd with ⟨⟨h0t, h0s, h0a, h0d, h0r, h0m, h0p2, h0fc⟩, ⟨hts, hta, htd, htr, htm, htp2, htfc⟩,
    ⟨hsa, hsd, hsr, hsm, hsp2, hsfc⟩, ⟨had, har, ham, hap2, hafc⟩, ⟨hdr, hdm, hdp2, hdf⟩,
    ⟨hrm, hrp2, hrfc⟩, ⟨hmp2, hmfc⟩, hp2fc, _⟩
  have hfinj : ∀ a ∈ Finset.range 9, ∀ b ∈ Finset.range 9, f a = f b → a = b := by
    intro a ha b hb heq
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
      first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
  have hb : ∀ q ∈ Finset.range 9, (dblSelSetup0_state s.phase sg dB aB b0B).basis q = s.basis (f q) := by
    intro q hq; have hq' := Finset.mem_range.mp hq
    interval_cases q <;> simp [dblSelSetup0_state, f, ht0, htmp, hsg, hao, hdo, hro, hmf, hp2, hfc]
  have hpool := ECDSAAdd.run_rename_pool f (Finset.range 9) hfinj dblSelSetup0 dblSelSetup0_wires m
    (dblSelSetup0_state s.phase sg dB aB b0B) s rfl hb
  have hrun0 : run dblSelSetup0 m (dblSelSetup0_state s.phase sg dB aB b0B) =
      run dblSelSetup0 ([] : List Bool) (dblSelSetup0_state s.phase sg dB aB b0B) := by
    rw [← run_take]; rfl
  rw [hrun0] at hpool
  have hev := dblSelSetup0_eval s.phase sg dB aB b0B
  dsimp only
  rw [← hren]
  refine ⟨hpool.1.trans hev.1, ?_,
    (hpool.2 3 (by decide)).trans hev.2.2.2.2.2.1,
    (hpool.2 5 (by decide)).trans hev.2.2.2.2.2.2.1,
    (hpool.2 6 (by decide)).trans hev.2.2.2.2.2.2.2.1,
    (hpool.2 7 (by decide)).trans hev.2.2.2.2.2.2.2.2.1,
    (hpool.2 8 (by decide)).trans hev.2.2.2.2.2.2.2.2.2⟩
  intro q hqa hqr hqm hqp2 hqfc
  by_cases hq0 : q = t0
  · subst hq0; exact (hpool.2 0 (by decide)).trans (hev.2.1.trans ht0.symm)
  · by_cases hq1 : q = tmpBit
    · subst hq1; exact (hpool.2 1 (by decide)).trans (hev.2.2.1.trans htmp.symm)
    · by_cases hq2 : q = sign
      · subst hq2; exact (hpool.2 2 (by decide)).trans (hev.2.2.2.1.trans hsg.symm)
      · by_cases hq4 : q = dOut
        · subst hq4; exact (hpool.2 4 (by decide)).trans (hev.2.2.2.2.1.trans hdo.symm)
        · apply ECDSAAdd.run_rename_pool_outside f (Finset.range 9) dblSelSetup0 dblSelSetup0_wires m s q
          intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
          have hi' := Finset.mem_range.mp hi
          interval_cases i <;> dsimp only [f] at heq <;> exact absurd heq.symm (by assumption)

private def dblSelUncomp0 : Program :=
  [Instr.CX 7 4, Instr.CX 5 4, Instr.CX 5 2, Instr.CX 4 2, Instr.CX 2 0] ++
  andUncompute 0 2 9 ++
  [Instr.CX 2 0, Instr.CX 5 2, Instr.CX 4 2, Instr.CX 7 8, Instr.CX 6 8] ++
  andUncompute 6 3 7 ++
  [Instr.CX 3 2, Instr.CX 4 2] ++
  andUncompute 5 2 6 ++
  [Instr.CX 4 2, Instr.CX 3 2, Instr.CX 0 5, Instr.CX 3 5, Instr.CX 1 5, Instr.CX 4 5]

private theorem dblSelUncomp0_wires : ECDSAAdd.wires dblSelUncomp0 ⊆ Finset.range 10 := by decide

private def dblSelUncomp0_state (ph sg dB aB s0B : Bool) : State :=
  let rB := dB && (sg ^^ aB)
  let mFB := rB && sg
  let p2FB := rB ^^ mFB
  let pFB := aB ^^ dB ^^ mFB
  let fcB := (sg ^^ s0B) && (dB ^^ aB)
  ⟨ph, fun w => if w = 0 then (sg ^^ s0B) ^^ (dB ^^ aB) else if w = 1 then s0B else if w = 2 then false
    else if w = 3 then sg else if w = 4 then pFB else if w = 5 then dB
    else if w = 6 then rB else if w = 7 then mFB else if w = 8 then p2FB else if w = 9 then fcB else false⟩

private theorem dblSelUncomp0_eval (ph sg dB aB s0B b0 b1 b2 : Bool) :
    let res := run dblSelUncomp0 ([b0, b1, b2] : List Bool) (dblSelUncomp0_state ph sg dB aB s0B)
    res.phase = ph ∧ res.basis 0 = ((sg ^^ s0B) ^^ (dB ^^ aB)) ∧ res.basis 1 = s0B ∧
    res.basis 2 = false ∧ res.basis 3 = sg ∧
    res.basis 4 = aB ∧ res.basis 5 = false ∧ res.basis 6 = false ∧
    res.basis 7 = false ∧ res.basis 8 = false ∧ res.basis 9 = false := by
  cases ph <;> cases sg <;> cases dB <;> cases aB <;> cases s0B <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Pure selector-uncompute & `dOut`-clear phase of `pmDoubleAdd` (`3` measurements, `0` Toffolis), via `run_rename_pool` on 10 wires! -/
private theorem pmDoubleAdd_selUncomp_spec (t0 s0 tmpBit sign addOut dOut routed minusF plus2F firstC : Wire)
    (hnd : [t0, s0, tmpBit, sign, addOut, dOut, routed, minusF, plus2F, firstC].Nodup)
    (s : State) (m : List Bool) (sg dB aB s0B : Bool)
    (ht0 : s.basis t0 = ((sg ^^ s0B) ^^ (dB ^^ aB))) (hs0 : s.basis s0 = s0B) (htmp : s.basis tmpBit = false)
    (hsg : s.basis sign = sg)
    (hao : s.basis addOut = (aB ^^ dB ^^ ((dB && (sg ^^ aB)) && sg)))
    (hdo : s.basis dOut = dB)
    (hro : s.basis routed = (dB && (sg ^^ aB)))
    (hmf : s.basis minusF = ((dB && (sg ^^ aB)) && sg))
    (hp2 : s.basis plus2F = ((dB && (sg ^^ aB)) ^^ ((dB && (sg ^^ aB)) && sg)))
    (hfc : s.basis firstC = ((sg ^^ s0B) && (dB ^^ aB))) :
    let P6 := [Instr.CX minusF addOut, Instr.CX dOut addOut, Instr.CX dOut tmpBit, Instr.CX addOut tmpBit,
      Instr.CX tmpBit t0] ++ andUncompute t0 tmpBit firstC ++
      [Instr.CX tmpBit t0, Instr.CX dOut tmpBit, Instr.CX addOut tmpBit,
       Instr.CX minusF plus2F, Instr.CX routed plus2F] ++ andUncompute routed sign minusF ++
      [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++ andUncompute dOut tmpBit routed ++
      [Instr.CX addOut tmpBit, Instr.CX sign tmpBit,
       Instr.CX t0 dOut, Instr.CX sign dOut, Instr.CX s0 dOut, Instr.CX addOut dOut]
    let res := run P6 m s
    res.phase = s.phase ∧
    (∀ q, q ≠ addOut → q ≠ dOut → q ≠ routed → q ≠ minusF → q ≠ plus2F → q ≠ firstC → res.basis q = s.basis q) ∧
    res.basis addOut = aB ∧ res.basis dOut = false ∧ res.basis routed = false ∧
    res.basis minusF = false ∧ res.basis plus2F = false ∧ res.basis firstC = false := by
  let f : Wire → Wire := fun i => match i with
    | 0 => t0 | 1 => s0 | 2 => tmpBit | 3 => sign | 4 => addOut | 5 => dOut | 6 => routed | 7 => minusF | 8 => plus2F | 9 => firstC | _ => 0
  have hren : ECDSAAdd.renameProgram f dblSelUncomp0 =
      [Instr.CX minusF addOut, Instr.CX dOut addOut, Instr.CX dOut tmpBit, Instr.CX addOut tmpBit,
      Instr.CX tmpBit t0] ++ andUncompute t0 tmpBit firstC ++
      [Instr.CX tmpBit t0, Instr.CX dOut tmpBit, Instr.CX addOut tmpBit,
       Instr.CX minusF plus2F, Instr.CX routed plus2F] ++ andUncompute routed sign minusF ++
      [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++ andUncompute dOut tmpBit routed ++
      [Instr.CX addOut tmpBit, Instr.CX sign tmpBit,
       Instr.CX t0 dOut, Instr.CX sign dOut, Instr.CX s0 dOut, Instr.CX addOut dOut] := rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hnd
  rcases hnd with ⟨⟨h0s0, h0t, h0s, h0a, h0d, h0r, h0m, h0p2, h0fc⟩, ⟨hs0t, hs0s, hs0a, hs0d, hs0r, hs0m, hs0p2, hs0fc⟩,
    ⟨hts, hta, htd, htr, htm, htp2, htfc⟩, ⟨hsa, hsd, hsr, hsm, hsp2, hsfc⟩, ⟨had, har, ham, hap2, hafc⟩,
    ⟨hdr, hdm, hdp2, hdf⟩, ⟨hrm, hrp2, hrfc⟩, ⟨hmp2, hmfc⟩, hp2fc, _⟩
  have hfinj : ∀ a ∈ Finset.range 10, ∀ b ∈ Finset.range 10, f a = f b → a = b := by
    intro a ha b hb heq
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
      first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
  have hb : ∀ q ∈ Finset.range 10, (dblSelUncomp0_state s.phase sg dB aB s0B).basis q = s.basis (f q) := by
    intro q hq; have hq' := Finset.mem_range.mp hq
    interval_cases q <;> simp [dblSelUncomp0_state, f, ht0, hs0, htmp, hsg, hao, hdo, hro, hmf, hp2, hfc]
  have hpool := ECDSAAdd.run_rename_pool f (Finset.range 10) hfinj dblSelUncomp0 dblSelUncomp0_wires m
    (dblSelUncomp0_state s.phase sg dB aB s0B) s rfl hb
  rw [run_pad3 dblSelUncomp0 (by decide) m] at hpool
  have hev := dblSelUncomp0_eval s.phase sg dB aB s0B (m.getD 0 false) (m.getD 1 false) (m.getD 2 false)
  dsimp only
  rw [← hren]
  refine ⟨hpool.1.trans hev.1, ?_,
    (hpool.2 4 (by decide)).trans hev.2.2.2.2.2.1,
    (hpool.2 5 (by decide)).trans hev.2.2.2.2.2.2.1,
    (hpool.2 6 (by decide)).trans hev.2.2.2.2.2.2.2.1,
    (hpool.2 7 (by decide)).trans hev.2.2.2.2.2.2.2.2.1,
    (hpool.2 8 (by decide)).trans hev.2.2.2.2.2.2.2.2.2.1,
    (hpool.2 9 (by decide)).trans hev.2.2.2.2.2.2.2.2.2.2⟩
  intro q hqa hqd hqr hqm hqp2 hqfc
  by_cases hq0 : q = t0
  · subst hq0; exact (hpool.2 0 (by decide)).trans (hev.2.1.trans ht0.symm)
  · by_cases hq1 : q = s0
    · subst hq1; exact (hpool.2 1 (by decide)).trans (hev.2.2.1.trans hs0.symm)
    · by_cases hq2 : q = tmpBit
      · subst hq2; exact (hpool.2 2 (by decide)).trans (hev.2.2.2.1.trans htmp.symm)
      · by_cases hq3 : q = sign
        · subst hq3; exact (hpool.2 3 (by decide)).trans (hev.2.2.2.2.1.trans hsg.symm)
        · apply ECDSAAdd.run_rename_pool_outside f (Finset.range 10) dblSelUncomp0 dblSelUncomp0_wires m s q
          intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
          have hi' := Finset.mem_range.mp hi
          interval_cases i <;> dsimp only [f] at heq <;> exact absurd heq.symm (by assumption)

/-- Exact fused pseudo-Mersenne multiplication cell (`pingpong-gcd.lsp:1086-1153`):
    `tgt ← (2 * tgt + (-1)^sign * src) mod p`.
    Uses ONLY the exact same `86` carry wires (`carry.length = 86`, using `carry.getLastD 0` as `tmpBit`
    disjoint from `carry.take (fw - 2)` and `carry.take fk`) + `6` clean scalar ancillas
    `(addOut, dOut, routed, minusF, plus2F, firstC)` = `92` ancillas total!
    Toffoli count: `(256 + 2*ck) + 3 + (fw - 2) + fk = 435` at `ck=36, fk=36, fw=70`. -/
def pmDoubleAdd (ck fk fw : Nat) (sign : Wire) (src tgt carry : List Wire)
    (addOut dOut routed minusF plus2F firstC : Wire) : Program :=
  let tmpBit := carry.getLastD 0
  -- Start doubling: `dOut ← tgt[255]`, `tgt ← (2 * tgt) mod 2^256` (`0` Tof)
  rotateLeft (tgt ++ [dOut]) ++
  ctrlNotReg sign tgt ++
  -- Chunked add reuses clean `routed, minusF, plus2F, firstC` as `(zpad, cin0, bc0, bc1)`, output `addOut`
  wChunkedAdd3 src tgt carry routed minusF plus2F firstC addOut ck ++
  -- `routed = dOut && (sign ^^ addOut)` via `tmpBit`
  [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++
  andCompute dOut tmpBit routed ++
  [Instr.CX addOut tmpBit, Instr.CX sign tmpBit] ++
  -- `minusF = routed && sign`, `plus2F = routed ^^ minusF`
  andCompute routed sign minusF ++
  [Instr.CX routed plus2F, Instr.CX minusF plus2F] ++
  -- `firstC = tgt[0] && (dOut ^^ addOut)` via `tmpBit`
  [Instr.CX dOut tmpBit, Instr.CX addOut tmpBit] ++
  andCompute (tgt.headD 0) tmpBit firstC ++
  [Instr.CX addOut tmpBit, Instr.CX dOut tmpBit] ++
  -- Host `plusF = addOut ^^ dOut ^^ minusF` on `addOut`
  [Instr.CX dOut addOut, Instr.CX minusF addOut] ++
  -- Single fused Solinas fold on low `fw` bits (uses `carry.take (fw - 2)`, disjoint from `tmpBit = carry[85]` for `fw ≤ 87`)
  pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC ++
  -- Restore `addOut` & measurement-uncompute `firstC`, `plus2F`, `minusF`, `routed` (`0` Tof!)
  [Instr.CX minusF addOut, Instr.CX dOut addOut,
   Instr.CX dOut tmpBit, Instr.CX addOut tmpBit, Instr.CX tmpBit (tgt.headD 0)] ++
  andUncompute (tgt.headD 0) tmpBit firstC ++
  [Instr.CX tmpBit (tgt.headD 0), Instr.CX dOut tmpBit, Instr.CX addOut tmpBit,
   Instr.CX minusF plus2F, Instr.CX routed plus2F] ++
  andUncompute routed sign minusF ++
  [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++
  andUncompute dOut tmpBit routed ++
  [Instr.CX addOut tmpBit, Instr.CX sign tmpBit] ++
  -- Clear `dOut = tgt[0] ^^ sign ^^ src[0] ^^ addOut` (`0` Tof!)
  [Instr.CX (tgt.headD 0) dOut, Instr.CX sign dOut, Instr.CX (src.headD 0) dOut, Instr.CX addOut dOut] ++
  -- Erase `addOut` via top-`fk` compare `(tgt, src)` (uses `routed` as clean `cin0`)
  compareLt none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut ++
  -- Undo complement
  ctrlNotReg sign tgt

private theorem getLastD_mem_of_pos_gen {α : Type*} (d : α) (l : List α) (h : 0 < l.length) :
    l.getLastD d ∈ l := by
  induction l generalizing d with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons y ys => exact List.mem_cons_of_mem x (ih x (by simp))

private theorem getLastD_mem_of_pos {α : Type*} [Inhabited α] (l : List α) (h : 0 < l.length) :
    l.getLastD default ∈ l :=
  getLastD_mem_of_pos_gen default l h

private theorem getLastD_not_mem_take_gen {α : Type*} (d : α) (l : List α) (k : Nat)
    (hnd : l.Nodup) (hk : k < l.length) : l.getLastD d ∉ l.take k := by
  induction l generalizing d k with
  | nil => simp at hk
  | cons x xs ih =>
    cases xs with
    | nil => cases k with | zero => simp | succ _ => simp at hk
    | cons y ys =>
      cases k with
      | zero => simp
      | succ k' =>
        have hmem : (y :: ys).getLastD x ∈ y :: ys := getLastD_mem_of_pos_gen x (y :: ys) (by simp)
        change (y :: ys).getLastD x ∉ x :: (y :: ys).take k'
        rw [List.mem_cons, not_or]
        exact ⟨fun e => (List.nodup_cons.mp hnd).1 (e ▸ hmem),
          ih x k' (List.nodup_cons.mp hnd).2 (by simp at hk ⊢; omega)⟩

private theorem getLastD_not_mem_take {α : Type*} [Inhabited α] (l : List α) (k : Nat)
    (hnd : l.Nodup) (hk : k < l.length) : l.getLastD default ∉ l.take k :=
  getLastD_not_mem_take_gen default l k hnd hk

theorem pmDoubleAdd_counts (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (sign : Wire) (src tgt carry : List Wire) (addOut dOut routed minusF plus2F firstC : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86) :
    toffoliCount (pmDoubleAdd ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) =
      256 + 2 * ck + 3 + (fw - 2) + fk ∧
    measurementCount (pmDoubleAdd ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) =
      256 + 2 * ck + 3 + (fw - 2) + fk := by
  have hrot := rotate_counts (tgt ++ [dOut])
  have hnot := ctrlNotReg_counts sign tgt
  have hadd := wChunkedAdd3_counts src tgt carry routed minusF plus2F firstC addOut ck hs ht hc hck
  have hfold := pmFoldSelected_counts (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC
    (by simp [ht]; omega) (by simp [ht, hc]; omega)
  have hcmp := compareLt_counts none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut
    (by simp [ht, hs]) (by simp [hs, hc]; omega)
  simp only [pmDoubleAdd, toffoliCount_append, measurementCount_append,
    hrot.2.2.1, hrot.2.2.2, hnot.1, hnot.2, hadd.1, hadd.2, hfold.1, hfold.2, hcmp.1, hcmp.2.1,
    (andCompute_counts _ _ _).1, (andCompute_counts _ _ _).2,
    (andUncompute_counts _ _ _).1, (andUncompute_counts _ _ _).2,
    toffoliCount, measurementCount, List.length_take, List.length_drop, hs, ht, hc,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Nat.min_eq_left (show fw ≤ 256 by omega), Nat.min_eq_left (show fk ≤ 256 by omega),
    Nat.min_eq_left (show fw - 2 ≤ 86 by omega), Nat.min_eq_left (show fk ≤ 86 by omega)]
  omega

theorem pmDoubleAdd_slots (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (sign : Wire) (src tgt carry : List Wire) (addOut dOut routed minusF plus2F firstC : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86) :
    ECDSAAdd.Challenge.gateSlots (pmDoubleAdd ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) ≤
      1286 + 24 * ck + 17 * fw + 12 * fk + 3088 + 771 + 50 := by
  have hrot := (rotate_slots (tgt ++ [dOut])).2
  have hnot := ctrlNotReg_slots sign tgt
  have hadd := wChunkedAdd3_slots src tgt carry routed minusF plus2F firstC addOut ck hs ht hc hck
  have hfold := pmFoldSelected_slots (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC
    (by simp [ht, hc]; omega)
  have hcmp := ECDSAAdd.Baselines.compareLt_gateSlots_le none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut
  simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton, ht, hs, hc,
    Nat.min_eq_left (show fw ≤ 256 by omega), Nat.min_eq_left (show fk ≤ 256 by omega),
    Nat.min_eq_left (show fw - 2 ≤ 86 by omega)] at hrot hnot hfold hcmp
  simp only [pmDoubleAdd, ECDSAAdd.Challenge.gateSlots_append, hnot, andCompute_slots, andUncompute_slots]
  let tmpBit := carry.getLastD 0
  have hx2 : ∀ a b c d : Wire, ECDSAAdd.Challenge.gateSlots [Instr.CX a b, Instr.CX c d] = 2 := fun _ _ _ _ => rfl
  have hx4 : ∀ a b c d e f g h : Wire, ECDSAAdd.Challenge.gateSlots [Instr.CX a b, Instr.CX c d, Instr.CX e f, Instr.CX g h] = 4 := fun _ _ _ _ _ _ _ _ => rfl
  have hx5 : ∀ a b c d e f g h i j : Wire, ECDSAAdd.Challenge.gateSlots [Instr.CX a b, Instr.CX c d, Instr.CX e f, Instr.CX g h, Instr.CX i j] = 5 := fun _ _ _ _ _ _ _ _ _ _ => rfl
  simp only [hx2, hx4, hx5]
  omega

theorem pmDoubleAdd_physical (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (sign : Wire) (src tgt carry : List Wire) (addOut dOut routed minusF plus2F firstC : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86)
    (hnd : (sign :: addOut :: dOut :: routed :: minusF :: plus2F :: firstC :: (src ++ tgt ++ carry)).Nodup) :
    GatePhysical (pmDoubleAdd ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) := by
  have hcnt := List.nodup_iff_count.mp hnd
  let tmpBit := carry.getLastD 0
  have htmp_mem : tmpBit ∈ carry := getLastD_mem_of_pos carry (by omega)
  have ht0_mem : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
  have hs0_mem : src.headD 0 ∈ src := by cases src with | nil => simp at hs | cons b _ => exact List.mem_cons_self
  have hnd_car : carry.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have htmp_ne_head (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC]) : u ≠ tmpBit := fun e => by
    have h1 := List.count_pos_iff.mpr htmp_mem; rw [← e] at h1; have h2 := hcnt u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
  have ht0_ne_tmp : tgt.headD 0 ≠ tmpBit := fun e => by
    have h1 := List.count_pos_iff.mpr ht0_mem; rw [e] at h1
    have h2 := List.count_pos_iff.mpr htmp_mem; have h3 := hcnt tmpBit
    simp only [List.count_cons, List.count_append] at h3; omega
  have ht0_ne_head (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC]) : tgt.headD 0 ≠ u := fun e => by
    have h1 := List.count_pos_iff.mpr ht0_mem; rw [e] at h1; have h2 := hcnt u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
  have hs0_ne_d : src.headD 0 ≠ dOut := fun e => by
    have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1; have h2 := hcnt dOut
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsign_not_tgt : sign ∉ tgt := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt sign
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd_rot : (tgt ++ [dOut]).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_add : (routed :: minusF :: plus2F :: firstC :: addOut :: (src ++ tgt ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_fold : (addOut :: plus2F :: minusF :: firstC :: (tgt.take fw ++ carry.take (fw - 2))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.take_sublist fw tgt).count_le u
    have hc1 := (List.take_sublist (fw - 2) carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_cmp : (addOut :: routed :: (tgt.drop (256 - fk) ++ src.drop (256 - fk) ++ carry.take fk)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.drop_sublist (256 - fk) tgt).count_le u
    have hs1 := (List.drop_sublist (256 - fk) src).count_le u
    have hc1 := (List.take_sublist fk carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hd_dr : dOut ≠ routed := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rs : routed ≠ sign := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rm : routed ≠ minusF := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sm : sign ≠ minusF := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rp2 : routed ≠ plus2F := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_mp2 : minusF ≠ plus2F := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_da : dOut ≠ addOut := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ma : minusF ≠ addOut := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sd : sign ≠ dOut := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hnd_t0_fc : [tgt.headD 0, tmpBit, firstC].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, true_and, and_true, ← ne_eq,
      ht0_ne_tmp, ht0_ne_head firstC (by simp), (htmp_ne_head firstC (by simp)).symm]
  simp only [pmDoubleAdd, gatePhysical_append, and_assoc]
  refine ⟨
    (PMFusedCells.rotate_physical (tgt ++ [dOut]) hnd_rot).2,
    ctrlNotReg_physical sign tgt hsign_not_tgt,
    wChunkedAdd3_physical src tgt carry routed minusF plus2F firstC addOut ck hnd_add,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head sign (by simp); exact htmp_ne_head addOut (by simp),
    andCompute_physical dOut tmpBit routed (by simp [htmp_ne_head dOut (by simp), hd_dr, (htmp_ne_head routed (by simp)).symm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head addOut (by simp); exact htmp_ne_head sign (by simp),
    andCompute_physical routed sign minusF (by simp [hd_rs, hd_rm, hd_sm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact hd_rp2; exact hd_mp2,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head dOut (by simp); exact htmp_ne_head addOut (by simp),
    andCompute_physical (tgt.headD 0) tmpBit firstC hnd_t0_fc,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head addOut (by simp); exact htmp_ne_head dOut (by simp),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact hd_da; exact hd_ma,
    pmFoldSelected_physical (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC hnd_fold,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl; exact hd_ma; exact hd_da; exact htmp_ne_head dOut (by simp); exact htmp_ne_head addOut (by simp); exact ht0_ne_tmp.symm,
    andUncompute_physical (tgt.headD 0) tmpBit firstC hnd_t0_fc,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl; exact ht0_ne_tmp.symm; exact htmp_ne_head dOut (by simp); exact htmp_ne_head addOut (by simp); exact hd_mp2; exact hd_rp2,
    andUncompute_physical routed sign minusF (by simp [hd_rs, hd_rm, hd_sm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head sign (by simp); exact htmp_ne_head addOut (by simp),
    andUncompute_physical dOut tmpBit routed (by simp [htmp_ne_head dOut (by simp), hd_dr, (htmp_ne_head routed (by simp)).symm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head addOut (by simp); exact htmp_ne_head sign (by simp),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; exact ht0_ne_head dOut (by simp); exact hd_sd; exact hs0_ne_d; exact hd_da.symm,
    YBlinding.compareLt_physical none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut hnd_cmp (by simp),
    ctrlNotReg_physical sign tgt hsign_not_tgt⟩

theorem pmDoubleAdd_wires (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (sign : Wire) (src tgt carry : List Wire) (addOut dOut routed minusF plus2F firstC : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86) :
    ECDSAAdd.wires (pmDoubleAdd ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) ⊆
      (sign :: addOut :: dOut :: routed :: minusF :: plus2F :: firstC :: (src ++ tgt ++ carry)).toFinset := by
  have htmp_mem : carry.getLastD 0 ∈ carry := getLastD_mem_of_pos carry (by omega)
  have ht0_mem : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
  have hs0_mem : src.headD 0 ∈ src := by cases src with | nil => simp at hs | cons b _ => exact List.mem_cons_self
  have hrot := (PMFusedCells.rotate_wires (tgt ++ [dOut])).2
  have hnot := ctrlNotReg_wires sign tgt
  have hadd := wChunkedAdd3_wires src tgt carry routed minusF plus2F firstC addOut ck hs ht hc hck
  have hfold := pmFoldSelected_wires (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC
  have hcmp := (ECDSAAdd.Arithmetic.compareLt_wires none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut
    (by simp [ht, hs]) (by simp [hs, hc]; omega)).1
  intro u hu
  simp only [pmDoubleAdd, ECDSAAdd.wires_append, Finset.mem_union, or_assoc] at hu
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have := hrot h; simp at this ⊢; tauto
  · have := hnot h; simp at this ⊢; tauto
  · have := hadd h; simp at this ⊢; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · have := andCompute_wires dOut _ routed h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · have := andCompute_wires routed sign minusF h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · have := andCompute_wires (tgt.headD 0) _ firstC h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, htmp_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := hfold h
    have ht1 : u ∈ tgt.take fw → u ∈ tgt := List.mem_of_mem_take
    have hc1 : u ∈ carry.take (fw - 2) → u ∈ carry := List.mem_of_mem_take
    simp at this ⊢; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, htmp_mem, true_or, or_true]
  · have := andUncompute_wires (tgt.headD 0) _ firstC h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, htmp_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, htmp_mem, true_or, or_true]
  · have := andUncompute_wires routed sign minusF h; simp at this ⊢; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · have := andUncompute_wires dOut _ routed h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, hs0_mem, true_or, or_true]
  · rw [hcmp] at h
    have ht1 : u ∈ tgt.drop (256 - fk) → u ∈ tgt := List.mem_of_mem_drop
    have hs1 : u ∈ src.drop (256 - fk) → u ∈ src := List.mem_of_mem_drop
    have hc1 : u ∈ carry.take fk → u ∈ carry := List.mem_of_mem_take
    simp at h ⊢; tauto
  · have := hnot h; simp at this ⊢; tauto

/-- Goodness predicate for `pmDoubleAdd` on `(T, S) ∈ [0, p)^2` with sign bit `sign`. -/
def GoodPMDoubleAdd (ck fk fw : Nat) (sign : Bool) (T S : Nat) : Prop :=
  let Tdbl := (2 * T) % 2 ^ 256
  let T1 := if sign then 2 ^ 256 - 1 - Tdbl else Tdbl
  let sumLo := (T1 + S) % 2 ^ 256
  GoodChunkedAdd3 ck T1 ∧
  cNat ≤ sumLo % 2 ^ fw ∧ sumLo % 2 ^ fw + 2 * cNat < 2 ^ fw ∧
  cNat ≤ sumLo ∧ sumLo + 2 * cNat < 2 ^ 256 ∧
  cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256

/-- Parametric integer arithmetic theorem for all 8 `(sign, dOut, addOut)` cases of `pmDoubleAdd`
    (abstracted over `(pMod, cMod, M)` to avoid kernel reduction of `2^256`!). -/
private theorem pmDoubleAdd_mod_exact_gen (pMod cMod M : Nat)
    (hM : pMod + cMod = 2 * M) (hc_odd : cMod % 2 = 1) (hc_pos : 0 < cMod) (hM_lo : 2 * cMod < M)
    (sign : Bool) (T S : Nat) (hT : T < pMod) (hS : S < pMod)
    (hsum_lo : cMod ≤ ((if sign then 2 * M - 1 - (2 * T) % (2 * M) else (2 * T) % (2 * M)) + S) % (2 * M))
    (hsum_hi : ((if sign then 2 * M - 1 - (2 * T) % (2 * M) else (2 * T) % (2 * M)) + S) % (2 * M) + 2 * cMod < 2 * M) :
    let dOut := decide (M ≤ T)
    let Tdbl := (2 * T) % (2 * M)
    let T1 := if sign then 2 * M - 1 - Tdbl else Tdbl
    let sumLo := (T1 + S) % (2 * M)
    let addOut := decide (2 * M ≤ T1 + S)
    let routed := dOut && (sign ^^ addOut)
    let minusF := routed && sign
    let plus2F := routed ^^ minusF
    let plusF := addOut ^^ dOut ^^ minusF
    let xFold := if plusF then sumLo + cMod else if plus2F then sumLo + 2 * cMod else if minusF then sumLo - cMod else sumLo
    let xOut := if sign then 2 * M - 1 - xFold else xFold
    (plusF.toNat + plus2F.toNat + minusF.toNat ≤ 1) ∧
    (xFold < 2 * M) ∧
    ((decide (xFold % 2 = 1) ^^ sign ^^ decide (S % 2 = 1) ^^ addOut) = dOut) ∧
    (xOut = (2 * T + if sign then pMod - S else S) % pMod) := by
  have h2M_pos : 0 < 2 * M := by omega
  dsimp only
  set dOut := decide (M ≤ T)
  set Tdbl := (2 * T) % (2 * M)
  set T1 := if sign then 2 * M - 1 - Tdbl else Tdbl
  set sumLo := (T1 + S) % (2 * M)
  set addOut := decide (2 * M ≤ T1 + S)
  have hTdbl_eq : 2 * T = Tdbl + 2 * M * dOut.toNat := by
    cases hd : dOut
    · simp only [dOut, decide_eq_false_iff_not, not_le] at hd
      simp [Tdbl, Nat.mod_eq_of_lt (show 2 * T < 2 * M by omega)]
    · simp only [dOut, decide_eq_true_eq] at hd
      have hsub : (2 * T) % (2 * M) = 2 * T - 2 * M := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [Tdbl, hsub, Bool.toNat_true, Nat.mul_one]; omega
  have hTdbl_even : Tdbl % 2 = 0 := by
    cases hd : dOut <;> simp only [hd, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one] at hTdbl_eq <;> omega
  have hTdbl_lt : Tdbl < 2 * M := Nat.mod_lt _ h2M_pos
  have hT1_lt : T1 < 2 * M := by dsimp only [T1]; split_ifs <;> omega
  change cMod ≤ sumLo at hsum_lo
  change sumLo + 2 * cMod < 2 * M at hsum_hi
  have hsum_eq : T1 + S = sumLo + 2 * M * addOut.toNat := by
    cases ha : addOut
    · simp only [addOut, decide_eq_false_iff_not, not_le] at ha
      simp [sumLo, Nat.mod_eq_of_lt ha]
    · simp only [addOut, decide_eq_true_eq] at ha
      have hsub : (T1 + S) % (2 * M) = T1 + S - 2 * M := by
        rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega)]
      simp only [sumLo, hsub, Bool.toNat_true, Nat.mul_one]; omega
  have hpar_check (sg' ad' do' : Bool) (xf : Nat) (hxf_par : xf % 2 = (S % 2 + (sg' ^^ ad' ^^ do').toNat) % 2) :
      ((decide (xf % 2 = 1) ^^ sg' ^^ decide (S % 2 = 1) ^^ ad') = do') := by
    have hS2 : S % 2 = 0 ∨ S % 2 = 1 := by omega
    have hx2 : xf % 2 = 0 ∨ xf % 2 = 1 := by omega
    rcases hS2 with hS2 | hS2 <;> rcases hx2 with hx2 | hx2 <;> cases sg' <;> cases ad' <;> cases do' <;>
      simp_all
  cases hsi : sign <;> cases hd : dOut <;> cases ha : addOut
  · simp only [hsi, hd, ha, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hTdbl_eq hsum_eq ⊢
    have hT1_d : T1 = Tdbl := by simp [T1, hsi]
    have hsum_val : 2 * T + S = sumLo := by omega
    refine ⟨by omega, Nat.mod_lt _ h2M_pos, by simpa using hpar_check false false false sumLo (by simp; omega), ?_⟩
    rw [hsum_val, Nat.mod_eq_of_lt (by omega)]
  · simp only [hsi, hd, ha, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hTdbl_eq hsum_eq ⊢
    have hT1_d : T1 = Tdbl := by simp [T1, hsi]
    have hsum_val : 2 * T + S = sumLo + 2 * M := by omega
    refine ⟨by omega, by omega, by simpa using hpar_check false true false (sumLo + cMod) (by simp; omega), ?_⟩
    rw [hsum_val, Nat.mod_eq_sub_mod (by omega), show sumLo + 2 * M - pMod = sumLo + cMod by omega,
      Nat.mod_eq_of_lt (by omega)]
  · simp only [hsi, hd, ha, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hTdbl_eq hsum_eq ⊢
    have hT1_d : T1 = Tdbl := by simp [T1, hsi]
    have hsum_val : 2 * T + S = sumLo + 2 * M := by omega
    refine ⟨by omega, by omega, by simpa using hpar_check false false true (sumLo + cMod) (by simp; omega), ?_⟩
    rw [hsum_val, Nat.mod_eq_sub_mod (by omega), show sumLo + 2 * M - pMod = sumLo + cMod by omega,
      Nat.mod_eq_of_lt (by omega)]
  · simp only [hsi, hd, ha, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hTdbl_eq hsum_eq ⊢
    have hT1_d : T1 = Tdbl := by simp [T1, hsi]
    have hsum_val : 2 * T + S = sumLo + 2 * (2 * M) := by omega
    refine ⟨by omega, by omega, by simpa using hpar_check false true true (sumLo + 2 * cMod) (by simp; omega), ?_⟩
    rw [hsum_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
      show sumLo + 2 * (2 * M) - pMod - pMod = sumLo + 2 * cMod by omega, Nat.mod_eq_of_lt (by omega)]
  · simp only [hsi, hd, ha, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hTdbl_eq hsum_eq ⊢
    have hT1_d : T1 = 2 * M - 1 - Tdbl := by simp [T1, hsi]
    have hge : S ≤ 2 * T ∧ sumLo = 2 * M - 1 - (2 * T - S) := by omega
    refine ⟨by omega, Nat.mod_lt _ h2M_pos, by simpa using hpar_check true false false sumLo (by simp; omega), ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), show 2 * T + (pMod - S) - pMod = 2 * T - S by omega,
      Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [hsi, hd, ha, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hTdbl_eq hsum_eq ⊢
    have hT1_d : T1 = 2 * M - 1 - Tdbl := by simp [T1, hsi]
    have hlt : 2 * T < S ∧ sumLo = S - 2 * T - 1 := by omega
    refine ⟨by omega, by omega, by simpa using hpar_check true true false (sumLo + cMod) (by simp; omega), ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [hsi, hd, ha, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hTdbl_eq hsum_eq ⊢
    have hT1_d : T1 = 2 * M - 1 - Tdbl := by simp [T1, hsi]
    have hge : S ≤ Tdbl ∧ sumLo = 2 * M - 1 - (Tdbl - S) := by omega
    refine ⟨by omega, by omega, by simpa using hpar_check true false true (sumLo - cMod) (by simp; omega), ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
      show 2 * T + (pMod - S) - pMod - pMod = Tdbl - S + cMod by omega,
      Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [hsi, hd, ha, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hTdbl_eq hsum_eq ⊢
    have hT1_d : T1 = 2 * M - 1 - Tdbl := by simp [T1, hsi]
    have hlt : Tdbl < S ∧ sumLo = S - Tdbl - 1 := by omega
    refine ⟨by omega, Nat.mod_lt _ h2M_pos, by simpa using hpar_check true true true sumLo (by simp; omega), ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), show 2 * T + (pMod - S) - pMod = 2 * M - (S - Tdbl) by omega,
      Nat.mod_eq_of_lt (by omega)]; omega

/-- Exact integer arithmetic theorem for all 8 `(sign, dOut, addOut)` cases of `pmDoubleAdd`! -/
theorem pmDoubleAdd_mod_exact (sign : Bool) (T S : Nat) (hT : T < ECDSAAdd.p) (hS : S < ECDSAAdd.p)
    (hsum_lo : cNat ≤ ((if sign then 2 ^ 256 - 1 - (2 * T) % 2 ^ 256 else (2 * T) % 2 ^ 256) + S) % 2 ^ 256)
    (hsum_hi : ((if sign then 2 ^ 256 - 1 - (2 * T) % 2 ^ 256 else (2 * T) % 2 ^ 256) + S) % 2 ^ 256 + 2 * cNat < 2 ^ 256) :
    let dOut := decide (2 ^ 255 ≤ T)
    let Tdbl := (2 * T) % 2 ^ 256
    let T1 := if sign then 2 ^ 256 - 1 - Tdbl else Tdbl
    let sumLo := (T1 + S) % 2 ^ 256
    let addOut := decide (2 ^ 256 ≤ T1 + S)
    let routed := dOut && (sign ^^ addOut)
    let minusF := routed && sign
    let plus2F := routed ^^ minusF
    let plusF := addOut ^^ dOut ^^ minusF
    let xFold := if plusF then sumLo + cNat else if plus2F then sumLo + 2 * cNat else if minusF then sumLo - cNat else sumLo
    let xOut := if sign then 2 ^ 256 - 1 - xFold else xFold
    (plusF.toNat + plus2F.toNat + minusF.toNat ≤ 1) ∧
    (xFold < 2 ^ 256) ∧
    ((decide (xFold % 2 = 1) ^^ sign ^^ decide (S % 2 = 1) ^^ addOut) = dOut) ∧
    (xOut = (2 * T + if sign then ECDSAAdd.p - S else S) % ECDSAAdd.p) := by
  have h256 : 2 * 2 ^ 255 = 2 ^ 256 := by rw [← pow_succ']
  have hM_lo : 2 * cNat < 2 ^ 255 := by
    have h35 : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
    exact h35.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  simpa only [h256] using pmDoubleAdd_mod_exact_gen ECDSAAdd.p cNat (2 ^ 255)
    (h256.symm ▸ p_add_cNat) (by unfold cNat; decide) (by unfold cNat; decide) hM_lo
    sign T S hT hS (h256.symm ▸ hsum_lo) (h256.symm ▸ hsum_hi)

attribute [local irreducible] ECDSAAdd.run

/-- Exact functional specification of `pmDoubleAdd` under `GoodPMDoubleAdd`! -/
theorem pmDoubleAdd_correct (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (sign : Wire) (src tgt carry : List Wire) (addOut dOut routed minusF plus2F firstC : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 86)
    (hnd : (sign :: addOut :: dOut :: routed :: minusF :: plus2F :: firstC :: (src ++ tgt ++ carry)).Nodup)
    (s : State) (m : List Bool)
    (hS_lt : ECDSAAdd.regValue src s.basis < ECDSAAdd.p)
    (hT_lt : ECDSAAdd.regValue tgt s.basis < ECDSAAdd.p)
    (hao0 : s.basis addOut = false) (hdo0 : s.basis dOut = false) (hro0 : s.basis routed = false)
    (hmf0 : s.basis minusF = false) (hp20 : s.basis plus2F = false) (hfc0 : s.basis firstC = false)
    (hcar0 : ∀ w ∈ carry, s.basis w = false)
    (hgood : GoodPMDoubleAdd ck fk fw (s.basis sign) (ECDSAAdd.regValue tgt s.basis) (ECDSAAdd.regValue src s.basis)) :
    let res := run (pmDoubleAdd ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ tgt → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue tgt res.basis =
      (2 * ECDSAAdd.regValue tgt s.basis + if s.basis sign then ECDSAAdd.p - ECDSAAdd.regValue src s.basis else ECDSAAdd.regValue src s.basis) % ECDSAAdd.p := by
  have hcnt := List.nodup_iff_count.mp hnd
  let tmpBit := carry.getLastD 0
  have htmp_mem : tmpBit ∈ carry := getLastD_mem_of_pos carry (by omega)
  have hnd_car : carry.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have htmp_not_fold : tmpBit ∉ carry.take (fw - 2) := getLastD_not_mem_take carry (fw - 2) hnd_car (by omega)
  have htmp_not_cmp : tmpBit ∉ carry.take fk := getLastD_not_mem_take carry fk hnd_car (by omega)
  set T := ECDSAAdd.regValue tgt s.basis
  set S := ECDSAAdd.regValue src s.basis
  set sg := s.basis sign
  set dB := decide (2 ^ 255 ≤ T)
  set Tdbl := (2 * T) % 2 ^ 256
  set T1 := if sg then 2 ^ 256 - 1 - Tdbl else Tdbl
  set sumLo := (T1 + S) % 2 ^ 256
  set aB := decide (2 ^ 256 ≤ T1 + S)
  set rB := dB && (sg ^^ aB)
  set mFB := rB && sg
  set p2FB := rB ^^ mFB
  set pFB := aB ^^ dB ^^ mFB
  set s0B := decide (S % 2 = 1)
  set b0B := sg ^^ s0B
  set fcB := b0B && (dB ^^ aB)
  have hnot_tgt (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC] ∨ u ∈ src ∨ u ∈ carry) : u ∉ tgt := fun hmt => by
    have h1 := List.count_pos_iff.mpr hmt; have h2 := hcnt u
    rcases hu with hu | hu | hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
  have hne_pair (u v : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC, tmpBit]) :
      u ≠ v → v ≠ u := Ne.symm
  have htmp_ne (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC]) : u ≠ tmpBit := fun e => by
    have h1 := List.count_pos_iff.mpr htmp_mem; rw [← e] at h1; have h2 := hcnt u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
  have ht0_mem : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
  have hs0_mem : src.headD 0 ∈ src := by cases src with | nil => simp at hs | cons b _ => exact List.mem_cons_self
  have ht0_ne (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC]) : tgt.headD 0 ≠ u := fun e =>
    hnot_tgt u (Or.inl hu) (e ▸ ht0_mem)
  have ht0_ne_tmp : tgt.headD 0 ≠ tmpBit := fun e => hnot_tgt tmpBit (Or.inr (Or.inr htmp_mem)) (e ▸ ht0_mem)
  have hs0_ne_d : src.headD 0 ≠ dOut := fun e => by
    have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1; have h2 := hcnt dOut
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hd_sa : sign ≠ addOut := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sd : sign ≠ dOut := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sr : sign ≠ routed := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sm : sign ≠ minusF := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sp2 : sign ≠ plus2F := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sfc : sign ≠ firstC := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ad : addOut ≠ dOut := by intro e; subst e; have := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ar : addOut ≠ routed := by intro e; subst e; have := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_am : addOut ≠ minusF := by intro e; subst e; have := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ap2 : addOut ≠ plus2F := by intro e; subst e; have := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_afc : addOut ≠ firstC := by intro e; subst e; have := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_dr : dOut ≠ routed := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_dm : dOut ≠ minusF := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_dp2 : dOut ≠ plus2F := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_dfc : dOut ≠ firstC := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rm : routed ≠ minusF := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rp2 : routed ≠ plus2F := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rfc : routed ≠ firstC := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_mp2 : minusF ≠ plus2F := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_mfc : minusF ≠ firstC := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_p2fc : plus2F ≠ firstC := by intro e; subst e; have := hcnt plus2F; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  -- Split into 8 phases
  let P1 := rotateLeft (tgt ++ [dOut])
  let P2 := ctrlNotReg sign tgt
  let P3 := wChunkedAdd3 src tgt carry routed minusF plus2F firstC addOut ck
  let P4 := [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++ andCompute dOut tmpBit routed ++
    [Instr.CX addOut tmpBit, Instr.CX sign tmpBit] ++ andCompute routed sign minusF ++
    [Instr.CX routed plus2F, Instr.CX minusF plus2F, Instr.CX dOut tmpBit, Instr.CX addOut tmpBit] ++
    andCompute (tgt.headD 0) tmpBit firstC ++
    [Instr.CX addOut tmpBit, Instr.CX dOut tmpBit, Instr.CX dOut addOut, Instr.CX minusF addOut]
  let P5 := pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC
  let P6 := [Instr.CX minusF addOut, Instr.CX dOut addOut, Instr.CX dOut tmpBit, Instr.CX addOut tmpBit,
    Instr.CX tmpBit (tgt.headD 0)] ++ andUncompute (tgt.headD 0) tmpBit firstC ++
    [Instr.CX tmpBit (tgt.headD 0), Instr.CX dOut tmpBit, Instr.CX addOut tmpBit,
     Instr.CX minusF plus2F, Instr.CX routed plus2F] ++ andUncompute routed sign minusF ++
    [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++ andUncompute dOut tmpBit routed ++
    [Instr.CX addOut tmpBit, Instr.CX sign tmpBit,
     Instr.CX (tgt.headD 0) dOut, Instr.CX sign dOut, Instr.CX (src.headD 0) dOut, Instr.CX addOut dOut]
  let P7 := compareLt none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut
  let P8 := ctrlNotReg sign tgt
  have hpm_eq : pmDoubleAdd ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC =
      ((((((P1 ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) ++ P7) ++ P8 := by
    simp only [pmDoubleAdd, P1, P2, P3, P4, P5, P6, P7, P8, tmpBit, List.append_assoc, List.cons_append, List.nil_append]
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, run (p ++ q) r st = run q r2 (run p r1 st) := ⟨_, _, run_append p q r st⟩
  dsimp only
  rw [hpm_eq]
  obtain ⟨m17, m8, hr⟩ := hsplit _ _ m s; rw [hr]; clear hr
  obtain ⟨m16, m7, hr⟩ := hsplit _ _ m17 s; rw [hr]; clear hr
  obtain ⟨m15, m6, hr⟩ := hsplit _ _ m16 s; rw [hr]; clear hr
  obtain ⟨m14, m5, hr⟩ := hsplit _ _ m15 s; rw [hr]; clear hr
  obtain ⟨m13, m4, hr⟩ := hsplit _ _ m14 s; rw [hr]; clear hr
  obtain ⟨m12, m3, hr⟩ := hsplit _ _ m13 s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := hsplit _ _ m12 s; rw [hr]; clear hr
  obtain ⟨s1, hs1⟩ : ∃ st, run P1 m1 s = st := ⟨_, rfl⟩; rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ st, run P2 m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
  obtain ⟨s3, hs3⟩ : ∃ st, run P3 m3 s2 = st := ⟨_, rfl⟩; rw [hs3]
  obtain ⟨s4, hs4⟩ : ∃ st, run P4 m4 s3 = st := ⟨_, rfl⟩; rw [hs4]
  obtain ⟨s5, hs5⟩ : ∃ st, run P5 m5 s4 = st := ⟨_, rfl⟩; rw [hs5]
  obtain ⟨s6, hs6⟩ : ∃ st, run P6 m6 s5 = st := ⟨_, rfl⟩; rw [hs6]
  obtain ⟨s7, hs7⟩ : ∃ st, run P7 m7 s6 = st := ⟨_, rfl⟩; rw [hs7]
  obtain ⟨s8, hs8⟩ : ∃ st, run P8 m8 s7 = st := ⟨_, rfl⟩; rw [hs8]
  -- Phase 1: `startDoubling`
  have hnd_rot : (dOut :: tgt).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  obtain ⟨hp1, hfr1, hd1, hrv1⟩ := startDoubling_correct tgt dOut ht hnd_rot s m1 hdo0
  rw [hs1] at hp1 hfr1 hd1 hrv1
  -- Phase 2: `ctrlNotReg sign tgt`
  have hnd_not : (sign :: tgt).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  obtain ⟨hp2, hfr2, hrv2⟩ := ctrlNotReg_correct sign tgt hnd_not s1 m2
  rw [hs2] at hp2 hfr2 hrv2
  have hs1_sg : s1.basis sign = sg := hfr1 sign (hnot_tgt sign (by simp)) hd_sd
  rw [ht, hs1_sg, hrv1] at hrv2
  have hs2_out (q : Wire) (hqt : q ∉ tgt) (hqd : q ≠ dOut) : s2.basis q = s.basis q :=
    (hfr2 q hqt).trans (hfr1 q hqt hqd)
  have hs2_src : ECDSAAdd.regValue src s2.basis = S :=
    ECDSAAdd.Arithmetic.regValue_congr src _ _ (fun q hq => hs2_out q (hnot_tgt q (Or.inr (Or.inl hq))) (fun e => by
      have h1 := List.count_pos_iff.mpr hq; rw [e] at h1; have h2 := hcnt dOut
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega))
  -- Phase 3: `wChunkedAdd3`
  have hnd_add : (routed :: minusF :: plus2F :: firstC :: addOut :: (src ++ tgt ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  obtain ⟨hp3, hfr3, hrv3_snoc⟩ := wChunkedAdd3_correct src tgt carry routed minusF plus2F firstC addOut ck hs ht hc hck hnd_add s2 m3
    ((hs2_out routed (hnot_tgt routed (by simp)) hd_dr.symm).trans hro0)
    ((hs2_out minusF (hnot_tgt minusF (by simp)) hd_dm.symm).trans hmf0)
    ((hs2_out plus2F (hnot_tgt plus2F (by simp)) hd_dp2.symm).trans hp20)
    ((hs2_out firstC (hnot_tgt firstC (by simp)) hd_dfc.symm).trans hfc0)
    ((hs2_out addOut (hnot_tgt addOut (by simp)) hd_ad).trans hao0)
    (fun w hw => (hs2_out w (hnot_tgt w (Or.inr (Or.inr hw))) (fun e => by
      have h1 := List.count_pos_iff.mpr hw; rw [e] at h1; have h2 := hcnt dOut
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)).trans (hcar0 w hw))
    (hrv2.symm ▸ hgood.1)
  rw [hs3] at hp3 hfr3 hrv3_snoc
  rw [hs2_src, hrv2, Nat.add_comm S T1] at hrv3_snoc
  have hT1_lt_256 : T1 < 2 ^ 256 := by dsimp only [T1, Tdbl]; split_ifs <;> (have := Nat.mod_lt (2 * T) (Nat.two_pow_pos 256); omega)
  have hS_lt_256 : S < 2 ^ 256 := hS_lt.trans p_lt_two256
  obtain ⟨hrv3, ha3⟩ := regValue_snoc_split tgt addOut s3.basis ht (T1 + S) (by omega) hrv3_snoc
  have hs3_out (q : Wire) (hqt : q ∉ tgt) (hqa : q ≠ addOut) (hqd : q ≠ dOut) : s3.basis q = s.basis q :=
    (hfr3 q (by simp [hqt, hqa])).trans (hs2_out q hqt hqd)
  have hs3_d : s3.basis dOut = dB := (hfr3 dOut (by simp [hnot_tgt dOut (by simp), hd_ad.symm])).trans ((hfr2 dOut (hnot_tgt dOut (by simp))).trans hd1)
  have hs3_b0 : s3.basis (tgt.headD 0) = b0B := by
    rw [regValue_headD_parity tgt s3.basis (by omega), hrv3]
    have hTdbl_even : Tdbl % 2 = 0 := by omega
    have hT1_par : T1 % 2 = sg.toNat := by dsimp only [T1]; cases sg <;> simp <;> omega
    dsimp only [b0B, s0B]
    cases hsg : sg <;> cases hs2 : decide (S % 2 = 1) <;>
      (try simp at hs2) <;> simp [hsg] at hT1_par ⊢ <;> omega
  -- Phase 4: selector setup via standalone `pmDoubleAdd_selSetup_spec`
  have hnd9 : [tgt.headD 0, tmpBit, sign, addOut, dOut, routed, minusF, plus2F, firstC].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, true_and, and_true, ← ne_eq,
      ht0_ne_tmp, ht0_ne sign (by simp), ht0_ne addOut (by simp), ht0_ne dOut (by simp),
      ht0_ne routed (by simp), ht0_ne minusF (by simp), ht0_ne plus2F (by simp), ht0_ne firstC (by simp),
      (htmp_ne sign (by simp)).symm, (htmp_ne addOut (by simp)).symm, (htmp_ne dOut (by simp)).symm,
      (htmp_ne routed (by simp)).symm, (htmp_ne minusF (by simp)).symm, (htmp_ne plus2F (by simp)).symm, (htmp_ne firstC (by simp)).symm,
      hd_sa, hd_sd, hd_sr, hd_sm, hd_sp2, hd_sfc, hd_ad, hd_ar, hd_am, hd_ap2, hd_afc,
      hd_dr, hd_dm, hd_dp2, hd_dfc, hd_rm, hd_rp2, hd_rfc, hd_mp2, hd_mfc, hd_p2fc]
  have hs4_eval : s4.phase = s3.phase ∧
      (∀ q, q ≠ addOut → q ≠ routed → q ≠ minusF → q ≠ plus2F → q ≠ firstC → s4.basis q = s3.basis q) ∧
      s4.basis addOut = pFB ∧ s4.basis routed = rB ∧ s4.basis minusF = mFB ∧
      s4.basis plus2F = p2FB ∧ s4.basis firstC = fcB := by
    have h := pmDoubleAdd_selSetup_spec (tgt.headD 0) tmpBit sign addOut dOut routed minusF plus2F firstC hnd9 s3 m4 sg dB aB b0B
      hs3_b0
      ((hs3_out tmpBit (hnot_tgt tmpBit (Or.inr (Or.inr htmp_mem))) (htmp_ne addOut (by simp)).symm (htmp_ne dOut (by simp)).symm).trans (hcar0 tmpBit htmp_mem))
      (hs3_out sign (hnot_tgt sign (by simp)) hd_sa hd_sd)
      ha3 hs3_d
      ((hs3_out routed (hnot_tgt routed (by simp)) hd_ar.symm hd_dr.symm).trans hro0)
      ((hs3_out minusF (hnot_tgt minusF (by simp)) hd_am.symm hd_dm.symm).trans hmf0)
      ((hs3_out plus2F (hnot_tgt plus2F (by simp)) hd_ap2.symm hd_dp2.symm).trans hp20)
      ((hs3_out firstC (hnot_tgt firstC (by simp)) hd_afc.symm hd_dfc.symm).trans hfc0)
    dsimp only at h; rw [show run _ m4 s3 = s4 from hs4] at h; exact h
  -- Phase 5: `pmFoldSelected`
  have harith := pmDoubleAdd_mod_exact sg T S hT_lt hS_lt hgood.2.2.2.1 hgood.2.2.2.2.1
  have hnd_fold : (addOut :: plus2F :: minusF :: firstC :: (tgt.take fw ++ carry.take (fw - 2))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.take_sublist fw tgt).count_le u
    have hc1 := (List.take_sublist (fw - 2) carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs4_b0 : s4.basis ((tgt.take fw).headD 0) = b0B := by
    have hhead : (tgt.take fw).headD 0 = tgt.headD 0 := by cases tgt with | nil => simp at ht | cons b _ => cases fw with | zero => omega | succ _ => rfl
    rw [hhead]
    exact (hs4_eval.2.1 _ (ht0_ne addOut (by simp)) (ht0_ne routed (by simp)) (ht0_ne minusF (by simp))
      (ht0_ne plus2F (by simp)) (ht0_ne firstC (by simp))).trans hs3_b0
  have hs4_car : ∀ w ∈ carry.take (fw - 2), s4.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne (u : Wire) (hu : u ∈ [addOut, dOut, routed, minusF, plus2F, firstC]) : w ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs4_eval.2.1 w (hne addOut (by simp)) (hne routed (by simp)) (hne minusF (by simp)) (hne plus2F (by simp)) (hne firstC (by simp))).trans
      ((hs3_out w (hnot_tgt w (Or.inr (Or.inr hwc))) (hne addOut (by simp)) (hne dOut (by simp))).trans (hcar0 w hwc))
  have hs4_fc_eq : s4.basis firstC = (s4.basis ((tgt.take fw).headD 0) && (s4.basis addOut ^^ s4.basis minusF)) := by
    rw [hs4_eval.2.2.2.2.2.2, hs4_b0, hs4_eval.2.2.1, hs4_eval.2.2.2.2.1]
    dsimp only [fcB, b0B, pFB, mFB, rB]
    cases sg <;> cases dB <;> cases aB <;> cases s0B <;> rfl
  obtain ⟨hp5, hfr5, hrv5⟩ := pmFoldSelected_correct (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC
    (by simp [ht]; omega) (by simp [ht, hc]; omega) hnd_fold s4 m5
    (by rw [hs4_eval.2.2.1, hs4_eval.2.2.2.2.2.1, hs4_eval.2.2.2.2.1]; exact harith.1)
    hs4_car hs4_fc_eq
  rw [hs5] at hp5 hfr5 hrv5
  set xFold := if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo
  have hs4_tgt : ECDSAAdd.regValue tgt s4.basis = sumLo := by
    dsimp only [sumLo]; rw [← hrv3]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hs4_eval.2.1 q (fun e => hnot_tgt addOut (by simp) (e ▸ hq)) (fun e => hnot_tgt routed (by simp) (e ▸ hq))
      (fun e => hnot_tgt minusF (by simp) (e ▸ hq)) (fun e => hnot_tgt plus2F (by simp) (e ▸ hq))
      (fun e => hnot_tgt firstC (by simp) (e ▸ hq))
  have hnd_tgt : tgt.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs5_tgt : ECDSAAdd.regValue tgt s5.basis = xFold := by
    have hsp4 := regValue_take_drop tgt fw s4.basis (by omega)
    have hhi_same : ECDSAAdd.regValue (tgt.drop fw) s5.basis = ECDSAAdd.regValue (tgt.drop fw) s4.basis := by
      apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      apply hfr5 q; intro hmt
      have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hmt
      have h3 := List.nodup_iff_count.mp hnd_tgt q
      have h4 : tgt.count q = (tgt.take fw).count q + (tgt.drop fw).count q := by
        conv_lhs => rw [← List.take_append_drop fw tgt]; rw [List.count_append]
      omega
    have hlo_val : ECDSAAdd.regValue (tgt.take fw) s5.basis =
        (sumLo % 2 ^ fw + foldDelta fw pFB p2FB mFB) % 2 ^ fw := by
      rw [hrv5, hsp4.1, hs4_tgt, hs4_eval.2.2.1, hs4_eval.2.2.2.2.2.1, hs4_eval.2.2.2.2.1,
        List.length_take, ht, Nat.min_eq_left (by omega)]
    have hhi_val : ECDSAAdd.regValue (tgt.drop fw) s5.basis = sumLo / 2 ^ fw := by
      rw [hhi_same, hsp4.2, hs4_tgt]
    have hrec_full : ECDSAAdd.regValue tgt s5.basis =
        ECDSAAdd.regValue (tgt.take fw) s5.basis + 2 ^ fw * ECDSAAdd.regValue (tgt.drop fw) s5.basis := by
      conv_lhs => rw [← List.take_append_drop fw tgt]
      rw [regValue_append, List.length_take, ht, Nat.min_eq_left (by omega)]
    rw [hrec_full, hlo_val, hhi_val]
    have hc_lt_fw : 2 * cNat < 2 ^ fw := by
      have h35 : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
      exact h35.trans_le (Nat.pow_le_pow_right (by decide) hfw_lo)
    exact foldDelta_recombine sumLo fw pFB p2FB mFB hgood.2.1 hgood.2.2.1 hc_lt_fw
  have hs5_b0 : s5.basis (tgt.headD 0) = decide (xFold % 2 = 1) := by
    rw [regValue_headD_parity tgt s5.basis (by omega), hs5_tgt]
  -- Phase 6: uncompute `firstC, plus2F, minusF, routed` and clear `dOut ← false`, restore `addOut ← aB`!
  have hs5_not_tgt (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC] ∨ u ∈ src ∨ u = tmpBit) :
      s5.basis u = s4.basis u := by
    apply hfr5 u; intro hm
    rcases hu with hu | hu | rfl
    · exact hnot_tgt u (Or.inl hu) (List.mem_of_mem_take hm)
    · exact hnot_tgt u (Or.inr (Or.inl hu)) (List.mem_of_mem_take hm)
    · exact hnot_tgt tmpBit (Or.inr (Or.inr htmp_mem)) (List.mem_of_mem_take hm)
  have hs5_src : ECDSAAdd.regValue src s5.basis = S := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hne (u : Wire) (hu : u ∈ [addOut, dOut, routed, minusF, plus2F, firstC]) : q ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs5_not_tgt q (Or.inr (Or.inl hq))).trans
      ((hs4_eval.2.1 q (hne addOut (by simp)) (hne routed (by simp)) (hne minusF (by simp)) (hne plus2F (by simp)) (hne firstC (by simp))).trans
        (hs3_out q (hnot_tgt q (Or.inr (Or.inl hq))) (hne addOut (by simp)) (hne dOut (by simp))))
  have hs5_s0 : s5.basis (src.headD 0) = s0B := by
    rw [regValue_headD_parity src s5.basis (by omega), hs5_src]
  have hb0_rel : decide (xFold % 2 = 1) = ((sg ^^ s0B) ^^ (dB ^^ aB)) := by
    have h1 : (decide (xFold % 2 = 1) ^^ sg ^^ s0B ^^ aB) = dB := harith.2.2.1
    revert h1; generalize decide (xFold % 2 = 1) = bx; generalize sg = bsg; generalize s0B = bs0; generalize aB = ba; generalize dB = bd
    cases bx <;> cases bsg <;> cases bs0 <;> cases ba <;> cases bd <;> decide
  have hnd10 : [tgt.headD 0, src.headD 0, tmpBit, sign, addOut, dOut, routed, minusF, plus2F, firstC].Nodup := by
    have hs0_ne_t0 : tgt.headD 0 ≠ src.headD 0 := fun e => hnot_tgt (src.headD 0) (Or.inr (Or.inl hs0_mem)) (e ▸ ht0_mem)
    have hs0_ne_other (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC]) : src.headD 0 ≠ u := fun e => by
      have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1; have h2 := hcnt u
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    have hs0_ne_tmp : src.headD 0 ≠ tmpBit := fun e => by
      have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1
      have h2 := List.count_pos_iff.mpr htmp_mem; have h3 := hcnt tmpBit
      simp only [List.count_cons, List.count_append] at h3; omega
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, true_and, and_true, ← ne_eq,
      hs0_ne_t0, hs0_ne_tmp,
      hs0_ne_other sign (by simp), hs0_ne_other addOut (by simp), hs0_ne_other dOut (by simp),
      hs0_ne_other routed (by simp), hs0_ne_other minusF (by simp), hs0_ne_other plus2F (by simp), hs0_ne_other firstC (by simp),
      ht0_ne_tmp, ht0_ne sign (by simp), ht0_ne addOut (by simp), ht0_ne dOut (by simp),
      ht0_ne routed (by simp), ht0_ne minusF (by simp), ht0_ne plus2F (by simp), ht0_ne firstC (by simp),
      (htmp_ne sign (by simp)).symm, (htmp_ne addOut (by simp)).symm, (htmp_ne dOut (by simp)).symm,
      (htmp_ne routed (by simp)).symm, (htmp_ne minusF (by simp)).symm, (htmp_ne plus2F (by simp)).symm, (htmp_ne firstC (by simp)).symm,
      hd_sa, hd_sd, hd_sr, hd_sm, hd_sp2, hd_sfc, hd_ad, hd_ar, hd_am, hd_ap2, hd_afc,
      hd_dr, hd_dm, hd_dp2, hd_dfc, hd_rm, hd_rp2, hd_rfc, hd_mp2, hd_mfc, hd_p2fc]
  have hs6_eval : s6.phase = s5.phase ∧
      (∀ q, q ≠ addOut → q ≠ dOut → q ≠ routed → q ≠ minusF → q ≠ plus2F → q ≠ firstC → s6.basis q = s5.basis q) ∧
      s6.basis addOut = aB ∧ s6.basis dOut = false ∧ s6.basis routed = false ∧
      s6.basis minusF = false ∧ s6.basis plus2F = false ∧ s6.basis firstC = false := by
    have h := pmDoubleAdd_selUncomp_spec (tgt.headD 0) (src.headD 0) tmpBit sign addOut dOut routed minusF plus2F firstC hnd10 s5 m6 sg dB aB s0B
      (hs5_b0.trans hb0_rel) hs5_s0
      ((hs5_not_tgt tmpBit (Or.inr (Or.inr rfl))).trans
        ((hs4_eval.2.1 tmpBit (htmp_ne addOut (by simp)).symm (htmp_ne routed (by simp)).symm
          (htmp_ne minusF (by simp)).symm (htmp_ne plus2F (by simp)).symm (htmp_ne firstC (by simp)).symm).trans
          ((hs3_out tmpBit (hnot_tgt tmpBit (Or.inr (Or.inr htmp_mem))) (htmp_ne addOut (by simp)).symm (htmp_ne dOut (by simp)).symm).trans
            (hcar0 tmpBit htmp_mem))))
      ((hs5_not_tgt sign (by simp)).trans ((hs4_eval.2.1 sign hd_sa hd_sr hd_sm hd_sp2 hd_sfc).trans (hs3_out sign (hnot_tgt sign (by simp)) hd_sa hd_sd)))
      ((hs5_not_tgt addOut (by simp)).trans hs4_eval.2.2.1)
      ((hs5_not_tgt dOut (by simp)).trans ((hs4_eval.2.1 dOut hd_ad.symm hd_dr hd_dm hd_dp2 hd_dfc).trans hs3_d))
      ((hs5_not_tgt routed (by simp)).trans hs4_eval.2.2.2.1)
      ((hs5_not_tgt minusF (by simp)).trans hs4_eval.2.2.2.2.1)
      ((hs5_not_tgt plus2F (by simp)).trans hs4_eval.2.2.2.2.2.1)
      ((hs5_not_tgt firstC (by simp)).trans hs4_eval.2.2.2.2.2.2)
    dsimp only at h; rw [show run _ m6 s5 = s6 from hs6] at h; exact h
  -- Phase 7: `compareLt` erases `addOut ← false`!
  have hnd_cmp : (addOut :: routed :: (tgt.drop (256 - fk) ++ src.drop (256 - fk) ++ carry.take fk)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.drop_sublist (256 - fk) tgt).count_le u
    have hs1 := (List.drop_sublist (256 - fk) src).count_le u
    have hc1 := (List.take_sublist fk carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs6_car : ∀ w ∈ carry.take fk, s6.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne (u : Wire) (hu : u ∈ [addOut, dOut, routed, minusF, plus2F, firstC]) : w ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs6_eval.2.1 w (hne addOut (by simp)) (hne dOut (by simp)) (hne routed (by simp))
      (hne minusF (by simp)) (hne plus2F (by simp)) (hne firstC (by simp))).trans
      ((hfr5 w (fun hm => hnot_tgt w (Or.inr (Or.inr hwc)) (List.mem_of_mem_take hm))).trans
        ((hs4_eval.2.1 w (hne addOut (by simp)) (hne routed (by simp)) (hne minusF (by simp)) (hne plus2F (by simp)) (hne firstC (by simp))).trans
          ((hs3_out w (hnot_tgt w (Or.inr (Or.inr hwc))) (hne addOut (by simp)) (hne dOut (by simp))).trans (hcar0 w hwc))))
  obtain ⟨hs7_ph', hs7_other, hs7_ao'⟩ := compareLt_correct none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut
    hnd_cmp (by simp) (by simp [ht, hs]) (by simp [hs, hc]; omega) s6 m7 hs6_eval.2.2.2.2.1 hs6_car
  rw [hs7] at hs7_ph' hs7_other hs7_ao'
  have hs6_tgt : ECDSAAdd.regValue tgt s6.basis = xFold := by
    rw [← hs5_tgt]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hs6_eval.2.1 q (fun e => hnot_tgt addOut (by simp) (e ▸ hq)) (fun e => hnot_tgt dOut (by simp) (e ▸ hq))
      (fun e => hnot_tgt routed (by simp) (e ▸ hq)) (fun e => hnot_tgt minusF (by simp) (e ▸ hq))
      (fun e => hnot_tgt plus2F (by simp) (e ▸ hq)) (fun e => hnot_tgt firstC (by simp) (e ▸ hq))
  have hs6_src : ECDSAAdd.regValue src s6.basis = S := by
    rw [← hs5_src]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hne (u : Wire) (hu : u ∈ [addOut, dOut, routed, minusF, plus2F, firstC]) : q ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact hs6_eval.2.1 q (hne addOut (by simp)) (hne dOut (by simp)) (hne routed (by simp))
      (hne minusF (by simp)) (hne plus2F (by simp)) (hne firstC (by simp))
  have hcmp_match : decide (ECDSAAdd.regValue (tgt.drop (256 - fk)) s6.basis < ECDSAAdd.regValue (src.drop (256 - fk)) s6.basis) = aB := by
    rw [(regValue_take_drop tgt (256 - fk) s6.basis (by omega)).2,
        (regValue_take_drop src (256 - fk) s6.basis (by omega)).2, hs6_tgt, hs6_src]
    have hd_lo : sumLo ≤ xFold + cNat := by dsimp only [xFold]; split_ifs <;> omega
    have hd_hi : xFold ≤ sumLo + 2 * cNat := by dsimp only [xFold]; split_ifs <;> omega
    exact pmAddHalve_cmp_exact (by omega) T1 S xFold hT1_lt_256 hS_lt_256 hgood.2.2.2.2.2.1 hgood.2.2.2.2.2.2 hd_lo hd_hi
  have hs7_ao : s7.basis addOut = false := by
    rw [hs7_ao']; simp only [controlValue, hs6_eval.2.2.1, hcmp_match, Bool.true_and, Bool.xor_self]
  have hs7_ph : s7.phase = s.phase :=
    hs7_ph'.trans (hs6_eval.1.trans (hp5.trans (hs4_eval.1.trans (hp3.trans (hp2.trans hp1)))))
  -- Phase 8: final `ctrlNotReg sign tgt`
  obtain ⟨hp8, hfr8, hrv8⟩ := ctrlNotReg_correct sign tgt hnd_not s7 m8
  rw [hs8] at hp8 hfr8 hrv8
  have hs7_sg : s7.basis sign = sg :=
    (hs7_other sign hd_sa).trans ((hs6_eval.2.1 sign hd_sa hd_sd hd_sr hd_sm hd_sp2 hd_sfc).trans
      ((hs5_not_tgt sign (by simp)).trans ((hs4_eval.2.1 sign hd_sa hd_sr hd_sm hd_sp2 hd_sfc).trans
        (hs3_out sign (hnot_tgt sign (by simp)) hd_sa hd_sd))))
  have hs7_tgt : ECDSAAdd.regValue tgt s7.basis = xFold :=
    (ECDSAAdd.Arithmetic.regValue_congr tgt _ _ (fun q hq => hs7_other q (fun e => hnot_tgt addOut (by simp) (e ▸ hq)))).trans hs6_tgt
  rw [ht, hs7_sg, hs7_tgt] at hrv8
  refine ⟨hp8.trans hs7_ph, ?_, ?_⟩
  · intro q hq
    rw [hfr8 q hq]
    by_cases hqa : q = addOut
    · rw [hqa, hs7_ao, hao0]
    · rw [hs7_other q hqa]
      by_cases hqd : q = dOut
      · rw [hqd, hs6_eval.2.2.2.1, hdo0]
      · by_cases hqr : q = routed
        · rw [hqr, hs6_eval.2.2.2.2.1, hro0]
        · by_cases hqm : q = minusF
          · rw [hqm, hs6_eval.2.2.2.2.2.1, hmf0]
          · by_cases hqp2 : q = plus2F
            · rw [hqp2, hs6_eval.2.2.2.2.2.2.1, hp20]
            · by_cases hqfc : q = firstC
              · rw [hqfc, hs6_eval.2.2.2.2.2.2.2, hfc0]
              · exact (hs6_eval.2.1 q hqa hqd hqr hqm hqp2 hqfc).trans
                  ((hfr5 q (fun hm => hq (List.mem_of_mem_take hm))).trans
                    ((hs4_eval.2.1 q hqa hqr hqm hqp2 hqfc).trans (hs3_out q hq hqa hqd)))
  · rw [hrv8]; exact harith.2.2.2

/-- Single-scalar failure cardinality for `pmDoubleAdd` along a linear Skywalk ray
    `T = α * κ`, `S = β * κ` with `α ≠ 0` and `γ := 2 * α + (-1)^sign * β ≠ 0` in `Fp`!
    Total bad `κ ∈ Fp`: `≤ 4 * 2^(256 - ck) + 2 * 2^(256 - fk) + 6 * cNat * 2^(256 - fw) + 12 * cNat`! -/
theorem pmDoubleAdd_bad_card {ck fk fw : Nat} (hck : ck ≤ 85) (hfk : fk ≤ 256) (hfw : 35 ≤ fw) (hfw_hi : fw ≤ 256)
    (sign : Bool) (α β : ECDSAAdd.Fp)
    (hα : α ≠ 0) (hγ : (if sign then 2 * α - β else 2 * α + β) ≠ 0) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
      ¬ GoodPMDoubleAdd ck fk fw sign (α * κ).val (β * κ).val)).card ≤
      4 * 2 ^ (256 - ck) + 2 * 2 ^ (256 - fk) + 6 * cNat * 2 ^ (256 - fw) + 12 * cNat := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  let γ : ECDSAAdd.Fp := if sign then 2 * α - β else 2 * α + β
  -- Helper: any subset of `z : Fp` satisfying a predicate on `(2 * z.val) % 2^256` splits by `z.val < 2^255` vs `2^255 ≤ z.val`,
  -- each mapping injectively into `Fp` (actually `Fin (2^256)`) via `z ↦ (2*z.val) % 2^256`!
  let B1 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let Tdbl := (2 * (α * κ).val) % 2 ^ 256
    ¬ GoodChunkedAdd3 ck (if sign then 2 ^ 256 - 1 - Tdbl else Tdbl))
  let B2 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let Tdbl := (2 * (α * κ).val) % 2 ^ 256
    let T1 := if sign then 2 ^ 256 - 1 - Tdbl else Tdbl
    ¬ (cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256))
  let B3 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let U := (γ * κ).val
    U < 3 * cNat ∨ ECDSAAdd.p ≤ U + 3 * cNat ∨ U % 2 ^ fw < 3 * cNat ∨ 2 ^ fw ≤ U % 2 ^ fw + 3 * cNat)
  have hsub : Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
      ¬ GoodPMDoubleAdd ck fk fw sign (α * κ).val (β * κ).val) ⊆ B1 ∪ B2 ∪ B3 := by
    intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, B3] at hκ ⊢
    by_contra hnot
    push_neg at hnot
    obtain ⟨⟨h1, h2a, h2b⟩, h3a, h3b, h3c, h3d⟩ := hnot
    apply hκ
    have h4 :
        let Tdbl := (2 * (α * κ).val) % 2 ^ 256
        let sumLo := ((if sign then 2 ^ 256 - 1 - Tdbl else Tdbl) + (β * κ).val) % 2 ^ 256
        cNat ≤ sumLo % 2 ^ fw ∧ sumLo % 2 ^ fw + 2 * cNat < 2 ^ fw ∧
        cNat ≤ sumLo ∧ sumLo + 2 * cNat < 2 ^ 256 := by
      dsimp only
      have hp := p_add_cNat
      have hT : (α * κ).val < ECDSAAdd.p := (α * κ).isLt
      have hS : (β * κ).val < ECDSAAdd.p := (β * κ).isLt
      have hc_fw : 3 * cNat < 2 ^ fw := by
        have : 3 * cNat < 2 ^ 35 := by unfold cNat; decide
        exact this.trans_le (Nat.pow_le_pow_right (by decide) hfw)
      set Tdbl := (2 * (α * κ).val) % 2 ^ 256
      have hTdbl_lt : Tdbl < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos 256)
      have hmod_sub_c (x : Nat) (hx_lo : 3 * cNat ≤ x % 2 ^ fw) (k : Nat) (hk : k ≤ 2) :
          (x - k * cNat) % 2 ^ fw = x % 2 ^ fw - k * cNat := by
        have hk2 : k * cNat ≤ 2 * cNat := Nat.mul_le_mul_right cNat hk
        have hdiv := Nat.div_add_mod x (2 ^ fw)
        have heq : x - k * cNat = (x % 2 ^ fw - k * cNat) + 2 ^ fw * (x / 2 ^ fw) := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt x (Nat.two_pow_pos fw); omega)]
      have hmod_comp (x : Nat) (hx_lt : x < ECDSAAdd.p) (d : Nat) (hd : d ≤ 2 * cNat) (hx_hi : x % 2 ^ fw + 3 * cNat < 2 ^ fw) :
          (2 ^ 256 - 1 - d - x) % 2 ^ fw = 2 ^ fw - 1 - d - x % 2 ^ fw := by
        have hq_lt : x / 2 ^ fw < 2 ^ (256 - fw) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]; omega
        have hpow : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by rw [← pow_add, Nat.add_sub_cancel' hfw_hi]
        have hdiv := Nat.div_add_mod x (2 ^ fw)
        have hmul : 2 ^ fw * (2 ^ (256 - fw) - 1 - x / 2 ^ fw) = 2 ^ 256 - 2 ^ fw - 2 ^ fw * (x / 2 ^ fw) := by
          have h1 : 2 ^ fw * (2 ^ (256 - fw) - 1) = 2 ^ 256 - 2 ^ fw := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow]
          rw [Nat.mul_sub_left_distrib, h1]
        have hle : 2 ^ fw * (x / 2 ^ fw) + 2 ^ fw ≤ 2 ^ 256 := by
          have := Nat.mul_le_mul_left (2 ^ fw) (Nat.succ_le_of_lt hq_lt); rw [Nat.mul_succ, hpow] at this; exact this
        have heq : 2 ^ 256 - 1 - d - x = (2 ^ fw - 1 - d - x % 2 ^ fw) + 2 ^ fw * (2 ^ (256 - fw) - 1 - x / 2 ^ fw) := by
          have := Nat.mod_lt x (Nat.two_pow_pos fw); omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt x (Nat.two_pow_pos fw); omega)]
      cases hsi : sign
      · have hU_eq : (γ * κ).val = (2 * (α * κ).val + (β * κ).val) % ECDSAAdd.p := by
          have h1 : γ * κ = ((2 * (α * κ).val + (β * κ).val : Nat) : ECDSAAdd.Fp) := by
            dsimp only [γ]; rw [hsi]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_mul, mul_assoc]
          rw [h1, ZMod.val_natCast]
        simp only [hsi, Bool.false_eq_true, ↓reduceIte] at h3a h3b h3c h3d ⊢
        by_cases hq0 : 2 * (α * κ).val + (β * κ).val < ECDSAAdd.p
        · have hU : (γ * κ).val = 2 * (α * κ).val + (β * κ).val := by rw [hU_eq, Nat.mod_eq_of_lt hq0]
          have hlo : (Tdbl + (β * κ).val) % 2 ^ 256 = (γ * κ).val := by
            have : Tdbl = 2 * (α * κ).val := Nat.mod_eq_of_lt (by omega)
            rw [this, Nat.mod_eq_of_lt (by omega), hU]
          rw [hlo]; exact ⟨by omega, by omega, by omega, by omega⟩
        · by_cases hq1 : 2 * (α * κ).val + (β * κ).val < 2 * ECDSAAdd.p
          · have hU : (γ * κ).val = 2 * (α * κ).val + (β * κ).val - ECDSAAdd.p := by
              rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            by_cases h256 : 2 * (α * κ).val + (β * κ).val < 2 ^ 256
            · omega
            · have hlo : (Tdbl + (β * κ).val) % 2 ^ 256 = (γ * κ).val - cNat := by
                by_cases hd : 2 * (α * κ).val < 2 ^ 256
                · have htd : Tdbl = 2 * (α * κ).val := Nat.mod_eq_of_lt hd
                  rw [htd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                · have htd : Tdbl = 2 * (α * κ).val - 2 ^ 256 := by
                    dsimp only [Tdbl]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [htd, Nat.mod_eq_of_lt (by omega)]; omega
              rw [hlo]
              have hm1 : ((γ * κ).val - cNat) % 2 ^ fw = (γ * κ).val % 2 ^ fw - cNat := by
                simpa only [Nat.one_mul] using hmod_sub_c _ h3c 1 (by decide)
              rw [hm1]; exact ⟨by omega, by omega, by omega, by omega⟩
          · have hU : (γ * κ).val = 2 * (α * κ).val + (β * κ).val - 2 * ECDSAAdd.p := by
              rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
                show 2 * (α * κ).val + (β * κ).val - ECDSAAdd.p - ECDSAAdd.p = 2 * (α * κ).val + (β * κ).val - 2 * ECDSAAdd.p by omega,
                Nat.mod_eq_of_lt (by omega)]
            by_cases h512 : 2 * (α * κ).val + (β * κ).val < 2 * 2 ^ 256
            · omega
            · have hlo : (Tdbl + (β * κ).val) % 2 ^ 256 = (γ * κ).val - 2 * cNat := by
                have htd : Tdbl = 2 * (α * κ).val - 2 ^ 256 := by
                  dsimp only [Tdbl]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [htd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              rw [hlo, hmod_sub_c _ h3c 2 (by decide)]
              exact ⟨by omega, by omega, by omega, by omega⟩
      · have hU_eq : (γ * κ).val = (2 * (α * κ).val + ECDSAAdd.p - (β * κ).val) % ECDSAAdd.p := by
          have h1 : γ * κ = ((2 * (α * κ).val + ECDSAAdd.p - (β * κ).val : Nat) : ECDSAAdd.Fp) := by
            dsimp only [γ]; rw [hsi]; simp only [↓reduceIte]
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero, sub_mul, mul_assoc]
          rw [h1, ZMod.val_natCast]
        simp only [hsi, ↓reduceIte] at h3a h3b h3c h3d ⊢
        by_cases hd : 2 * (α * κ).val < 2 ^ 256
        · have htd : Tdbl = 2 * (α * κ).val := Nat.mod_eq_of_lt hd
          by_cases hST : (β * κ).val ≤ 2 * (α * κ).val
          · have hU : (γ * κ).val = 2 * (α * κ).val - (β * κ).val := by
              by_cases hlt : 2 * (α * κ).val - (β * κ).val < ECDSAAdd.p
              · rw [hU_eq, Nat.mod_eq_sub_mod (by omega), show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p = 2 * (α * κ).val - (β * κ).val by omega,
                  Nat.mod_eq_of_lt hlt]
              · have hU2 : (γ * κ).val = 2 * (α * κ).val - (β * κ).val - ECDSAAdd.p := by
                  rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
                    show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p - ECDSAAdd.p = 2 * (α * κ).val - (β * κ).val - ECDSAAdd.p by omega,
                    Nat.mod_eq_of_lt (by omega)]
                omega
            have hlo : (2 ^ 256 - 1 - Tdbl + (β * κ).val) % 2 ^ 256 = 2 ^ 256 - 1 - 0 - (γ * κ).val := by
              rw [htd, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hlo, hmod_comp _ (ZMod.val_lt (γ * κ)) 0 (by omega) h3d]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · have hU : (γ * κ).val = ECDSAAdd.p - ((β * κ).val - 2 * (α * κ).val) := by
              rw [hU_eq, show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val = ECDSAAdd.p - ((β * κ).val - 2 * (α * κ).val) by omega,
                Nat.mod_eq_of_lt (by omega)]
            have hlo : (2 ^ 256 - 1 - Tdbl + (β * κ).val) % 2 ^ 256 = 2 ^ 256 - 1 - cNat - (γ * κ).val := by
              rw [htd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [hlo, hmod_comp _ (ZMod.val_lt (γ * κ)) cNat (by omega) h3d]
            exact ⟨by omega, by omega, by omega, by omega⟩
        · have htd : Tdbl = 2 * (α * κ).val - 2 ^ 256 := by
            dsimp only [Tdbl]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          by_cases hST : (β * κ).val ≤ Tdbl
          · have hU : (γ * κ).val = Tdbl - (β * κ).val + cNat := by
              rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
                show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p - ECDSAAdd.p = Tdbl - (β * κ).val + cNat by omega,
                Nat.mod_eq_of_lt (by omega)]
            have hlo : (2 ^ 256 - 1 - Tdbl + (β * κ).val) % 2 ^ 256 = 2 ^ 256 - 1 - (γ * κ).val + cNat := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [hlo]
            have hmod_plus_c : (2 ^ 256 - 1 - (γ * κ).val + cNat) % 2 ^ fw = 2 ^ fw - 1 - (γ * κ).val % 2 ^ fw + cNat := by
              have h1 := hmod_comp ((γ * κ).val - cNat) (by omega) 0 (by omega) (by
                rw [show (γ * κ).val - cNat = (γ * κ).val - 1 * cNat by omega, hmod_sub_c _ h3c 1 (by decide)]; omega)
              rw [show 2 ^ 256 - 1 - 0 - ((γ * κ).val - cNat) = 2 ^ 256 - 1 - (γ * κ).val + cNat by omega,
                show (γ * κ).val - cNat = (γ * κ).val - 1 * cNat by omega, hmod_sub_c _ h3c 1 (by decide)] at h1
              rw [h1]; omega
            rw [hmod_plus_c]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · by_cases hUhi : 2 ^ 256 - ((β * κ).val - Tdbl) < ECDSAAdd.p
            · have hU : (γ * κ).val = 2 ^ 256 - ((β * κ).val - Tdbl) := by
                rw [hU_eq, Nat.mod_eq_sub_mod (by omega),
                  show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p = 2 ^ 256 - ((β * κ).val - Tdbl) by omega,
                  Nat.mod_eq_of_lt hUhi]
              have hlo : (2 ^ 256 - 1 - Tdbl + (β * κ).val) % 2 ^ 256 = 2 ^ 256 - 1 - 0 - (γ * κ).val := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              rw [hlo, hmod_comp _ (ZMod.val_lt (γ * κ)) 0 (by omega) h3d]
              exact ⟨by omega, by omega, by omega, by omega⟩
            · have hU : (γ * κ).val = 2 ^ 256 - ((β * κ).val - Tdbl) - ECDSAAdd.p := by
                rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
                  show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p - ECDSAAdd.p = 2 ^ 256 - ((β * κ).val - Tdbl) - ECDSAAdd.p by omega,
                  Nat.mod_eq_of_lt (by omega)]
              omega
    exact ⟨h1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h2a, h2b⟩
  -- Helper: split any set `S : Finset Fp` mapping into `T : Finset (Fin (2^256))` into `lo` and `hi`!
  have hdbl_bound (S : Finset ECDSAAdd.Fp) (T : Finset (Fin (2 ^ 256))) (M : Nat)
      (hS : ∀ κ ∈ S, (⟨(2 * (α * κ).val) % 2 ^ 256, Nat.mod_lt _ (Nat.two_pow_pos 256)⟩ : Fin (2 ^ 256)) ∈ T)
      (hM : T.card ≤ M) :
      S.card ≤ 2 * M := by
    let Slo := S.filter (fun κ : ECDSAAdd.Fp => (α * κ).val < 2 ^ 255)
    let Shi := S.filter (fun κ : ECDSAAdd.Fp => 2 ^ 255 ≤ (α * κ).val)
    have hsp : S ⊆ Slo ∪ Shi := by
      intro κ hκ; simp only [Finset.mem_union, Finset.mem_filter, Slo, Shi]
      by_cases hlt : (α * κ).val < 2 ^ 255
      · exact Or.inl ⟨hκ, hlt⟩
      · exact Or.inr ⟨hκ, by omega⟩
    let f : ECDSAAdd.Fp → Fin (2 ^ 256) := fun κ => ⟨(2 * (α * κ).val) % 2 ^ 256, Nat.mod_lt _ (Nat.two_pow_pos 256)⟩
    have hlo : Slo.card ≤ M := by
      have hinj : Set.InjOn f (Slo : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, Slo, Finset.mem_filter] at ha hb
        simp only [f, Fin.mk.injEq, Nat.mod_eq_of_lt (show 2 * (α * a).val < 2 ^ 256 by omega),
          Nat.mod_eq_of_lt (show 2 * (α * b).val < 2 ^ 256 by omega)] at heq
        exact mul_left_cancel₀ hα (ZMod.val_injective _ (by omega))
      have hmaps : Set.MapsTo f (Slo : Set ECDSAAdd.Fp) (T : Set (Fin (2 ^ 256))) := by
        intro κ hκ; simp only [Finset.mem_coe, Slo, Finset.mem_filter] at hκ; exact hS κ hκ.1
      exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hM
    have hhi : Shi.card ≤ M := by
      have hinj : Set.InjOn f (Shi : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, Shi, Finset.mem_filter] at ha hb
        have ha_lt : (α * a).val < 2 ^ 256 := (α * a).isLt.trans p_lt_two256
        have hb_lt : (α * b).val < 2 ^ 256 := (α * b).isLt.trans p_lt_two256
        have ha_mod : (2 * (α * a).val) % 2 ^ 256 = 2 * (α * a).val - 2 ^ 256 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hb_mod : (2 * (α * b).val) % 2 ^ 256 = 2 * (α * b).val - 2 ^ 256 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        simp only [f, Fin.mk.injEq, ha_mod, hb_mod] at heq
        exact mul_left_cancel₀ hα (ZMod.val_injective _ (by omega))
      have hmaps : Set.MapsTo f (Shi : Set ECDSAAdd.Fp) (T : Set (Fin (2 ^ 256))) := by
        intro κ hκ; simp only [Finset.mem_coe, Shi, Finset.mem_filter] at hκ; exact hS κ hκ.1
      exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hM
    exact (Finset.card_le_card hsp).trans ((Finset.card_union_le Slo Shi).trans (by omega))
  -- Now bound `B1`, `B2`, `B3`!
  have hB1 : B1.card ≤ 4 * 2 ^ (256 - ck) := by
    let T1set := Finset.univ.filter (fun x : Fin (2 ^ 256) =>
        ¬ GoodChunkedAdd3 ck (if sign then 2 ^ 256 - 1 - x.val else x.val))
    have hM : T1set.card ≤ 2 * 2 ^ (256 - ck) := by
      let g : Fin (2 ^ 256) → Fin (2 ^ 256) := fun x =>
        if sign then ⟨2 ^ 256 - 1 - x.val, by have := x.isLt; omega⟩ else x
      have hginj : Set.InjOn g (Set.univ : Set (Fin (2 ^ 256))) := by
        intro a _ b _ heq; dsimp only [g] at heq; cases sign <;> simp at heq
        · exact heq
        · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      have hmaps : Set.MapsTo g (T1set : Set (Fin (2 ^ 256)))
          (Finset.univ.filter (fun y : Fin (2 ^ 256) => ¬ GoodChunkedAdd3 ck y.val) : Set (Fin (2 ^ 256))) := by
        intro x hx; simp only [Finset.mem_coe, T1set, Finset.mem_filter, Finset.mem_univ, true_and, g] at hx ⊢
        cases sign <;> simpa using hx
      have hfin : (Finset.univ.filter (fun y : Fin (2 ^ 256) => ¬ GoodChunkedAdd3 ck y.val)).card ≤ 2 * 2 ^ (256 - ck) := by
        -- Split into `y.val < p` (`≤ 2 * 2^(256 - ck)`?) Wait: direct 2-chunk injection on `Fin (2^256)` is exact `2 * 2^(256-ck)`!
        let S0 := Finset.univ.filter (fun y : Fin (2 ^ 256) => ¬ ((y.val % 2 ^ 86) / 2 ^ (86 - ck) < 2 ^ ck - 1))
        let S1 := Finset.univ.filter (fun y : Fin (2 ^ 256) => ¬ (((y.val / 2 ^ 86) % 2 ^ 85) / 2 ^ (85 - ck) < 2 ^ ck - 1))
        have hsu : Finset.univ.filter (fun y : Fin (2 ^ 256) => ¬ GoodChunkedAdd3 ck y.val) ⊆ S0 ∪ S1 := by
          intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodChunkedAdd3, not_and_or, Finset.mem_union, S0, S1] at hy ⊢; exact hy
        have hmul_div (q r d : Nat) (hd : 0 < d) (hr : r < d) : (q * d + r) / d = q := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]
        have hc0 : S0.card ≤ 2 ^ (256 - ck) := by
          let f0 : Fin (2 ^ 256) → Fin (2 ^ (256 - ck)) := fun z =>
            ⟨(z.val / 2 ^ 86) * 2 ^ (86 - ck) + z.val % 2 ^ (86 - ck), by
              have hz := z.isLt
              have hq : z.val / 2 ^ 86 < 2 ^ 170 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 86)]; exact hz.trans_eq (by norm_num)
              have hr := Nat.mod_lt z.val (Nat.two_pow_pos (86 - ck))
              have hpow : 2 ^ 170 * 2 ^ (86 - ck) = 2 ^ (256 - ck) := by rw [← pow_add]; congr 1; omega
              have hle := Nat.mul_le_mul_right (2 ^ (86 - ck)) (Nat.succ_le_of_lt hq)
              rw [Nat.succ_mul, hpow] at hle; omega⟩
          have hinj0 : Set.InjOn f0 (S0 : Set (Fin (2 ^ 256))) := by
            intro a ha b hb heq
            simp only [Finset.mem_coe, S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hb
            simp only [f0, Fin.mk.injEq] at heq
            have hpos := Nat.two_pow_pos (86 - ck)
            have ha_r := Nat.mod_lt a.val hpos; have hb_r := Nat.mod_lt b.val hpos
            have hq_eq : a.val / 2 ^ 86 = b.val / 2 ^ 86 := by
              have h1 := congrArg (· / 2 ^ (86 - ck)) heq; dsimp only at h1
              rw [hmul_div _ _ _ hpos ha_r, hmul_div _ _ _ hpos hb_r] at h1; exact h1
            have hr_eq : a.val % 2 ^ (86 - ck) = b.val % 2 ^ (86 - ck) := by rw [hq_eq] at heq; omega
            have htop_eq (x : Nat) (hx : 2 ^ ck - 1 ≤ (x % 2 ^ 86) / 2 ^ (86 - ck)) :
                (x % 2 ^ 86) / 2 ^ (86 - ck) = 2 ^ ck - 1 := by
              have hlt : (x % 2 ^ 86) / 2 ^ (86 - ck) < 2 ^ ck := by
                rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, show ck + (86 - ck) = 86 by omega]; exact Nat.mod_lt _ (Nat.two_pow_pos 86)
              omega
            have hmod_mod (x : Nat) : (x % 2 ^ 86) % 2 ^ (86 - ck) = x % 2 ^ (86 - ck) :=
              Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega))
            have ha1 := Nat.div_add_mod (a.val % 2 ^ 86) (2 ^ (86 - ck))
            have hb1 := Nat.div_add_mod (b.val % 2 ^ 86) (2 ^ (86 - ck))
            rw [htop_eq a.val ha, hmod_mod] at ha1; rw [htop_eq b.val hb, hmod_mod] at hb1
            have ha_f := Nat.div_add_mod a.val (2 ^ 86); have hb_f := Nat.div_add_mod b.val (2 ^ 86)
            exact Fin.ext (by omega)
          simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn f0 (fun _ _ => Finset.mem_univ _) hinj0
        have hc1 : S1.card ≤ 2 ^ (256 - ck) := by
          let f1 : Fin (2 ^ 256) → Fin (2 ^ (256 - ck)) := fun z =>
            ⟨((z.val / 2 ^ 171) * 2 ^ (85 - ck) + (z.val / 2 ^ 86) % 2 ^ (85 - ck)) * 2 ^ 86 + z.val % 2 ^ 86, by
              have hz := z.isLt
              have hq2 : z.val / 2 ^ 171 < 2 ^ 85 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 171)]; exact hz.trans_eq (by norm_num)
              have hr1 := Nat.mod_lt (z.val / 2 ^ 86) (Nat.two_pow_pos (85 - ck))
              have hr0 := Nat.mod_lt z.val (Nat.two_pow_pos 86)
              have hmid : (z.val / 2 ^ 171) * 2 ^ (85 - ck) + (z.val / 2 ^ 86) % 2 ^ (85 - ck) < 2 ^ (170 - ck) := by
                have hpow : 2 ^ 85 * 2 ^ (85 - ck) = 2 ^ (170 - ck) := by rw [← pow_add]; congr 1; omega
                have hle := Nat.mul_le_mul_right (2 ^ (85 - ck)) (Nat.succ_le_of_lt hq2); rw [Nat.succ_mul, hpow] at hle; omega
              have hpow2 : 2 ^ (170 - ck) * 2 ^ 86 = 2 ^ (256 - ck) := by rw [← pow_add]; congr 1; omega
              have hle2 := Nat.mul_le_mul_right (2 ^ 86) (Nat.succ_le_of_lt hmid); rw [Nat.succ_mul, hpow2] at hle2; omega⟩
          have hinj1 : Set.InjOn f1 (S1 : Set (Fin (2 ^ 256))) := by
            intro a ha b hb heq
            simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hb
            simp only [f1, Fin.mk.injEq] at heq
            have hp86 := Nat.two_pow_pos 86; have hp85 := Nat.two_pow_pos (85 - ck)
            have ha0 := Nat.mod_lt a.val hp86; have hb0 := Nat.mod_lt b.val hp86
            have hmid_eq : (a.val / 2 ^ 171) * 2 ^ (85 - ck) + (a.val / 2 ^ 86) % 2 ^ (85 - ck) =
                (b.val / 2 ^ 171) * 2 ^ (85 - ck) + (b.val / 2 ^ 86) % 2 ^ (85 - ck) := by
              have h1 := congrArg (· / 2 ^ 86) heq; dsimp only at h1
              rw [hmul_div _ _ _ hp86 ha0, hmul_div _ _ _ hp86 hb0] at h1; exact h1
            have hr0_eq : a.val % 2 ^ 86 = b.val % 2 ^ 86 := by rw [hmid_eq] at heq; omega
            have ha1 := Nat.mod_lt (a.val / 2 ^ 86) hp85; have hb1 := Nat.mod_lt (b.val / 2 ^ 86) hp85
            have hq2_eq : a.val / 2 ^ 171 = b.val / 2 ^ 171 := by
              have h1 := congrArg (· / 2 ^ (85 - ck)) hmid_eq; dsimp only at h1
              rw [hmul_div _ _ _ hp85 ha1, hmul_div _ _ _ hp85 hb1] at h1; exact h1
            have hr1_eq : (a.val / 2 ^ 86) % 2 ^ (85 - ck) = (b.val / 2 ^ 86) % 2 ^ (85 - ck) := by rw [hq2_eq] at hmid_eq; omega
            have htop_eq (x : Nat) (hx : 2 ^ ck - 1 ≤ ((x / 2 ^ 86) % 2 ^ 85) / 2 ^ (85 - ck)) :
                ((x / 2 ^ 86) % 2 ^ 85) / 2 ^ (85 - ck) = 2 ^ ck - 1 := by
              have hlt : ((x / 2 ^ 86) % 2 ^ 85) / 2 ^ (85 - ck) < 2 ^ ck := by
                rw [Nat.div_lt_iff_lt_mul hp85, ← pow_add, show ck + (85 - ck) = 85 by omega]; exact Nat.mod_lt _ (Nat.two_pow_pos 85)
              omega
            have hmod_mod (x : Nat) : ((x / 2 ^ 86) % 2 ^ 85) % 2 ^ (85 - ck) = (x / 2 ^ 86) % 2 ^ (85 - ck) :=
              Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
            have ha_m := Nat.div_add_mod ((a.val / 2 ^ 86) % 2 ^ 85) (2 ^ (85 - ck))
            have hb_m := Nat.div_add_mod ((b.val / 2 ^ 86) % 2 ^ 85) (2 ^ (85 - ck))
            rw [htop_eq a.val ha, hmod_mod] at ha_m; rw [htop_eq b.val hb, hmod_mod] at hb_m
            have hdiv171 (x : Nat) : (x / 2 ^ 86) / 2 ^ 85 = x / 2 ^ 171 := by rw [Nat.div_div_eq_div_mul]; rfl
            have ha_d := Nat.div_add_mod (a.val / 2 ^ 86) (2 ^ 85); have hb_d := Nat.div_add_mod (b.val / 2 ^ 86) (2 ^ 85)
            rw [hdiv171] at ha_d hb_d
            have ha_f := Nat.div_add_mod a.val (2 ^ 86); have hb_f := Nat.div_add_mod b.val (2 ^ 86)
            exact Fin.ext (by omega)
          simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn f1 (fun _ _ => Finset.mem_univ _) hinj1
        exact (Finset.card_le_card hsu).trans ((Finset.card_union_le S0 S1).trans (by omega))
      exact (Finset.card_le_card_of_injOn g hmaps (hginj.mono (by intro _ _; trivial))).trans hfin
    exact (hdbl_bound B1 T1set (2 * 2 ^ (256 - ck))
      (fun κ hκ => by
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
        simp only [T1set, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hκ) hM).trans (by omega)
  have hB2 : B2.card ≤ 2 * (2 ^ (256 - fk) + 3 * cNat) := by
    let T2set := Finset.univ.filter (fun x : Fin (2 ^ 256) =>
        let T1 := if sign then 2 ^ 256 - 1 - x.val else x.val
        ¬ (cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256))
    have hM : T2set.card ≤ 2 ^ (256 - fk) + 3 * cNat := by
      have hpow_pos : 0 < 2 ^ (256 - fk) := Nat.two_pow_pos (256 - fk)
      let g : Fin (2 ^ 256) → Fin (2 ^ (256 - fk) + 3 * cNat) := fun x =>
        let T1 := if sign then 2 ^ 256 - 1 - x.val else x.val
        if h1 : T1 < cNat then ⟨T1, by omega⟩
        else ⟨cNat + (2 ^ 256 - 1 - T1) % (2 ^ (256 - fk) + 2 * cNat), by
          have := Nat.mod_lt (2 ^ 256 - 1 - T1) (by omega : 0 < 2 ^ (256 - fk) + 2 * cNat); omega⟩
      have hginj : Set.InjOn g (T2set : Set (Fin (2 ^ 256))) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, T2set, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at ha hb
        have ha_lt := a.isLt; have hb_lt := b.isLt
        set Ta := if sign then 2 ^ 256 - 1 - a.val else a.val
        set Tb := if sign then 2 ^ 256 - 1 - b.val else b.val
        have hTa_eq : Ta = Tb := by
          have heq' : (if h1 : Ta < cNat then (⟨Ta, by omega⟩ : Fin (2 ^ (256 - fk) + 3 * cNat))
                else ⟨cNat + (2 ^ 256 - 1 - Ta) % (2 ^ (256 - fk) + 2 * cNat), by
                  have := Nat.mod_lt (2 ^ 256 - 1 - Ta) (by omega : 0 < 2 ^ (256 - fk) + 2 * cNat); omega⟩).val =
              (if h2 : Tb < cNat then (⟨Tb, by omega⟩ : Fin (2 ^ (256 - fk) + 3 * cNat))
                else ⟨cNat + (2 ^ 256 - 1 - Tb) % (2 ^ (256 - fk) + 2 * cNat), by
                  have := Nat.mod_lt (2 ^ 256 - 1 - Tb) (by omega : 0 < 2 ^ (256 - fk) + 2 * cNat); omega⟩).val :=
            congrArg Fin.val heq
          split_ifs at heq' with h1 h2 h2
          · exact heq'
          · dsimp only at heq'; omega
          · dsimp only at heq'; omega
          · dsimp only at heq'
            have ha2 : 2 ^ 256 ≤ Ta + 2 ^ (256 - fk) + 2 * cNat := by rcases ha with h | h; omega; exact h
            have hb2 : 2 ^ 256 ≤ Tb + 2 ^ (256 - fk) + 2 * cNat := by rcases hb with h | h; omega; exact h
            have hTa_lt : Ta < 2 ^ 256 := by dsimp only [Ta]; split_ifs <;> omega
            have hTb_lt : Tb < 2 ^ 256 := by dsimp only [Tb]; split_ifs <;> omega
            have hma : (2 ^ 256 - 1 - Ta) % (2 ^ (256 - fk) + 2 * cNat) = 2 ^ 256 - 1 - Ta := Nat.mod_eq_of_lt (by omega)
            have hmb : (2 ^ 256 - 1 - Tb) % (2 ^ (256 - fk) + 2 * cNat) = 2 ^ 256 - 1 - Tb := Nat.mod_eq_of_lt (by omega)
            rw [hma, hmb] at heq'; omega
        cases sign <;> simp only [Ta, Tb, Bool.false_eq_true, ↓reduceIte] at hTa_eq <;> exact Fin.ext (by omega)
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
    exact hdbl_bound B2 T2set (2 ^ (256 - fk) + 3 * cNat)
      (fun κ hκ => by
        simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
        simp only [T2set, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hκ) hM
  have hB3 : B3.card ≤ 6 * cNat * 2 ^ (256 - fw) + 6 * cNat := by
    let f : ECDSAAdd.Fp → ECDSAAdd.Fp := fun κ => γ * κ
    have hinj : Set.InjOn f (B3 : Set ECDSAAdd.Fp) := fun a _ b _ heq => mul_left_cancel₀ hγ heq
    let S3a := Finset.univ.filter (fun z : ECDSAAdd.Fp => z.val < 3 * cNat ∨ ECDSAAdd.p ≤ z.val + 3 * cNat)
    let S3b := Finset.univ.filter (fun z : ECDSAAdd.Fp => z.val % 2 ^ fw < 3 * cNat ∨ 2 ^ fw ≤ z.val % 2 ^ fw + 3 * cNat)
    have hmaps : Set.MapsTo f (B3 : Set ECDSAAdd.Fp) ((S3a ∪ S3b : Finset ECDSAAdd.Fp) : Set ECDSAAdd.Fp) := by
      intro κ hκ; simp only [Finset.mem_coe, B3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S3a, S3b, f] at hκ ⊢
      rcases hκ with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hc3a : S3a.card ≤ 6 * cNat := by
      have hc_pos : 0 < 3 * cNat := by unfold cNat; decide
      let g : ECDSAAdd.Fp → Fin (6 * cNat) := fun z =>
        if h1 : z.val < 3 * cNat then ⟨z.val, by omega⟩
        else ⟨3 * cNat + (ECDSAAdd.p - 1 - z.val) % (3 * cNat), by have := Nat.mod_lt (ECDSAAdd.p - 1 - z.val) hc_pos; omega⟩
      have hginj : Set.InjOn g (S3a : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, S3a, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha_lt : a.val < ECDSAAdd.p := ZMod.val_lt a
        have hb_lt : b.val < ECDSAAdd.p := ZMod.val_lt b
        have heq' := congrArg Fin.val heq
        dsimp only [g] at heq'
        split_ifs at heq' with h1 h2 h2
        · exact ZMod.val_injective _ heq'
        · dsimp only at heq'; omega
        · dsimp only at heq'; omega
        · dsimp only at heq'
          have ha2 : ECDSAAdd.p ≤ a.val + 3 * cNat := by rcases ha with h | h; omega; exact h
          have hb2 : ECDSAAdd.p ≤ b.val + 3 * cNat := by rcases hb with h | h; omega; exact h
          have hma : (ECDSAAdd.p - 1 - a.val) % (3 * cNat) = ECDSAAdd.p - 1 - a.val := Nat.mod_eq_of_lt (by omega)
          have hmb : (ECDSAAdd.p - 1 - b.val) % (3 * cNat) = ECDSAAdd.p - 1 - b.val := Nat.mod_eq_of_lt (by omega)
          rw [hma, hmb] at heq'; exact ZMod.val_injective _ (by omega)
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
    have hc3b : S3b.card ≤ 6 * cNat * 2 ^ (256 - fw) := by
      have hc_pos : 0 < 3 * cNat := by unfold cNat; decide
      let g : ECDSAAdd.Fp → Fin (2 ^ (256 - fw)) × Fin (6 * cNat) := fun z =>
        (⟨z.val / 2 ^ fw, by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]; exact z.isLt.trans p_lt_two256⟩,
         if h1 : z.val % 2 ^ fw < 3 * cNat then ⟨z.val % 2 ^ fw, by omega⟩
         else ⟨3 * cNat + (2 ^ fw - 1 - z.val % 2 ^ fw) % (3 * cNat), by have := Nat.mod_lt (2 ^ fw - 1 - z.val % 2 ^ fw) hc_pos; omega⟩)
      have hginj : Set.InjOn g (S3b : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, S3b, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hq : ZMod.val a / 2 ^ fw = ZMod.val b / 2 ^ fw := congrArg (fun x => x.1.val) heq
        have hr := congrArg (fun x => x.2.val) heq
        dsimp only [g] at hr
        have ham : ZMod.val a % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
        have hbm : ZMod.val b % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
        have hmod_eq : ZMod.val a % 2 ^ fw = ZMod.val b % 2 ^ fw := by
          split_ifs at hr with h1 h2 h2
          · exact hr
          · dsimp only at hr; omega
          · dsimp only at hr; omega
          · dsimp only at hr
            have ha2 : 2 ^ fw ≤ ZMod.val a % 2 ^ fw + 3 * cNat := by rcases ha with h | h; omega; exact h
            have hb2 : 2 ^ fw ≤ ZMod.val b % 2 ^ fw + 3 * cNat := by rcases hb with h | h; omega; exact h
            have hma : (2 ^ fw - 1 - ZMod.val a % 2 ^ fw) % (3 * cNat) = 2 ^ fw - 1 - ZMod.val a % 2 ^ fw := Nat.mod_eq_of_lt (by omega)
            have hmb : (2 ^ fw - 1 - ZMod.val b % 2 ^ fw) % (3 * cNat) = 2 ^ fw - 1 - ZMod.val b % 2 ^ fw := Nat.mod_eq_of_lt (by omega)
            rw [hma, hmb] at hr; omega
        exact ZMod.val_injective _ (by rw [← Nat.div_add_mod (ZMod.val a) (2 ^ fw), ← Nat.div_add_mod (ZMod.val b) (2 ^ fw), hq, hmod_eq])
      have hcard := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard; rw [Nat.mul_comm] at hcard; exact hcard
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans ((Finset.card_union_le S3a S3b).trans (by omega))
  have htot := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hB1 hB2)) hB3))
  omega

end
end ShorECDLP.Entrant.PMFusedDouble
end MergePart_PMFusedDouble

section MergePart_PMFusedStep1
namespace ShorECDLP.Entrant.PMFusedStep1
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Baselines ECDSAAdd.Frontier
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.PMFused
open ShorECDLP.Entrant.PMFusedCells
open ShorECDLP.Entrant.PMFusedDouble
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

/-! ## Section 1. Exact 86-Bit Step-1 / Reverse-Step-1 (`426` Tof, `170` Meas, Failure `< 2^-52`) -/

/-- Goodness predicate for 86-bit Step-1 / Reverse-Step-1 on `Y ∈ [0, p)`.
    Guarantees zero borrow/overflow out of bit 85 in both `±(cNat - 1)` and `±cNat`. -/
def GoodStep1 (Y : Nat) : Prop :=
  cNat ≤ Y % 2 ^ 86 ∧ Y % 2 ^ 86 + 2 * cNat ≤ 2 ^ 86

/-- Step-1 forward division cell (`(rReg = 0, yReg = Y) ↦ skywalkFieldNat p g1 s1 0 Y`).
    Costs `85 + 85 + 256 = 426` Toffolis and `170` measurements. -/
def pmStep1Div (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire) : Program :=
  copyRegister none yReg rReg ++
  [Instr.X g1] ++ ctrlNotReg g1 rReg ++
  mappedConstAdd (some g1) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - (cNat - 1)) ++
  [Instr.X g1, Instr.CX (rReg.headD 0) par] ++
  mappedConstAdd (some par) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - cNat) ++
  rotateRight (rReg ++ [par]) ++
  swapRegisters s1 rReg yReg

/-- Step-1 reverse multiplication cell (`skywalkFieldNat p g1 s1 0 Y ↦ (rReg = 0, yReg = Y)`).
    Costs `256 + 85 + 85 = 426` Toffolis and `170` measurements. -/
def pmStep1Mul (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire) : Program :=
  swapRegisters s1 rReg yReg ++
  rotateLeft (rReg ++ [par]) ++
  mappedConstAdd (some par) (rReg.take 86) (carry.take 85) cin cNat ++
  [Instr.CX (rReg.headD 0) par, Instr.X g1] ++
  mappedConstAdd (some g1) (rReg.take 86) (carry.take 85) cin (cNat - 1) ++
  ctrlNotReg g1 rReg ++ [Instr.X g1] ++
  copyRegister none yReg rReg

theorem pmStep1Div_counts (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire)
    (hy : yReg.length = 256) (hr : rReg.length = 256) (hc : carry.length = 86)
    (hnd_sw : (s1 :: (rReg ++ yReg)).Nodup) :
    toffoliCount (pmStep1Div g1 s1 yReg rReg carry par cin) = 426 ∧
    measurementCount (pmStep1Div g1 s1 yReg rReg carry par cin) = 170 := by
  have hcp := copyRegister_counts none yReg rReg (by omega)
  have hnot := ctrlNotReg_counts g1 rReg
  have hm1 := mappedConstAdd_counts (some g1) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - (cNat - 1)) (by simp [hr, hc])
  have hm2 := mappedConstAdd_counts (some par) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - cNat) (by simp [hr, hc])
  have hrot := rotate_counts (rReg ++ [par])
  have hsw := swapRegisters_resources s1 rReg yReg (by omega) hnd_sw
  simp only [pmStep1Div, toffoliCount_append, measurementCount_append,
    hcp.1, hcp.2, hnot.1, hnot.2, hm1.1, hm1.2, hm2.1, hm2.2, hrot.1, hrot.2.1, hsw.1, hsw.2.1, hr]
  simp [toffoliCount, measurementCount, hr]

theorem pmStep1Mul_counts (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire)
    (hy : yReg.length = 256) (hr : rReg.length = 256) (hc : carry.length = 86)
    (hnd_sw : (s1 :: (rReg ++ yReg)).Nodup) :
    toffoliCount (pmStep1Mul g1 s1 yReg rReg carry par cin) = 426 ∧
    measurementCount (pmStep1Mul g1 s1 yReg rReg carry par cin) = 170 := by
  have hcp := copyRegister_counts none yReg rReg (by omega)
  have hnot := ctrlNotReg_counts g1 rReg
  have hm1 := mappedConstAdd_counts (some par) (rReg.take 86) (carry.take 85) cin cNat (by simp [hr, hc])
  have hm2 := mappedConstAdd_counts (some g1) (rReg.take 86) (carry.take 85) cin (cNat - 1) (by simp [hr, hc])
  have hrot := rotate_counts (rReg ++ [par])
  have hsw := swapRegisters_resources s1 rReg yReg (by omega) hnd_sw
  simp only [pmStep1Mul, toffoliCount_append, measurementCount_append,
    hcp.1, hcp.2, hnot.1, hnot.2, hm1.1, hm1.2, hm2.1, hm2.2, hrot.2.2.1, hrot.2.2.2, hsw.1, hsw.2.1, hr]
  simp [toffoliCount, measurementCount, hr]

theorem pmStep1Div_slots (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire)
    (hy : yReg.length = 256) (hr : rReg.length = 256) (hc : carry.length = 86) :
    ECDSAAdd.Challenge.gateSlots (pmStep1Div g1 s1 yReg rReg carry par cin) ≤ 6000 := by
  have hcp := copyRegister_gateSlots none yReg rReg
  have hnot := ctrlNotReg_slots g1 rReg
  have hm1 := ECDSAAdd.Baselines.mappedConst_gateSlots_le (some g1) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - (cNat - 1))
  have hm2 := ECDSAAdd.Baselines.mappedConst_gateSlots_le (some par) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - cNat)
  have hrot := (rotate_slots (rReg ++ [par])).1
  have hsw := swapRegisters_gateSlots s1 rReg yReg
  simp only [List.length_take, List.length_append, List.length_singleton, hy, hr, hc,
    Nat.min_eq_left (by decide : 86 ≤ 256), Nat.min_eq_left (by decide : 85 ≤ 86), Nat.min_self] at hcp hnot hm1 hm2 hrot hsw
  simp only [pmStep1Div, ECDSAAdd.Challenge.gateSlots_append, hcp, hnot, hsw]
  have hx1 : ECDSAAdd.Challenge.gateSlots [Instr.X g1] = 1 := rfl
  have hx2 : ECDSAAdd.Challenge.gateSlots [Instr.X g1, Instr.CX (rReg.headD 0) par] = 2 := rfl
  rw [hx1, hx2]; omega

theorem pmStep1Mul_slots (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire)
    (hy : yReg.length = 256) (hr : rReg.length = 256) (hc : carry.length = 86) :
    ECDSAAdd.Challenge.gateSlots (pmStep1Mul g1 s1 yReg rReg carry par cin) ≤ 6000 := by
  have hcp := copyRegister_gateSlots none yReg rReg
  have hnot := ctrlNotReg_slots g1 rReg
  have hm1 := ECDSAAdd.Baselines.mappedConst_gateSlots_le (some par) (rReg.take 86) (carry.take 85) cin cNat
  have hm2 := ECDSAAdd.Baselines.mappedConst_gateSlots_le (some g1) (rReg.take 86) (carry.take 85) cin (cNat - 1)
  have hrot := (rotate_slots (rReg ++ [par])).2
  have hsw := swapRegisters_gateSlots s1 rReg yReg
  simp only [List.length_take, List.length_append, List.length_singleton, hy, hr, hc,
    Nat.min_eq_left (by decide : 86 ≤ 256), Nat.min_eq_left (by decide : 85 ≤ 86), Nat.min_self] at hcp hnot hm1 hm2 hrot hsw
  simp only [pmStep1Mul, ECDSAAdd.Challenge.gateSlots_append, hcp, hnot, hsw]
  have hx1 : ECDSAAdd.Challenge.gateSlots [Instr.X g1] = 1 := rfl
  have hx2 : ECDSAAdd.Challenge.gateSlots [Instr.CX (rReg.headD 0) par, Instr.X g1] = 2 := rfl
  rw [hx1, hx2]; omega

theorem pmStep1Div_wires (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire)
    (hy : yReg.length = 256) (hr : rReg.length = 256) (hc : carry.length = 86) :
    ECDSAAdd.wires (pmStep1Div g1 s1 yReg rReg carry par cin) ⊆
      (g1 :: s1 :: par :: cin :: (yReg ++ rReg ++ carry)).toFinset := by
  have h0_mem : rReg.headD 0 ∈ rReg := by cases rReg with | nil => simp at hr | cons b _ => exact List.mem_cons_self
  have hcp := copyRegister_wires_subset none yReg rReg
  have hnot := ctrlNotReg_wires g1 rReg
  have hm1 := mappedConstAdd_wires_subset (some g1) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - (cNat - 1))
  have hm2 := mappedConstAdd_wires_subset (some par) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - cNat)
  have hrot := (PMFusedCells.rotate_wires (rReg ++ [par])).1
  have hsw := swapRegisters_wires s1 rReg yReg (by omega)
  intro u hu
  simp only [pmStep1Div, ECDSAAdd.wires_append, Finset.mem_union, or_assoc] at hu
  rcases hu with h | h | h | h | h | h | h | h
  · have := hcp h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp [h]
  · have := hnot h; simp at this ⊢; tauto
  · have := hm1 h
    have hr1 : u ∈ rReg.take 86 → u ∈ rReg := List.mem_of_mem_take
    have hc1 : u ∈ carry.take 85 → u ∈ carry := List.mem_of_mem_take
    simp at this ⊢; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with rfl | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, h0_mem, true_or, or_true]
  · have := hm2 h
    have hr1 : u ∈ rReg.take 86 → u ∈ rReg := List.mem_of_mem_take
    have hc1 : u ∈ carry.take 85 → u ∈ carry := List.mem_of_mem_take
    simp at this ⊢; tauto
  · have := hrot h; simp at this ⊢; tauto
  · have := hsw h; simp at this ⊢; tauto

theorem pmStep1Mul_wires (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire)
    (hy : yReg.length = 256) (hr : rReg.length = 256) (hc : carry.length = 86) :
    ECDSAAdd.wires (pmStep1Mul g1 s1 yReg rReg carry par cin) ⊆
      (g1 :: s1 :: par :: cin :: (yReg ++ rReg ++ carry)).toFinset := by
  have h0_mem : rReg.headD 0 ∈ rReg := by cases rReg with | nil => simp at hr | cons b _ => exact List.mem_cons_self
  have hcp := copyRegister_wires_subset none yReg rReg
  have hnot := ctrlNotReg_wires g1 rReg
  have hm1 := mappedConstAdd_wires_subset (some par) (rReg.take 86) (carry.take 85) cin cNat
  have hm2 := mappedConstAdd_wires_subset (some g1) (rReg.take 86) (carry.take 85) cin (cNat - 1)
  have hrot := (PMFusedCells.rotate_wires (rReg ++ [par])).2
  have hsw := swapRegisters_wires s1 rReg yReg (by omega)
  intro u hu
  simp only [pmStep1Mul, ECDSAAdd.wires_append, Finset.mem_union, or_assoc] at hu
  rcases hu with h | h | h | h | h | h | h | h
  · have := hsw h; simp at this ⊢; tauto
  · have := hrot h; simp at this ⊢; tauto
  · have := hm1 h
    have hr1 : u ∈ rReg.take 86 → u ∈ rReg := List.mem_of_mem_take
    have hc1 : u ∈ carry.take 85 → u ∈ carry := List.mem_of_mem_take
    simp at this ⊢; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, h0_mem, true_or, or_true]
  · have := hm2 h
    have hr1 : u ∈ rReg.take 86 → u ∈ rReg := List.mem_of_mem_take
    have hc1 : u ∈ carry.take 85 → u ∈ carry := List.mem_of_mem_take
    simp at this ⊢; tauto
  · have := hnot h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp [h]
  · have := hcp h; simp at this ⊢; tauto

theorem pmStep1Div_physical (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire)
    (hy : yReg.length = 256) (hr : rReg.length = 256) (hc : carry.length = 86)
    (hnd : (g1 :: s1 :: par :: cin :: (yReg ++ rReg ++ carry)).Nodup) :
    GatePhysical (pmStep1Div g1 s1 yReg rReg carry par cin) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have h0_mem : rReg.headD 0 ∈ rReg := by cases rReg with | nil => simp at hr | cons b _ => exact List.mem_cons_self
  have h0_ne_par : rReg.headD 0 ≠ par := fun e => by
    have h1 := List.count_pos_iff.mpr h0_mem; rw [e] at h1; have h2 := hcnt par
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd_cp : (yReg ++ rReg).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hg1_r : g1 ∉ rReg := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt g1
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd_m1 : (cin :: (rReg.take 86 ++ carry.take 85)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.take_sublist 86 rReg).count_le u
    have h2 := (List.take_sublist 85 carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hg1_m1 : ∀ q ∈ some g1, q ∉ cin :: (rReg.take 86 ++ carry.take 85) := fun q hq hm => by
    simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt g1
    have hr1 := (List.take_sublist 86 rReg).count_le g1
    have hc1 := (List.take_sublist 85 carry).count_le g1
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hpar_m2 : ∀ q ∈ some par, q ∉ cin :: (rReg.take 86 ++ carry.take 85) := fun q hq hm => by
    simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt par
    have hr1 := (List.take_sublist 86 rReg).count_le par
    have hc1 := (List.take_sublist 85 carry).count_le par
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hnd_rot : (rReg ++ [par]).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_sw : (s1 :: (rReg ++ yReg)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  simp only [pmStep1Div, gatePhysical_append]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact copyRegister_physical none yReg rReg hnd_cp (by simp)
  · intro i hi; simp at hi; subst hi; trivial
  · exact ctrlNotReg_physical g1 rReg hg1_r
  · exact mappedConstAdd_physical (some g1) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - (cNat - 1)) hnd_m1 hg1_m1
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · trivial
    · exact h0_ne_par
  · exact mappedConstAdd_physical (some par) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - cNat) hnd_m1 hpar_m2
  · exact (PMFusedCells.rotate_physical (rReg ++ [par]) hnd_rot).1
  · exact swapRegisters_physical s1 rReg yReg hnd_sw

theorem pmStep1Mul_physical (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire)
    (hy : yReg.length = 256) (hr : rReg.length = 256) (hc : carry.length = 86)
    (hnd : (g1 :: s1 :: par :: cin :: (yReg ++ rReg ++ carry)).Nodup) :
    GatePhysical (pmStep1Mul g1 s1 yReg rReg carry par cin) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have h0_mem : rReg.headD 0 ∈ rReg := by cases rReg with | nil => simp at hr | cons b _ => exact List.mem_cons_self
  have h0_ne_par : rReg.headD 0 ≠ par := fun e => by
    have h1 := List.count_pos_iff.mpr h0_mem; rw [e] at h1; have h2 := hcnt par
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd_cp : (yReg ++ rReg).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hg1_r : g1 ∉ rReg := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt g1
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd_m1 : (cin :: (rReg.take 86 ++ carry.take 85)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.take_sublist 86 rReg).count_le u
    have h2 := (List.take_sublist 85 carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hg1_m1 : ∀ q ∈ some g1, q ∉ cin :: (rReg.take 86 ++ carry.take 85) := fun q hq hm => by
    simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt g1
    have hr1 := (List.take_sublist 86 rReg).count_le g1
    have hc1 := (List.take_sublist 85 carry).count_le g1
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hpar_m2 : ∀ q ∈ some par, q ∉ cin :: (rReg.take 86 ++ carry.take 85) := fun q hq hm => by
    simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt par
    have hr1 := (List.take_sublist 86 rReg).count_le par
    have hc1 := (List.take_sublist 85 carry).count_le par
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hnd_rot : (rReg ++ [par]).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_sw : (s1 :: (rReg ++ yReg)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  simp only [pmStep1Mul, gatePhysical_append]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact swapRegisters_physical s1 rReg yReg hnd_sw
  · exact (PMFusedCells.rotate_physical (rReg ++ [par]) hnd_rot).2
  · exact mappedConstAdd_physical (some par) (rReg.take 86) (carry.take 85) cin cNat hnd_m1 hpar_m2
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact h0_ne_par
    · trivial
  · exact mappedConstAdd_physical (some g1) (rReg.take 86) (carry.take 85) cin (cNat - 1) hnd_m1 hg1_m1
  · exact ctrlNotReg_physical g1 rReg hg1_r
  · intro i hi; simp at hi; subst hi; trivial
  · exact copyRegister_physical none yReg rReg hnd_cp (by simp)

/-- Low-86-bit modular addition/subtraction without borrow/carry out of bit 85. -/
private theorem add86_recombine_sub (X k : Nat) (hk : k < 2 ^ 86) (hlo : k ≤ X % 2 ^ 86) :
    ((2 ^ 86 - k) + X % 2 ^ 86) % 2 ^ 86 + 2 ^ 86 * (X / 2 ^ 86) = X - k := by
  have hdiv := Nat.div_add_mod X (2 ^ 86)
  have hm := Nat.mod_lt X (Nat.two_pow_pos 86)
  have hmod : ((2 ^ 86 - k) + X % 2 ^ 86) % 2 ^ 86 = X % 2 ^ 86 - k := by
    rw [show 2 ^ 86 - k + X % 2 ^ 86 = (X % 2 ^ 86 - k) + 2 ^ 86 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]; omega

private theorem add86_recombine_add (X k : Nat) (hhi : X % 2 ^ 86 + k < 2 ^ 86) :
    (k + X % 2 ^ 86) % 2 ^ 86 + 2 ^ 86 * (X / 2 ^ 86) = X + k := by
  have hdiv := Nat.div_add_mod X (2 ^ 86)
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Exact arithmetic helper for `GoodStep1 Y`: `(p - Y)` and `(if g then Y else p - Y)` stay clean in low 86 bits. -/
private theorem goodStep1_arith (g : Bool) (Y : Nat) (hY : Y < ECDSAAdd.p) (hg : GoodStep1 Y) :
    let exp := if g then Y else ECDSAAdd.p - Y
    let par := decide (exp % 2 = 1)
    let x1 := if par then exp - cNat else exp
    (g = false → cNat - 1 ≤ (2 ^ 256 - 1 - Y) % 2 ^ 86 ∧ 2 ^ 256 - 1 - Y - (cNat - 1) = ECDSAAdd.p - Y) ∧
    (cNat ≤ exp % 2 ^ 86) ∧
    (x1 < 2 ^ 256) ∧ (x1 % 2 = 0) ∧
    (x1 / 2 + 2 ^ 255 * par.toNat = halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p g 0 Y)) ∧
    (2 * (halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p g 0 Y)) % 2 ^ 256 = x1) ∧
    (decide (2 ^ 255 ≤ halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p g 0 Y)) = par) ∧
    (x1 % 2 ^ 86 + cNat < 2 ^ 86) ∧
    (g = false → (ECDSAAdd.p - Y) % 2 ^ 86 + (cNat - 1) < 2 ^ 86) := by
  rcases hg with ⟨hg1, hg2⟩
  have hp := p_add_cNat
  have hc_odd : cNat % 2 = 1 := by unfold cNat; decide
  have hc_pos : 0 < cNat := by unfold cNat; decide
  have hp_odd : ECDSAAdd.p % 2 = 1 := by omega
  have hc_86 : 2 * cNat < 2 ^ 86 := by
    have : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
    exact this.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have hpow : 2 ^ 86 * 2 ^ 170 = 2 ^ 256 := by rw [← pow_add]
  have hpow' : 2 ^ 170 * 2 ^ 86 = 2 ^ 256 := by rw [← pow_add]
  have hq_lt : Y / 2 ^ 86 < 2 ^ 170 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 86), hpow']; exact hY.trans p_lt_two256
  have hY_div := Nat.div_add_mod Y (2 ^ 86)
  have hY_mod := Nat.mod_lt Y (Nat.two_pow_pos 86)
  have hcomp_mod : (2 ^ 256 - 1 - Y) % 2 ^ 86 = 2 ^ 86 - 1 - Y % 2 ^ 86 := by
    have hmul : 2 ^ 86 * (2 ^ 170 - 1 - Y / 2 ^ 86) = 2 ^ 256 - 2 ^ 86 - 2 ^ 86 * (Y / 2 ^ 86) := by
      have h1 : 2 ^ 86 * (2 ^ 170 - 1) = 2 ^ 256 - 2 ^ 86 := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow]
      rw [Nat.mul_sub_left_distrib, h1]
    have hle : 2 ^ 86 * (Y / 2 ^ 86) + 2 ^ 86 ≤ 2 ^ 256 := by
      have := Nat.mul_le_mul_left (2 ^ 86) (Nat.succ_le_of_lt hq_lt); rw [Nat.mul_succ, hpow] at this; exact this
    have heq : 2 ^ 256 - 1 - Y = (2 ^ 86 - 1 - Y % 2 ^ 86) + 2 ^ 86 * (2 ^ 170 - 1 - Y / 2 ^ 86) := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hpY_mod : (ECDSAAdd.p - Y) % 2 ^ 86 = 2 ^ 86 - cNat - Y % 2 ^ 86 := by
    have h1 := add86_recombine_sub (2 ^ 256 - 1 - Y) (cNat - 1) (by omega) (by rw [hcomp_mod]; omega)
    have hsub : 2 ^ 256 - 1 - Y - (cNat - 1) = ECDSAAdd.p - Y := by omega
    rw [hsub] at h1
    rw [← h1, Nat.add_mul_mod_self_left, Nat.mod_mod, hcomp_mod]
    rw [show 2 ^ 86 - (cNat - 1) + (2 ^ 86 - 1 - Y % 2 ^ 86) = (2 ^ 86 - cNat - Y % 2 ^ 86) + 2 ^ 86 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hY_pos : 0 < Y := by omega
  have hsn : skywalkSignedNat ECDSAAdd.p g 0 Y = if g then Y else ECDSAAdd.p - Y := by
    cases g <;> simp only [skywalkSignedNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · exact Nat.mod_eq_of_lt (by omega)
    · exact Nat.mod_eq_of_lt hY
  have hexp_lt : (if g then Y else ECDSAAdd.p - Y) < ECDSAAdd.p := by cases g <;> simp <;> omega
  have hexp_lo : cNat ≤ (if g then Y else ECDSAAdd.p - Y) % 2 ^ 86 := by
    cases g
    · simp only [Bool.false_eq_true, ↓reduceIte, hpY_mod]; omega
    · simpa only [↓reduceIte] using hg1
  have hexp_hi : (if g then Y else ECDSAAdd.p - Y) % 2 ^ 86 + cNat < 2 ^ 86 := by
    cases g
    · simp only [Bool.false_eq_true, ↓reduceIte, hpY_mod]; omega
    · simp only [↓reduceIte]; omega
  dsimp only
  rw [hsn]
  set E := if g then Y else ECDSAAdd.p - Y
  have hE_lt : E < ECDSAAdd.p := hexp_lt
  have hE_lo : cNat ≤ E % 2 ^ 86 := hexp_lo
  have hE_hi : E % 2 ^ 86 + cNat < 2 ^ 86 := hexp_hi
  have hE_div := Nat.div_add_mod E (2 ^ 86)
  have hE_mod := Nat.mod_lt E (Nat.two_pow_pos 86)
  have hE_ge : cNat ≤ E := by omega
  have h256 : 2 * 2 ^ 255 = 2 ^ 256 := by rw [← pow_succ']
  have hx1_mod : (if decide (E % 2 = 1) then E - cNat else E) % 2 ^ 86 =
      if decide (E % 2 = 1) then E % 2 ^ 86 - cNat else E % 2 ^ 86 := by
    split_ifs
    · have h1 := add86_recombine_sub E cNat (by omega) hE_lo
      rw [← h1, Nat.add_mul_mod_self_left, Nat.mod_mod,
        show 2 ^ 86 - cNat + E % 2 ^ 86 = (E % 2 ^ 86 - cNat) + 2 ^ 86 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rfl
  refine ⟨fun hgf => ⟨by rw [hcomp_mod]; omega, by omega⟩, hE_lo, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => by rw [hpY_mod]; omega⟩
  · split_ifs <;> omega
  · split_ifs with h <;> (simp only [decide_eq_true_eq] at h; omega)
  · unfold halveMod
    by_cases hE0 : E % 2 = 0
    · have hd0 : decide (E % 2 = 1) = false := decide_eq_false (by omega)
      rw [hd0, if_pos hE0]; simp only [Bool.false_eq_true, Bool.toNat_false, ↓reduceIte]; omega
    · have hd1 : decide (E % 2 = 1) = true := decide_eq_true (by omega)
      rw [hd1, if_neg hE0]; simp only [Bool.toNat_true, ↓reduceIte]; omega
  · unfold halveMod
    by_cases hE0 : E % 2 = 0
    · have hd0 : decide (E % 2 = 1) = false := decide_eq_false (by omega)
      rw [hd0, if_pos hE0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hd1 : decide (E % 2 = 1) = true := decide_eq_true (by omega)
      rw [hd1, if_neg hE0]; simp only [↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · unfold halveMod
    by_cases hE0 : E % 2 = 0
    · have hd0 : decide (E % 2 = 1) = false := decide_eq_false (by omega)
      rw [hd0, if_pos hE0]
      exact decide_eq_false (by omega)
    · have hd1 : decide (E % 2 = 1) = true := decide_eq_true (by omega)
      rw [hd1, if_neg hE0]
      exact decide_eq_true (by omega)
  · rw [hx1_mod]; split_ifs <;> omega

private theorem step1_const_bounds :
    cNat < 2 ^ 86 ∧ 1 < cNat ∧ 2 ^ 86 - (cNat - 1) < 2 ^ 86 ∧ 2 ^ 86 - cNat < 2 ^ 86 ∧ cNat - 1 < 2 ^ 86 := by
  have h1 : cNat < 2 ^ 35 := by unfold cNat; decide
  have h2 : cNat < 2 ^ 86 := h1.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have h3 : 1 < cNat := by unfold cNat; decide
  exact ⟨h2, h3, by omega, by omega, by omega⟩

private theorem swap_skywalkFieldNat (sB : Bool) (H Y : Nat) :
    (if sB then Y else H) = (if sB then (Y, H) else (H, Y)).1 ∧
    (if sB then H else Y) = (if sB then (Y, H) else (H, Y)).2 := by
  cases sB <;> exact ⟨rfl, rfl⟩

private theorem unswap_skywalkFieldNat (sB : Bool) (H Y : Nat) :
    (if sB then (if sB then (Y, H) else (H, Y)).2 else (if sB then (Y, H) else (H, Y)).1) = H ∧
    (if sB then (if sB then (Y, H) else (H, Y)).1 else (if sB then (Y, H) else (H, Y)).2) = Y := by
  cases sB <;> exact ⟨rfl, rfl⟩

private theorem step1_constAdd86_recombine (rReg : List Wire) (hr : rReg.length = 256) (hnd_r : rReg.Nodup)
    (b_before b_after : BasisState)
    (hfr : ∀ q, q ∉ rReg.take 86 → b_after q = b_before q)
    (hlo : ECDSAAdd.regValue (rReg.take 86) b_after = (k + ECDSAAdd.regValue (rReg.take 86) b_before) % 2 ^ 86) :
    ECDSAAdd.regValue rReg b_after =
      (k + ECDSAAdd.regValue rReg b_before % 2 ^ 86) % 2 ^ 86 + 2 ^ 86 * (ECDSAAdd.regValue rReg b_before / 2 ^ 86) := by
  have htake86_len : (rReg.take 86).length = 86 := by simp [hr]
  have hsp := regValue_take_drop rReg 86 b_before (by omega)
  have hhi : ECDSAAdd.regValue (rReg.drop 86) b_after = ECDSAAdd.regValue (rReg.drop 86) b_before := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    apply hfr q; intro hm
    have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hm
    have h3 := List.nodup_iff_count.mp hnd_r q
    have h4 : rReg.count q = (rReg.take 86).count q + (rReg.drop 86).count q := by
      conv_lhs => rw [← List.take_append_drop 86 rReg]; rw [List.count_append]
    omega
  have hrec : ECDSAAdd.regValue rReg b_after =
      ECDSAAdd.regValue (rReg.take 86) b_after + 2 ^ 86 * ECDSAAdd.regValue (rReg.drop 86) b_after := by
    conv_lhs => rw [← List.take_append_drop 86 rReg]; rw [regValue_append, htake86_len]
  rw [hrec, hlo, hhi, hsp.1, hsp.2]

private theorem run_single_X (w : Wire) (m : List Bool) (s : State) :
    (run [Instr.X w] m s).phase = s.phase ∧
    (run [Instr.X w] m s).basis w = !s.basis w ∧
    ∀ q, q ≠ w → (run [Instr.X w] m s).basis q = s.basis q := by
  refine ⟨rfl, ?_, fun q hq => ?_⟩
  · change writeBit s.basis w (!s.basis w) w = !s.basis w; simp [writeBit]
  · change writeBit s.basis w (!s.basis w) q = s.basis q; simp [writeBit, hq]

private theorem run_X_CX_diff (w1 c2 t2 : Wire) (h12 : w1 ≠ t2) (hc1 : c2 ≠ w1) (m : List Bool) (s : State) :
    (run [Instr.X w1, Instr.CX c2 t2] m s).phase = s.phase ∧
    (run [Instr.X w1, Instr.CX c2 t2] m s).basis w1 = !s.basis w1 ∧
    (run [Instr.X w1, Instr.CX c2 t2] m s).basis t2 = (s.basis t2 ^^ s.basis c2) ∧
    ∀ q, q ≠ w1 → q ≠ t2 → (run [Instr.X w1, Instr.CX c2 t2] m s).basis q = s.basis q := by
  refine ⟨rfl, ?_, ?_, fun q hq1 hq2 => ?_⟩
  · change writeBit (writeBit s.basis w1 (!s.basis w1)) t2 _ w1 = !s.basis w1
    simp [writeBit, h12]
  · change writeBit (writeBit s.basis w1 (!s.basis w1)) t2
      (writeBit s.basis w1 (!s.basis w1) t2 ^^ writeBit s.basis w1 (!s.basis w1) c2) t2 = _
    simp [writeBit, h12.symm, hc1]
  · change writeBit (writeBit s.basis w1 (!s.basis w1)) t2 _ q = s.basis q
    simp [writeBit, hq1, hq2]

private theorem run_CX_X_diff (c1 t1 w2 : Wire) (h12 : t1 ≠ w2) (m : List Bool) (s : State) :
    (run [Instr.CX c1 t1, Instr.X w2] m s).phase = s.phase ∧
    (run [Instr.CX c1 t1, Instr.X w2] m s).basis t1 = (s.basis t1 ^^ s.basis c1) ∧
    (run [Instr.CX c1 t1, Instr.X w2] m s).basis w2 = !s.basis w2 ∧
    ∀ q, q ≠ t1 → q ≠ w2 → (run [Instr.CX c1 t1, Instr.X w2] m s).basis q = s.basis q := by
  refine ⟨rfl, ?_, ?_, fun q hq1 hq2 => ?_⟩
  · change writeBit (writeBit s.basis t1 (s.basis t1 ^^ s.basis c1)) w2 _ t1 = _
    simp [writeBit, h12]
  · change writeBit (writeBit s.basis t1 (s.basis t1 ^^ s.basis c1)) w2
      (!(writeBit s.basis t1 (s.basis t1 ^^ s.basis c1)) w2) w2 = !s.basis w2
    simp [writeBit, h12.symm]
  · change writeBit (writeBit s.basis t1 (s.basis t1 ^^ s.basis c1)) w2 _ q = s.basis q
    simp [writeBit, hq1, hq2]

private theorem run_X_CX_same (c t : Wire) (hct : c ≠ t) (m : List Bool) (s : State) :
    (run [Instr.X t, Instr.CX c t] m s).phase = s.phase ∧
    (run [Instr.X t, Instr.CX c t] m s).basis t = ((!s.basis t) ^^ s.basis c) ∧
    ∀ q, q ≠ t → (run [Instr.X t, Instr.CX c t] m s).basis q = s.basis q := by
  refine ⟨rfl, ?_, fun q hq => ?_⟩
  · change writeBit (writeBit s.basis t (!s.basis t)) t
      (writeBit s.basis t (!s.basis t) t ^^ writeBit s.basis t (!s.basis t) c) t = _
    simp [writeBit, hct]
  · change writeBit (writeBit s.basis t (!s.basis t)) t _ q = s.basis q
    simp [writeBit, hq]

private theorem run_CX_X_same (c t : Wire) (m : List Bool) (s : State) :
    (run [Instr.CX c t, Instr.X t] m s).phase = s.phase ∧
    (run [Instr.CX c t, Instr.X t] m s).basis t = !(s.basis t ^^ s.basis c) ∧
    ∀ q, q ≠ t → (run [Instr.CX c t, Instr.X t] m s).basis q = s.basis q := by
  refine ⟨rfl, ?_, fun q hq => ?_⟩
  · change writeBit (writeBit s.basis t (s.basis t ^^ s.basis c)) t
      (!(writeBit s.basis t (s.basis t ^^ s.basis c)) t) t = _
    simp [writeBit]
  · change writeBit (writeBit s.basis t (s.basis t ^^ s.basis c)) t _ q = s.basis q
    simp [writeBit, hq]

attribute [local irreducible] ECDSAAdd.run

theorem pmStep1Div_correct (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire)
    (hy : yReg.length = 256) (hr : rReg.length = 256) (hc : carry.length = 86)
    (hnd : (g1 :: s1 :: par :: cin :: (yReg ++ rReg ++ carry)).Nodup)
    (s : State) (m : List Bool)
    (hY_lt : ECDSAAdd.regValue yReg s.basis < ECDSAAdd.p)
    (hr0 : ECDSAAdd.regValue rReg s.basis = 0)
    (hpar0 : s.basis par = false) (hcin0 : s.basis cin = false)
    (hcar0 : ∀ w ∈ carry, s.basis w = false)
    (hgood : GoodStep1 (ECDSAAdd.regValue yReg s.basis)) :
    let res := run (pmStep1Div g1 s1 yReg rReg carry par cin) m s
    let out := skywalkFieldNat ECDSAAdd.p (s.basis g1) (s.basis s1) 0 (ECDSAAdd.regValue yReg s.basis)
    res.phase = s.phase ∧
    (∀ q, q ∉ rReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue rReg res.basis = out.1 ∧
    ECDSAAdd.regValue yReg res.basis = out.2 := by
  have hcnt := List.nodup_iff_count.mp hnd
  set Y := ECDSAAdd.regValue yReg s.basis
  set gB := s.basis g1
  set sB := s.basis s1
  have har := goodStep1_arith gB Y hY_lt hgood
  set E := if gB then Y else ECDSAAdd.p - Y
  set pB := decide (E % 2 = 1)
  set x1 := if pB then E - cNat else E
  have hnot_r (u : Wire) (hu : u ∈ [g1, s1, par, cin] ∨ u ∈ yReg ∨ u ∈ carry) : u ∉ rReg := fun hmr => by
    have h1 := List.count_pos_iff.mpr hmr; have h2 := hcnt u
    rcases hu with hu | hu | hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
  have hd_gs : g1 ≠ s1 := by intro e; subst e; have := hcnt g1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_gp : g1 ≠ par := by intro e; subst e; have := hcnt g1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_gc : g1 ≠ cin := by intro e; subst e; have := hcnt g1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sp : s1 ≠ par := by intro e; subst e; have := hcnt s1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sc : s1 ≠ cin := by intro e; subst e; have := hcnt s1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_pc : par ≠ cin := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hnd_r : rReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_cp : (yReg ++ rReg).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_not : (g1 :: rReg).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_m : (cin :: (rReg.take 86 ++ carry.take 85)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.take_sublist 86 rReg).count_le u; have h2 := (List.take_sublist 85 carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_rot : (par :: rReg).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_sw : (s1 :: (rReg ++ yReg)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  -- Split `pmStep1Div` into 8 sequential pieces
  let P1 := copyRegister none yReg rReg
  let P2 := [Instr.X g1]
  let P3 := ctrlNotReg g1 rReg
  let P4 := mappedConstAdd (some g1) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - (cNat - 1))
  let P5 := [Instr.X g1, Instr.CX (rReg.headD 0) par]
  let P6 := mappedConstAdd (some par) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - cNat)
  let P7 := rotateRight (rReg ++ [par])
  let P8 := swapRegisters s1 rReg yReg
  have heq : pmStep1Div g1 s1 yReg rReg carry par cin =
      ((((((P1 ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) ++ P7) ++ P8 := by
    simp only [pmStep1Div, P1, P2, P3, P4, P5, P6, P7, P8, List.append_assoc]
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, run (p ++ q) r st = run q r2 (run p r1 st) := ⟨_, _, run_append p q r st⟩
  dsimp only
  rw [heq]
  obtain ⟨m17, m8, hr'⟩ := hsplit _ _ m s; rw [hr']; clear hr'
  obtain ⟨m16, m7, hr'⟩ := hsplit _ _ m17 s; rw [hr']; clear hr'
  obtain ⟨m15, m6, hr'⟩ := hsplit _ _ m16 s; rw [hr']; clear hr'
  obtain ⟨m14, m5, hr'⟩ := hsplit _ _ m15 s; rw [hr']; clear hr'
  obtain ⟨m13, m4, hr'⟩ := hsplit _ _ m14 s; rw [hr']; clear hr'
  obtain ⟨m12, m3, hr'⟩ := hsplit _ _ m13 s; rw [hr']; clear hr'
  obtain ⟨m1, m2, hr'⟩ := hsplit _ _ m12 s; rw [hr']; clear hr'
  obtain ⟨s1', hs1⟩ : ∃ st, run P1 m1 s = st := ⟨_, rfl⟩; rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ st, run P2 m2 s1' = st := ⟨_, rfl⟩; rw [hs2]
  obtain ⟨s3, hs3⟩ : ∃ st, run P3 m3 s2 = st := ⟨_, rfl⟩; rw [hs3]
  obtain ⟨s4, hs4⟩ : ∃ st, run P4 m4 s3 = st := ⟨_, rfl⟩; rw [hs4]
  obtain ⟨s5, hs5⟩ : ∃ st, run P5 m5 s4 = st := ⟨_, rfl⟩; rw [hs5]
  obtain ⟨s6, hs6⟩ : ∃ st, run P6 m6 s5 = st := ⟨_, rfl⟩; rw [hs6]
  obtain ⟨s7, hs7⟩ : ∃ st, run P7 m7 s6 = st := ⟨_, rfl⟩; rw [hs7]
  obtain ⟨s8, hs8⟩ : ∃ st, run P8 m8 s7 = st := ⟨_, rfl⟩; rw [hs8]
  -- P1: copyRegister none yReg rReg -> `rReg = Y`
  obtain ⟨hp1, hfr1, hrv1⟩ := copyRegister_correct none yReg rReg (by omega) hnd_cp (by simp) s m1
  rw [hs1] at hp1 hfr1 hrv1
  rw [hr0, copyValue, Nat.zero_xor] at hrv1
  -- P2: X g1
  have hs2_eq : s2.phase = s1'.phase ∧ s2.basis g1 = !gB ∧ ∀ q, q ≠ g1 → s2.basis q = s1'.basis q := by
    have h := run_single_X g1 m2 s1'
    rw [show run [Instr.X g1] m2 s1' = s2 from hs2] at h
    exact ⟨h.1, h.2.1.trans (congrArg (!·) (hfr1 g1 (hnot_r g1 (by simp)))), h.2.2⟩
  -- P3: ctrlNotReg g1 rReg -> `rReg = if !gB then 2^256 - 1 - Y else Y`
  obtain ⟨hp3, hfr3, hrv3⟩ := ctrlNotReg_correct g1 rReg hnd_not s2 m3
  rw [hs3] at hp3 hfr3 hrv3
  have hs2_r : ECDSAAdd.regValue rReg s2.basis = Y :=
    (ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hs2_eq.2.2 q (fun e => hnot_r g1 (by simp) (e ▸ hq)))).trans hrv1
  rw [hr, hs2_eq.2.1, hs2_r] at hrv3
  -- P4: mappedConstAdd (some g1) (rReg.take 86) (carry.take 85) cin (2^86 - (cNat - 1)) -> `rReg = E`
  have hg1_away : ∀ q ∈ some g1, q ∉ cin :: (rReg.take 86 ++ carry.take 85) := fun q hq hm => by
    simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt g1
    have h3 := (List.take_sublist 86 rReg).count_le g1; have h4 := (List.take_sublist 85 carry).count_le g1
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hs3_out (q : Wire) (hqr : q ∉ rReg) (hqg : q ≠ g1) : s3.basis q = s.basis q :=
    (hfr3 q hqr).trans ((hs2_eq.2.2 q hqg).trans (hfr1 q hqr))
  have hs3_car : ∀ w ∈ carry.take 85, s3.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne : w ≠ g1 := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    exact (hs3_out w (hnot_r w (Or.inr (Or.inr hwc))) hne).trans (hcar0 w hwc)
  have htake86_len : (rReg.take 86).length = 86 := by simp [hr]
  have hcar85_len : (carry.take 85).length + 1 = (rReg.take 86).length := by simp [hr, hc]
  have hcb := step1_const_bounds
  obtain ⟨hp4, hfr4, hrv4⟩ := mappedConstAdd_correct (some g1) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - (cNat - 1))
    hnd_m hg1_away hcar85_len (by rw [htake86_len]; exact hcb.2.2.1) s3 m4 hs3_car
  rw [hs4] at hp4 hfr4 hrv4
  have hs3_g1 : s3.basis g1 = !gB := (hfr3 g1 (hnot_r g1 (by simp))).trans hs2_eq.2.1
  have hs3_cin : s3.basis cin = false := (hs3_out cin (hnot_r cin (by simp)) hd_gc.symm).trans hcin0
  have hs4_r : ECDSAAdd.regValue rReg s4.basis = E := by
    rw [htake86_len] at hrv4
    simp only [mappedEnabled, Option.map_some, Option.getD_some, hs3_g1, hs3_cin, Bool.toNat_false, Nat.add_zero] at hrv4
    rw [step1_constAdd86_recombine rReg hr hnd_r s3.basis s4.basis hfr4 hrv4, hrv3]
    cases hg : gB
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, E, hg]
      exact (add86_recombine_sub (2 ^ 256 - 1 - Y) (cNat - 1) hcb.2.2.2.2 (har.1 hg).1).trans (har.1 hg).2
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_mod, E, hg]
      rw [Nat.add_comm, Nat.div_add_mod]
  -- P5: [X g1, CX rReg[0] par] -> restores `g1 ← gB`, sets `par ← pB`
  have hs4_g1 : s4.basis g1 = !gB := (hfr4 g1 (fun hm => hnot_r g1 (by simp) (List.mem_of_mem_take hm))).trans hs3_g1
  have hs4_par : s4.basis par = false :=
    (hfr4 par (fun hm => hnot_r par (by simp) (List.mem_of_mem_take hm))).trans ((hs3_out par (hnot_r par (by simp)) hd_gp.symm).trans hpar0)
  have hs4_b0 : s4.basis (rReg.headD 0) = pB := by
    rw [regValue_headD_parity rReg s4.basis (by omega), hs4_r]
  have h0_mem : rReg.headD 0 ∈ rReg := headD_mem_of_pos rReg (by omega)
  have h0_ne_g1 : rReg.headD 0 ≠ g1 := fun e => hnot_r g1 (by simp) (e ▸ h0_mem)
  have hs5_eq : s5.phase = s4.phase ∧ s5.basis g1 = gB ∧ s5.basis par = pB ∧
      ∀ q, q ≠ g1 → q ≠ par → s5.basis q = s4.basis q := by
    have h := run_X_CX_diff g1 (rReg.headD 0) par hd_gp h0_ne_g1 m5 s4
    rw [show run [Instr.X g1, Instr.CX (rReg.headD 0) par] m5 s4 = s5 from hs5] at h
    exact ⟨h.1, by rw [h.2.1, hs4_g1, Bool.not_not], by rw [h.2.2.1, hs4_par, hs4_b0, Bool.false_xor], h.2.2.2⟩
  -- P6: mappedConstAdd (some par) (rReg.take 86) (carry.take 85) cin (2^86 - cNat) -> `rReg = x1`
  have hpar_away : ∀ q ∈ some par, q ∉ cin :: (rReg.take 86 ++ carry.take 85) := fun q hq hm => by
    simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt par
    have h3 := (List.take_sublist 86 rReg).count_le par; have h4 := (List.take_sublist 85 carry).count_le par
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hs5_car : ∀ w ∈ carry.take 85, s5.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne1 : w ≠ g1 := fun e => by subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    have hne2 : w ≠ par := fun e => by subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    exact (hs5_eq.2.2.2 w hne1 hne2).trans ((hfr4 w (fun hm => hnot_r w (Or.inr (Or.inr hwc)) (List.mem_of_mem_take hm))).trans (hs3_car w hw))
  obtain ⟨hp6, hfr6, hrv6⟩ := mappedConstAdd_correct (some par) (rReg.take 86) (carry.take 85) cin (2 ^ 86 - cNat)
    hnd_m hpar_away hcar85_len (by rw [htake86_len]; exact hcb.2.2.2.1) s5 m6 hs5_car
  rw [hs6] at hp6 hfr6 hrv6
  have hs5_cin : s5.basis cin = false :=
    (hs5_eq.2.2.2 cin hd_gc.symm hd_pc.symm).trans ((hfr4 cin (fun hm => hnot_r cin (by simp) (List.mem_of_mem_take hm))).trans hs3_cin)
  have hs5_r : ECDSAAdd.regValue rReg s5.basis = E :=
    (ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hs5_eq.2.2.2 q (fun e => hnot_r g1 (by simp) (e ▸ hq)) (fun e => hnot_r par (by simp) (e ▸ hq)))).trans hs4_r
  have hs6_r : ECDSAAdd.regValue rReg s6.basis = x1 := by
    rw [htake86_len] at hrv6
    simp only [mappedEnabled, Option.map_some, Option.getD_some, hs5_eq.2.2.1, hs5_cin, Bool.toNat_false, Nat.add_zero] at hrv6
    rw [step1_constAdd86_recombine rReg hr hnd_r s5.basis s6.basis hfr6 hrv6, hs5_r]
    cases hp : pB
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_mod, x1, hp]
      rw [Nat.add_comm, Nat.div_add_mod]
    · simp only [↓reduceIte, x1, hp]
      exact add86_recombine_sub E cNat hcb.1 har.2.1
  -- P7: rotateRight (rReg ++ [par]) -> `rReg = halveMod p (skywalkSignedNat p gB 0 Y)`, `par ← false`!
  have hs6_par : s6.basis par = pB := (hfr6 par (fun hm => hnot_r par (by simp) (List.mem_of_mem_take hm))).trans hs5_eq.2.2.1
  obtain ⟨hp7, hfr7, hpar7, hrv7⟩ := finishHalving_correct rReg par hr hnd_rot s6 m7 (hs6_r.symm ▸ har.2.2.2.1)
  rw [hs7] at hp7 hfr7 hpar7 hrv7
  rw [hs6_r, hs6_par, har.2.2.2.2.1] at hrv7
  -- P8: swapRegisters s1 rReg yReg
  have hs7_out (q : Wire) (hqr : q ∉ rReg) : s7.basis q = s.basis q := by
    by_cases hqp : q = par
    · rw [hqp, hpar7, hpar0]
    · rw [hfr7 q hqr hqp, hfr6 q (fun hm => hqr (List.mem_of_mem_take hm))]
      by_cases hqg : q = g1
      · rw [hqg, hs5_eq.2.1]
      · exact (hs5_eq.2.2.2 q hqg hqp).trans ((hfr4 q (fun hm => hqr (List.mem_of_mem_take hm))).trans (hs3_out q hqr hqg))
  have hs7_s1 : s7.basis s1 = sB := hs7_out s1 (hnot_r s1 (by simp))
  have hs7_y : ECDSAAdd.regValue yReg s7.basis = Y :=
    ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hs7_out q (hnot_r q (Or.inr (Or.inl hq))))
  obtain ⟨hp8, hfr8, hrv8_r, hrv8_y⟩ := swapRegisters_correct s1 rReg yReg (by omega) hnd_sw s7 m8
  rw [hs8] at hp8 hfr8 hrv8_r hrv8_y
  refine ⟨hp8.trans (hp7.trans (hp6.trans (hs5_eq.1.trans (hp4.trans (hp3.trans (hs2_eq.1.trans hp1)))))), ?_, ?_, ?_⟩
  · intro q hqr hqy; exact (hfr8 q hqr hqy).trans (hs7_out q hqr)
  · rw [hrv8_r, hs7_s1, hrv7, hs7_y]; exact (swap_skywalkFieldNat sB _ Y).1
  · rw [hrv8_y, hs7_s1, hrv7, hs7_y]; exact (swap_skywalkFieldNat sB _ Y).2

theorem pmStep1Mul_correct (g1 s1 : Wire) (yReg rReg carry : List Wire) (par cin : Wire)
    (hy : yReg.length = 256) (hr : rReg.length = 256) (hc : carry.length = 86)
    (hnd : (g1 :: s1 :: par :: cin :: (yReg ++ rReg ++ carry)).Nodup)
    (s : State) (m : List Bool) (Y : Nat) (hY_lt : Y < ECDSAAdd.p) (hgood : GoodStep1 Y)
    (hin_r : ECDSAAdd.regValue rReg s.basis = (skywalkFieldNat ECDSAAdd.p (s.basis g1) (s.basis s1) 0 Y).1)
    (hin_y : ECDSAAdd.regValue yReg s.basis = (skywalkFieldNat ECDSAAdd.p (s.basis g1) (s.basis s1) 0 Y).2)
    (hpar0 : s.basis par = false) (hcin0 : s.basis cin = false)
    (hcar0 : ∀ w ∈ carry, s.basis w = false) :
    let res := run (pmStep1Mul g1 s1 yReg rReg carry par cin) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ rReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue rReg res.basis = 0 ∧
    ECDSAAdd.regValue yReg res.basis = Y := by
  have hcnt := List.nodup_iff_count.mp hnd
  set gB := s.basis g1
  set sB := s.basis s1
  have har := goodStep1_arith gB Y hY_lt hgood
  set E := if gB then Y else ECDSAAdd.p - Y
  set pB := decide (E % 2 = 1)
  set x1 := if pB then E - cNat else E
  set H := halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p gB 0 Y)
  have hnot_r (u : Wire) (hu : u ∈ [g1, s1, par, cin] ∨ u ∈ yReg ∨ u ∈ carry) : u ∉ rReg := fun hmr => by
    have h1 := List.count_pos_iff.mpr hmr; have h2 := hcnt u
    rcases hu with hu | hu | hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
  have hnot_y (u : Wire) (hu : u ∈ [g1, s1, par, cin] ∨ u ∈ carry) : u ∉ yReg := fun hmy => by
    have h1 := List.count_pos_iff.mpr hmy; have h2 := hcnt u
    rcases hu with hu | hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
  have hd_gs : g1 ≠ s1 := by intro e; subst e; have := hcnt g1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_gp : g1 ≠ par := by intro e; subst e; have := hcnt g1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_gc : g1 ≠ cin := by intro e; subst e; have := hcnt g1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sp : s1 ≠ par := by intro e; subst e; have := hcnt s1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sc : s1 ≠ cin := by intro e; subst e; have := hcnt s1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_pc : par ≠ cin := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hnd_r : rReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_cp : (yReg ++ rReg).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_not : (g1 :: rReg).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_m : (cin :: (rReg.take 86 ++ carry.take 85)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.take_sublist 86 rReg).count_le u; have h2 := (List.take_sublist 85 carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_rot : (par :: rReg).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_sw : (s1 :: (rReg ++ yReg)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  let P1 := swapRegisters s1 rReg yReg
  let P2 := rotateLeft (rReg ++ [par])
  let P3 := mappedConstAdd (some par) (rReg.take 86) (carry.take 85) cin cNat
  let P4 := [Instr.CX (rReg.headD 0) par, Instr.X g1]
  let P5 := mappedConstAdd (some g1) (rReg.take 86) (carry.take 85) cin (cNat - 1)
  let P6 := ctrlNotReg g1 rReg
  let P7 := [Instr.X g1]
  let P8 := copyRegister none yReg rReg
  have heq : pmStep1Mul g1 s1 yReg rReg carry par cin =
      ((((((P1 ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) ++ P7) ++ P8 := by
    simp only [pmStep1Mul, P1, P2, P3, P4, P5, P6, P7, P8, List.append_assoc]
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, run (p ++ q) r st = run q r2 (run p r1 st) := ⟨_, _, run_append p q r st⟩
  dsimp only
  rw [heq]
  obtain ⟨m17, m8, hr'⟩ := hsplit _ _ m s; rw [hr']; clear hr'
  obtain ⟨m16, m7, hr'⟩ := hsplit _ _ m17 s; rw [hr']; clear hr'
  obtain ⟨m15, m6, hr'⟩ := hsplit _ _ m16 s; rw [hr']; clear hr'
  obtain ⟨m14, m5, hr'⟩ := hsplit _ _ m15 s; rw [hr']; clear hr'
  obtain ⟨m13, m4, hr'⟩ := hsplit _ _ m14 s; rw [hr']; clear hr'
  obtain ⟨m12, m3, hr'⟩ := hsplit _ _ m13 s; rw [hr']; clear hr'
  obtain ⟨m1, m2, hr'⟩ := hsplit _ _ m12 s; rw [hr']; clear hr'
  obtain ⟨s1', hs1⟩ : ∃ st, run P1 m1 s = st := ⟨_, rfl⟩; rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ st, run P2 m2 s1' = st := ⟨_, rfl⟩; rw [hs2]
  obtain ⟨s3, hs3⟩ : ∃ st, run P3 m3 s2 = st := ⟨_, rfl⟩; rw [hs3]
  obtain ⟨s4, hs4⟩ : ∃ st, run P4 m4 s3 = st := ⟨_, rfl⟩; rw [hs4]
  obtain ⟨s5, hs5⟩ : ∃ st, run P5 m5 s4 = st := ⟨_, rfl⟩; rw [hs5]
  obtain ⟨s6, hs6⟩ : ∃ st, run P6 m6 s5 = st := ⟨_, rfl⟩; rw [hs6]
  obtain ⟨s7, hs7⟩ : ∃ st, run P7 m7 s6 = st := ⟨_, rfl⟩; rw [hs7]
  obtain ⟨s8, hs8⟩ : ∃ st, run P8 m8 s7 = st := ⟨_, rfl⟩; rw [hs8]
  -- P1: swapRegisters s1 rReg yReg -> `(rReg, yReg) = (H, Y)`
  obtain ⟨hp1, hfr1, hrv1_r, hrv1_y⟩ := swapRegisters_correct s1 rReg yReg (by omega) hnd_sw s m1
  rw [hs1] at hp1 hfr1 hrv1_r hrv1_y
  have hs1_r : ECDSAAdd.regValue rReg s1'.basis = H := by
    have hsB_eq : s.basis s1 = sB := rfl
    rw [hrv1_r, hin_r, hin_y, hsB_eq]; exact (unswap_skywalkFieldNat sB H Y).1
  have hs1_y : ECDSAAdd.regValue yReg s1'.basis = Y := by
    have hsB_eq : s.basis s1 = sB := rfl
    rw [hrv1_y, hin_r, hin_y, hsB_eq]; exact (unswap_skywalkFieldNat sB H Y).2
  -- P2: rotateLeft (rReg ++ [par]) -> `rReg = x1`, `par = pB`
  have hs1_par : s1'.basis par = false := (hfr1 par (hnot_r par (by simp)) (hnot_y par (by simp))).trans hpar0
  obtain ⟨hp2, hfr2, hpar2, hrv2⟩ := startDoubling_correct rReg par hr hnd_rot s1' m2 hs1_par
  rw [hs2] at hp2 hfr2 hpar2 hrv2
  rw [hs1_r, har.2.2.2.2.2.2.1] at hpar2
  change s2.basis par = pB at hpar2
  rw [hs1_r, har.2.2.2.2.2.1] at hrv2
  change ECDSAAdd.regValue rReg s2.basis = x1 at hrv2
  -- P3: mappedConstAdd (some par) (rReg.take 86) (carry.take 85) cin cNat -> `rReg = E`
  have hpar_away : ∀ q ∈ some par, q ∉ cin :: (rReg.take 86 ++ carry.take 85) := fun q hq hm => by
    simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt par
    have h3 := (List.take_sublist 86 rReg).count_le par; have h4 := (List.take_sublist 85 carry).count_le par
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hs2_car : ∀ w ∈ carry.take 85, s2.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne : w ≠ par := fun e => by subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    exact (hfr2 w (hnot_r w (Or.inr (Or.inr hwc))) hne).trans ((hfr1 w (hnot_r w (Or.inr (Or.inr hwc))) (hnot_y w (Or.inr hwc))).trans (hcar0 w hwc))
  have htake86_len : (rReg.take 86).length = 86 := by simp [hr]
  have hcar85_len : (carry.take 85).length + 1 = (rReg.take 86).length := by simp [hr, hc]
  have hcb := step1_const_bounds
  obtain ⟨hp3, hfr3, hrv3⟩ := mappedConstAdd_correct (some par) (rReg.take 86) (carry.take 85) cin cNat
    hnd_m hpar_away hcar85_len (by rw [htake86_len]; exact hcb.1) s2 m3 hs2_car
  rw [hs3] at hp3 hfr3 hrv3
  have hs2_cin : s2.basis cin = false :=
    (hfr2 cin (hnot_r cin (by simp)) hd_pc.symm).trans ((hfr1 cin (hnot_r cin (by simp)) (hnot_y cin (by simp))).trans hcin0)
  have hs3_r : ECDSAAdd.regValue rReg s3.basis = E := by
    rw [htake86_len] at hrv3
    simp only [mappedEnabled, Option.map_some, Option.getD_some, hpar2, hs2_cin, Bool.toNat_false, Nat.add_zero] at hrv3
    rw [step1_constAdd86_recombine rReg hr hnd_r s2.basis s3.basis hfr3 hrv3, hrv2]
    cases hp : pB
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_mod, x1, hp]
      rw [Nat.add_comm, Nat.div_add_mod]
    · simp only [↓reduceIte]
      have hadd := add86_recombine_add x1 cNat har.2.2.2.2.2.2.2.1
      rw [hadd]; dsimp only [x1]; simp only [hp, ↓reduceIte]
      have hle : cNat ≤ E := by have := har.2.1; have := Nat.div_add_mod E (2 ^ 86); omega
      omega
  -- P4: [CX rReg[0] par, X g1] -> `par ← false`, `g1 ← !gB`
  have hs3_b0 : s3.basis (rReg.headD 0) = pB := by
    rw [regValue_headD_parity rReg s3.basis (by omega), hs3_r]
  have hs3_par : s3.basis par = pB := (hfr3 par (fun hm => hnot_r par (by simp) (List.mem_of_mem_take hm))).trans hpar2
  have hs3_g1 : s3.basis g1 = gB :=
    (hfr3 g1 (fun hm => hnot_r g1 (by simp) (List.mem_of_mem_take hm))).trans
      ((hfr2 g1 (hnot_r g1 (by simp)) hd_gp).trans (hfr1 g1 (hnot_r g1 (by simp)) (hnot_y g1 (by simp))))
  have hs4_eq : s4.phase = s3.phase ∧ s4.basis par = false ∧ s4.basis g1 = !gB ∧
      ∀ q, q ≠ par → q ≠ g1 → s4.basis q = s3.basis q := by
    have h := run_CX_X_diff (rReg.headD 0) par g1 hd_gp.symm m4 s3
    rw [show run [Instr.CX (rReg.headD 0) par, Instr.X g1] m4 s3 = s4 from hs4] at h
    exact ⟨h.1, by rw [h.2.1, hs3_par, hs3_b0, Bool.xor_self], by rw [h.2.2.1, hs3_g1], h.2.2.2⟩
  -- P5: mappedConstAdd (some g1) (rReg.take 86) (carry.take 85) cin (cNat - 1)
  have hg1_away : ∀ q ∈ some g1, q ∉ cin :: (rReg.take 86 ++ carry.take 85) := fun q hq hm => by
    simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt g1
    have h3 := (List.take_sublist 86 rReg).count_le g1; have h4 := (List.take_sublist 85 carry).count_le g1
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hs4_car : ∀ w ∈ carry.take 85, s4.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne1 : w ≠ par := fun e => by subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    have hne2 : w ≠ g1 := fun e => by subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    exact (hs4_eq.2.2.2 w hne1 hne2).trans ((hfr3 w (fun hm => hnot_r w (Or.inr (Or.inr hwc)) (List.mem_of_mem_take hm))).trans (hs2_car w hw))
  obtain ⟨hp5, hfr5, hrv5⟩ := mappedConstAdd_correct (some g1) (rReg.take 86) (carry.take 85) cin (cNat - 1)
    hnd_m hg1_away hcar85_len (by rw [htake86_len]; exact hcb.2.2.2.2) s4 m5 hs4_car
  rw [hs5] at hp5 hfr5 hrv5
  have hs4_cin : s4.basis cin = false :=
    (hs4_eq.2.2.2 cin hd_pc.symm hd_gc.symm).trans ((hfr3 cin (fun hm => hnot_r cin (by simp) (List.mem_of_mem_take hm))).trans hs2_cin)
  have hs4_r : ECDSAAdd.regValue rReg s4.basis = E :=
    (ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hs4_eq.2.2.2 q (fun e => hnot_r par (by simp) (e ▸ hq)) (fun e => hnot_r g1 (by simp) (e ▸ hq)))).trans hs3_r
  have hs5_r : ECDSAAdd.regValue rReg s5.basis = if !gB then 2 ^ 256 - 1 - Y else Y := by
    rw [htake86_len] at hrv5
    simp only [mappedEnabled, Option.map_some, Option.getD_some, hs4_eq.2.2.1, hs4_cin, Bool.toNat_false, Nat.add_zero] at hrv5
    rw [step1_constAdd86_recombine rReg hr hnd_r s4.basis s5.basis hfr5 hrv5, hs4_r]
    cases hg : gB
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, E, hg]
      have hadd := add86_recombine_add (ECDSAAdd.p - Y) (cNat - 1) (har.2.2.2.2.2.2.2.2 hg)
      rw [hadd]; have := p_add_cNat; have := hcb.2.1; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_mod, E, hg]
      rw [Nat.add_comm, Nat.div_add_mod]
  -- P6: ctrlNotReg g1 rReg -> `rReg = Y`
  obtain ⟨hp6, hfr6, hrv6⟩ := ctrlNotReg_correct g1 rReg hnd_not s5 m6
  rw [hs6] at hp6 hfr6 hrv6
  have hs5_g1 : s5.basis g1 = !gB := (hfr5 g1 (fun hm => hnot_r g1 (by simp) (List.mem_of_mem_take hm))).trans hs4_eq.2.2.1
  have hs6_r : ECDSAAdd.regValue rReg s6.basis = Y := by
    rw [hrv6, hr, hs5_g1, hs5_r]
    have hY256 := hY_lt.trans p_lt_two256
    cases gB
    · simp; omega
    · simp
  -- P7: X g1 -> restores `g1 ← gB`
  have hs6_g1 : s6.basis g1 = !gB := (hfr6 g1 (hnot_r g1 (by simp))).trans hs5_g1
  have hs7_eq : s7.phase = s6.phase ∧ s7.basis g1 = gB ∧ ∀ q, q ≠ g1 → s7.basis q = s6.basis q := by
    have h := run_single_X g1 m7 s6
    rw [show run [Instr.X g1] m7 s6 = s7 from hs7] at h
    exact ⟨h.1, by rw [h.2.1, hs6_g1, Bool.not_not], h.2.2⟩
  -- P8: copyRegister none yReg rReg -> `rReg = Y ^^^ Y = 0`!
  obtain ⟨hp8, hfr8, hrv8⟩ := copyRegister_correct none yReg rReg (by omega) hnd_cp (by simp) s7 m8
  rw [hs8] at hp8 hfr8 hrv8
  have hs7_out (q : Wire) (hqr : q ∉ rReg) (hqy : q ∉ yReg) : s7.basis q = s.basis q := by
    by_cases hqg : q = g1
    · rw [hqg, hs7_eq.2.1]
    · rw [hs7_eq.2.2 q hqg, hfr6 q hqr, hfr5 q (fun hm => hqr (List.mem_of_mem_take hm))]
      by_cases hqp : q = par
      · rw [hqp, hs4_eq.2.1, hpar0]
      · exact (hs4_eq.2.2.2 q hqp hqg).trans ((hfr3 q (fun hm => hqr (List.mem_of_mem_take hm))).trans
          ((hfr2 q hqr hqp).trans (hfr1 q hqr hqy)))
  have hs7_r : ECDSAAdd.regValue rReg s7.basis = Y :=
    (ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hs7_eq.2.2 q (fun e => hnot_r g1 (by simp) (e ▸ hq)))).trans hs6_r
  have hs7_y : ECDSAAdd.regValue yReg s7.basis = Y := by
    rw [← hs1_y]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hqr := hnot_r q (Or.inr (Or.inl hq))
    have hqg : q ≠ g1 := fun e => hnot_y g1 (by simp) (e ▸ hq)
    have hqp : q ≠ par := fun e => hnot_y par (by simp) (e ▸ hq)
    exact (hs7_eq.2.2 q hqg).trans ((hfr6 q hqr).trans ((hfr5 q (fun hm => hqr (List.mem_of_mem_take hm))).trans
      ((hs4_eq.2.2.2 q hqp hqg).trans ((hfr3 q (fun hm => hqr (List.mem_of_mem_take hm))).trans (hfr2 q hqr hqp)))))
  have hs8_y : ECDSAAdd.regValue yReg s8.basis = Y :=
    (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hfr8 q (hnot_r q (Or.inr (Or.inl hq))))).trans hs7_y
  refine ⟨hp8.trans (hs7_eq.1.trans (hp6.trans (hp5.trans (hs4_eq.1.trans (hp3.trans (hp2.trans hp1)))))), ?_, ?_, hs8_y⟩
  · intro q hqr hqy; exact (hfr8 q hqr).trans (hs7_out q hqr hqy)
  · rw [hrv8, hs7_r, hs7_y, copyValue, Nat.xor_self]

/-- Single-scalar failure cardinality for `GoodStep1 (α * κ).val`: `≤ 3 * cNat * 2^170`. -/
theorem goodStep1_bad_card {α : ECDSAAdd.Fp} (hα : α ≠ 0) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodStep1 (α * κ).val)).card ≤ 3 * cNat * 2 ^ 170 := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  have hc_pos : 0 < 2 * cNat := by unfold cNat; decide
  have hc_lt : 3 * cNat < 2 ^ 86 := by
    have : 3 * cNat < 2 ^ 35 := by unfold cNat; decide
    exact this.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  let S := Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodStep1 z.val)
  have hinj : Set.InjOn (fun κ : ECDSAAdd.Fp => α * κ)
      ((Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodStep1 (α * κ).val)) : Set ECDSAAdd.Fp) :=
    fun a _ b _ heq => mul_left_cancel₀ hα heq
  have hmaps : Set.MapsTo (fun κ : ECDSAAdd.Fp => α * κ)
      ((Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodStep1 (α * κ).val)) : Set ECDSAAdd.Fp) (S : Set ECDSAAdd.Fp) := by
    intro κ hκ; simpa [S] using hκ
  let g : ECDSAAdd.Fp → Fin (3 * cNat * 2 ^ 170) := fun z =>
    let q := z.val / 2 ^ 86
    let r := if z.val % 2 ^ 86 < cNat then z.val % 2 ^ 86 else cNat + (2 ^ 86 - 1 - z.val % 2 ^ 86) % (2 * cNat)
    ⟨r * 2 ^ 170 + q, by
      have hq : q < 2 ^ 170 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 86), ← pow_add]; exact z.isLt.trans p_lt_two256
      have hr : r < 3 * cNat := by
        dsimp only [r]; split_ifs
        · omega
        · have := Nat.mod_lt (2 ^ 86 - 1 - z.val % 2 ^ 86) hc_pos; omega
      have hle : (r + 1) * 2 ^ 170 ≤ 3 * cNat * 2 ^ 170 := Nat.mul_le_mul_right _ hr
      rw [Nat.add_mul, Nat.one_mul] at hle; omega⟩
  have hginj : Set.InjOn g (S : Set ECDSAAdd.Fp) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, S, GoodStep1, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at ha hb
    simp only [g, Fin.mk.injEq] at heq
    have hp170 := Nat.two_pow_pos 170
    have haq : ZMod.val a / 2 ^ 86 < 2 ^ 170 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 86), ← pow_add]; exact a.isLt.trans p_lt_two256
    have hbq : ZMod.val b / 2 ^ 86 < 2 ^ 170 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 86), ← pow_add]; exact b.isLt.trans p_lt_two256
    have hr : (if ZMod.val a % 2 ^ 86 < cNat then ZMod.val a % 2 ^ 86 else cNat + (2 ^ 86 - 1 - ZMod.val a % 2 ^ 86) % (2 * cNat)) =
        (if ZMod.val b % 2 ^ 86 < cNat then ZMod.val b % 2 ^ 86 else cNat + (2 ^ 86 - 1 - ZMod.val b % 2 ^ 86) % (2 * cNat)) := by
      have h1 := congrArg (· / 2 ^ 170) heq
      dsimp only at h1
      rw [Nat.mul_comm _ (2 ^ 170), Nat.mul_add_div hp170, Nat.div_eq_of_lt haq, Nat.add_zero,
          Nat.mul_comm _ (2 ^ 170), Nat.mul_add_div hp170, Nat.div_eq_of_lt hbq, Nat.add_zero] at h1
      exact h1
    have hq : ZMod.val a / 2 ^ 86 = ZMod.val b / 2 ^ 86 := by rw [hr] at heq; omega
    have ham : ZMod.val a % 2 ^ 86 < 2 ^ 86 := Nat.mod_lt _ (Nat.two_pow_pos 86)
    have hbm : ZMod.val b % 2 ^ 86 < 2 ^ 86 := Nat.mod_lt _ (Nat.two_pow_pos 86)
    have hmod_eq : ZMod.val a % 2 ^ 86 = ZMod.val b % 2 ^ 86 := by
      split_ifs at hr with h1 h2 h2
      · exact hr
      · omega
      · omega
      · have ha2 : 2 ^ 86 < ZMod.val a % 2 ^ 86 + 2 * cNat := by rcases ha with h | h; omega; exact h
        have hb2 : 2 ^ 86 < ZMod.val b % 2 ^ 86 + 2 * cNat := by rcases hb with h | h; omega; exact h
        have hma : (2 ^ 86 - 1 - ZMod.val a % 2 ^ 86) % (2 * cNat) = 2 ^ 86 - 1 - ZMod.val a % 2 ^ 86 := Nat.mod_eq_of_lt (by omega)
        have hmb : (2 ^ 86 - 1 - ZMod.val b % 2 ^ 86) % (2 * cNat) = 2 ^ 86 - 1 - ZMod.val b % 2 ^ 86 := Nat.mod_eq_of_lt (by omega)
        rw [hma, hmb] at hr; omega
    exact ZMod.val_injective _ (by rw [← Nat.div_add_mod (ZMod.val a) (2 ^ 86), ← Nat.div_add_mod (ZMod.val b) (2 ^ 86), hq, hmod_eq])
  have hS : S.card ≤ 3 * cNat * 2 ^ 170 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans hS

/-! ## Section 2. Skywalk Non-Degeneracy for Odd `0 < x < p` (All `t ≥ 2`) -/

theorem skywalk_odd_step0 (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) :
    ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) = ⟨(ECDSAAdd.p - x) / 2, x⟩ := by
  have hne : x ≠ 0 := by omega
  have hne2 : x % 2 ≠ 0 := by omega
  have hle : ¬ (ECDSAAdd.p ≤ x) := by omega
  simp [ECDSAAdd.SkywalkNat.init, ECDSAAdd.SkywalkNat.step, hne, hne2, hle]

theorem skywalk_step_preserves_lt (z : ECDSAAdd.SkywalkNat.State)
    (hv_odd : z.v % 2 = 1) (hv_pos : 0 < z.v) (hsum : 2 * z.u + z.v < ECDSAAdd.p) :
    let z' := ECDSAAdd.SkywalkNat.step z
    0 < z'.v ∧ z'.v % 2 = 1 ∧ 2 * z'.u + z'.v < ECDSAAdd.p := by
  cases z with
  | mk u v =>
    dsimp only at hv_odd hv_pos hsum ⊢
    unfold ECDSAAdd.SkywalkNat.step
    dsimp only
    split_ifs <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩

/-- For ANY odd `0 < x < p` and EVERY step `t ≥ 2`, `z_t = SkywalkNat.step^[t] ⟨x, p⟩` satisfies
    `0 < v_t`, `v_t % 2 = 1`, and `2 * u_t + v_t < p`!
    Consequently ALL linear ray scalars `(α_t, γ_t)` for BOTH `pmAddHalve` and `pmDoubleAdd` are nonzero in `Fp`! -/
theorem skywalk_odd_bounds (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (t : Nat) (ht : 2 ≤ t) :
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    0 < z.v ∧ z.v % 2 = 1 ∧ 2 * z.u + z.v < ECDSAAdd.p := by
  have hp_odd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  have h2 : let z := ECDSAAdd.SkywalkNat.step^[2] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      0 < z.v ∧ z.v % 2 = 1 ∧ 2 * z.u + z.v < ECDSAAdd.p := by
    have hstep2 : ECDSAAdd.SkywalkNat.step^[2] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) =
        ECDSAAdd.SkywalkNat.step ⟨(ECDSAAdd.p - x) / 2, x⟩ := by
      change ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)) = _
      rw [skywalk_odd_step0 x hx_odd hx_lt]
    dsimp only
    rw [hstep2]
    unfold ECDSAAdd.SkywalkNat.step
    dsimp only
    split_ifs <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact h2
  | succ k ih =>
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Function.iterate_succ_apply']
    exact skywalk_step_preserves_lt _ ih.2.1 ih.1 ih.2.2

theorem skywalk_pm_nondeg (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (t : Nat) (ht : 2 ≤ t) :
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    let g := decide (z.u % 2 = 0)
    let α : ECDSAAdd.Fp := ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp)
    let β : ECDSAAdd.Fp := (z.v : ECDSAAdd.Fp)
    let z1 := ECDSAAdd.SkywalkNat.step z
    let α1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.u : ECDSAAdd.Fp) else ((2 * z1.u + z1.v : Nat) : ECDSAAdd.Fp)
    let β1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.v : ECDSAAdd.Fp) else (z1.v : ECDSAAdd.Fp)
    α ≠ 0 ∧
    (if !g then α - β else α + β) ≠ 0 ∧
    α1 ≠ 0 ∧
    (if g then 2 * α1 - β1 else 2 * α1 + β1) ≠ 0 := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have h2ne : (2 : ECDSAAdd.Fp) ≠ 0 := by change (2 : ZMod ECDSAAdd.p) ≠ 0; decide
  have hne_fp (n : Nat) (h0 : 0 < n) (hlt : n < ECDSAAdd.p) : (n : ECDSAAdd.Fp) ≠ 0 := fun h => by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv; omega
  have hb := skywalk_odd_bounds x hx_odd hx_lt t ht
  dsimp only
  set z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
  have hα : ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) ≠ 0 := hne_fp (2 * z.u + z.v) (by omega) hb.2.2
  have hγ_div : (if !decide (z.u % 2 = 0) then ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) - (z.v : ECDSAAdd.Fp)
      else ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) + (z.v : ECDSAAdd.Fp)) ≠ 0 := by
    by_cases he : z.u % 2 = 0
    · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsum : ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) + (z.v : ECDSAAdd.Fp) = 2 * ((z.u + z.v : Nat) : ECDSAAdd.Fp) := by
        push_cast; ring
      rw [hsum]; exact mul_ne_zero h2ne (hne_fp (z.u + z.v) (by omega) (by omega))
    · simp only [he, decide_false, Bool.not_false, ↓reduceIte]
      have hsub : ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) - (z.v : ECDSAAdd.Fp) = 2 * (z.u : ECDSAAdd.Fp) := by
        push_cast; ring
      rw [hsub]; exact mul_ne_zero h2ne (hne_fp z.u (by omega) (by omega))
  have hb1 := skywalk_step_preserves_lt z hb.2.1 hb.1 hb.2.2
  refine ⟨hα, hγ_div, ?_, ?_⟩
  · split_ifs with h
    · exact hne_fp z.u (by omega) (by omega)
    · exact hne_fp (2 * (ECDSAAdd.SkywalkNat.step z).u + (ECDSAAdd.SkywalkNat.step z).v) (by omega) hb1.2.2
  · by_cases he : z.u % 2 = 0
    · have hst : ECDSAAdd.SkywalkNat.step z = ⟨z.u / 2, z.v⟩ := by
        by_cases hz : z.u = 0
        · apply ECDSAAdd.SkywalkNat.State.ext <;> simp [ECDSAAdd.SkywalkNat.step, hz]
        · simp [ECDSAAdd.SkywalkNat.step, hz, he]
      have hn : ¬ (z.u % 2 ≠ 0 ∧ z.u ≤ z.v) := fun h => h.1 he
      rw [if_neg hn, if_neg hn]
      simp only [he, decide_true, ↓reduceIte, hst]
      have hcast : 2 * ((2 * (z.u / 2) + z.v : Nat) : ECDSAAdd.Fp) - (z.v : ECDSAAdd.Fp) =
          ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) := by
        have h2u : 2 * (z.u / 2) = z.u := by omega
        rw [h2u]; push_cast; ring
      rw [hcast]; exact hα
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : z.u ≤ z.v
      · have hyes : z.u % 2 ≠ 0 ∧ z.u ≤ z.v := ⟨he, hle⟩
        rw [if_pos hyes, if_pos hyes]
        have hcast : 2 * (z.u : ECDSAAdd.Fp) + (z.v : ECDSAAdd.Fp) = ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) := by push_cast; ring
        rw [hcast]; exact hα
      · have hno : ¬ (z.u % 2 ≠ 0 ∧ z.u ≤ z.v) := fun h => hle h.2
        have hst : ECDSAAdd.SkywalkNat.step z = ⟨(z.u - z.v) / 2, z.v⟩ := by
          simp [ECDSAAdd.SkywalkNat.step, show z.u ≠ 0 by omega, he, show z.v ≤ z.u by omega]
        rw [if_neg hno, if_neg hno]
        simp only [hst]
        have hcast : 2 * ((2 * ((z.u - z.v) / 2) + z.v : Nat) : ECDSAAdd.Fp) + (z.v : ECDSAAdd.Fp) =
            ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) := by
          have h2d : 2 * ((z.u - z.v) / 2) + z.v = z.u := by omega
          rw [h2d]; push_cast; ring
        rw [hcast]; exact hα

/-! ## Section 3. Fast Non-Zero Controlled Negation & `oddLift` (`765` Tof Total, `0%` Failure) -/

/-- Exact controlled negation `word ← if ctrl then p - word else word` for `0 < word < p`
    (`255` Toffolis, `255` measurements — zero checkZero needed since `0 < word < p`!). -/
def pmNegNz (ctrl : Wire) (word carry255 : List Wire) (cin : Wire) : Program :=
  ctrlNotReg ctrl word ++ mappedConstAdd (some ctrl) word carry255 cin (ECDSAAdd.p + 1)

theorem pmNegNz_counts (ctrl : Wire) (word carry255 : List Wire) (cin : Wire)
    (hw : word.length = 256) (hc : carry255.length = 255) :
    toffoliCount (pmNegNz ctrl word carry255 cin) = 255 ∧
    measurementCount (pmNegNz ctrl word carry255 cin) = 255 := by
  have h1 := ctrlNotReg_counts ctrl word
  have h2 := mappedConstAdd_counts (some ctrl) word carry255 cin (ECDSAAdd.p + 1) (by omega)
  simp [pmNegNz, toffoliCount_append, measurementCount_append, h1.1, h1.2, h2.1, h2.2, hw]

theorem pmNegNz_slots (ctrl : Wire) (word carry255 : List Wire) (cin : Wire)
    (hw : word.length = 256) :
    ECDSAAdd.Challenge.gateSlots (pmNegNz ctrl word carry255 cin) ≤ 4608 := by
  have h1 := ctrlNotReg_slots ctrl word
  have h2 := ECDSAAdd.Baselines.mappedConst_gateSlots_le (some ctrl) word carry255 cin (ECDSAAdd.p + 1)
  simp only [pmNegNz, ECDSAAdd.Challenge.gateSlots_append, hw] at h1 h2 ⊢; omega

theorem pmNegNz_wires (ctrl : Wire) (word carry255 : List Wire) (cin : Wire) :
    ECDSAAdd.wires (pmNegNz ctrl word carry255 cin) ⊆ (ctrl :: cin :: (word ++ carry255)).toFinset := by
  have h1 := ctrlNotReg_wires ctrl word
  have h2 := mappedConstAdd_wires_subset (some ctrl) word carry255 cin (ECDSAAdd.p + 1)
  intro u hu; simp only [pmNegNz, ECDSAAdd.wires_append, Finset.mem_union] at hu
  rcases hu with h | h
  · have := h1 h; simp at this ⊢; tauto
  · have := h2 h; simp at this ⊢; tauto

theorem pmNegNz_physical (ctrl : Wire) (word carry255 : List Wire) (cin : Wire)
    (hnd : (ctrl :: cin :: (word ++ carry255)).Nodup) :
    GatePhysical (pmNegNz ctrl word carry255 cin) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hc_w : ctrl ∉ word := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt ctrl
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd2 : (cin :: (word ++ carry255)).Nodup := (List.nodup_cons.mp hnd).2
  have hc_aw : ∀ q ∈ some ctrl, q ∉ cin :: (word ++ carry255) := fun q hq hm => by
    simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
    exact (List.nodup_cons.mp hnd).1 hm
  simp only [pmNegNz, gatePhysical_append]
  exact ⟨ctrlNotReg_physical ctrl word hc_w, mappedConstAdd_physical (some ctrl) word carry255 cin (ECDSAAdd.p + 1) hnd2 hc_aw⟩

theorem pmNegNz_correct (ctrl : Wire) (word carry255 : List Wire) (cin : Wire)
    (hw : word.length = 256) (hc : carry255.length = 255)
    (hnd : (ctrl :: cin :: (word ++ carry255)).Nodup)
    (s : State) (m : List Bool) (X : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p)
    (hrw : ECDSAAdd.regValue word s.basis = X) (hcin0 : s.basis cin = false)
    (hcar0 : ∀ w ∈ carry255, s.basis w = false) :
    let res := run (pmNegNz ctrl word carry255 cin) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ word → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue word res.basis = (if s.basis ctrl then ECDSAAdd.p - X else X) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnot_w (u : Wire) (hu : u = ctrl ∨ u = cin ∨ u ∈ carry255) : u ∉ word := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt u
    rcases hu with rfl | rfl | hu
    · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    · have := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
  have hnd1 : (ctrl :: word).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd2 : (cin :: (word ++ carry255)).Nodup := (List.nodup_cons.mp hnd).2
  have hc_aw : ∀ q ∈ some ctrl, q ∉ cin :: (word ++ carry255) := fun q hq hm => by
    simp only [Option.mem_def, Option.some.injEq] at hq; subst hq; exact (List.nodup_cons.mp hnd).1 hm
  dsimp only [pmNegNz]
  rw [run_append]
  set m1 := m.take (measurementCount (ctrlNotReg ctrl word))
  set m2 := m.drop (measurementCount (ctrlNotReg ctrl word))
  obtain ⟨s1, hs1⟩ : ∃ st, run (ctrlNotReg ctrl word) m1 s = st := ⟨_, rfl⟩; rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ st, run (mappedConstAdd (some ctrl) word carry255 cin (ECDSAAdd.p + 1)) m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
  obtain ⟨hp1, hfr1, hrv1⟩ := ctrlNotReg_correct ctrl word hnd1 s m1
  rw [hs1] at hp1 hfr1 hrv1
  have hp_lt : ECDSAAdd.p + 1 < 2 ^ 256 := by
    have := p_add_cNat
    have : 1 < cNat := by unfold cNat; decide
    omega
  obtain ⟨hp2, hfr2, hrv2⟩ := mappedConstAdd_correct (some ctrl) word carry255 cin (ECDSAAdd.p + 1)
    hnd2 hc_aw (by omega) (by rw [hw]; exact hp_lt) s1 m2 (fun w hw' => (hfr1 w (hnot_w w (Or.inr (Or.inr hw')))).trans (hcar0 w hw'))
  rw [hs2] at hp2 hfr2 hrv2
  refine ⟨hp2.trans hp1, fun q hq => (hfr2 q hq).trans (hfr1 q hq), ?_⟩
  rw [hrv2, hrv1, hw, hrw]
  simp only [mappedEnabled, Option.map_some, Option.getD_some,
    (hfr1 ctrl (hnot_w ctrl (Or.inl rfl))), (hfr1 cin (hnot_w cin (Or.inr (Or.inl rfl)))).trans hcin0,
    Bool.toNat_false, Nat.add_zero]
  cases s.basis ctrl
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact Nat.mod_eq_of_lt (hX.trans p_lt_two256)
  · simp only [↓reduceIte]
    have hsum : ECDSAAdd.p + 1 + (2 ^ 256 - 1 - X) = 2 ^ 256 + (ECDSAAdd.p - X) := by
      have := hX.trans p_lt_two256; omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := p_lt_two256; omega)]

def oddLiftNat (x : Nat) : Nat := if x % 2 = 0 then ECDSAAdd.p - x else x

theorem oddLiftNat_odd {x : Nat} (hx0 : 0 < x) (hx : x < ECDSAAdd.p) :
    oddLiftNat x % 2 = 1 ∧ 0 < oddLiftNat x ∧ oddLiftNat x < ECDSAAdd.p := by
  have hp_odd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  unfold oddLiftNat; split_ifs <;> omega

theorem oddLiftNat_two_to_one (S : Finset Nat) :
    ((Finset.range ECDSAAdd.p).filter (fun x => 0 < x ∧ oddLiftNat x ∈ S)).card ≤ 2 * S.card := by
  let A := (Finset.range ECDSAAdd.p).filter (fun x => 0 < x ∧ x % 2 = 1 ∧ oddLiftNat x ∈ S)
  let B := (Finset.range ECDSAAdd.p).filter (fun x => 0 < x ∧ x % 2 = 0 ∧ oddLiftNat x ∈ S)
  have hcov : (Finset.range ECDSAAdd.p).filter (fun x => 0 < x ∧ oddLiftNat x ∈ S) ⊆ A ∪ B := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, A, B] at hx ⊢
    by_cases h : x % 2 = 1
    · exact Or.inl ⟨hx.1, hx.2.1, h, hx.2.2⟩
    · exact Or.inr ⟨hx.1, hx.2.1, by omega, hx.2.2⟩
  have hA : A.card ≤ S.card := Finset.card_le_card_of_injOn oddLiftNat
    (fun x hx => by simp only [Finset.mem_coe, A, Finset.mem_filter] at hx; exact hx.2.2.2)
    (fun a ha b hb heq => by
      simp only [Finset.mem_coe, A, Finset.mem_filter] at ha hb
      simp only [oddLiftNat, show a % 2 ≠ 0 by omega, show b % 2 ≠ 0 by omega, ↓reduceIte] at heq; exact heq)
  have hB : B.card ≤ S.card := Finset.card_le_card_of_injOn oddLiftNat
    (fun x hx => by simp only [Finset.mem_coe, B, Finset.mem_filter] at hx; exact hx.2.2.2)
    (fun a ha b hb heq => by
      simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_range] at ha hb
      simp only [oddLiftNat, ha.2.2.1, hb.2.2.1, ↓reduceIte] at heq; omega)
  exact (Finset.card_le_card hcov).trans ((Finset.card_union_le A B).trans (by omega))

def pmOddLiftPre (xReg yReg carry255 : List Wire) (isEven cin : Wire) : Program :=
  [Instr.X isEven, Instr.CX (xReg.headD 0) isEven] ++
  pmNegNz isEven xReg carry255 cin ++
  pmNegNz isEven yReg carry255 cin

def pmOddLiftPost (xReg carry255 : List Wire) (isEven cin : Wire) : Program :=
  pmNegNz isEven xReg carry255 cin ++
  [Instr.CX (xReg.headD 0) isEven, Instr.X isEven]

theorem pmOddLift_counts (xReg yReg carry255 : List Wire) (isEven cin : Wire)
    (hx : xReg.length = 256) (hy : yReg.length = 256) (hc : carry255.length = 255) :
    toffoliCount (pmOddLiftPre xReg yReg carry255 isEven cin) = 510 ∧
    measurementCount (pmOddLiftPre xReg yReg carry255 isEven cin) = 510 ∧
    toffoliCount (pmOddLiftPost xReg carry255 isEven cin) = 255 ∧
    measurementCount (pmOddLiftPost xReg carry255 isEven cin) = 255 := by
  have h1 := pmNegNz_counts isEven xReg carry255 cin hx hc
  have h2 := pmNegNz_counts isEven yReg carry255 cin hy hc
  simp [pmOddLiftPre, pmOddLiftPost, toffoliCount_append, measurementCount_append,
    h1.1, h1.2, h2.1, h2.2, toffoliCount, measurementCount]

theorem pmOddLift_slots (xReg yReg carry255 : List Wire) (isEven cin : Wire)
    (hx : xReg.length = 256) (hy : yReg.length = 256) :
    ECDSAAdd.Challenge.gateSlots (pmOddLiftPre xReg yReg carry255 isEven cin) ≤ 9300 ∧
    ECDSAAdd.Challenge.gateSlots (pmOddLiftPost xReg carry255 isEven cin) ≤ 4700 := by
  have h1 := pmNegNz_slots isEven xReg carry255 cin hx
  have h2 := pmNegNz_slots isEven yReg carry255 cin hy
  have hx1 : ECDSAAdd.Challenge.gateSlots [Instr.X isEven, Instr.CX (xReg.headD 0) isEven] = 2 := rfl
  have hx2 : ECDSAAdd.Challenge.gateSlots [Instr.CX (xReg.headD 0) isEven, Instr.X isEven] = 2 := rfl
  simp only [pmOddLiftPre, pmOddLiftPost, ECDSAAdd.Challenge.gateSlots_append, hx1, hx2]; omega

theorem pmOddLift_wires (xReg yReg carry255 : List Wire) (isEven cin : Wire)
    (hx : xReg.length = 256) :
    ECDSAAdd.wires (pmOddLiftPre xReg yReg carry255 isEven cin) ⊆ (isEven :: cin :: (xReg ++ yReg ++ carry255)).toFinset ∧
    ECDSAAdd.wires (pmOddLiftPost xReg carry255 isEven cin) ⊆ (isEven :: cin :: (xReg ++ carry255)).toFinset := by
  have hx0_mem : xReg.headD 0 ∈ xReg := headD_mem_of_pos xReg (by omega)
  have h1 := pmNegNz_wires isEven xReg carry255 cin
  have h2 := pmNegNz_wires isEven yReg carry255 cin
  constructor
  · intro u hu; simp only [pmOddLiftPre, ECDSAAdd.wires_append, Finset.mem_union] at hu
    rcases hu with (h | h) | h
    · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false] at h
      rcases h with rfl | (rfl | rfl) <;>
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append, hx0_mem, true_or, or_true]
    · have := h1 h; simp at this ⊢; tauto
    · have := h2 h; simp at this ⊢; tauto
  · intro u hu; simp only [pmOddLiftPost, ECDSAAdd.wires_append, Finset.mem_union] at hu
    rcases hu with h | h
    · exact h1 h
    · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false] at h
      rcases h with (rfl | rfl) | rfl <;>
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append, hx0_mem, true_or, or_true]

theorem pmOddLift_physical (xReg yReg carry255 : List Wire) (isEven cin : Wire)
    (hx : xReg.length = 256) (hnd : (isEven :: cin :: (xReg ++ yReg ++ carry255)).Nodup) :
    GatePhysical (pmOddLiftPre xReg yReg carry255 isEven cin) ∧
    GatePhysical (pmOddLiftPost xReg carry255 isEven cin) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hx0_mem : xReg.headD 0 ∈ xReg := headD_mem_of_pos xReg (by omega)
  have hx0_ne : xReg.headD 0 ≠ isEven := fun e => by
    have h1 := List.count_pos_iff.mpr hx0_mem; rw [e] at h1; have h2 := hcnt isEven
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd_x : (isEven :: cin :: (xReg ++ carry255)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_y : (isEven :: cin :: (yReg ++ carry255)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  constructor
  · simp only [pmOddLiftPre, gatePhysical_append]
    exact ⟨⟨fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; trivial; exact hx0_ne,
      pmNegNz_physical isEven xReg carry255 cin hnd_x⟩, pmNegNz_physical isEven yReg carry255 cin hnd_y⟩
  · simp only [pmOddLiftPost, gatePhysical_append]
    exact ⟨pmNegNz_physical isEven xReg carry255 cin hnd_x,
      fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact hx0_ne; trivial⟩

theorem pmOddLiftPre_correct (xReg yReg carry255 : List Wire) (isEven cin : Wire)
    (hx : xReg.length = 256) (hy : yReg.length = 256) (hc : carry255.length = 255)
    (hnd : (isEven :: cin :: (xReg ++ yReg ++ carry255)).Nodup)
    (s : State) (m : List Bool) (X Y : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p) (hY0 : 0 < Y) (hY : Y < ECDSAAdd.p)
    (hrx : ECDSAAdd.regValue xReg s.basis = X) (hry : ECDSAAdd.regValue yReg s.basis = Y)
    (hie0 : s.basis isEven = false) (hcin0 : s.basis cin = false)
    (hcar0 : ∀ w ∈ carry255, s.basis w = false) :
    let res := run (pmOddLiftPre xReg yReg carry255 isEven cin) m s
    res.phase = s.phase ∧
    res.basis isEven = decide (X % 2 = 0) ∧
    ECDSAAdd.regValue xReg res.basis = oddLiftNat X ∧
    ECDSAAdd.regValue yReg res.basis = (if X % 2 = 0 then ECDSAAdd.p - Y else Y) ∧
    (∀ q, q ∉ xReg → q ∉ yReg → q ≠ isEven → res.basis q = s.basis q) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_x : (isEven :: cin :: (xReg ++ carry255)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_y : (isEven :: cin :: (yReg ++ carry255)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_ie (u : Wire) (hu : u ∈ xReg ∨ u ∈ yReg ∨ u ∈ carry255 ∨ u = cin) : u ≠ isEven := fun e => by
    subst e; have h2 := hcnt u
    rcases hu with hu | hu | hu | rfl
    · have := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    · have := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    · have := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnot_x (u : Wire) (hu : u ∈ yReg ∨ u ∈ carry255 ∨ u = isEven ∨ u = cin) : u ∉ xReg := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt u
    rcases hu with hu | hu | rfl | rfl
    · have := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
    · have := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
    · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnot_y (u : Wire) (hu : u ∈ xReg ∨ u = isEven) : u ∉ yReg := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt u
    rcases hu with hu | rfl
    · have := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
    · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  let P1 := [Instr.X isEven, Instr.CX (xReg.headD 0) isEven]
  let P2 := pmNegNz isEven xReg carry255 cin
  let P3 := pmNegNz isEven yReg carry255 cin
  have heq : pmOddLiftPre xReg yReg carry255 isEven cin = (P1 ++ P2) ++ P3 := rfl
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, run (p ++ q) r st = run q r2 (run p r1 st) := ⟨_, _, run_append p q r st⟩
  dsimp only; rw [heq]
  obtain ⟨m12, m3, h'⟩ := hsplit _ _ m s; rw [h']; clear h'
  obtain ⟨m1, m2, h'⟩ := hsplit _ _ m12 s; rw [h']; clear h'
  obtain ⟨s1, hs1⟩ : ∃ st, run P1 m1 s = st := ⟨_, rfl⟩; rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ st, run P2 m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
  obtain ⟨s3, hs3⟩ : ∃ st, run P3 m3 s2 = st := ⟨_, rfl⟩; rw [hs3]
  have hx0_mem : xReg.headD 0 ∈ xReg := headD_mem_of_pos xReg (by omega)
  have hx0_par : s.basis (xReg.headD 0) = decide (X % 2 = 1) := by
    rw [regValue_headD_parity xReg s.basis (by omega), hrx]
  have hs1_eq : s1.phase = s.phase ∧ s1.basis isEven = decide (X % 2 = 0) ∧ ∀ q, q ≠ isEven → s1.basis q = s.basis q := by
    have h := run_X_CX_same (xReg.headD 0) isEven (hnot_ie _ (Or.inl hx0_mem)) m1 s
    rw [show run [Instr.X isEven, Instr.CX (xReg.headD 0) isEven] m1 s = s1 from hs1] at h
    refine ⟨h.1, ?_, h.2.2⟩
    rw [h.2.1, hie0, hx0_par, Bool.not_false, Bool.true_xor]
    by_cases he : X % 2 = 0 <;> simp [he, show X % 2 = 1 ↔ X % 2 ≠ 0 by omega]
  have hs1_x : ECDSAAdd.regValue xReg s1.basis = X :=
    (ECDSAAdd.Arithmetic.regValue_congr xReg _ _ (fun q hq => hs1_eq.2.2 q (hnot_ie q (Or.inl hq)))).trans hrx
  obtain ⟨hp2, hfr2, hrv2⟩ := pmNegNz_correct isEven xReg carry255 cin hx hc hnd_x s1 m2 X hX0 hX
    hs1_x ((hs1_eq.2.2 cin (hnot_ie cin (by simp))).trans hcin0)
    (fun w hw => (hs1_eq.2.2 w (hnot_ie w (Or.inr (Or.inr (Or.inl hw))))).trans (hcar0 w hw))
  rw [hs2] at hp2 hfr2 hrv2
  have hs2_ie : s2.basis isEven = decide (X % 2 = 0) := (hfr2 isEven (hnot_x isEven (by simp))).trans hs1_eq.2.1
  have hs2_y : ECDSAAdd.regValue yReg s2.basis = Y :=
    (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => (hfr2 q (hnot_x q (Or.inl hq))).trans (hs1_eq.2.2 q (hnot_ie q (Or.inr (Or.inl hq)))))).trans hry
  obtain ⟨hp3, hfr3, hrv3⟩ := pmNegNz_correct isEven yReg carry255 cin hy hc hnd_y s2 m3 Y hY0 hY
    hs2_y ((hfr2 cin (hnot_x cin (by simp))).trans ((hs1_eq.2.2 cin (hnot_ie cin (by simp))).trans hcin0))
    (fun w hw => (hfr2 w (hnot_x w (Or.inr (Or.inl hw)))).trans ((hs1_eq.2.2 w (hnot_ie w (Or.inr (Or.inr (Or.inl hw))))).trans (hcar0 w hw)))
  rw [hs3] at hp3 hfr3 hrv3
  have hodd_eq : (if decide (X % 2 = 0) = true then ECDSAAdd.p - X else X) = oddLiftNat X := by
    unfold oddLiftNat; by_cases he : X % 2 = 0 <;> simp [he]
  refine ⟨hp3.trans (hp2.trans hs1_eq.1), (hfr3 isEven (hnot_y isEven (by simp))).trans hs2_ie, ?_, ?_, ?_⟩
  · rw [ECDSAAdd.Arithmetic.regValue_congr xReg _ _ (fun q hq => hfr3 q (hnot_y q (Or.inl hq))), hrv2, hs1_eq.2.1, hodd_eq]
  · rw [hrv3, hs2_ie]; by_cases he : X % 2 = 0 <;> simp [he]
  · intro q hqx hqy hqi; exact (hfr3 q hqy).trans ((hfr2 q hqx).trans (hs1_eq.2.2 q hqi))

theorem pmOddLiftPost_correct (xReg carry255 : List Wire) (isEven cin : Wire)
    (hx : xReg.length = 256) (hc : carry255.length = 255)
    (hnd : (isEven :: cin :: (xReg ++ carry255)).Nodup)
    (s : State) (m : List Bool) (X : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p)
    (hrx : ECDSAAdd.regValue xReg s.basis = oddLiftNat X)
    (hie : s.basis isEven = decide (X % 2 = 0))
    (hcin0 : s.basis cin = false) (hcar0 : ∀ w ∈ carry255, s.basis w = false) :
    let res := run (pmOddLiftPost xReg carry255 isEven cin) m s
    res.phase = s.phase ∧
    res.basis isEven = false ∧
    ECDSAAdd.regValue xReg res.basis = X ∧
    (∀ q, q ∉ xReg → q ≠ isEven → res.basis q = s.basis q) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnot_ie (u : Wire) (hu : u ∈ xReg) : u ≠ isEven := fun e => by
    subst e; have := List.count_pos_iff.mpr hu; have h2 := hcnt u
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hie_not_x : isEven ∉ xReg := fun hm => hnot_ie isEven hm rfl
  let P1 := pmNegNz isEven xReg carry255 cin
  let P2 := [Instr.CX (xReg.headD 0) isEven, Instr.X isEven]
  have heq : pmOddLiftPost xReg carry255 isEven cin = P1 ++ P2 := rfl
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, run (p ++ q) r st = run q r2 (run p r1 st) := ⟨_, _, run_append p q r st⟩
  dsimp only; rw [heq]
  obtain ⟨m1, m2, h'⟩ := hsplit _ _ m s; rw [h']; clear h'
  obtain ⟨s1, hs1⟩ : ∃ st, run P1 m1 s = st := ⟨_, rfl⟩; rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ st, run P2 m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
  have ho := oddLiftNat_odd hX0 hX
  obtain ⟨hp1, hfr1, hrv1⟩ := pmNegNz_correct isEven xReg carry255 cin hx hc hnd s m1 (oddLiftNat X) ho.2.1 ho.2.2 hrx hcin0 hcar0
  rw [hs1] at hp1 hfr1 hrv1
  have hs1_x : ECDSAAdd.regValue xReg s1.basis = X := by
    rw [hrv1, hie]; unfold oddLiftNat; by_cases he : X % 2 = 0
    · simp only [he, decide_true, ↓reduceIte]; omega
    · simp [he]
  have hs1_ie : s1.basis isEven = decide (X % 2 = 0) := (hfr1 isEven hie_not_x).trans hie
  have hx0_mem : xReg.headD 0 ∈ xReg := headD_mem_of_pos xReg (by omega)
  have hx0_par : s1.basis (xReg.headD 0) = decide (X % 2 = 1) := by
    rw [regValue_headD_parity xReg s1.basis (by omega), hs1_x]
  have hs2_eq : s2.phase = s1.phase ∧ s2.basis isEven = false ∧ ∀ q, q ≠ isEven → s2.basis q = s1.basis q := by
    have h := run_CX_X_same (xReg.headD 0) isEven m2 s1
    rw [show run [Instr.CX (xReg.headD 0) isEven, Instr.X isEven] m2 s1 = s2 from hs2] at h
    refine ⟨h.1, ?_, h.2.2⟩
    rw [h.2.1, hs1_ie, hx0_par]
    by_cases he : X % 2 = 0 <;> simp [he, show X % 2 = 1 ↔ X % 2 ≠ 0 by omega]
  refine ⟨hs2_eq.1.trans hp1, hs2_eq.2.1, ?_, fun q hqx hqi => (hs2_eq.2.2 q hqi).trans (hfr1 q hqx)⟩
  rw [ECDSAAdd.Arithmetic.regValue_congr xReg _ _ (fun q hq => hs2_eq.2.2 q (hnot_ie q hq)), hs1_x]

end
end ShorECDLP.Entrant.PMFusedStep1
end MergePart_PMFusedStep1

section MergePart_PMFusedWalk
/-! ## Section 0. Pure Decidable Geometry for `pool1078`, `sig2A/B/C`, `clean350`, and `groupMap` -/

section
namespace ShorECDLP.Entrant.PMFusedWalk

def pool1078K : List Nat :=
  List.range' 0 306 ++ List.range' 770 258 ++ List.range' 1028 257 ++ List.range' 1540 257

def inPool1078K (k : Nat) : Bool :=
  k < 306 || (770 ≤ k && k < 1285) || (1540 ≤ k && k < 1797)

def hSwapK (G k : Nat) : Nat :=
  if 306 ≤ k ∧ k < 306 + 2 * G then
    let j := k - 306
    1028 + 5 * (j / 2) + (if j % 2 = 0 then 2 else 4)
  else if 1028 ≤ k ∧ k < 1028 + 5 * G then
    let r := (k - 1028) % 5
    let g := (k - 1028) / 5
    if r = 2 then 306 + 2 * g
    else if r = 4 then 306 + 2 * g + 1
    else k
  else k

def bSwapK (k : Nat) : Nat :=
  if (354 ≤ k ∧ k ≤ 457) ∨ (924 ≤ k ∧ k ≤ 1027) then 1381 - k else k

def sig2AK (k : Nat) : Nat := hSwapK 11 k
def sig2BK (k : Nat) : Nat := hSwapK 24 k
def sig2CK (k : Nat) : Nat := bSwapK (hSwapK 24 k)

def ob5SigK (j l : Nat) : Nat :=
  if (1285 ≤ l ∧ l ≤ 1028 + j) ∨ (2053 ≤ l + j ∧ l ≤ 1796) then 3081 - l else l

def phi454K (l : Nat) : Nat := sig2CK (ob5SigK 454 l)
def phi454InvK (k : Nat) : Nat := ob5SigK 454 (sig2CK k)

def clean350K : List Nat :=
  List.range' 770 157 ++ List.range' 1540 59 ++
    (List.range' 24 67).flatMap (fun g => [phi454K (1028 + 5 * g + 2), phi454K (1028 + 5 * g + 4)])

def historyIdK (t : Nat) (r : Fin 10) : Nat :=
  if r.val % 2 = 0 then t + r.val / 2 else 1028 + t + r.val / 2

def groupMapK (g : Nat) (r : Fin 10) : Nat :=
  if r.val = 5 then clean350K.getD 348 0
  else if r.val = 9 then clean350K.getD 349 0
  else phi454K (historyIdK (5 * g) r)

def segFnK (j : Nat) : Nat → Nat :=
  if j < 68 then id
  else if j < 130 then sig2AK
  else if j < 200 then sig2BK
  else sig2CK

def env460StageWK (t : Nat) : Nat :=
  if t = 0 then 258 else Env460Walk.env460PostW (t - 1)

def swap1796K (k : Nat) : Nat :=
  if k = 1796 then 1797 else if k = 1797 then 1796 else k

def inClean350K (k : Nat) : Bool :=
  (770 ≤ k && k < 927) || (1540 ≤ k && k < 1599) ||
  (let l := phi454InvK k
   1148 ≤ l && l < 1483 && ((l - 1028) % 5 == 2 || (l - 1028) % 5 == 4))

theorem pool1078K_len : pool1078K.length = 1078 := by
  simp [pool1078K]

theorem pool1078K_nodup : pool1078K.Nodup := by
  unfold pool1078K
  simp only [List.nodup_append, List.mem_append, List.mem_range'_1]
  refine ⟨⟨⟨List.nodup_range', List.nodup_range', fun a ha b hb => by omega⟩,
    List.nodup_range', fun a ha b hb => by omega⟩,
    List.nodup_range', fun a ha b hb => by omega⟩

theorem clean350K_len : clean350K.length = 350 := by
  have hflat : ((List.range' 24 67).flatMap (fun g => [phi454K (1028 + 5 * g + 2), phi454K (1028 + 5 * g + 4)])).length = 134 := by
    rw [List.length_flatMap]; simp
  simp [clean350K, hflat]

theorem mem_pool1078K_iff (k : Nat) : k ∈ pool1078K ↔ inPool1078K k = true := by
  simp only [pool1078K, inPool1078K, List.mem_append, List.mem_range'_1, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Decidable O(454) bound check on `env460StageWK` guaranteeing all 4 segments stay in `pool1078K`. -/
def checkStageWBounds : Bool :=
  (List.range' 1 454).all fun j =>
    let pw := env460StageWK j
    2 ≤ pw && pw ≤ 258 &&
    (if j < 68 then j + pw < 306
     else if j < 130 then j + pw < 328
     else if j < 200 then j + pw < 354
     else j + pw ≤ 457 && pw ≤ 154)

theorem checkStageWBounds_true : checkStageWBounds = true := by decide +kernel

/-- Decidable check that `envClear` + `envPackLast` wires map into `pool1078K`. -/
theorem checkTerminalPool_true :
    inPool1078K (phi454K 454) = true ∧ inPool1078K (phi454K 455) = true ∧ inPool1078K (phi454K 770) = true ∧
    (∀ r : Fin 10, inPool1078K (phi454K (historyIdK 450 r)) = true) := by decide +kernel

/-- Decidable O(910) check that every `groupMapK g` (`g < 91`) has 10 distinct entries inside `pool1078K`
    and its 8 live entries (`r ≠ 5, 9`) have `inClean350K = false`. -/
def checkGroupMaps : Bool :=
  (List.range 91).all fun g =>
    let gm := (List.finRange 10).map (groupMapK g)
    let cPool := gm.all inPool1078K
    let cNodup := gm.Nodup
    let cLive := (List.finRange 10).all fun r =>
      if r.val == 5 || r.val == 9 then true else !(inClean350K (groupMapK g r))
    cPool && cNodup && cLive

theorem checkGroupMaps_true : checkGroupMaps = true := by decide +kernel

theorem clean350K_take348_eq :
    clean350K.take 348 = clean350K.take 256 ++ (clean350K.drop 256).take 86 ++
      [clean350K.getD 342 0, clean350K.getD 343 0, clean350K.getD 344 0,
       clean350K.getD 345 0, clean350K.getD 346 0, clean350K.getD 347 0] := by
  have hlen := clean350K_len
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have hi : i < 348 := by simp [hlen] at h1; exact h1
    rw [List.getElem_take]
    by_cases hA : i < 256
    · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
    · by_cases hB : i < 342
      · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_append_right (by simp [hlen]; omega),
            List.getElem_take, List.getElem_drop]
        have hidx : 256 + (i - (clean350K.take 256).length) = i := by simp [hlen]; omega
        simp only [hidx]
      · rw [List.getElem_append_right (by simp [hlen]; omega)]
        have hlenL : (clean350K.take 256 ++ (clean350K.drop 256).take 86).length = 342 := by simp [hlen]
        have hget (k : Nat) (hk : k < 350) : clean350K.getD k 0 = clean350K[k]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hi6 : i = 342 ∨ i = 343 ∨ i = 344 ∨ i = 345 ∨ i = 346 ∨ i = 347 := by omega
        rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hlenL, hget 342 (by omega), hget 343 (by omega), hget 344 (by omega),
            hget 345 (by omega), hget 346 (by omega), hget 347 (by omega),
            Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ]

/-- Decidable check that `env460StageWK` matches checkpoints `t = 68, 130, 200`. -/
theorem checkCheckpoints :
    env460StageWK 68 = 237 ∧ env460StageWK 130 = 198 ∧ env460StageWK 200 = 152 := by decide +kernel

end ShorECDLP.Entrant.PMFusedWalk
end

section
namespace ShorECDLP.Entrant.PMFusedWalk
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Baselines ECDSAAdd.Frontier
open MappedCompressed CompressedFieldSupport ECDSAAdd.Secp256k1 DirectSkywalk
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.PMFused
open ShorECDLP.Entrant.PMFusedCells
open ShorECDLP.Entrant.PMFusedDouble
open ShorECDLP.Entrant.PMFusedStep1
open ShorECDLP.Entrant.Env460Walk
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] NativeFirstDirect.forward NativeFirstKnown.inverse
  envForwardOB5 envReverseOB5 envForwardLogical envReverseLogical
  pmAddHalve pmDoubleAdd pmStep1Div pmStep1Mul pmOddLiftPre pmOddLiftPost
  MeasuredCodec5.encodeAt MeasuredCodec5.decodeAt History5.encode History5.decode History5.allEncode

/-! ## Section 1. Wire Maps, Involutions, `pool1078`, `clean350`, and `groupMap` -/

private theorem hSwapK_lo {G k : Nat} (h1 : 306 ≤ k) (h2 : k < 306 + 2 * G) :
    hSwapK G k = 1028 + 5 * ((k - 306) / 2) + (if (k - 306) % 2 = 0 then 2 else 4) := by
  unfold hSwapK; rw [if_pos ⟨h1, h2⟩]

private theorem hSwapK_hi2 {G k : Nat} (hG : G ≤ 100) (h1 : 1028 ≤ k) (h2 : k < 1028 + 5 * G)
    (hm : (k - 1028) % 5 = 2) :
    hSwapK G k = 306 + 2 * ((k - 1028) / 5) := by
  unfold hSwapK; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]; dsimp only; rw [if_pos hm]

private theorem hSwapK_hi4 {G k : Nat} (hG : G ≤ 100) (h1 : 1028 ≤ k) (h2 : k < 1028 + 5 * G)
    (hm : (k - 1028) % 5 = 4) :
    hSwapK G k = 306 + 2 * ((k - 1028) / 5) + 1 := by
  unfold hSwapK; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]; dsimp only; rw [if_neg (by omega), if_pos hm]

private theorem hSwapK_fix {G k : Nat}
    (h1 : ¬(306 ≤ k ∧ k < 306 + 2 * G))
    (h2 : ¬(1028 ≤ k ∧ k < 1028 + 5 * G ∧ ((k - 1028) % 5 = 2 ∨ (k - 1028) % 5 = 4))) :
    hSwapK G k = k := by
  unfold hSwapK; rw [if_neg h1]
  by_cases hh : 1028 ≤ k ∧ k < 1028 + 5 * G
  · rw [if_pos hh]; dsimp only
    rw [if_neg (fun e => h2 ⟨hh.1, hh.2, Or.inl e⟩), if_neg (fun e => h2 ⟨hh.1, hh.2, Or.inr e⟩)]
  · rw [if_neg hh]

theorem hSwapK_invol (G : Nat) (hG : G ≤ 100) (k : Nat) : hSwapK G (hSwapK G k) = k := by
  by_cases h1 : 306 ≤ k ∧ k < 306 + 2 * G
  · rw [hSwapK_lo h1.1 h1.2]
    by_cases hp : (k - 306) % 2 = 0
    · rw [if_pos hp, hSwapK_hi2 hG (by omega) (by omega) (by omega)]; omega
    · rw [if_neg hp, hSwapK_hi4 hG (by omega) (by omega) (by omega)]; omega
  · by_cases h2 : 1028 ≤ k ∧ k < 1028 + 5 * G ∧ ((k - 1028) % 5 = 2 ∨ (k - 1028) % 5 = 4)
    · rcases h2.2.2 with hm | hm
      · rw [hSwapK_hi2 hG h2.1 h2.2.1 hm, hSwapK_lo (by omega) (by omega)]; rw [if_pos (by omega)]; omega
      · rw [hSwapK_hi4 hG h2.1 h2.2.1 hm, hSwapK_lo (by omega) (by omega)]; rw [if_neg (by omega)]; omega
    · rw [hSwapK_fix h1 h2, hSwapK_fix h1 h2]

theorem bSwapK_invol (k : Nat) : bSwapK (bSwapK k) = k := by
  unfold bSwapK
  split_ifs <;> omega

theorem hSwapK_bSwapK_comm (k : Nat) : hSwapK 24 (bSwapK k) = bSwapK (hSwapK 24 k) := by
  by_cases hb : (354 ≤ k ∧ k ≤ 457) ∨ (924 ≤ k ∧ k ≤ 1027)
  · have hb_val : bSwapK k = 1381 - k := by unfold bSwapK; rw [if_pos hb]
    have hfix1 : hSwapK 24 k = k := hSwapK_fix (by omega) (by omega)
    have hfix2 : hSwapK 24 (1381 - k) = 1381 - k := hSwapK_fix (by omega) (by omega)
    rw [hb_val, hfix1, hfix2, hb_val]
  · have hb_val : bSwapK k = k := by unfold bSwapK; rw [if_neg hb]
    rw [hb_val]
    have hnot : ¬((354 ≤ hSwapK 24 k ∧ hSwapK 24 k ≤ 457) ∨ (924 ≤ hSwapK 24 k ∧ hSwapK 24 k ≤ 1027)) := by
      by_cases h1 : 306 ≤ k ∧ k < 306 + 2 * 24
      · rw [hSwapK_lo h1.1 h1.2]; split_ifs <;> omega
      · by_cases h2 : 1028 ≤ k ∧ k < 1028 + 5 * 24 ∧ ((k - 1028) % 5 = 2 ∨ (k - 1028) % 5 = 4)
        · rcases h2.2.2 with hm | hm
          · rw [hSwapK_hi2 (by omega) h2.1 h2.2.1 hm]; omega
          · rw [hSwapK_hi4 (by omega) h2.1 h2.2.1 hm]; omega
        · rw [hSwapK_fix h1 h2]; exact hb
    unfold bSwapK; rw [if_neg hnot]

theorem sig2AK_invol (k : Nat) : sig2AK (sig2AK k) = k := hSwapK_invol 11 (by omega) k
theorem sig2BK_invol (k : Nat) : sig2BK (sig2BK k) = k := hSwapK_invol 24 (by omega) k
theorem sig2CK_invol (k : Nat) : sig2CK (sig2CK k) = k := by
  unfold sig2CK
  rw [← hSwapK_bSwapK_comm, bSwapK_invol, hSwapK_invol 24 (by omega)]

def liftK (f : Nat → Nat) (w : Wire) : Wire :=
  if 16 ≤ w then f (w - 16) + 16 else w

def sig2A : Wire → Wire := liftK sig2AK
def sig2B : Wire → Wire := liftK sig2BK
def sig2C : Wire → Wire := liftK sig2CK
def swap1796 : Wire → Wire := liftK swap1796K

theorem swap1796K_invol (k : Nat) : swap1796K (swap1796K k) = k := by
  unfold swap1796K; split_ifs <;> omega

theorem liftK_base (f : Nat → Nat) (k : Nat) : liftK f (base k) = base (f k) := by
  show (if 16 ≤ k + 16 then f (k + 16 - 16) + 16 else k + 16) = f k + 16
  rw [if_pos (by omega), Nat.add_sub_cancel]

theorem liftK_invol (f : Nat → Nat) (hf : ∀ k, f (f k) = k) (w : Wire) :
    liftK f (liftK f w) = w := by
  unfold liftK
  by_cases h1 : 16 ≤ w
  · rw [if_pos h1, if_pos (show 16 ≤ f (w - 16) + 16 by dsimp only [Wire, ECDSAAdd.Wire] at *; omega)]
    show f (f (w - 16) + 16 - 16) + 16 = w
    rw [Nat.add_sub_cancel, hf]; dsimp only [Wire, ECDSAAdd.Wire] at *; omega
  · rw [if_neg h1, if_neg h1]

theorem sig2A_invol (w : Wire) : sig2A (sig2A w) = w := liftK_invol sig2AK sig2AK_invol w
theorem sig2B_invol (w : Wire) : sig2B (sig2B w) = w := liftK_invol sig2BK sig2BK_invol w
theorem sig2C_invol (w : Wire) : sig2C (sig2C w) = w := liftK_invol sig2CK sig2CK_invol w
theorem swap1796_invol (w : Wire) : swap1796 (swap1796 w) = w := liftK_invol swap1796K swap1796K_invol w

theorem sig2A_injective : Function.Injective sig2A := fun a b h => by rw [← sig2A_invol a, ← sig2A_invol b, h]
theorem sig2B_injective : Function.Injective sig2B := fun a b h => by rw [← sig2B_invol a, ← sig2B_invol b, h]
theorem sig2C_injective : Function.Injective sig2C := fun a b h => by rw [← sig2C_invol a, ← sig2C_invol b, h]
theorem swap1796_injective : Function.Injective swap1796 := fun a b h => by rw [← swap1796_invol a, ← swap1796_invol b, h]

theorem sig2A_base (k : Nat) : sig2A (base k) = base (sig2AK k) := liftK_base sig2AK k
theorem sig2B_base (k : Nat) : sig2B (base k) = base (sig2BK k) := liftK_base sig2BK k
theorem sig2C_base (k : Nat) : sig2C (base k) = base (sig2CK k) := liftK_base sig2CK k
theorem swap1796_base (k : Nat) : swap1796 (base k) = base (swap1796K k) := liftK_base swap1796K k

theorem ob5SigK_invol (j l : Nat) (hj : j ≤ 511) : ob5SigK j (ob5SigK j l) = l := by
  unfold ob5SigK; split_ifs <;> omega

theorem phi454K_left_inv (l : Nat) : phi454InvK (phi454K l) = l := by
  unfold phi454InvK phi454K; rw [sig2CK_invol, ob5SigK_invol 454 l (by omega)]

theorem phi454K_right_inv (k : Nat) : phi454K (phi454InvK k) = k := by
  unfold phi454K phi454InvK; rw [ob5SigK_invol 454 _ (by omega), sig2CK_invol]

theorem phi454K_injective : Function.Injective phi454K := fun a b h => by
  rw [← phi454K_left_inv a, ← phi454K_left_inv b, h]

private theorem sig2CK_fix_clean {k : Nat}
    (h : (770 ≤ k ∧ k < 924) ∨ (1148 ≤ k ∧ k < 1285) ∨ (1540 ≤ k ∧ k < 1797)) :
    sig2CK k = k := by
  unfold sig2CK
  have hh : hSwapK 24 k = k := hSwapK_fix (by omega) (by omega)
  rw [hh]; unfold bSwapK; rw [if_neg (by omega)]

private theorem phi454K_tail_val {l : Nat} (h1 : 1148 ≤ l) (h2 : l < 1483) :
    (l < 1285 ∧ phi454K l = l) ∨ (1285 ≤ l ∧ phi454K l = 3081 - l) := by
  unfold phi454K
  by_cases hl : l < 1285
  · left; refine ⟨hl, ?_⟩
    have ho : ob5SigK 454 l = l := by unfold ob5SigK; rw [if_neg (by omega)]
    rw [ho, sig2CK_fix_clean (by omega)]
  · right; refine ⟨by omega, ?_⟩
    have ho : ob5SigK 454 l = 3081 - l := by unfold ob5SigK; rw [if_pos (by omega)]
    rw [ho, sig2CK_fix_clean (by omega)]

theorem clean350K_nodup : clean350K.Nodup := by
  set tailSrc : List Nat := (List.range' 24 67).flatMap (fun g => [1028 + 5 * g + 2, 1028 + 5 * g + 4])
  have htail_eq : (List.range' 24 67).flatMap (fun g => [phi454K (1028 + 5 * g + 2), phi454K (1028 + 5 * g + 4)]) =
      tailSrc.map phi454K := by
    simp [tailSrc, List.map_flatMap]
  have hsrc_nd : tailSrc.Nodup := by
    dsimp only [tailSrc]
    rw [List.nodup_flatMap]
    refine ⟨fun g _ => by simp, ?_⟩
    exact List.pairwise_iff_getElem.mpr (fun i j hi hj hij => by
      simp only [List.length_range'] at hi hj
      simp only [List.getElem_range', List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
      intro x hx1 hx2; omega)
  have htail_nd : (tailSrc.map phi454K).Nodup := hsrc_nd.map phi454K_injective
  have htail_bounds : ∀ k ∈ tailSrc.map phi454K, (1148 ≤ k ∧ k < 1285) ∨ (1599 ≤ k ∧ k < 1797) := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    obtain ⟨g, hg, hgl⟩ := List.mem_flatMap.mp hl
    simp only [List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hg hgl
    rcases phi454K_tail_val (l := l) (by omega) (by omega) with ⟨h1, heq⟩ | ⟨h1, heq⟩
    · rw [heq]; omega
    · rw [heq]; omega
  unfold clean350K
  rw [htail_eq]
  simp only [List.nodup_append, List.mem_append, List.mem_range'_1]
  refine ⟨⟨List.nodup_range', List.nodup_range', fun a ha b hb => by omega⟩, htail_nd, fun a ha b hb => ?_⟩
  have := htail_bounds b hb; omega

theorem clean350K_sub_pool1078K : ∀ k ∈ clean350K, inPool1078K k = true := by
  intro k hk
  simp only [clean350K, List.mem_append, List.mem_range'_1, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  simp only [inPool1078K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases hk with (h | h) | ⟨g, hg, rfl | rfl⟩
  · omega
  · omega
  · rcases phi454K_tail_val (l := 1028 + 5 * g + 2) (by omega) (by omega) with ⟨_, heq⟩ | ⟨_, heq⟩ <;> (rw [heq]; omega)
  · rcases phi454K_tail_val (l := 1028 + 5 * g + 4) (by omega) (by omega) with ⟨_, heq⟩ | ⟨_, heq⟩ <;> (rw [heq]; omega)

theorem mem_clean350K_imp_inClean350K {k : Nat} (hk : k ∈ clean350K) : inClean350K k = true := by
  simp only [clean350K, List.mem_append, List.mem_range'_1, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  simp only [inClean350K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases hk with (h | h) | ⟨g, hg, rfl | rfl⟩
  · left; left; omega
  · left; right; omega
  · right; rw [phi454K_left_inv]; refine ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩
  · right; rw [phi454K_left_inv]; refine ⟨⟨by omega, by omega⟩, Or.inr (by omega)⟩

theorem clean350K_dec_not_take348 :
    clean350K.getD 348 0 ∉ clean350K.take 348 ∧ clean350K.getD 349 0 ∉ clean350K.take 348 := by
  have hlen := clean350K_len
  have hget (k : Nat) (hk : k < 350) : clean350K.getD k 0 = clean350K[k]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hnot (k : Nat) (hk1 : 348 ≤ k) (hk2 : k < 350) : clean350K.getD k 0 ∉ clean350K.take 348 := by
    rw [hget k hk2]; intro hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_take] at he
    have hi' : i < 348 := by simp [hlen] at hi; exact hi
    have hinj := List.nodup_iff_injective_getElem.mp clean350K_nodup
    have hfin : (⟨i, by omega⟩ : Fin clean350K.length) = ⟨k, by omega⟩ := hinj he
    have hik : i = k := congrArg Fin.val hfin
    omega
  exact ⟨hnot 348 (by omega) (by omega), hnot 349 (by omega) (by omega)⟩

theorem clean350K_inv_prop (k : Nat) (hk : k ∈ clean350K) :
    let l := phi454InvK k
    (455 ≤ l ∧ l < 1028) ∨ (1483 ≤ l ∧ l < 1798) ∨
    (1028 ≤ l ∧ l < 1483 ∧ ((l - 1028) % 5 = 2 ∨ (l - 1028) % 5 = 4)) := by
  simp only [clean350K, List.mem_append, List.mem_range'_1, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  rcases hk with (h | h) | ⟨g, hg, rfl | rfl⟩
  · dsimp only [phi454InvK]
    by_cases h924 : k < 924
    · rw [sig2CK_fix_clean (by omega)]
      have ho : ob5SigK 454 k = k := by unfold ob5SigK; rw [if_neg (by omega)]
      rw [ho]; omega
    · have hh : hSwapK 24 k = k := hSwapK_fix (by omega) (by omega)
      have hs : sig2CK k = 1381 - k := by unfold sig2CK; rw [hh]; unfold bSwapK; rw [if_pos (by omega)]
      rw [hs]
      have ho : ob5SigK 454 (1381 - k) = 1381 - k := by unfold ob5SigK; rw [if_neg (by omega)]
      rw [ho]; omega
  · dsimp only [phi454InvK]
    rw [sig2CK_fix_clean (by omega)]
    have ho : ob5SigK 454 k = k := by unfold ob5SigK; rw [if_neg (by omega)]
    rw [ho]; omega
  · dsimp only; rw [phi454K_left_inv]; right; right; exact ⟨by omega, by omega, Or.inl (by omega)⟩
  · dsimp only; rw [phi454K_left_inv]; right; right; exact ⟨by omega, by omega, Or.inr (by omega)⟩

theorem ob5_sig_base_eq (j l : Nat) (hj : j ≤ 511) : OB5.sig j (base l) = base (ob5SigK j l) := by
  rw [OB5.sig_base j l hj]; rfl

theorem ob5_sig_fix_lt1285 (j : Nat) (hj : j ≤ 511) (k : Nat) (hk : k < 1285) :
    OB5.sig j (base k) = base k := by
  rw [ob5_sig_base_eq j k hj]; unfold ob5SigK; rw [if_neg (by omega)]

def phi454 (w : Wire) : Wire := sig2C (OB5.sig 454 w)
def phi454Inv (w : Wire) : Wire := OB5.sig 454 (sig2C w)

theorem phi454_left_inv (w : Wire) : phi454Inv (phi454 w) = w := by
  unfold phi454Inv phi454; rw [sig2C_invol, OB5.sig_invol 454 (by omega)]

theorem phi454_right_inv (w : Wire) : phi454 (phi454Inv w) = w := by
  unfold phi454 phi454Inv; rw [OB5.sig_invol 454 (by omega), sig2C_invol]

theorem phi454_injective : Function.Injective phi454 :=
  fun a b h => by rw [← phi454_left_inv a, ← phi454_left_inv b, h]

theorem phi454_base (l : Nat) : phi454 (base l) = base (phi454K l) := by
  unfold phi454 phi454K; rw [ob5_sig_base_eq 454 l (by omega), sig2C_base]

theorem phi454Inv_base (k : Nat) : phi454Inv (base k) = base (phi454InvK k) := by
  unfold phi454Inv phi454InvK; rw [sig2C_base, ob5_sig_base_eq 454 _ (by omega)]

def pool1078 : List Wire := pool1078K.map base
def clean350 : List Wire := clean350K.map base

theorem pool1078_len : pool1078.length = 1078 := by simp [pool1078, pool1078K_len]
theorem pool1078_nodup : pool1078.Nodup := pool1078K_nodup.map MappedCompressed.base_injective
theorem clean350_len : clean350.length = 350 := by simp [clean350, clean350K_len]
theorem clean350_nodup : clean350.Nodup := clean350K_nodup.map MappedCompressed.base_injective

theorem base_mem_pool1078 {k : Nat} (hk : inPool1078K k = true) : base k ∈ pool1078 :=
  List.mem_map.mpr ⟨k, (mem_pool1078K_iff k).mpr hk, rfl⟩

theorem clean350_sub_pool1078 : ∀ w ∈ clean350, w ∈ pool1078 := fun w hw => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  exact base_mem_pool1078 (clean350K_sub_pool1078K k hk)

def pmRReg : List Wire := clean350.take 256
def pmCarry : List Wire := (clean350.drop 256).take 86
def pmSc0 : Wire := clean350.getD 342 0
def pmSc1 : Wire := clean350.getD 343 0
def pmSc2 : Wire := clean350.getD 344 0
def pmSc3 : Wire := clean350.getD 345 0
def pmSc4 : Wire := clean350.getD 346 0
def pmSc5 : Wire := clean350.getD 347 0
def pmDec0 : Wire := clean350.getD 348 0
def pmDec1 : Wire := clean350.getD 349 0

def pmXReg : List Wire := wireBlock base 770 256
def pmCarry255 : List Wire := (List.range' 0 255).map base
def pmCin : Wire := base 255

theorem pmRReg_len : pmRReg.length = 256 := by simp [pmRReg, clean350_len]
theorem pmCarry_len : pmCarry.length = 86 := by simp [pmCarry, clean350_len]
theorem pmXReg_len : pmXReg.length = 256 := by simp [pmXReg, wireBlock]
theorem pmCarry255_len : pmCarry255.length = 255 := by simp [pmCarry255]

theorem clean350_getD_eq_base (i : Nat) (hi : i < 350) :
    clean350.getD i 0 = base (clean350K.getD i 0) := by
  have hi' : i < clean350K.length := by rw [clean350K_len]; exact hi
  have hi'' : i < clean350.length := by rw [clean350_len]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi'', List.getElem?_eq_getElem hi', Option.getD_some, Option.getD_some]
  simp [clean350]

theorem clean350_take348_eq :
    clean350.take 348 = pmRReg ++ pmCarry ++ [pmSc0, pmSc1, pmSc2, pmSc3, pmSc4, pmSc5] := by
  have hmap := congrArg (List.map base) clean350K_take348_eq
  simp only [List.map_take, List.map_drop, List.map_append, List.map_cons, List.map_nil] at hmap
  simpa only [clean350, pmRReg, pmCarry, pmSc0, pmSc1, pmSc2, pmSc3, pmSc4, pmSc5,
    clean350_getD_eq_base 342 (by omega), clean350_getD_eq_base 343 (by omega),
    clean350_getD_eq_base 344 (by omega), clean350_getD_eq_base 345 (by omega),
    clean350_getD_eq_base 346 (by omega), clean350_getD_eq_base 347 (by omega)] using hmap

theorem pmWork_mem_clean350 :
    (∀ w ∈ pmRReg, w ∈ clean350) ∧ (∀ w ∈ pmCarry, w ∈ clean350) ∧
    pmSc0 ∈ clean350 ∧ pmSc1 ∈ clean350 ∧ pmSc2 ∈ clean350 ∧
    pmSc3 ∈ clean350 ∧ pmSc4 ∈ clean350 ∧ pmSc5 ∈ clean350 ∧
    pmDec0 ∈ clean350 ∧ pmDec1 ∈ clean350 := by
  have hmem (k : Nat) (hk : k < 350) : clean350.getD k 0 ∈ clean350 := by
    have hk' : k < clean350.length := by rw [clean350_len]; exact hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    exact List.getElem_mem hk'
  exact ⟨fun _ h => List.mem_of_mem_take h,
    fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h),
    hmem 342 (by omega), hmem 343 (by omega), hmem 344 (by omega), hmem 345 (by omega),
    hmem 346 (by omega), hmem 347 (by omega), hmem 348 (by omega), hmem 349 (by omega)⟩

def groupMap (g : Nat) (r : Fin 10) : Wire :=
  if r.val = 5 then pmDec0
  else if r.val = 9 then pmDec1
  else phi454 (History5.historyMap base (5 * g) r)

theorem historyId_eq_K (t : Nat) (r : Fin 10) : History5.historyId t r = historyIdK t r := by
  unfold History5.historyId historyIdK
  have hr := r.isLt
  split_ifs <;> omega

theorem groupMap_eq_base (g : Nat) (r : Fin 10) : groupMap g r = base (groupMapK g r) := by
  unfold groupMap groupMapK
  by_cases h5 : r.val = 5
  · rw [if_pos h5, if_pos h5, pmDec0, clean350_getD_eq_base 348 (by omega)]
  · rw [if_neg h5, if_neg h5]
    by_cases h9 : r.val = 9
    · rw [if_pos h9, if_pos h9, pmDec1, clean350_getD_eq_base 349 (by omega)]
    · rw [if_neg h9, if_neg h9, History5.historyMap, historyId_eq_K, phi454_base]

theorem groupMap_props (g : Nat) (hg : g < 91) :
    (∀ r : Fin 10, groupMap g r ∈ pool1078) ∧
    (List.ofFn (groupMap g) ++ pmRReg ++ pmCarry ++ [pmSc0, pmSc1, pmSc2, pmSc3, pmSc4, pmSc5]).Nodup ∧
    Function.Injective (groupMap g) ∧
    (∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 → groupMap g r ∉ clean350) := by
  have hall := (List.all_eq_true.mp checkGroupMaps_true) g (List.mem_range.mpr hg)
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨hcPool, hcNodup⟩, hcLive⟩
  have hnd_gm : ((List.finRange 10).map (groupMapK g)).Nodup := by
    simpa only [decide_eq_true_eq] using hcNodup
  have hliveK (r : Fin 10) (h5 : r.val ≠ 5) (h9 : r.val ≠ 9) : groupMapK g r ∉ clean350K := by
    intro hk
    have hr := (List.all_eq_true.mp hcLive) r (List.mem_finRange r)
    have hcond : (r.val == 5 || r.val == 9) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨h5, h9⟩
    rw [hcond] at hr; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hr
    have hin := mem_clean350K_imp_inClean350K hk
    rw [hr] at hin; cases hin
  have hnd_gm_work : ((List.finRange 10).map (groupMapK g) ++ clean350K.take 348).Nodup := by
    refine List.nodup_append.mpr ⟨hnd_gm, clean350K_nodup.sublist (List.take_sublist _ _), fun a ha b hb he => ?_⟩
    subst he
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    by_cases h5 : r.val = 5
    · have hg5 : groupMapK g r = clean350K.getD 348 0 := by unfold groupMapK; rw [if_pos h5]
      rw [hg5] at hb; exact clean350K_dec_not_take348.1 hb
    · by_cases h9 : r.val = 9
      · have hg9 : groupMapK g r = clean350K.getD 349 0 := by unfold groupMapK; rw [if_neg h5, if_pos h9]
        rw [hg9] at hb; exact clean350K_dec_not_take348.2 hb
      · exact hliveK r h5 h9 (List.mem_of_mem_take hb)
  have hofFn_map : List.ofFn (groupMap g) = ((List.finRange 10).map (groupMapK g)).map base := by
    rw [List.ofFn_eq_map, List.map_map]
    apply List.map_congr_left; intro r _; exact groupMap_eq_base g r
  have hwork_map : pmRReg ++ pmCarry ++ [pmSc0, pmSc1, pmSc2, pmSc3, pmSc4, pmSc5] =
      (clean350K.take 348).map base := by
    rw [← clean350_take348_eq, clean350, List.map_take]
  have hnd_full : (List.ofFn (groupMap g) ++ pmRReg ++ pmCarry ++ [pmSc0, pmSc1, pmSc2, pmSc3, pmSc4, pmSc5]).Nodup := by
    have ha : List.ofFn (groupMap g) ++ pmRReg ++ pmCarry ++ [pmSc0, pmSc1, pmSc2, pmSc3, pmSc4, pmSc5] =
        List.ofFn (groupMap g) ++ (pmRReg ++ pmCarry ++ [pmSc0, pmSc1, pmSc2, pmSc3, pmSc4, pmSc5]) := by
      simp [List.append_assoc]
    rw [ha, hofFn_map, hwork_map, ← List.map_append]
    exact hnd_gm_work.map MappedCompressed.base_injective
  have hinj : Function.Injective (groupMap g) := by
    have hnd_ofFn : (List.ofFn (groupMap g)).Nodup := by
      rw [hofFn_map]; exact hnd_gm.map MappedCompressed.base_injective
    intro a b heq
    have ha : a.val < (List.ofFn (groupMap g)).length := by simp
    have hb : b.val < (List.ofFn (groupMap g)).length := by simp
    have heq' : (List.ofFn (groupMap g))[a.val]'ha = (List.ofFn (groupMap g))[b.val]'hb := by
      rw [List.getElem_ofFn, List.getElem_ofFn]; exact heq
    have hinj_get := List.nodup_iff_injective_getElem.mp hnd_ofFn
    have hidx : (⟨a.val, ha⟩ : Fin (List.ofFn (groupMap g)).length) = ⟨b.val, hb⟩ := hinj_get heq'
    exact Fin.ext (congrArg Fin.val hidx)
  refine ⟨fun r => ?_, hnd_full, hinj, fun r h5 h9 hm => ?_⟩
  · rw [groupMap_eq_base]
    exact base_mem_pool1078 ((List.all_eq_true.mp hcPool) _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
  · rw [groupMap_eq_base] at hm
    obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
    have hek : k = groupMapK g r := MappedCompressed.base_injective he
    subst hek; exact hliveK r h5 h9 hk

theorem env460StageWK_eq (t : Nat) : env460.toWidths.stageW t = env460StageWK t := rfl

theorem pmOddLift_pool_sub :
    (∀ w ∈ pmCarry255, w ∈ pool1078) ∧ pmCin ∈ pool1078 ∧ (∀ w ∈ pmXReg, w ∈ pool1078) ∧
    (pmCin :: (pmXReg ++ pmCarry255)).Nodup := by
  have h1 : ∀ w ∈ pmCarry255, w ∈ pool1078 := fun w hw => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    simp only [List.mem_range'_1] at hk
    exact base_mem_pool1078 (by simp only [inPool1078K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)
  have hcin : pmCin ∈ pool1078 :=
    base_mem_pool1078 (by decide)
  have hx : ∀ w ∈ pmXReg, w ∈ pool1078 := fun w hw => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    simp only [List.mem_range'_1] at hk
    exact base_mem_pool1078 (by simp only [inPool1078K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)
  have hnd : (pmCin :: (pmXReg ++ pmCarry255)).Nodup := by
    have hndK : (255 :: (List.range' 770 256 ++ List.range' 0 255)).Nodup := by
      simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_range'_1]
      exact ⟨by omega, List.nodup_range', List.nodup_range', fun a ha b hb => by omega⟩
    have hmap : pmCin :: (pmXReg ++ pmCarry255) = (255 :: (List.range' 770 256 ++ List.range' 0 255)).map base := by
      simp [pmCin, pmXReg, pmCarry255, wireBlock]
    rw [hmap]; exact hndK.map MappedCompressed.base_injective
  exact ⟨h1, hcin, hx, hnd⟩

/-! ## Section 2. 4-Segment `pmForward460` & `pmReverse460` Inside `pool1078` -/

theorem run_rename_invol (f : Wire → Wire) (hf : ∀ q, f (f q) = q)
    (P : Program) (m : List Bool) (t : State) :
    ECDSAAdd.run (ECDSAAdd.renameProgram f P) m (ECDSAAdd.pullState f t) =
      ECDSAAdd.pullState f (ECDSAAdd.run P m t) := by
  have hinj : Function.Injective f := fun a b h => by rw [← hf a, ← hf b, h]
  have hinv (s : State) : ECDSAAdd.pullState f (ECDSAAdd.pullState f s) = s := by
    apply ECDSAAdd.State.extensionality; · rfl
    · funext q; show s.basis (f (f q)) = s.basis q; rw [hf]
  have h1 := ECDSAAdd.run_rename f hinj P m (ECDSAAdd.pullState f t)
  rw [hinv] at h1
  rw [← hinv (ECDSAAdd.run (ECDSAAdd.renameProgram f P) m (ECDSAAdd.pullState f t)), h1]

theorem pullState_comp (f g : Wire → Wire) (s : State) :
    ECDSAAdd.pullState f (ECDSAAdd.pullState g s) = ECDSAAdd.pullState (fun q => g (f q)) s := rfl

private theorem renameProgram_id (P : Program) : ECDSAAdd.renameProgram id P = P := by
  have hc (c : Correction) : ECDSAAdd.renameCorrection id c = c := by cases c <;> rfl
  have hi (i : Instr) : ECDSAAdd.renameInstr id i = i := by
    cases i with
    | X a => rfl
    | CX a b => rfl
    | CCX a b c => rfl
    | measureX t c0 c1 =>
      have h0 : c0.map (ECDSAAdd.renameCorrection id) = c0 := by
        rw [List.map_congr_left (fun c _ => hc c), List.map_id']
      have h1 : c1.map (ECDSAAdd.renameCorrection id) = c1 := by
        rw [List.map_congr_left (fun c _ => hc c), List.map_id']
      simp [ECDSAAdd.renameInstr, h0, h1]
  unfold ECDSAAdd.renameProgram
  rw [List.map_congr_left (fun i _ => hi i), List.map_id']

private theorem correct_phase_shift (cs : List Correction) (b : BasisState) (p1 p2 : Bool) :
    ECDSAAdd.correct cs ⟨p1, b⟩ =
      ⟨(ECDSAAdd.correct cs ⟨p2, b⟩).phase ^^ (p1 ^^ p2), (ECDSAAdd.correct cs ⟨p2, b⟩).basis⟩ := by
  induction cs generalizing p1 p2 with
  | nil =>
    simp only [ECDSAAdd.correct]
    apply ECDSAAdd.State.extensionality
    · dsimp only; cases p1 <;> cases p2 <;> rfl
    · rfl
  | cons c cs ih =>
    cases c with
    | Z q =>
      simp only [ECDSAAdd.correct]
      rw [ih (p1 ^^ b q) (p2 ^^ b q)]
      apply ECDSAAdd.State.extensionality
      · dsimp only; cases (ECDSAAdd.correct cs ⟨p2 ^^ b q, b⟩).phase <;> cases p1 <;> cases p2 <;> cases b q <;> rfl
      · rfl
    | CZ q1 q2 =>
      simp only [ECDSAAdd.correct]
      rw [ih (p1 ^^ (b q1 && b q2)) (p2 ^^ (b q1 && b q2))]
      apply ECDSAAdd.State.extensionality
      · dsimp only; cases (ECDSAAdd.correct cs ⟨p2 ^^ (b q1 && b q2), b⟩).phase <;> cases p1 <;> cases p2 <;> cases (b q1 && b q2) <;> rfl
      · rfl

private theorem run_phase_shift (P : Program) (m : List Bool) (b : BasisState) (p1 p2 : Bool) :
    ECDSAAdd.run P m ⟨p1, b⟩ =
      ⟨(ECDSAAdd.run P m ⟨p2, b⟩).phase ^^ (p1 ^^ p2), (ECDSAAdd.run P m ⟨p2, b⟩).basis⟩ := by
  induction P generalizing m b p1 p2 with
  | nil =>
    simp only [ECDSAAdd.run]
    apply ECDSAAdd.State.extensionality
    · dsimp only; cases p1 <;> cases p2 <;> rfl
    · rfl
  | cons i ps ih =>
    cases i with
    | X a => simpa [ECDSAAdd.run] using ih m (ECDSAAdd.writeBit b a (!b a)) p1 p2
    | CX a t => simpa [ECDSAAdd.run] using ih m (ECDSAAdd.writeBit b t (b t ^^ b a)) p1 p2
    | CCX a c t => simpa [ECDSAAdd.run] using ih m (ECDSAAdd.writeBit b t (b t ^^ (b a && b c))) p1 p2
    | measureX t c0 c1 =>
      simp only [ECDSAAdd.run, ECDSAAdd.measureAndCorrect]
      set cs := if m.headD false then c1 else c0
      set b' := ECDSAAdd.writeBit b t false
      have hc := correct_phase_shift cs b' (p1 ^^ (m.headD false && b t)) (p2 ^^ (m.headD false && b t))
      rw [hc]
      have h1 := ih m.tail (ECDSAAdd.correct cs ⟨p2 ^^ (m.headD false && b t), b'⟩).basis
        ((ECDSAAdd.correct cs ⟨p2 ^^ (m.headD false && b t), b'⟩).phase ^^
          ((p1 ^^ (m.headD false && b t)) ^^ (p2 ^^ (m.headD false && b t))))
        (ECDSAAdd.correct cs ⟨p2 ^^ (m.headD false && b t), b'⟩).phase
      rw [h1]
      apply ECDSAAdd.State.extensionality
      · dsimp only
        cases (ECDSAAdd.run ps m.tail ⟨(ECDSAAdd.correct cs ⟨p2 ^^ (m.headD false && b t), b'⟩).phase,
            (ECDSAAdd.correct cs ⟨p2 ^^ (m.headD false && b t), b'⟩).basis⟩).phase <;>
          cases (ECDSAAdd.correct cs ⟨p2 ^^ (m.headD false && b t), b'⟩).phase <;>
          cases p1 <;> cases p2 <;> cases (m.headD false && b t) <;> rfl
      · rfl

theorem run_agrees_on_pool (P : Program) (S : Finset Wire) (hS : ECDSAAdd.wires P ⊆ S)
    (m : List Bool) (s1 s2 : State) (hb : ∀ q ∈ S, s1.basis q = s2.basis q) :
    ((ECDSAAdd.run P m s1).phase = ((ECDSAAdd.run P m s2).phase ^^ (s1.phase ^^ s2.phase))) ∧
    (∀ q ∈ S, (ECDSAAdd.run P m s1).basis q = (ECDSAAdd.run P m s2).basis q) ∧
    (∀ q, q ∉ S → (ECDSAAdd.run P m s1).basis q = s1.basis q) := by
  have h1 := ECDSAAdd.run_rename_pool id S (fun _ _ _ _ h => h) P hS m ⟨s2.phase, s1.basis⟩ s2 rfl hb
  rw [renameProgram_id] at h1
  have hs1 := run_phase_shift P m s1.basis s1.phase s2.phase
  have hs1_eq : (⟨s1.phase, s1.basis⟩ : State) = s1 := rfl
  rw [hs1_eq] at hs1
  refine ⟨?_, ?_, ?_⟩
  · rw [hs1]; exact congrArg (· ^^ (s1.phase ^^ s2.phase)) h1.1.symm
  · intro q hq; rw [hs1]; exact (h1.2 q hq).symm
  · intro q hq; exact ECDSAAdd.run_preserves_outside P m s1 q (fun hm => hq (hS hm))

def pmForward460 : Program :=
  ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base) ++
  envForwardOB5 env460.toWidths 1 67 ++
  ECDSAAdd.renameProgram sig2A (envForwardOB5 env460.toWidths 68 62) ++
  ECDSAAdd.renameProgram sig2B (envForwardOB5 env460.toWidths 130 70) ++
  ECDSAAdd.renameProgram sig2C (envForwardOB5 env460.toWidths 200 255 ++ envClear env460 ++ envPackLast env460)

def pmReverse460 : Program :=
  ECDSAAdd.renameProgram sig2C (envDecodeLast env460 ++ envClear env460 ++ envReverseOB5 env460.toWidths 200 255) ++
  ECDSAAdd.renameProgram sig2B (envReverseOB5 env460.toWidths 130 70) ++
  ECDSAAdd.renameProgram sig2A (envReverseOB5 env460.toWidths 68 62) ++
  envReverseOB5 env460.toWidths 1 67 ++
  ECDSAAdd.renameProgram swap1796 (NativeFirstKnown.inverse base)

attribute [local irreducible] pmForward460 pmReverse460

theorem envSumRange_split (f : Nat → Nat) (i a b : Nat) :
    envSumRange f i (a + b) = envSumRange f i a + envSumRange f (i + a) b := by
  induction a generalizing i with
  | zero => simp [envSumRange]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, envSumRange, envSumRange, ih (i + 1)]
    rw [show i + 1 + a = i + (a + 1) by omega]; omega

theorem envPackCount_split (i a b : Nat) :
    envPackCount i (a + b) = envPackCount i a + envPackCount (i + a) b := by
  induction a generalizing i with
  | zero => simp [envPackCount]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, envPackCount, envPackCount, ih (i + 1)]
    rw [show i + 1 + a = i + (a + 1) by omega]; omega

private theorem env460_toWidths_S : env460.toWidths.S = 455 := env460_S.1

theorem pmForwardReverse460_counts :
    ECDSAAdd.toffoliCount pmForward460 = 138719 ∧
    ECDSAAdd.measurementCount pmForward460 = 69824 ∧
    ECDSAAdd.toffoliCount pmReverse460 = 138451 ∧
    ECDSAAdd.measurementCount pmReverse460 = 69386 := by
  have hS := env460_toWidths_S
  have hnf := NativeFirstDirect.forward_counts base
  have hni := NativeFirstKnown.inverse_counts base
  have hf0 := envForwardOB5_counts_seg env460.toWidths 1 67 (by omega) (by rw [hS]; omega)
  have hf1 := envForwardOB5_counts_seg env460.toWidths 68 62 (by omega) (by rw [hS]; omega)
  have hf2 := envForwardOB5_counts_seg env460.toWidths 130 70 (by omega) (by rw [hS]; omega)
  have hf3 := envForwardOB5_counts_seg env460.toWidths 200 255 (by omega) (by rw [hS])
  have hr0 := envReverseOB5_counts_seg env460.toWidths 1 67 (by omega) (by rw [hS]; omega)
  have hr1 := envReverseOB5_counts_seg env460.toWidths 68 62 (by omega) (by rw [hS]; omega)
  have hr2 := envReverseOB5_counts_seg env460.toWidths 130 70 (by omega) (by rw [hS]; omega)
  have hr3 := envReverseOB5_counts_seg env460.toWidths 200 255 (by omega) (by rw [hS])
  have hcl := envClear_counts env460
  have hpd := envPackDecodeLast_props env460
  have hex := env460_counts_exact
  have hft : envSumRange (envTickFTofW env460.toWidths) 1 67 + envSumRange (envTickFTofW env460.toWidths) 68 62 +
      envSumRange (envTickFTofW env460.toWidths) 130 70 + envSumRange (envTickFTofW env460.toWidths) 200 255 = 137392 := by
    rw [← envSumRange_split _ 1 67 62, ← envSumRange_split _ 1 129 70, ← envSumRange_split _ 1 199 255]; exact hex.1
  have hfm : envSumRange (envTickFMeasW env460.toWidths) 1 67 + envSumRange (envTickFMeasW env460.toWidths) 68 62 +
      envSumRange (envTickFMeasW env460.toWidths) 130 70 + envSumRange (envTickFMeasW env460.toWidths) 200 255 = 68952 := by
    rw [← envSumRange_split _ 1 67 62, ← envSumRange_split _ 1 129 70, ← envSumRange_split _ 1 199 255]; exact hex.2.1
  have hrt : envSumRange (envTickRTofW env460.toWidths) 1 67 + envSumRange (envTickRTofW env460.toWidths) 68 62 +
      envSumRange (envTickRTofW env460.toWidths) 130 70 + envSumRange (envTickRTofW env460.toWidths) 200 255 = 137194 := by
    rw [← envSumRange_split _ 1 67 62, ← envSumRange_split _ 1 129 70, ← envSumRange_split _ 1 199 255]; exact hex.2.2.1
  have hrm : envSumRange (envTickRMeasW env460.toWidths) 1 67 + envSumRange (envTickRMeasW env460.toWidths) 68 62 +
      envSumRange (envTickRMeasW env460.toWidths) 130 70 + envSumRange (envTickRMeasW env460.toWidths) 200 255 = 68696 := by
    rw [← envSumRange_split _ 1 67 62, ← envSumRange_split _ 1 129 70, ← envSumRange_split _ 1 199 255]; exact hex.2.2.2.1
  have hpk : envPackCount 1 67 + envPackCount 68 62 + envPackCount 130 70 + envPackCount 200 255 = 90 := by
    rw [← envPackCount_split 1 67 62, ← envPackCount_split 1 129 70, ← envPackCount_split 1 199 255]; exact hex.2.2.2.2
  simp only [pmForward460, pmReverse460, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    (ECDSAAdd.renameProgram_counts _ _).1, (ECDSAAdd.renameProgram_counts _ _).2,
    hnf.1, hnf.2, hni.1, hni.2,
    hf0.1, hf0.2, hf1.1, hf1.2, hf2.1, hf2.2, hf3.1, hf3.2,
    hr0.1, hr0.2, hr1.1, hr1.2, hr2.1, hr2.2, hr3.1, hr3.2,
    hcl.1, hcl.2.1, hpd.1, hpd.2.1, hpd.2.2.1, hpd.2.2.2.1]
  omega

theorem pmForwardReverse460_slots :
    ECDSAAdd.Challenge.gateSlots pmForward460 ≤ 4000000 ∧
    ECDSAAdd.Challenge.gateSlots pmReverse460 ≤ 4000000 := by
  have hS := env460_toWidths_S
  have hns := ECDSAAdd.Baselines.nativeFirst_gateSlots_le base
  have hs0 := envForwardReverseOB5_slots_seg env460.toWidths 1 67 (by omega) (by rw [hS]; omega)
  have hs1 := envForwardReverseOB5_slots_seg env460.toWidths 68 62 (by omega) (by rw [hS]; omega)
  have hs2 := envForwardReverseOB5_slots_seg env460.toWidths 130 70 (by omega) (by rw [hS]; omega)
  have hs3 := envForwardReverseOB5_slots_seg env460.toWidths 200 255 (by omega) (by rw [hS])
  have hcl := envClear_counts env460
  have hpd := envPackDecodeLast_props env460
  simp only [pmForward460, pmReverse460, ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.rename_gateSlots]
  omega

theorem pmForwardReverse460_physical :
    GatePhysical pmForward460 ∧ GatePhysical pmReverse460 := by
  have hS := env460_toWidths_S
  have hnpf := gatePhysical_rename swap1796 swap1796_injective _ (NativeFirstDirect.programs_physical base MappedCompressed.base_pool_nodup).1
  have hnpi := gatePhysical_rename swap1796 swap1796_injective _ (NativeFirstKnown.inverse_physical base MappedCompressed.base_pool_nodup)
  have hp0 := envForwardReverseOB5_physical_seg env460.toWidths 1 67 (by omega) (by rw [hS]; omega)
  have hp1 := envForwardReverseOB5_physical_seg env460.toWidths 68 62 (by omega) (by rw [hS]; omega)
  have hp2 := envForwardReverseOB5_physical_seg env460.toWidths 130 70 (by omega) (by rw [hS]; omega)
  have hp3 := envForwardReverseOB5_physical_seg env460.toWidths 200 255 (by omega) (by rw [hS])
  have hcl := envClear_physical env460
  have hpd := envPackDecodeLast_props env460
  refine ⟨?_, ?_⟩
  · simp only [pmForward460, gatePhysical_append]
    exact ⟨⟨⟨⟨hnpf, hp0.1⟩, gatePhysical_rename _ sig2A_injective _ hp1.1⟩,
      gatePhysical_rename _ sig2B_injective _ hp2.1⟩,
      gatePhysical_rename _ sig2C_injective _ (by simp only [gatePhysical_append]; exact ⟨⟨hp3.1, hcl⟩, hpd.2.2.2.2.2.2.1⟩)⟩
  · simp only [pmReverse460, gatePhysical_append]
    exact ⟨⟨⟨⟨gatePhysical_rename _ sig2C_injective _ (by simp only [gatePhysical_append]; exact ⟨⟨hpd.2.2.2.2.2.2.2, hcl⟩, hp3.2⟩),
      gatePhysical_rename _ sig2B_injective _ hp2.2⟩,
      gatePhysical_rename _ sig2A_injective _ hp1.2⟩, hp0.2⟩, hnpi⟩

private theorem seg_wires_in_pool (lo len : Nat) (h1 : 1 ≤ lo) (hb : lo + len ≤ 455)
    (f : Wire → Wire) (fK : Nat → Nat)
    (hf : ∀ k, f (base k) = base (fK k))
    (hseg : ∀ j, lo ≤ j → j < lo + len → segFnK j = fK) :
    ECDSAAdd.wires (ECDSAAdd.renameProgram f (envForwardOB5 env460.toWidths lo len)) ⊆ pool1078.toFinset ∧
    ECDSAAdd.wires (ECDSAAdd.renameProgram f (envReverseOB5 env460.toWidths lo len)) ⊆ pool1078.toFinset := by
  have hw := envForwardReverseOB5_wires_seg env460.toWidths lo len h1 (by rw [env460_toWidths_S]; exact hb)
  have hpool_of (k : Nat) (h : k < 306 ∨ (770 ≤ k ∧ k < 1285) ∨ (1540 ≤ k ∧ k < 1797)) : inPool1078K k = true := by
    simp only [inPool1078K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hcore (j l : Nat) (hj1 : lo ≤ j) (hj2 : j < lo + len)
      (hl : (j - 1 ≤ l ∧ l ≤ j + env460.toWidths.preW j) ∨ (770 ≤ l ∧ l < 770 + env460.toWidths.preW j) ∨
        l = 1028 + j ∨ (1540 ≤ l ∧ l < 1540 + env460.toWidths.preW j - 1) ∨
        (History5.packDue j = true ∧ ∃ r : Fin 10, l = History5.historyId (j - 5) r)) :
      f (OB5.sig j (base l)) ∈ pool1078.toFinset := by
    rw [ob5_sig_base_eq j l (by omega), hf, List.mem_toFinset]
    apply base_mem_pool1078
    have hbd := (List.all_eq_true.mp checkStageWBounds_true) j (by simp only [List.mem_range'_1]; omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
    have hpw : env460.toWidths.preW j = env460StageWK j := env460StageWK_eq j
    rw [hpw] at hl
    set pw := env460StageWK j
    have hpw2 : 2 ≤ pw := hbd.1.1
    have hpw258 : pw ≤ 258 := hbd.1.2
    have hfn := hseg j hj1 hj2
    rw [← hfn]
    -- Show `m := ob5SigK j l` satisfies clean range bounds depending on which segment `j` is in!
    have hm_bound :
        (l ≤ j + pw ∧ ob5SigK j l = l) ∨
        (770 ≤ l ∧ l < 770 + pw ∧ ob5SigK j l = l) ∨
        (1028 + j < 1285 ∧ ob5SigK j l = 1028 + j) ∨
        (1028 + j - 5 ≤ ob5SigK j l ∧ ob5SigK j l < 1285 ∧ j ≥ 5) ∨
        (1540 ≤ ob5SigK j l ∧ ob5SigK j l < 1797) := by
      rcases hl with ⟨_, hhi⟩ | ⟨hlo, hhi⟩ | rfl | ⟨hlo, hhi⟩ | ⟨hdue, r, rfl⟩
      · left; refine ⟨hhi, ?_⟩
        have : j + pw ≤ 457 := by
          have hb2 := hbd.2; split_ifs at hb2 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 <;> omega
        unfold ob5SigK; rw [if_neg (by omega)]
      · right; left; refine ⟨hlo, hhi, ?_⟩; unfold ob5SigK; rw [if_neg (by omega)]
      · by_cases h1285 : 1028 + j < 1285
        · right; right; left; refine ⟨h1285, ?_⟩; unfold ob5SigK; rw [if_neg (by omega)]
        · right; right; right; right; unfold ob5SigK; rw [if_pos (by omega)]; omega
      · right; right; right; right
        have : j + pw ≤ 457 := by
          have hb2 := hbd.2; split_ifs at hb2 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 <;> omega
        unfold ob5SigK; rw [if_neg (by omega)]; omega
      · have hd := History5.packDue_true j hdue
        have hr := r.isLt
        unfold History5.historyId
        split_ifs with hev
        · left
          have hhi : j - 5 + r.val / 2 ≤ j + pw := by omega
          refine ⟨hhi, ?_⟩; unfold ob5SigK; rw [if_neg (by omega)]
        · by_cases h1285 : 1028 + (j - 5) + r.val / 2 < 1285
          · right; right; right; left
            have ho : ob5SigK j (1028 + (j - 5) + r.val / 2) = 1028 + (j - 5) + r.val / 2 := by
              unfold ob5SigK; rw [if_neg (by omega)]
            rw [ho]; omega
          · right; right; right; right
            have ho : ob5SigK j (1028 + (j - 5) + r.val / 2) = 3081 - (1028 + (j - 5) + r.val / 2) := by
              unfold ob5SigK; rw [if_pos (by omega)]
            rw [ho]; omega
    set m := ob5SigK j l
    have hseg_b := hbd.2
    unfold segFnK
    by_cases h68 : j < 68
    · rw [if_pos h68] at hseg_b ⊢; simp only [decide_eq_true_eq] at hseg_b
      apply hpool_of; dsimp only [id_eq]; rcases hm_bound with ⟨_, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    · rw [if_neg h68] at hseg_b ⊢
      by_cases h130 : j < 130
      · rw [if_pos h130] at hseg_b ⊢; simp only [decide_eq_true_eq] at hseg_b
        dsimp only [sig2AK]
        apply hpool_of
        by_cases hlo : 306 ≤ m ∧ m < 306 + 2 * 11
        · rw [hSwapK_lo hlo.1 hlo.2]; split_ifs <;> omega
        · have hnot2 : ¬(1028 ≤ m ∧ m < 1028 + 5 * 11 ∧ ((m - 1028) % 5 = 2 ∨ (m - 1028) % 5 = 4)) := by
            rcases hm_bound with ⟨_, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
          rw [hSwapK_fix hlo hnot2]
          rcases hm_bound with ⟨_, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
      · rw [if_neg h130] at hseg_b ⊢
        by_cases h200 : j < 200
        · rw [if_pos h200] at hseg_b ⊢; simp only [decide_eq_true_eq] at hseg_b
          dsimp only [sig2BK]
          apply hpool_of
          by_cases hlo : 306 ≤ m ∧ m < 306 + 2 * 24
          · rw [hSwapK_lo hlo.1 hlo.2]; split_ifs <;> omega
          · have hnot2 : ¬(1028 ≤ m ∧ m < 1028 + 5 * 24 ∧ ((m - 1028) % 5 = 2 ∨ (m - 1028) % 5 = 4)) := by
              rcases hm_bound with ⟨_, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
            rw [hSwapK_fix hlo hnot2]
            rcases hm_bound with ⟨_, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
        · rw [if_neg h200] at hseg_b ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq] at hseg_b
          dsimp only [sig2CK]
          apply hpool_of
          by_cases hlo : 306 ≤ m ∧ m < 306 + 2 * 24
          · rw [hSwapK_lo hlo.1 hlo.2]; unfold bSwapK; split_ifs <;> omega
          · have hnot2 : ¬(1028 ≤ m ∧ m < 1028 + 5 * 24 ∧ ((m - 1028) % 5 = 2 ∨ (m - 1028) % 5 = 4)) := by
              rcases hm_bound with ⟨_, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
            rw [hSwapK_fix hlo hnot2]; unfold bSwapK
            by_cases hb1 : 354 ≤ m ∧ m ≤ 457
            · rw [if_pos (Or.inl hb1)]; omega
            · have hb2 : ¬((354 ≤ m ∧ m ≤ 457) ∨ (924 ≤ m ∧ m ≤ 1027)) := by
                rcases hm_bound with ⟨_, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
              rw [if_neg hb2]
              rcases hm_bound with ⟨_, hm⟩ | ⟨_, _, hm⟩ | ⟨_, hm⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
  constructor <;> (intro q hq; rw [ECDSAAdd.renameProgram_support] at hq; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq)
  · obtain ⟨j, hj1, hj2, l, rfl, hl⟩ := hw.1 u hu; exact hcore j l hj1 hj2 hl
  · obtain ⟨j, hj1, hj2, l, rfl, hl⟩ := hw.2 u hu; exact hcore j l hj1 hj2 hl

theorem pmForwardReverse460_wires :
    ECDSAAdd.wires pmForward460 ⊆ pool1078.toFinset ∧
    ECDSAAdd.wires pmReverse460 ⊆ pool1078.toFinset := by
  have hpre_sub : ∀ u ∈ (NativeFirstDirect.prefixSites base).toFinset, swap1796 u ∈ pool1078.toFinset := by
    intro u hu
    simp only [NativeFirstDirect.prefixSites, List.mem_toFinset, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rw [List.mem_toFinset]
    have hmem (k : Nat) (hk : k < 306 ∨ (770 ≤ k ∧ k < 1285) ∨ (1540 ≤ k ∧ k < 1797)) : base k ∈ pool1078 :=
      base_mem_pool1078 (by simp only [inPool1078K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)
    rcases hu with ((h | h) | h) | (rfl | rfl)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; simp only [List.mem_range'_1] at hk
      rw [swap1796_base]; unfold swap1796K; rw [if_neg (by omega), if_neg (by omega)]; exact hmem k (by omega)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; simp only [List.mem_range'_1] at hk
      rw [swap1796_base]; unfold swap1796K; rw [if_neg (by omega), if_neg (by omega)]; exact hmem k (by omega)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; simp only [List.mem_range'_1] at hk
      rw [swap1796_base]; unfold swap1796K; rw [if_neg (by omega), if_neg (by omega)]; exact hmem k (by omega)
    · rw [swap1796_base]; exact hmem 1028 (by omega)
    · rw [swap1796_base]; exact hmem 1796 (by omega)
  have hnf_w : ECDSAAdd.wires (ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base)) ⊆ pool1078.toFinset := by
    intro q hq; rw [ECDSAAdd.renameProgram_support] at hq; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    exact hpre_sub u ((NativeFirstDirect.prefix_support base).1 hu)
  have hni_w : ECDSAAdd.wires (ECDSAAdd.renameProgram swap1796 (NativeFirstKnown.inverse base)) ⊆ pool1078.toFinset := by
    intro q hq; rw [ECDSAAdd.renameProgram_support] at hq; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    exact hpre_sub u (NativeFirstKnown.inverse_support base hu)
  have hs0 := seg_wires_in_pool 1 67 (by omega) (by omega) id id (fun _ => rfl)
    (fun j _ hj => by unfold segFnK; rw [if_pos hj])
  have hs1 := seg_wires_in_pool 68 62 (by omega) (by omega) sig2A sig2AK sig2A_base
    (fun j hj1 hj2 => by unfold segFnK; rw [if_neg (by omega), if_pos (by omega)])
  have hs2 := seg_wires_in_pool 130 70 (by omega) (by omega) sig2B sig2BK sig2B_base
    (fun j hj1 hj2 => by unfold segFnK; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])
  have hs3 := seg_wires_in_pool 200 255 (by omega) (by omega) sig2C sig2CK sig2C_base
    (fun j hj1 hj2 => by unfold segFnK; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])
  rw [renameProgram_id, renameProgram_id] at hs0
  have hterm := checkTerminalPool_true
  have hcl_w : ECDSAAdd.wires (ECDSAAdd.renameProgram sig2C (envClear env460)) ⊆ pool1078.toFinset := by
    intro q hq
    rw [ECDSAAdd.renameProgram_support] at hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    rw [envClear, env460_S.1, skywalkTerminalClear_wires] at hu
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
    rw [List.mem_toFinset]
    have hfix (k : Nat) (hk : k < 1285) : sig2C (base k) = base (phi454K k) := by
      rw [← phi454_base, phi454, ob5_sig_fix_lt1285 454 (by omega) k hk]
    rcases hu with rfl | rfl | rfl
    · rw [hfix 454 (by omega)]; exact base_mem_pool1078 hterm.1
    · rw [hfix 455 (by omega)]; exact base_mem_pool1078 hterm.2.1
    · rw [hfix 770 (by omega)]; exact base_mem_pool1078 hterm.2.2.1
  have hpd_w : ECDSAAdd.wires (ECDSAAdd.renameProgram sig2C (envPackLast env460)) ⊆ pool1078.toFinset ∧
      ECDSAAdd.wires (ECDSAAdd.renameProgram sig2C (envDecodeLast env460)) ⊆ pool1078.toFinset := by
    have hsp : env460.Spack - 1 = 454 := by rw [env460_S.2.2]
    have hlg : 5 * env460.lastGroup = 450 := by rw [env460_S.2.1]
    constructor
    · intro q hq
      rw [ECDSAAdd.renameProgram_support] at hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      rw [envPackLast, hsp, hlg, ECDSAAdd.renameProgram_support] at hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨r, rfl⟩ := History5.history_gate_mem base 450 (History5.encode base 450) (Or.inl rfl) v hv
      rw [List.mem_toFinset]
      change phi454 (History5.historyMap base 450 r) ∈ pool1078
      rw [History5.historyMap, historyId_eq_K, phi454_base]
      exact base_mem_pool1078 (hterm.2.2.2 r)
    · intro q hq
      rw [ECDSAAdd.renameProgram_support] at hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      rw [envDecodeLast, hsp, hlg, ECDSAAdd.renameProgram_support] at hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨r, rfl⟩ := History5.history_gate_mem base 450 (History5.decode base 450) (Or.inr rfl) v hv
      rw [List.mem_toFinset]
      change phi454 (History5.historyMap base 450 r) ∈ pool1078
      rw [History5.historyMap, historyId_eq_K, phi454_base]
      exact base_mem_pool1078 (hterm.2.2.2 r)
  have hren_app (f : Wire → Wire) (p q : Program) :
      ECDSAAdd.renameProgram f (p ++ q) = ECDSAAdd.renameProgram f p ++ ECDSAAdd.renameProgram f q :=
    List.map_append
  constructor
  · simp only [pmForward460, hren_app, ECDSAAdd.wires_append]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset hnf_w hs0.1) hs1.1) hs2.1)
      (Finset.union_subset (Finset.union_subset hs3.1 hcl_w) hpd_w.1)
  · simp only [pmReverse460, hren_app, ECDSAAdd.wires_append]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset (Finset.union_subset (Finset.union_subset hpd_w.2 hcl_w) hs3.2) hs2.2) hs1.2) hs0.2) hni_w

/-- Zero-gate checkpoint transition: whenever `sig2_prev` and `sig2_next` agree on all wires outside
    a set of `k < 1285` whose logical values are `false` at `CompressedEnvStage5 env460 x t`,
    `pullState sig2_next (pullState (OB5.sig (t - 1)) st) = pullState sig2_prev (pullState (OB5.sig (t - 1)) st)`! -/
private theorem checkpoint_pull_eq (x t : Nat) (ht1 : 1 ≤ t) (ht : t ≤ 455)
    (st : State) (hst : CompressedEnvStage5 env460.toWidths base x t st.basis)
    (f1 f2 : Wire → Wire) (f1K f2K : Nat → Nat)
    (hf1 : ∀ w, f1 w = liftK f1K w) (hf2 : ∀ w, f2 w = liftK f2K w)
    (hdiff : ∀ k, f1K k ≠ f2K k → k < 1285 ∧ f1K k < 1285 ∧ f2K k < 1285 ∧
      st.basis (base (f1K k)) = false ∧ st.basis (base (f2K k)) = false) :
    ECDSAAdd.pullState f2 (ECDSAAdd.pullState (OB5.sig (t - 1)) st) =
      ECDSAAdd.pullState f1 (ECDSAAdd.pullState (OB5.sig (t - 1)) st) := by
  apply ECDSAAdd.State.extensionality; · rfl
  funext q
  show st.basis (OB5.sig (t - 1) (f2 q)) = st.basis (OB5.sig (t - 1) (f1 q))
  rw [hf1 q, hf2 q]
  unfold liftK
  by_cases h16 : 16 ≤ q
  · rw [if_pos h16, if_pos h16]
    set k := q - 16
    by_cases heq : f1K k = f2K k
    · rw [heq]
    · obtain ⟨_, h1lt, h2lt, h1z, h2z⟩ := hdiff k heq
      change st.basis (OB5.sig (t - 1) (base (f2K k))) = st.basis (OB5.sig (t - 1) (base (f1K k)))
      rw [ob5_sig_fix_lt1285 (t - 1) (by omega) _ h2lt, ob5_sig_fix_lt1285 (t - 1) (by omega) _ h1lt, h2z, h1z]
  · rw [if_neg h16, if_neg h16]

private theorem checkpoint_68 (x : Nat) (st : State)
    (hst : CompressedEnvStage5 env460.toWidths base x 68 st.basis) :
    ECDSAAdd.pullState sig2A (ECDSAAdd.pullState (OB5.sig 67) st) =
      ECDSAAdd.pullState (OB5.sig 67) st := by
  have hcl := envStage5_clean env460.toWidths x 68 (by omega) (by rw [env460_toWidths_S]; omega) st.basis hst
  have hsw : env460.toWidths.stageW 68 = 237 := (env460StageWK_eq 68).trans checkCheckpoints.1
  have hfree (g : Nat) (hg : g < 11) :
      st.basis (base (1028 + 5 * g + 2)) = false ∧ st.basis (base (1028 + 5 * g + 4)) = false :=
    hcl.2.2.2.2 g (by omega)
  exact checkpoint_pull_eq x 68 (by omega) (by omega) st hst id sig2A id sig2AK
    (fun w => by
      unfold liftK
      by_cases h : 16 ≤ w
      · simp only [h, ↓reduceIte, id_eq]; dsimp only [Wire, ECDSAAdd.Wire] at *; omega
      · simp only [h, ↓reduceIte, id_eq])
    (fun _ => rfl) (fun k hne => by
      dsimp only [id_eq, sig2AK] at hne ⊢
      by_cases h1 : 306 ≤ k ∧ k < 306 + 2 * 11
      · rw [hSwapK_lo h1.1 h1.2]
        by_cases hp : (k - 306) % 2 = 0
        · rw [if_pos hp]; exact ⟨by omega, by omega, by omega, hcl.1 k (by omega) (by omega), (hfree ((k - 306) / 2) (by omega)).1⟩
        · rw [if_neg hp]; exact ⟨by omega, by omega, by omega, hcl.1 k (by omega) (by omega), (hfree ((k - 306) / 2) (by omega)).2⟩
      · by_cases h2 : 1028 ≤ k ∧ k < 1028 + 5 * 11 ∧ ((k - 1028) % 5 = 2 ∨ (k - 1028) % 5 = 4)
        · rcases h2.2.2 with hm | hm
          · rw [hSwapK_hi2 (by omega) h2.1 h2.2.1 hm]
            have hk : k = 1028 + 5 * ((k - 1028) / 5) + 2 := by omega
            exact ⟨by omega, by omega, by omega, hk ▸ (hfree ((k - 1028) / 5) (by omega)).1, hcl.1 _ (by omega) (by omega)⟩
          · rw [hSwapK_hi4 (by omega) h2.1 h2.2.1 hm]
            have hk : k = 1028 + 5 * ((k - 1028) / 5) + 4 := by omega
            exact ⟨by omega, by omega, by omega, hk ▸ (hfree ((k - 1028) / 5) (by omega)).2, hcl.1 _ (by omega) (by omega)⟩
        · exact absurd (hSwapK_fix h1 h2).symm hne)

private theorem checkpoint_130 (x : Nat) (st : State)
    (hst : CompressedEnvStage5 env460.toWidths base x 130 st.basis) :
    ECDSAAdd.pullState sig2B (ECDSAAdd.pullState (OB5.sig 129) st) =
      ECDSAAdd.pullState sig2A (ECDSAAdd.pullState (OB5.sig 129) st) := by
  have hcl := envStage5_clean env460.toWidths x 130 (by omega) (by rw [env460_toWidths_S]; omega) st.basis hst
  have hsw : env460.toWidths.stageW 130 = 198 := (env460StageWK_eq 130).trans checkCheckpoints.2.1
  have hfree (g : Nat) (hg : g < 24) :
      st.basis (base (1028 + 5 * g + 2)) = false ∧ st.basis (base (1028 + 5 * g + 4)) = false :=
    hcl.2.2.2.2 g (by omega)
  exact checkpoint_pull_eq x 130 (by omega) (by omega) st hst sig2A sig2B sig2AK sig2BK
    (fun _ => rfl) (fun _ => rfl) (fun k hne => by
      dsimp only [sig2AK, sig2BK] at hne ⊢
      by_cases ha : 306 ≤ k ∧ k < 306 + 2 * 11
      · rw [hSwapK_lo ha.1 ha.2, hSwapK_lo ha.1 (by omega)] at hne; exact absurd rfl hne
      by_cases hb : 306 ≤ k ∧ k < 306 + 2 * 24
      · rw [hSwapK_fix ha (by omega), hSwapK_lo hb.1 hb.2]
        by_cases hp : (k - 306) % 2 = 0
        · rw [if_pos hp]; exact ⟨by omega, by omega, by omega, hcl.1 k (by omega) (by omega), (hfree ((k - 306) / 2) (by omega)).1⟩
        · rw [if_neg hp]; exact ⟨by omega, by omega, by omega, hcl.1 k (by omega) (by omega), (hfree ((k - 306) / 2) (by omega)).2⟩
      by_cases hc : 1028 ≤ k ∧ k < 1028 + 5 * 11 ∧ ((k - 1028) % 5 = 2 ∨ (k - 1028) % 5 = 4)
      · rcases hc.2.2 with hm | hm
        · rw [hSwapK_hi2 (by omega) hc.1 hc.2.1 hm, hSwapK_hi2 (by omega) hc.1 (by omega) hm] at hne; exact absurd rfl hne
        · rw [hSwapK_hi4 (by omega) hc.1 hc.2.1 hm, hSwapK_hi4 (by omega) hc.1 (by omega) hm] at hne; exact absurd rfl hne
      by_cases hd : 1028 ≤ k ∧ k < 1028 + 5 * 24 ∧ ((k - 1028) % 5 = 2 ∨ (k - 1028) % 5 = 4)
      · rcases hd.2.2 with hm | hm
        · rw [hSwapK_fix ha hc, hSwapK_hi2 (by omega) hd.1 hd.2.1 hm]
          have hk : k = 1028 + 5 * ((k - 1028) / 5) + 2 := by omega
          exact ⟨by omega, by omega, by omega, hk ▸ (hfree ((k - 1028) / 5) (by omega)).1, hcl.1 _ (by omega) (by omega)⟩
        · rw [hSwapK_fix ha hc, hSwapK_hi4 (by omega) hd.1 hd.2.1 hm]
          have hk : k = 1028 + 5 * ((k - 1028) / 5) + 4 := by omega
          exact ⟨by omega, by omega, by omega, hk ▸ (hfree ((k - 1028) / 5) (by omega)).2, hcl.1 _ (by omega) (by omega)⟩
      · rw [hSwapK_fix ha hc, hSwapK_fix hb hd] at hne; exact absurd rfl hne)

private theorem checkpoint_200 (x : Nat) (st : State)
    (hst : CompressedEnvStage5 env460.toWidths base x 200 st.basis) :
    ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 199) st) =
      ECDSAAdd.pullState sig2B (ECDSAAdd.pullState (OB5.sig 199) st) := by
  have hcl := envStage5_clean env460.toWidths x 200 (by omega) (by rw [env460_toWidths_S]; omega) st.basis hst
  have hsw : env460.toWidths.stageW 200 = 152 := (env460StageWK_eq 200).trans checkCheckpoints.2.2
  exact checkpoint_pull_eq x 200 (by omega) (by omega) st hst sig2B sig2C sig2BK sig2CK
    (fun _ => rfl) (fun _ => rfl) (fun k hne => by
      dsimp only [sig2BK, sig2CK] at hne ⊢
      by_cases h1 : 354 ≤ k ∧ k ≤ 457
      · have hf : hSwapK 24 k = k := hSwapK_fix (by omega) (by omega)
        have hb : bSwapK k = 1381 - k := by unfold bSwapK; rw [if_pos (Or.inl h1)]
        rw [hf, hb]
        exact ⟨by omega, by omega, by omega, hcl.1 k (by omega) (by omega), hcl.2.1 (1381 - k) (by omega) (by omega)⟩
      by_cases h2 : 924 ≤ k ∧ k ≤ 1027
      · have hf : hSwapK 24 k = k := hSwapK_fix (by omega) (by omega)
        have hb : bSwapK k = 1381 - k := by unfold bSwapK; rw [if_pos (Or.inr h2)]
        rw [hf, hb]
        exact ⟨by omega, by omega, by omega, hcl.2.1 k (by omega) (by omega), hcl.1 (1381 - k) (by omega) (by omega)⟩
      · have hnot : ¬((354 ≤ hSwapK 24 k ∧ hSwapK 24 k ≤ 457) ∨ (924 ≤ hSwapK 24 k ∧ hSwapK 24 k ≤ 1027)) := by
          by_cases ha : 306 ≤ k ∧ k < 306 + 2 * 24
          · rw [hSwapK_lo ha.1 ha.2]; split_ifs <;> omega
          by_cases hc : 1028 ≤ k ∧ k < 1028 + 5 * 24 ∧ ((k - 1028) % 5 = 2 ∨ (k - 1028) % 5 = 4)
          · rcases hc.2.2 with hm | hm
            · rw [hSwapK_hi2 (by omega) hc.1 hc.2.1 hm]; omega
            · rw [hSwapK_hi4 (by omega) hc.1 hc.2.1 hm]; omega
          · rw [hSwapK_fix ha hc]; omega
        have hb : bSwapK (hSwapK 24 k) = hSwapK 24 k := by unfold bSwapK; rw [if_neg hnot]
        rw [hb] at hne; exact absurd rfl hne)

private theorem pullState_phi454Inv (st : State) :
    ECDSAAdd.pullState phi454Inv st = ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) st) := rfl

private theorem envPackLast_env460 :
    envPackLast env460 = ECDSAAdd.renameProgram (OB5.sig 454) (History5.encode base 450) := by
  unfold envPackLast; rw [env460_S.2.2, env460_S.2.1]

private theorem envDecodeLast_env460 :
    envDecodeLast env460 = ECDSAAdd.renameProgram (OB5.sig 454) (History5.decode base 450) := by
  unfold envDecodeLast; rw [env460_S.2.2, env460_S.2.1]

/-- Forward and reverse semantic theorem for `pmForward460` / `pmReverse460` on clean `pool1078` states! -/
theorem pmForward460_correct (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p) (hgood : GoodStack env460 x)
    (s : State) (mF : List Bool)
    (hrx : ECDSAAdd.regValue pmXReg s.basis = x)
    (hcl : ∀ w ∈ pool1078, w ∉ pmXReg → s.basis w = false) :
    let t := ECDSAAdd.run pmForward460 mF s
    ∃ rawCl : State,
      t.phase = s.phase ∧
      (∀ q, q ∉ pool1078 → t.basis q = s.basis q) ∧
      (∀ g < 91, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
        t.basis (groupMap g r) = (ECDSAAdd.run (History5.allEncode base 91) List.nil rawCl).basis (History5.historyMap base (5 * g) r)) ∧
      (∀ w ∈ clean350, t.basis w = false) ∧
      (∀ k < 455,
        rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
        rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2) ∧
      (∀ g < 91, MeasuredCodec5.legalAt (History5.historyMap base (5 * g)) rawCl.basis) ∧
      (∀ (t' : State) (mR : List Bool),
        (∀ w ∈ pool1078, t'.basis w = t.basis w) →
        (ECDSAAdd.run pmReverse460 mR t').phase = t'.phase ∧
        (∀ w ∈ pool1078, (ECDSAAdd.run pmReverse460 mR t').basis w = s.basis w) ∧
        (∀ w, w ∉ pool1078 → (ECDSAAdd.run pmReverse460 mR t').basis w = t'.basis w)) := by
  -- Construct clean global state `s0` agreeing with `s` on `pool1078` and `false` elsewhere!
  let s0 : State := ⟨s.phase, fun q => if q ∈ pool1078 then s.basis q else false⟩
  have hs0_agree : ∀ q ∈ pool1078.toFinset, s.basis q = s0.basis q := fun q hq => by
    have hq' := List.mem_toFinset.mp hq; simp [s0, hq']
  have hs0_hin : SkywalkArithmeticInput base x 0 s0.basis := by
    have hdx : ECDSAAdd.regValue (wireBlock base 770 256) s0.basis = x := by
      rw [← hrx]; apply ECDSAAdd.Arithmetic.regValue_congr
      intro q hq; simp only [s0, if_pos (pmOddLift_pool_sub.2.2.1 q hq)]
    have hdy : ECDSAAdd.regValue (wireBlock base 2056 256) s0.basis = 0 := by
      apply (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr
      intro q hq; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; simp only [List.mem_range'_1] at hk
      have hnp : base k ∉ pool1078 := fun hm => by
        obtain ⟨k', hk', he⟩ := List.mem_map.mp hm
        have hkk : k' = k := MappedCompressed.base_injective he
        rw [hkk] at hk'
        have := (mem_pool1078K_iff k).mp hk'
        simp only [inPool1078K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this; omega
      simp only [s0, if_neg hnp]
    refine ⟨hdx, hdy, fun q _ hnx _ => ?_⟩
    dsimp only [s0]; split_ifs with hp
    · exact hcl q hp hnx
    · rfl
  have hcfg := MappedCompressed.LaneA.laneLogical_config
  have hready := NativeFirstDirect.caller_ready base hcfg.1 x 0 s0.basis hs0_hin
  -- Run `pmForward460` on `s0` step by step through `NativeFirstDirect.forward` + 4 segments + terminal clear/pack!
  have hS := env460_toWidths_S
  have hgw := goodStack_toWidths hgood
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
    ⟨_, _, ECDSAAdd.run_append p q r st⟩
  have hren_app (f : Wire → Wire) (p q : Program) :
      ECDSAAdd.renameProgram f (p ++ q) = ECDSAAdd.renameProgram f p ++ ECDSAAdd.renameProgram f q :=
    List.map_append
  have hpmF : pmForward460 =
      ((((ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base) ++
          envForwardOB5 env460.toWidths 1 67) ++
          ECDSAAdd.renameProgram sig2A (envForwardOB5 env460.toWidths 68 62)) ++
          ECDSAAdd.renameProgram sig2B (envForwardOB5 env460.toWidths 130 70)) ++
          ECDSAAdd.renameProgram sig2C (envForwardOB5 env460.toWidths 200 255)) ++
          (ECDSAAdd.renameProgram sig2C (envClear env460) ++ ECDSAAdd.renameProgram sig2C (envPackLast env460)) := by
    simp only [pmForward460, hren_app, List.append_assoc]
  obtain ⟨mA, mTerm, hmF0⟩ := hsplit
    ((((ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base) ++
        envForwardOB5 env460.toWidths 1 67) ++
        ECDSAAdd.renameProgram sig2A (envForwardOB5 env460.toWidths 68 62)) ++
        ECDSAAdd.renameProgram sig2B (envForwardOB5 env460.toWidths 130 70)) ++
        ECDSAAdd.renameProgram sig2C (envForwardOB5 env460.toWidths 200 255))
    (ECDSAAdd.renameProgram sig2C (envClear env460) ++ ECDSAAdd.renameProgram sig2C (envPackLast env460)) mF s0
  obtain ⟨m012, m3, hmA⟩ := hsplit
    (((ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base) ++
        envForwardOB5 env460.toWidths 1 67) ++
        ECDSAAdd.renameProgram sig2A (envForwardOB5 env460.toWidths 68 62)) ++
        ECDSAAdd.renameProgram sig2B (envForwardOB5 env460.toWidths 130 70))
    (ECDSAAdd.renameProgram sig2C (envForwardOB5 env460.toWidths 200 255)) mA s0
  obtain ⟨m01, m2, hm012⟩ := hsplit
    ((ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base) ++
        envForwardOB5 env460.toWidths 1 67) ++
        ECDSAAdd.renameProgram sig2A (envForwardOB5 env460.toWidths 68 62))
    (ECDSAAdd.renameProgram sig2B (envForwardOB5 env460.toWidths 130 70)) m012 s0
  obtain ⟨mPre0, m1, hm01⟩ := hsplit
    (ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base) ++
        envForwardOB5 env460.toWidths 1 67)
    (ECDSAAdd.renameProgram sig2A (envForwardOB5 env460.toWidths 68 62)) m01 s0
  obtain ⟨mPre, m0, hmPre0⟩ := hsplit
    (ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base))
    (envForwardOB5 env460.toWidths 1 67) mPre0 s0
  -- Introduce opaque state variables `L0..L5` so neither elaborator nor kernel ever unfolds `ECDSAAdd.run`!
  obtain ⟨L0, hL0⟩ : ∃ st, ECDSAAdd.run (NativeFirstDirect.forward base) mPre s0 = st := ⟨_, rfl⟩
  have hL0_first : SkywalkIntegerStage base (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) 1 L0.basis := by
    have hfirst_cmp := NativeFirstDirect.caller_first_stage base hcfg.1 x 0 hx0 hx s0 mPre hs0_hin
    rw [hL0] at hfirst_cmp
    have hv1 : compactSkywalkStageVirtual base 1 L0.basis = L0.basis := by
      funext q
      apply compactSkywalkStage_virtual_outside
      · change q ∉ (wireBlock base 1 258).drop (narrowSkywalkRouteWidth 1)
        have hw1 : narrowSkywalkRouteWidth 1 = 258 := by decide
        rw [hw1, show (wireBlock base 1 258).drop 258 = [] from by
          simpa only [wireBlock_length] using (List.drop_length (l := wireBlock base 1 258))]; simp
      · change q ∉ (wireBlock base 770 258).drop (narrowSkywalkRouteWidth 1)
        have hw1 : narrowSkywalkRouteWidth 1 = 258 := by decide
        rw [hw1, show (wireBlock base 770 258).drop 258 = [] from by
          simpa only [wireBlock_length] using (List.drop_length (l := wireBlock base 770 258))]; simp
    have h1 := hfirst_cmp.1
    rwa [hv1] at h1
  have hL0_ph : L0.phase = s0.phase := by
    have hstage0 := ECDSAAdd.Arithmetic.DirectSkywalk.arith_seed_stage0 base hcfg.1 x 0 hx s0 List.nil hs0_hin
    have hseedEq := ECDSAAdd.Arithmetic.directSkywalkLiteralSeed_seed_eq base hcfg.1 x 0 hx s0 List.nil hs0_hin
    rw [← hseedEq] at hstage0
    have hcmp0 := (compactSkywalkStage_zero_iff base (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) _).mpr hstage0
    have hstep0 := compactSkywalkStageStep base MappedCompressed.base_pool_nodup x ECDSAAdd.p 0
      (by norm_num [ECDSAAdd.p]) hx0 (by norm_num [ECDSAAdd.p]) (by norm_num [ECDSAAdd.p]) hx
      (arith_coprime x hx0 hx) (by omega)
      (ECDSAAdd.run (literalSkywalkSeed (literalSkywalkPoolSeed base) ECDSAAdd.p) List.nil s0) List.nil hcmp0
    have hseedPh := (literalSkywalkSeed_spec (literalSkywalkPoolSeed base) 258 ECDSAAdd.p x
      (literalSkywalkPoolSeed_widths base) (literalSkywalkPoolSeed_valid base MappedCompressed.base_pool_nodup)
      (by decide) (by norm_num [ECDSAAdd.p]) (hx.trans (by norm_num [ECDSAAdd.p])) s0 List.nil hready.1).1
    have href := NativeFirstDirect.forward_reference_eq base MappedCompressed.base_pool_nodup x hx s0 mPre List.nil hready.1 hready.2
    have href_app : ECDSAAdd.run (NativeFirstDirect.reference base) List.nil s0 =
        ECDSAAdd.run (compactSkywalkTick base 0) List.nil (ECDSAAdd.run (literalSkywalkSeed (literalSkywalkPoolSeed base) ECDSAAdd.p) List.nil s0) := by
      rw [NativeFirstDirect.reference, ECDSAAdd.run_append]; simp only [List.take_nil, List.drop_nil]
    rw [← hL0, href, href_app, hstep0.1, hseedPh]
  have hpull_swap_eq (st : State) (h6 : st.basis (base 1796) = false) (h7 : st.basis (base 1797) = false) :
      ECDSAAdd.pullState swap1796 st = st := by
    apply ECDSAAdd.State.extensionality; · rfl
    funext q
    show st.basis (swap1796 q) = st.basis q
    unfold swap1796 liftK
    by_cases h16 : 16 ≤ q
    · rw [if_pos h16]
      have hq : base (q - 16) = q := by show (q - 16) + 16 = q; dsimp only [Wire, ECDSAAdd.Wire] at *; omega
      unfold swap1796K
      split_ifs with ha hb
      · rw [← hq, ha]; exact h7.trans h6.symm
      · rw [← hq, hb]; exact h6.trans h7.symm
      · rw [show (q - 16) + 16 = q by dsimp only [Wire, ECDSAAdd.Wire] at *; omega]
    · rw [if_neg h16]
  have hs0_swap : ECDSAAdd.pullState swap1796 s0 = s0 := by
    apply hpull_swap_eq
    · have h1796 : base 1796 ∈ pool1078 := base_mem_pool1078 (by decide)
      have hnx : base 1796 ∉ pmXReg := fun hm => by
        obtain ⟨k, hk, he⟩ := List.mem_map.mp hm; simp only [List.mem_range'_1] at hk
        have := MappedCompressed.base_injective he; omega
      simp only [s0, if_pos h1796]; exact hcl _ h1796 hnx
    · have hnp : base 1797 ∉ pool1078 := fun hm => by
        obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
        have := MappedCompressed.base_injective he; subst this
        have := (mem_pool1078K_iff 1797).mp hk; simp [inPool1078K] at this
      simp only [s0, if_neg hnp]
  have hL0_swap : ECDSAAdd.pullState swap1796 L0 = L0 := by
    apply hpull_swap_eq
    · exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hL0_first.2.2.2.2.2.1 (base 1796)
        (List.mem_map.mpr ⟨1796, by simp only [List.mem_range'_1]; omega, rfl⟩)
    · exact hL0_first.2.2.2.2.2.2
  have hpPre : ECDSAAdd.run (ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base)) mPre s0 = L0 := by
    conv_lhs => rw [← hs0_swap]
    rw [run_rename_invol swap1796 swap1796_invol, hL0]; exact hL0_swap
  have hL0_stage : CompressedEnvStage5 env460.toWidths base x 1 L0.basis :=
    ⟨L0, envStage_of_first env460.toWidths base _ L0.basis hL0_first,
      by simp [History5.encodePrefix, History5.packAfter, History5.packDue, ECDSAAdd.run]⟩
  obtain ⟨L1, hL1⟩ : ∃ st, ECDSAAdd.run (envForwardLogical env460.toWidths base 1 67) m0 L0 = st := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ st, ECDSAAdd.run (envForwardLogical env460.toWidths base 68 62) m1 L1 = st := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ st, ECDSAAdd.run (envForwardLogical env460.toWidths base 130 70) m2 L2 = st := ⟨_, rfl⟩
  obtain ⟨L4, hL4⟩ : ∃ st, ECDSAAdd.run (envForwardLogical env460.toWidths base 200 255) m3 L3 = st := ⟨_, rfl⟩
  have hst1 := envForwardLogical_stage env460.toWidths x hx0 hx hgw 67 1 (by omega) (by rw [hS]; omega) L0 m0 hL0_stage
  rw [hL1] at hst1
  have hst2 := envForwardLogical_stage env460.toWidths x hx0 hx hgw 62 68 (by omega) (by rw [hS]; omega) L1 m1 hst1.2
  rw [hL2] at hst2
  have hst3 := envForwardLogical_stage env460.toWidths x hx0 hx hgw 70 130 (by omega) (by rw [hS]; omega) L2 m2 hst2.2
  rw [hL3] at hst3
  have hst4 := envForwardLogical_stage env460.toWidths x hx0 hx hgw 255 200 (by omega) (by rw [hS]) L3 m3 hst3.2
  rw [hL4] at hst4
  have hpull0 : ECDSAAdd.pullState (OB5.sig 0) L0 = L0 := by
    apply ECDSAAdd.State.extensionality; · rfl
    · funext q; show L0.basis (OB5.sig 0 q) = L0.basis q; rw [OB5.sig_zero]
  have hp0 : ECDSAAdd.run (envForwardOB5 env460.toWidths 1 67) m0 L0 = ECDSAAdd.pullState (OB5.sig 67) L1 := by
    have h := envForwardOB5_gen env460.toWidths x hx0 hx hgw 67 1 (by omega) (by rw [hS]; omega) L0 m0 hL0_stage
    rw [show 1 - 1 = 0 from rfl, hpull0, show 1 + 67 - 1 = 67 from rfl, hL1] at h; exact h
  have hp1 : ECDSAAdd.run (ECDSAAdd.renameProgram sig2A (envForwardOB5 env460.toWidths 68 62)) m1 (ECDSAAdd.pullState (OB5.sig 67) L1) =
      ECDSAAdd.pullState sig2A (ECDSAAdd.pullState (OB5.sig 129) L2) := by
    rw [← checkpoint_68 x L1 hst1.2, run_rename_invol sig2A sig2A_invol]
    have h := envForwardOB5_gen env460.toWidths x hx0 hx hgw 62 68 (by omega) (by rw [hS]; omega) L1 m1 hst1.2
    rw [show 68 - 1 = 67 from rfl, show 68 + 62 - 1 = 129 from rfl, hL2] at h; rw [h]
  have hp2 : ECDSAAdd.run (ECDSAAdd.renameProgram sig2B (envForwardOB5 env460.toWidths 130 70)) m2 (ECDSAAdd.pullState sig2A (ECDSAAdd.pullState (OB5.sig 129) L2)) =
      ECDSAAdd.pullState sig2B (ECDSAAdd.pullState (OB5.sig 199) L3) := by
    rw [← checkpoint_130 x L2 hst2.2, run_rename_invol sig2B sig2B_invol]
    have h := envForwardOB5_gen env460.toWidths x hx0 hx hgw 70 130 (by omega) (by rw [hS]; omega) L2 m2 hst2.2
    rw [show 130 - 1 = 129 from rfl, show 130 + 70 - 1 = 199 from rfl, hL3] at h; rw [h]
  have hp3 : ECDSAAdd.run (ECDSAAdd.renameProgram sig2C (envForwardOB5 env460.toWidths 200 255)) m3 (ECDSAAdd.pullState sig2B (ECDSAAdd.pullState (OB5.sig 199) L3)) =
      ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) L4) := by
    rw [← checkpoint_200 x L3 hst3.2, run_rename_invol sig2C sig2C_invol]
    have h := envForwardOB5_gen env460.toWidths x hx0 hx hgw 255 200 (by omega) (by rw [hS]) L3 m3 hst3.2
    rw [show 200 - 1 = 199 from rfl, show 200 + 255 - 1 = 454 from rfl, hL4] at h; rw [h]
  have hrun_A :
      ECDSAAdd.run
        ((((ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base) ++
          envForwardOB5 env460.toWidths 1 67) ++
          ECDSAAdd.renameProgram sig2A (envForwardOB5 env460.toWidths 68 62)) ++
          ECDSAAdd.renameProgram sig2B (envForwardOB5 env460.toWidths 130 70)) ++
          ECDSAAdd.renameProgram sig2C (envForwardOB5 env460.toWidths 200 255)) mA s0 =
        ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) L4) := by
    rw [hmA, hm012, hm01, hmPre0, hpPre, hp0, hp1, hp2, hp3]
  obtain ⟨mCl, mPk, hmTerm⟩ := hsplit
    (ECDSAAdd.renameProgram sig2C (envClear env460))
    (ECDSAAdd.renameProgram sig2C (envPackLast env460)) mTerm
    (ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) L4))
  obtain ⟨Lcl, hLcl⟩ : ∃ st, ECDSAAdd.run (envClear env460) mCl L4 = st := ⟨_, rfl⟩
  obtain ⟨L5, hL5⟩ : ∃ st, ECDSAAdd.run (History5.encode base 450) mPk Lcl = st := ⟨_, rfl⟩
  have hpCl : ECDSAAdd.run (ECDSAAdd.renameProgram sig2C (envClear env460)) mCl (ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) L4)) =
      ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) Lcl) := by
    rw [run_rename_invol sig2C sig2C_invol]
    have hcl_ren : envClear env460 = ECDSAAdd.renameProgram (OB5.sig 454) (envClear env460) :=
      (envClear_rename env460).symm
    conv_lhs => rw [hcl_ren]
    rw [OB5.run_rename 454 (by omega), hLcl]
  have hpPk : ECDSAAdd.run (ECDSAAdd.renameProgram sig2C (envPackLast env460)) mPk (ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) Lcl)) =
      ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) L5) := by
    rw [run_rename_invol sig2C sig2C_invol, envPackLast_env460, OB5.run_rename 454 (by omega), hL5]
  have hrun_s0 : ECDSAAdd.run pmForward460 mF s0 = ECDSAAdd.pullState phi454Inv L5 := by
    rw [hpmF, hmF0, hrun_A, hmTerm, hpCl, hpPk, pullState_phi454Inv]
  -- Now apply `env460_clear_pack_logical` to `L4` -> `L5`!
  obtain ⟨rawCl, hL5_ph, hL5_bits, hraw_g, hraw_z, hraw_leg, hL5_rev⟩ :=
    env460_clear_pack_logical x hx0 hx hgood L4 mCl mPk hst4.2
  rw [hLcl, hL5] at hL5_ph hL5_bits hL5_rev
  -- Relate `run pmForward460 mF s` to `run pmForward460 mF s0 = pullState phi454Inv L5`!
  have hagF := run_agrees_on_pool pmForward460 pool1078.toFinset pmForwardReverse460_wires.1 mF s s0 hs0_agree
  have hs0_ph : s0.phase = s.phase := rfl
  have hph_t : (ECDSAAdd.run pmForward460 mF s).phase = s.phase := by
    rw [hagF.1, hs0_ph, Bool.xor_self, Bool.xor_false, hrun_s0]
    exact hL5_ph.trans (hst4.1.trans (hst3.1.trans (hst2.1.trans (hst1.1.trans hL0_ph))))
  refine ⟨rawCl, hph_t, fun q hq => hagF.2.2 q (fun hm => hq (List.mem_toFinset.mp hm)), ?_, ?_, hraw_g, hraw_leg, ?_⟩
  · -- Live bits at `groupMap g r` (`r ≠ 5, 9`)
    intro g hg r h5 h9
    have hmem : groupMap g r ∈ pool1078.toFinset := List.mem_toFinset.mpr ((groupMap_props g hg).1 r)
    rw [hagF.2.1 _ hmem, hrun_s0]
    show L5.basis (phi454Inv (groupMap g r)) = _
    have hgm : groupMap g r = phi454 (History5.historyMap base (5 * g) r) := by
      unfold groupMap; rw [if_neg h5, if_neg h9]
    rw [hgm, phi454_left_inv, hL5_bits]
  · -- Clean350 wires are all `false`
    intro w hw
    have hmem : w ∈ pool1078.toFinset := List.mem_toFinset.mpr (clean350_sub_pool1078 w hw)
    rw [hagF.2.1 _ hmem, hrun_s0]
    show L5.basis (phi454Inv w) = false
    rw [hL5_bits]
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    rw [phi454Inv_base]
    have hchk := clean350K_inv_prop k hk
    have hall91 := allEncode91_clean_slots rawCl hraw_leg
    rcases hchk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hmod⟩
    · have hnot : base (phi454InvK k) ∉ ECDSAAdd.wires (History5.allEncode base 91) := by
        intro hm
        obtain ⟨j, hj, hmj⟩ := History5.allEncode_member base 91 _ hm
        obtain ⟨r, he⟩ := History5.history_gate_mem base (5 * j) (History5.encode base (5 * j)) (Or.inl rfl) _ hmj
        have := MappedCompressed.base_injective he
        have hr := r.isLt; unfold History5.historyId at this; split_ifs at this <;> omega
      rw [hall91.2 _ hnot]; exact hraw_z _ (Or.inl ⟨h1, h2⟩)
    · have hnot : base (phi454InvK k) ∉ ECDSAAdd.wires (History5.allEncode base 91) := by
        intro hm
        obtain ⟨j, hj, hmj⟩ := History5.allEncode_member base 91 _ hm
        obtain ⟨r, he⟩ := History5.history_gate_mem base (5 * j) (History5.encode base (5 * j)) (Or.inl rfl) _ hmj
        have := MappedCompressed.base_injective he
        have hr := r.isLt; unfold History5.historyId at this; split_ifs at this <;> omega
      rw [hall91.2 _ hnot]; exact hraw_z _ (Or.inr ⟨h1, h2⟩)
    · set g := (phi454InvK k - 1028) / 5
      have hg91 : g < 91 := by omega
      rcases hmod with hm2 | hm4
      · have heq : base (phi454InvK k) = History5.historyMap base (5 * g) 5 := by
          apply congrArg base
          change phi454InvK k = History5.historyId (5 * g) 5
          unfold History5.historyId; split_ifs <;> omega
        rw [heq]; exact (hall91.1 g hg91).1
      · have heq : base (phi454InvK k) = History5.historyMap base (5 * g) 9 := by
          apply congrArg base
          change phi454InvK k = History5.historyId (5 * g) 9
          unfold History5.historyId; split_ifs <;> omega
        rw [heq]; exact (hall91.1 g hg91).2
  · -- Reverse roundtrip on any `t'` agreeing with `t` on `pool1078`!
    intro t' mR ht'
    have hagR := run_agrees_on_pool pmReverse460 pool1078.toFinset pmForwardReverse460_wires.2 mR t'
      (ECDSAAdd.pullState phi454Inv L5) (fun q hq => by
        rw [ht' q (List.mem_toFinset.mp hq), hagF.2.1 q hq, hrun_s0])
    -- Prove `ECDSAAdd.run pmReverse460 mR (pullState phi454Inv L5) = s0` step by step on opaque states!
    have hpmR : pmReverse460 =
        ((ECDSAAdd.renameProgram sig2C (envDecodeLast env460) ++ ECDSAAdd.renameProgram sig2C (envClear env460)) ++
          ECDSAAdd.renameProgram sig2C (envReverseOB5 env460.toWidths 200 255)) ++
        (((ECDSAAdd.renameProgram sig2B (envReverseOB5 env460.toWidths 130 70) ++
          ECDSAAdd.renameProgram sig2A (envReverseOB5 env460.toWidths 68 62)) ++
          envReverseOB5 env460.toWidths 1 67) ++
          ECDSAAdd.renameProgram swap1796 (NativeFirstKnown.inverse base)) := by
      simp only [pmReverse460, hren_app, List.append_assoc]
    have hrev_s0 : ECDSAAdd.run pmReverse460 mR (ECDSAAdd.pullState phi454Inv L5) = s0 := by
      rw [hpmR, pullState_phi454Inv]
      set st5 := ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) L5)
      set st4 := ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) L4)
      set st3 := ECDSAAdd.pullState sig2B (ECDSAAdd.pullState (OB5.sig 199) L3)
      set st2 := ECDSAAdd.pullState sig2A (ECDSAAdd.pullState (OB5.sig 129) L2)
      set st1 := ECDSAAdd.pullState (OB5.sig 67) L1
      obtain ⟨mR1, mR2, h1⟩ := hsplit
        ((ECDSAAdd.renameProgram sig2C (envDecodeLast env460) ++ ECDSAAdd.renameProgram sig2C (envClear env460)) ++
          ECDSAAdd.renameProgram sig2C (envReverseOB5 env460.toWidths 200 255))
        (((ECDSAAdd.renameProgram sig2B (envReverseOB5 env460.toWidths 130 70) ++
          ECDSAAdd.renameProgram sig2A (envReverseOB5 env460.toWidths 68 62)) ++
          envReverseOB5 env460.toWidths 1 67) ++
          ECDSAAdd.renameProgram swap1796 (NativeFirstKnown.inverse base)) mR st5
      rw [h1]
      obtain ⟨mRdcl, mR3, h2⟩ := hsplit
        (ECDSAAdd.renameProgram sig2C (envDecodeLast env460) ++ ECDSAAdd.renameProgram sig2C (envClear env460))
        (ECDSAAdd.renameProgram sig2C (envReverseOB5 env460.toWidths 200 255)) mR1 st5
      rw [h2]
      obtain ⟨mRdec, mRcl, h3⟩ := hsplit
        (ECDSAAdd.renameProgram sig2C (envDecodeLast env460))
        (ECDSAAdd.renameProgram sig2C (envClear env460)) mRdcl st5
      rw [h3]
      have hstep_dec : ECDSAAdd.run (ECDSAAdd.renameProgram sig2C (envDecodeLast env460)) mRdec st5 =
          ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) (ECDSAAdd.run (History5.decode base 450) mRdec L5)) := by
        dsimp only [st5]
        rw [run_rename_invol sig2C sig2C_invol, envDecodeLast_env460, OB5.run_rename 454 (by omega)]
      have hstep_cl : ECDSAAdd.run (ECDSAAdd.renameProgram sig2C (envClear env460)) mRcl
          (ECDSAAdd.pullState sig2C (ECDSAAdd.pullState (OB5.sig 454) (ECDSAAdd.run (History5.decode base 450) mRdec L5))) = st4 := by
        dsimp only [st4]
        rw [run_rename_invol sig2C sig2C_invol]
        have hcl_ren : envClear env460 = ECDSAAdd.renameProgram (OB5.sig 454) (envClear env460) :=
          (envClear_rename env460).symm
        conv_lhs => rw [hcl_ren]
        rw [OB5.run_rename 454 (by omega), hL5_rev mRdec mRcl]
      have hstep_r3 : ECDSAAdd.run (ECDSAAdd.renameProgram sig2C (envReverseOB5 env460.toWidths 200 255)) mR3 st4 = st3 := by
        dsimp only [st4, st3]
        rw [run_rename_invol sig2C sig2C_invol]
        have hr := envReverseOB5_gen env460.toWidths x hx0 hx hgw 255 200 (by omega) (by rw [hS]) L3 L4 m3 mR3 hst3.2
          (fun q _ => by rw [hL4])
        rw [show 200 + 255 - 1 = 454 from rfl, show 200 - 1 = 199 from rfl] at hr
        rw [hr, ← hL4, envReverse_roundtrip_logical env460.toWidths x hx0 hx hgw 255 200 (by omega) (by rw [hS]) L3 m3 mR3 hst3.2]
        exact checkpoint_200 x L3 hst3.2
      rw [hstep_dec, hstep_cl, hstep_r3]
      obtain ⟨mR210, mRpre, h4⟩ := hsplit
        ((ECDSAAdd.renameProgram sig2B (envReverseOB5 env460.toWidths 130 70) ++
          ECDSAAdd.renameProgram sig2A (envReverseOB5 env460.toWidths 68 62)) ++
          envReverseOB5 env460.toWidths 1 67)
        (ECDSAAdd.renameProgram swap1796 (NativeFirstKnown.inverse base)) mR2 st3
      rw [h4]
      obtain ⟨mR21, mR0, h5⟩ := hsplit
        (ECDSAAdd.renameProgram sig2B (envReverseOB5 env460.toWidths 130 70) ++
          ECDSAAdd.renameProgram sig2A (envReverseOB5 env460.toWidths 68 62))
        (envReverseOB5 env460.toWidths 1 67) mR210 st3
      rw [h5]
      obtain ⟨mR2', mR1', h6⟩ := hsplit
        (ECDSAAdd.renameProgram sig2B (envReverseOB5 env460.toWidths 130 70))
        (ECDSAAdd.renameProgram sig2A (envReverseOB5 env460.toWidths 68 62)) mR21 st3
      rw [h6]
      have hstep_r2 : ECDSAAdd.run (ECDSAAdd.renameProgram sig2B (envReverseOB5 env460.toWidths 130 70)) mR2' st3 = st2 := by
        dsimp only [st3, st2]
        rw [run_rename_invol sig2B sig2B_invol]
        have hr := envReverseOB5_gen env460.toWidths x hx0 hx hgw 70 130 (by omega) (by rw [hS]; omega) L2 L3 m2 mR2' hst2.2
          (fun q _ => by rw [hL3])
        rw [show 130 + 70 - 1 = 199 from rfl, show 130 - 1 = 129 from rfl] at hr
        rw [hr, ← hL3, envReverse_roundtrip_logical env460.toWidths x hx0 hx hgw 70 130 (by omega) (by rw [hS]; omega) L2 m2 mR2' hst2.2]
        exact checkpoint_130 x L2 hst2.2
      have hstep_r1 : ECDSAAdd.run (ECDSAAdd.renameProgram sig2A (envReverseOB5 env460.toWidths 68 62)) mR1' st2 = st1 := by
        dsimp only [st2, st1]
        rw [run_rename_invol sig2A sig2A_invol]
        have hr := envReverseOB5_gen env460.toWidths x hx0 hx hgw 62 68 (by omega) (by rw [hS]; omega) L1 L2 m1 mR1' hst1.2
          (fun q _ => by rw [hL2])
        rw [show 68 + 62 - 1 = 129 from rfl, show 68 - 1 = 67 from rfl] at hr
        rw [hr, ← hL2, envReverse_roundtrip_logical env460.toWidths x hx0 hx hgw 62 68 (by omega) (by rw [hS]; omega) L1 m1 mR1' hst1.2]
        exact checkpoint_68 x L1 hst1.2
      have hstep_r0 : ECDSAAdd.run (envReverseOB5 env460.toWidths 1 67) mR0 st1 = L0 := by
        dsimp only [st1]
        have hr := envReverseOB5_gen env460.toWidths x hx0 hx hgw 67 1 (by omega) (by rw [hS]; omega) L0 L1 m0 mR0 hL0_stage
          (fun q _ => by rw [hL1])
        rw [show 1 + 67 - 1 = 67 from rfl, show 1 - 1 = 0 from rfl] at hr
        rw [hr, ← hL1, envReverse_roundtrip_logical env460.toWidths x hx0 hx hgw 67 1 (by omega) (by rw [hS]; omega) L0 m0 mR0 hL0_stage,
            hpull0]
      have hstep_rpre : ECDSAAdd.run (ECDSAAdd.renameProgram swap1796 (NativeFirstKnown.inverse base)) mRpre L0 = s0 := by
        conv_lhs => rw [← hL0_swap]
        rw [run_rename_invol swap1796 swap1796_invol, ← hL0]
        rw [NativeFirstKnown.inverse_roundtrip base MappedCompressed.base_pool_nodup x s0 mPre mRpre hready.1]
        exact hs0_swap
      rw [hstep_r2, hstep_r1, hstep_r0, hstep_rpre]
    have hL5_ph_s0 : (ECDSAAdd.pullState phi454Inv L5).phase = s0.phase :=
      hL5_ph.trans (hst4.1.trans (hst3.1.trans (hst2.1.trans (hst1.1.trans hL0_ph))))
    refine ⟨?_, fun w hw => ?_, fun w hw => hagR.2.2 w (fun hm => hw (List.mem_toFinset.mp hm))⟩
    · rw [hagR.1, hrev_s0, hL5_ph_s0]
      cases s0.phase <;> cases t'.phase <;> rfl
    · rw [hagR.2.1 w (List.mem_toFinset.mpr hw), hrev_s0]; simp [s0, hw]

/-! ## Section 3. 91-Group `pmReplayDiv460` & `pmReplayMul460` -/

def pmDivTick (ck fk fw : Nat) (yReg : List Wire) (t : Nat) (gW sW : Wire) : Program :=
  if t = 0 then []
  else if t = 1 then pmStep1Div gW sW yReg pmRReg pmCarry pmSc0 pmSc1
  else [Instr.X gW] ++ pmAddHalve ck fk fw gW yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 ++
       [Instr.X gW] ++ swapRegisters sW pmRReg yReg

def pmMulTick (ck fk fw : Nat) (yReg : List Wire) (t : Nat) (gW sW : Wire) : Program :=
  if t = 0 then []
  else if t = 1 then pmStep1Mul gW sW yReg pmRReg pmCarry pmSc0 pmSc1
  else swapRegisters sW pmRReg yReg ++
       pmDoubleAdd ck fk fw gW yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5

def pmDivGroup (ck fk fw : Nat) (yReg : List Wire) (g : Nat) : Program :=
  MeasuredCodec5.decodeAt (groupMap g) ++
  pmDivTick ck fk fw yReg (5 * g + 0) (groupMap g 0) (groupMap g 1) ++
  pmDivTick ck fk fw yReg (5 * g + 1) (groupMap g 2) (groupMap g 3) ++
  pmDivTick ck fk fw yReg (5 * g + 2) (groupMap g 4) (groupMap g 5) ++
  pmDivTick ck fk fw yReg (5 * g + 3) (groupMap g 6) (groupMap g 7) ++
  pmDivTick ck fk fw yReg (5 * g + 4) (groupMap g 8) (groupMap g 9) ++
  MeasuredCodec5.encodeAt (groupMap g)

def pmMulGroup (ck fk fw : Nat) (yReg : List Wire) (g : Nat) : Program :=
  MeasuredCodec5.decodeAt (groupMap g) ++
  pmMulTick ck fk fw yReg (5 * g + 4) (groupMap g 8) (groupMap g 9) ++
  pmMulTick ck fk fw yReg (5 * g + 3) (groupMap g 6) (groupMap g 7) ++
  pmMulTick ck fk fw yReg (5 * g + 2) (groupMap g 4) (groupMap g 5) ++
  pmMulTick ck fk fw yReg (5 * g + 1) (groupMap g 2) (groupMap g 3) ++
  pmMulTick ck fk fw yReg (5 * g + 0) (groupMap g 0) (groupMap g 1) ++
  MeasuredCodec5.encodeAt (groupMap g)

def pmReplayDiv460 (ck fk fw : Nat) (yReg : List Wire) : Program :=
  (List.range 91).flatMap (pmDivGroup ck fk fw yReg) ++ copyRegister none yReg pmRReg

def pmReplayMul460 (ck fk fw : Nat) (yReg : List Wire) : Program :=
  copyRegister none yReg pmRReg ++ (List.range 91).reverse.flatMap (pmMulGroup ck fk fw yReg)

attribute [local irreducible] pmDivTick pmMulTick pmDivGroup pmMulGroup pmReplayDiv460 pmReplayMul460

private theorem toffoliCount_flatMap {α : Type*} (l : List α) (f : α → Program) :
    ECDSAAdd.toffoliCount (l.flatMap f) = (l.map (fun x => ECDSAAdd.toffoliCount (f x))).sum := by
  induction l with
  | nil => simp [ECDSAAdd.toffoliCount]
  | cons a as ih => simp [ECDSAAdd.toffoliCount_append, ih]

private theorem measurementCount_flatMap {α : Type*} (l : List α) (f : α → Program) :
    ECDSAAdd.measurementCount (l.flatMap f) = (l.map (fun x => ECDSAAdd.measurementCount (f x))).sum := by
  induction l with
  | nil => simp [ECDSAAdd.measurementCount]
  | cons a as ih => simp [ECDSAAdd.measurementCount_append, ih]

private theorem gateSlots_flatMap {α : Type*} (l : List α) (f : α → Program) :
    ECDSAAdd.Challenge.gateSlots (l.flatMap f) = (l.map (fun x => ECDSAAdd.Challenge.gateSlots (f x))).sum := by
  induction l with
  | nil => simp [ECDSAAdd.Challenge.gateSlots]
  | cons a as ih => simp [ECDSAAdd.Challenge.gateSlots_append, ih]

private theorem gatePhysical_flatMap {α : Type*} (l : List α) (f : α → Program)
    (h : ∀ x ∈ l, GatePhysical (f x)) : GatePhysical (l.flatMap f) := by
  induction l with
  | nil => intro i hi; cases hi
  | cons a as ih =>
    rw [List.flatMap_cons, gatePhysical_append]
    exact ⟨h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem wires_flatMap {α : Type*} (l : List α) (f : α → Program) (S : Finset Wire)
    (h : ∀ x ∈ l, ECDSAAdd.wires (f x) ⊆ S) : ECDSAAdd.wires (l.flatMap f) ⊆ S := by
  induction l with
  | nil => intro q hq; simp [ECDSAAdd.wires] at hq
  | cons a as ih =>
    rw [List.flatMap_cons, ECDSAAdd.wires_append]
    exact Finset.union_subset (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem group_nodup_pair (yReg : List Wire) (hy_nd : yReg.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1078) (g : Nat) (hg : g < 91) (r0 r1 : Fin 10) (hne : r0 ≠ r1) :
    (groupMap g r0 :: groupMap g r1 :: pmSc0 :: pmSc1 :: pmSc2 :: pmSc3 :: pmSc4 :: pmSc5 :: (yReg ++ pmRReg ++ pmCarry)).Nodup := by
  have hgp := groupMap_props g hg
  have hcnt := List.nodup_iff_count.mp hgp.2.1
  have hcnt_y := List.nodup_iff_count.mp hy_nd
  have hdisj_y (w : Wire) (hw : w ∈ yReg) :
      w ∉ List.ofFn (groupMap g) ++ pmRReg ++ pmCarry ++ [pmSc0, pmSc1, pmSc2, pmSc3, pmSc4, pmSc5] := by
    intro hm
    have hpool : w ∈ pool1078 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ((h | h) | h) | h
      · rw [List.mem_ofFn] at h; obtain ⟨r, rfl⟩ := h; exact hgp.1 r
      · exact clean350_sub_pool1078 _ (pmWork_mem_clean350.1 _ h)
      · exact clean350_sub_pool1078 _ (pmWork_mem_clean350.2.1 _ h)
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact clean350_sub_pool1078 _ pmWork_mem_clean350.2.2.1
        · exact clean350_sub_pool1078 _ pmWork_mem_clean350.2.2.2.1
        · exact clean350_sub_pool1078 _ pmWork_mem_clean350.2.2.2.2.1
        · exact clean350_sub_pool1078 _ pmWork_mem_clean350.2.2.2.2.2.1
        · exact clean350_sub_pool1078 _ pmWork_mem_clean350.2.2.2.2.2.2.1
        · exact clean350_sub_pool1078 _ pmWork_mem_clean350.2.2.2.2.2.2.2.1
    exact hy_disj w hw hpool
  have hne_gs : groupMap g r0 ≠ groupMap g r1 := fun e => hne (hgp.2.2.1 e)
  have hsub_ofFn (w : Wire) :
      (if groupMap g r0 == w then 1 else 0) + (if groupMap g r1 == w then 1 else 0) ≤
      (List.ofFn (groupMap g)).count w := by
    by_cases h1 : groupMap g r0 = w
    · subst h1
      have h2 : ¬(groupMap g r1 = groupMap g r0) := hne_gs.symm
      have hm : groupMap g r0 ∈ List.ofFn (groupMap g) := List.mem_ofFn.mpr ⟨_, rfl⟩
      have hc := List.count_pos_iff.mpr hm
      simp only [beq_self_eq_true, beq_iff_eq, h2, ↓reduceIte]; omega
    · by_cases h2 : groupMap g r1 = w
      · subst h2
        have hm : groupMap g r1 ∈ List.ofFn (groupMap g) := List.mem_ofFn.mpr ⟨_, rfl⟩
        have hc := List.count_pos_iff.mpr hm
        simp only [beq_self_eq_true, beq_iff_eq, h1, ↓reduceIte]; omega
      · simp only [beq_iff_eq, h1, h2, ↓reduceIte]; omega
  apply List.nodup_iff_count.mpr; intro w
  have h1 := hcnt w
  have h2 := hcnt_y w
  have h3 := hsub_ofFn w
  by_cases hwy : w ∈ yReg
  · have hz := List.count_eq_zero.mpr (hdisj_y w hwy)
    simp only [List.count_cons, List.count_append, List.count_nil] at hz h1 ⊢
    omega
  · have hzy : yReg.count w = 0 := List.count_eq_zero.mpr hwy
    simp only [List.count_cons, List.count_append, List.count_nil, hzy] at h1 ⊢
    omega

private theorem group_nodup_sub (yReg : List Wire) (hy_nd : yReg.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1078) (g : Nat) (hg : g < 91) (j : Fin 5) :
    let gW := groupMap g ⟨2 * j.val, by omega⟩
    let sW := groupMap g ⟨2 * j.val + 1, by omega⟩
    (gW :: sW :: pmSc0 :: pmSc1 :: pmSc2 :: pmSc3 :: pmSc4 :: pmSc5 :: (yReg ++ pmRReg ++ pmCarry)).Nodup :=
  group_nodup_pair yReg hy_nd hy_disj g hg ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)

private theorem sum_range_step (n a b : Nat) (hn : 1 ≤ n) :
    ((List.range n).map (fun g => if g = 0 then a else b)).sum = a + (n - 1) * b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : List.range (m + 1) = 0 :: List.range' 1 m := by
    rw [List.range_eq_range', List.range'_succ]
  rw [h1, List.map_cons, List.sum_cons, if_pos rfl]
  have hrest : (List.range' 1 m).map (fun g => if g = 0 then a else b) = List.replicate m b := by
    apply List.ext_getElem; · simp
    · intro i hi _; simp only [List.getElem_map, List.getElem_range', List.getElem_replicate]; rw [if_neg (by omega)]
  rw [hrest, List.sum_replicate, smul_eq_mul, Nat.add_sub_cancel]

private theorem flatMap_tail0_toffoli (n : Nat) (f : Nat → Program) (tail : Program) (a b : Nat)
    (hn : 1 ≤ n) (hf : ∀ g < n, ECDSAAdd.toffoliCount (f g) = if g = 0 then a else b)
    (ht : ECDSAAdd.toffoliCount tail = 0) :
    ECDSAAdd.toffoliCount ((List.range n).flatMap f ++ tail) = a + (n - 1) * b := by
  rw [ECDSAAdd.toffoliCount_append, toffoliCount_flatMap, ht, Nat.add_zero]
  rw [List.map_congr_left (fun g hg => hf g (List.mem_range.mp hg)), sum_range_step n a b hn]

private theorem flatMap_tail0_meas (n : Nat) (f : Nat → Program) (tail : Program) (a b : Nat)
    (hn : 1 ≤ n) (hf : ∀ g < n, ECDSAAdd.measurementCount (f g) = if g = 0 then a else b)
    (ht : ECDSAAdd.measurementCount tail = 0) :
    ECDSAAdd.measurementCount ((List.range n).flatMap f ++ tail) = a + (n - 1) * b := by
  rw [ECDSAAdd.measurementCount_append, measurementCount_flatMap, ht, Nat.add_zero]
  rw [List.map_congr_left (fun g hg => hf g (List.mem_range.mp hg)), sum_range_step n a b hn]

private theorem head0_revFlatMap_toffoli (n : Nat) (head : Program) (f : Nat → Program) (a b : Nat)
    (hn : 1 ≤ n) (hf : ∀ g < n, ECDSAAdd.toffoliCount (f g) = if g = 0 then a else b)
    (hh : ECDSAAdd.toffoliCount head = 0) :
    ECDSAAdd.toffoliCount (head ++ (List.range n).reverse.flatMap f) = a + (n - 1) * b := by
  rw [ECDSAAdd.toffoliCount_append, toffoliCount_flatMap, hh, Nat.zero_add, List.map_reverse, List.sum_reverse]
  rw [List.map_congr_left (fun g hg => hf g (List.mem_range.mp hg)), sum_range_step n a b hn]

private theorem head0_revFlatMap_meas (n : Nat) (head : Program) (f : Nat → Program) (a b : Nat)
    (hn : 1 ≤ n) (hf : ∀ g < n, ECDSAAdd.measurementCount (f g) = if g = 0 then a else b)
    (hh : ECDSAAdd.measurementCount head = 0) :
    ECDSAAdd.measurementCount (head ++ (List.range n).reverse.flatMap f) = a + (n - 1) * b := by
  rw [ECDSAAdd.measurementCount_append, measurementCount_flatMap, hh, Nat.zero_add, List.map_reverse, List.sum_reverse]
  rw [List.map_congr_left (fun g hg => hf g (List.mem_range.mp hg)), sum_range_step n a b hn]

theorem pmReplay460_counts (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1078) :
    ECDSAAdd.toffoliCount (pmReplayDiv460 ck fk fw yReg) =
      1820 + 426 + 453 * (512 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.measurementCount (pmReplayDiv460 ck fk fw yReg) =
      546 + 170 + 453 * (256 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.toffoliCount (pmReplayMul460 ck fk fw yReg) =
      1820 + 426 + 453 * (512 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.measurementCount (pmReplayMul460 ck fk fw yReg) =
      546 + 170 + 453 * (256 + 2 * ck + 3 + (fw - 2) + fk) := by
  set cellT := 256 + 2 * ck + 3 + (fw - 2) + fk
  have htick_d (t : Nat) (gW sW : Wire)
      (hnd : (gW :: sW :: pmSc0 :: pmSc1 :: pmSc2 :: pmSc3 :: pmSc4 :: pmSc5 :: (yReg ++ pmRReg ++ pmCarry)).Nodup) :
      ECDSAAdd.toffoliCount (pmDivTick ck fk fw yReg t gW sW) =
        (if t = 0 then 0 else if t = 1 then 426 else cellT + 256) ∧
      ECDSAAdd.measurementCount (pmDivTick ck fk fw yReg t gW sW) =
        (if t = 0 then 0 else if t = 1 then 170 else cellT) := by
    have hcnt := List.nodup_iff_count.mp hnd
    have hnd_sw : (sW :: (pmRReg ++ yReg)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
    unfold pmDivTick
    split_ifs with h0 h1
    · simp [ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount]
    · exact pmStep1Div_counts gW sW yReg pmRReg pmCarry pmSc0 pmSc1 hy pmRReg_len pmCarry_len hnd_sw
    · have ha := pmAddHalve_counts ck fk fw hck (by omega) hfw_lo (by omega)
        gW yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 hy pmRReg_len pmCarry_len
      have hs := swapRegisters_resources sW pmRReg yReg (by rw [pmRReg_len, hy]) hnd_sw
      simp only [ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append, ha.1, ha.2, hs.1, hs.2.1, pmRReg_len]
      simp only [ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount, List.foldr, cellT]; omega
  have htick_m (t : Nat) (gW sW : Wire)
      (hnd : (gW :: sW :: pmSc0 :: pmSc1 :: pmSc2 :: pmSc3 :: pmSc4 :: pmSc5 :: (yReg ++ pmRReg ++ pmCarry)).Nodup) :
      ECDSAAdd.toffoliCount (pmMulTick ck fk fw yReg t gW sW) =
        (if t = 0 then 0 else if t = 1 then 426 else cellT + 256) ∧
      ECDSAAdd.measurementCount (pmMulTick ck fk fw yReg t gW sW) =
        (if t = 0 then 0 else if t = 1 then 170 else cellT) := by
    have hcnt := List.nodup_iff_count.mp hnd
    have hnd_sw : (sW :: (pmRReg ++ yReg)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
    unfold pmMulTick
    split_ifs with h0 h1
    · simp [ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount]
    · exact pmStep1Mul_counts gW sW yReg pmRReg pmCarry pmSc0 pmSc1 hy pmRReg_len pmCarry_len hnd_sw
    · have ha := pmDoubleAdd_counts ck fk fw hck hfk hfw_lo hfw_hi
        gW yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 hy pmRReg_len pmCarry_len
      have hs := swapRegisters_resources sW pmRReg yReg (by rw [pmRReg_len, hy]) hnd_sw
      simp only [ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append, ha.1, ha.2, hs.1, hs.2.1, pmRReg_len, cellT]; omega
  have hgrp_d (g : Nat) (hg : g < 91) :
      ECDSAAdd.toffoliCount (pmDivGroup ck fk fw yReg g) =
        (if g = 0 then 20 + 426 + 3 * (cellT + 256) else 20 + 5 * (cellT + 256)) ∧
      ECDSAAdd.measurementCount (pmDivGroup ck fk fw yReg g) =
        (if g = 0 then 6 + 170 + 3 * cellT else 6 + 5 * cellT) := by
    have hc := MeasuredCodec5.countsAt (groupMap g)
    have t0 := htick_d (5 * g + 0) (groupMap g 0) (groupMap g 1) (group_nodup_pair yReg hy_nd hy_disj g hg 0 1 (by decide))
    have t1 := htick_d (5 * g + 1) (groupMap g 2) (groupMap g 3) (group_nodup_pair yReg hy_nd hy_disj g hg 2 3 (by decide))
    have t2 := htick_d (5 * g + 2) (groupMap g 4) (groupMap g 5) (group_nodup_pair yReg hy_nd hy_disj g hg 4 5 (by decide))
    have t3 := htick_d (5 * g + 3) (groupMap g 6) (groupMap g 7) (group_nodup_pair yReg hy_nd hy_disj g hg 6 7 (by decide))
    have t4 := htick_d (5 * g + 4) (groupMap g 8) (groupMap g 9) (group_nodup_pair yReg hy_nd hy_disj g hg 8 9 (by decide))
    simp only [pmDivGroup, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
    cases g <;> simp <;> omega
  have hgrp_m (g : Nat) (hg : g < 91) :
      ECDSAAdd.toffoliCount (pmMulGroup ck fk fw yReg g) =
        (if g = 0 then 20 + 426 + 3 * (cellT + 256) else 20 + 5 * (cellT + 256)) ∧
      ECDSAAdd.measurementCount (pmMulGroup ck fk fw yReg g) =
        (if g = 0 then 6 + 170 + 3 * cellT else 6 + 5 * cellT) := by
    have hc := MeasuredCodec5.countsAt (groupMap g)
    have t0 := htick_m (5 * g + 0) (groupMap g 0) (groupMap g 1) (group_nodup_pair yReg hy_nd hy_disj g hg 0 1 (by decide))
    have t1 := htick_m (5 * g + 1) (groupMap g 2) (groupMap g 3) (group_nodup_pair yReg hy_nd hy_disj g hg 2 3 (by decide))
    have t2 := htick_m (5 * g + 2) (groupMap g 4) (groupMap g 5) (group_nodup_pair yReg hy_nd hy_disj g hg 4 5 (by decide))
    have t3 := htick_m (5 * g + 3) (groupMap g 6) (groupMap g 7) (group_nodup_pair yReg hy_nd hy_disj g hg 6 7 (by decide))
    have t4 := htick_m (5 * g + 4) (groupMap g 8) (groupMap g 9) (group_nodup_pair yReg hy_nd hy_disj g hg 8 9 (by decide))
    simp only [pmMulGroup, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
    cases g <;> simp <;> omega
  have hcp := copyRegister_counts none yReg pmRReg (by rw [hy, pmRReg_len])
  have hcpT : ECDSAAdd.toffoliCount (copyRegister none yReg pmRReg) = 0 := by
    simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using hcp.1
  have hcpM : ECDSAAdd.measurementCount (copyRegister none yReg pmRReg) = 0 := hcp.2
  have hdT := flatMap_tail0_toffoli 91 (pmDivGroup ck fk fw yReg) (copyRegister none yReg pmRReg)
    (20 + 426 + 3 * (cellT + 256)) (20 + 5 * (cellT + 256)) (by decide) (fun g hg => (hgrp_d g hg).1) hcpT
  have hdM := flatMap_tail0_meas 91 (pmDivGroup ck fk fw yReg) (copyRegister none yReg pmRReg)
    (6 + 170 + 3 * cellT) (6 + 5 * cellT) (by decide) (fun g hg => (hgrp_d g hg).2) hcpM
  have hmT := head0_revFlatMap_toffoli 91 (copyRegister none yReg pmRReg) (pmMulGroup ck fk fw yReg)
    (20 + 426 + 3 * (cellT + 256)) (20 + 5 * (cellT + 256)) (by decide) (fun g hg => (hgrp_m g hg).1) hcpT
  have hmM := head0_revFlatMap_meas 91 (copyRegister none yReg pmRReg) (pmMulGroup ck fk fw yReg)
    (6 + 170 + 3 * cellT) (6 + 5 * cellT) (by decide) (fun g hg => (hgrp_m g hg).2) hcpM
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pmReplayDiv460; rw [hdT]; dsimp only [cellT]; omega
  · unfold pmReplayDiv460; rw [hdM]; dsimp only [cellT]; omega
  · unfold pmReplayMul460; rw [hmT]; dsimp only [cellT]; omega
  · unfold pmReplayMul460; rw [hmM]; dsimp only [cellT]; omega

theorem pmReplay460_slots (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (hy : yReg.length = 256) :
    ECDSAAdd.Challenge.gateSlots (pmReplayDiv460 ck fk fw yReg) ≤ 6000000 ∧
    ECDSAAdd.Challenge.gateSlots (pmReplayMul460 ck fk fw yReg) ≤ 6000000 := by
  have hsw_any (sW : Wire) : ECDSAAdd.Challenge.gateSlots (swapRegisters sW pmRReg yReg) ≤ 1600 := by
    have h := swapRegisters_gateSlots sW pmRReg yReg; rw [pmRReg_len, hy] at h; omega
  have hcp : ECDSAAdd.Challenge.gateSlots (copyRegister none yReg pmRReg) ≤ 300 := by
    have h := copyRegister_gateSlots none yReg pmRReg; rw [hy, pmRReg_len] at h; omega
  have hd_t (t : Nat) (gW sW : Wire) : ECDSAAdd.Challenge.gateSlots (pmDivTick ck fk fw yReg t gW sW) ≤ 11500 := by
    unfold pmDivTick
    split_ifs
    · simp [ECDSAAdd.Challenge.gateSlots]
    · have := pmStep1Div_slots gW sW yReg pmRReg pmCarry pmSc0 pmSc1 hy pmRReg_len pmCarry_len; omega
    · have ha := pmAddHalve_slots ck fk fw hck (by omega) hfw_lo (by omega) gW yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 hy pmRReg_len pmCarry_len
      have hs := hsw_any sW
      have hx : ECDSAAdd.Challenge.gateSlots [Instr.X gW] = 1 := rfl
      simp only [ECDSAAdd.Challenge.gateSlots_append, hx]; omega
  have hm_t (t : Nat) (gW sW : Wire) : ECDSAAdd.Challenge.gateSlots (pmMulTick ck fk fw yReg t gW sW) ≤ 11500 := by
    unfold pmMulTick
    split_ifs
    · simp [ECDSAAdd.Challenge.gateSlots]
    · have := pmStep1Mul_slots gW sW yReg pmRReg pmCarry pmSc0 pmSc1 hy pmRReg_len pmCarry_len; omega
    · have ha := pmDoubleAdd_slots ck fk fw hck hfk hfw_lo hfw_hi gW yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 hy pmRReg_len pmCarry_len
      have hs := hsw_any sW
      simp only [ECDSAAdd.Challenge.gateSlots_append]; omega
  have hgrp_d (g : Nat) : ECDSAAdd.Challenge.gateSlots (pmDivGroup ck fk fw yReg g) ≤ 58000 := by
    have hc := MeasuredCodec5.slotsAt (groupMap g)
    simp only [pmDivGroup, ECDSAAdd.Challenge.gateSlots_append, hc.1, hc.2]
    have := hd_t (5 * g + 0) (groupMap g 0) (groupMap g 1)
    have := hd_t (5 * g + 1) (groupMap g 2) (groupMap g 3)
    have := hd_t (5 * g + 2) (groupMap g 4) (groupMap g 5)
    have := hd_t (5 * g + 3) (groupMap g 6) (groupMap g 7)
    have := hd_t (5 * g + 4) (groupMap g 8) (groupMap g 9)
    omega
  have hgrp_m (g : Nat) : ECDSAAdd.Challenge.gateSlots (pmMulGroup ck fk fw yReg g) ≤ 58000 := by
    have hc := MeasuredCodec5.slotsAt (groupMap g)
    simp only [pmMulGroup, ECDSAAdd.Challenge.gateSlots_append, hc.1, hc.2]
    have := hm_t (5 * g + 0) (groupMap g 0) (groupMap g 1)
    have := hm_t (5 * g + 1) (groupMap g 2) (groupMap g 3)
    have := hm_t (5 * g + 2) (groupMap g 4) (groupMap g 5)
    have := hm_t (5 * g + 3) (groupMap g 6) (groupMap g 7)
    have := hm_t (5 * g + 4) (groupMap g 8) (groupMap g 9)
    omega
  have hsum_le (l : List Nat) (f : Nat → Nat) (B : Nat) (hf : ∀ x ∈ l, f x ≤ B) :
      (l.map f).sum ≤ l.length * B := by
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hf a List.mem_cons_self
      have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      omega
  simp only [pmReplayDiv460, pmReplayMul460, ECDSAAdd.Challenge.gateSlots_append, gateSlots_flatMap]
  have hd := hsum_le (List.range 91) _ 58000 (fun g _ => hgrp_d g)
  have hm := hsum_le (List.range 91).reverse _ 58000 (fun g _ => hgrp_m g)
  simp only [List.length_range, List.length_reverse] at hd hm
  exact ⟨by omega, by omega⟩

theorem pmReplay460_physical (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1078) :
    GatePhysical (pmReplayDiv460 ck fk fw yReg) ∧ GatePhysical (pmReplayMul460 ck fk fw yReg) := by
  have hnd_cp : (yReg ++ pmRReg).Nodup := by
    have h0 := group_nodup_sub yReg hy_nd hy_disj 0 (by omega) 0
    have hcnt := List.nodup_iff_count.mp h0
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcp_p : GatePhysical (copyRegister none yReg pmRReg) :=
    copyRegister_physical none yReg pmRReg hnd_cp (by simp)
  have htd (g : Nat) (hg : g < 91) (j : Fin 5) :
      GatePhysical (pmDivTick ck fk fw yReg (5 * g + j.val) (groupMap g ⟨2 * j.val, by omega⟩) (groupMap g ⟨2 * j.val + 1, by omega⟩)) ∧
      GatePhysical (pmMulTick ck fk fw yReg (5 * g + j.val) (groupMap g ⟨2 * j.val, by omega⟩) (groupMap g ⟨2 * j.val + 1, by omega⟩)) := by
    have hnd := group_nodup_sub yReg hy_nd hy_disj g hg j
    have hcnt := List.nodup_iff_count.mp hnd
    have hnd_s1 : (groupMap g ⟨2 * j.val, by omega⟩ :: groupMap g ⟨2 * j.val + 1, by omega⟩ :: pmSc0 :: pmSc1 :: (yReg ++ pmRReg ++ pmCarry)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hnd_pm : (groupMap g ⟨2 * j.val, by omega⟩ :: pmSc0 :: pmSc1 :: pmSc2 :: pmSc3 :: pmSc4 :: pmSc5 :: (yReg ++ pmRReg ++ pmCarry)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hnd_sw : (groupMap g ⟨2 * j.val + 1, by omega⟩ :: pmRReg ++ yReg).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hsw_p := swapRegisters_physical (groupMap g ⟨2 * j.val + 1, by omega⟩) pmRReg yReg hnd_sw
    have hx_p : GatePhysical [Instr.X (groupMap g ⟨2 * j.val, by omega⟩)] := fun i hi => by
      simp only [List.mem_singleton] at hi; subst hi; trivial
    constructor
    · unfold pmDivTick; split_ifs
      · intro i hi; cases hi
      · exact pmStep1Div_physical _ _ yReg pmRReg pmCarry pmSc0 pmSc1 hy pmRReg_len pmCarry_len hnd_s1
      · simp only [gatePhysical_append]
        exact ⟨⟨⟨hx_p, pmAddHalve_physical ck fk fw hck (by omega) hfw_lo (by omega) _ yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 hy pmRReg_len pmCarry_len hnd_pm⟩, hx_p⟩, hsw_p⟩
    · unfold pmMulTick; split_ifs
      · intro i hi; cases hi
      · exact pmStep1Mul_physical _ _ yReg pmRReg pmCarry pmSc0 pmSc1 hy pmRReg_len pmCarry_len hnd_s1
      · simp only [gatePhysical_append]
        exact ⟨hsw_p, pmDoubleAdd_physical ck fk fw hck hfk hfw_lo hfw_hi _ yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 hy pmRReg_len pmCarry_len hnd_pm⟩
  constructor
  · rw [pmReplayDiv460, gatePhysical_append]
    refine ⟨gatePhysical_flatMap _ _ (fun g hg => ?_), hcp_p⟩
    have hg' := List.mem_range.mp hg
    have hc := MeasuredCodec5.physicalAt (groupMap g) (groupMap_props g hg').2.2.1
    simp only [pmDivGroup, gatePhysical_append]
    exact ⟨⟨⟨⟨⟨⟨hc.2, (htd g hg' 0).1⟩, (htd g hg' 1).1⟩, (htd g hg' 2).1⟩, (htd g hg' 3).1⟩, (htd g hg' 4).1⟩, hc.1⟩
  · rw [pmReplayMul460, gatePhysical_append]
    refine ⟨hcp_p, gatePhysical_flatMap _ _ (fun g hg => ?_)⟩
    have hg' := List.mem_range.mp (List.mem_reverse.mp hg)
    have hc := MeasuredCodec5.physicalAt (groupMap g) (groupMap_props g hg').2.2.1
    simp only [pmMulGroup, gatePhysical_append]
    exact ⟨⟨⟨⟨⟨⟨hc.2, (htd g hg' 4).2⟩, (htd g hg' 3).2⟩, (htd g hg' 2).2⟩, (htd g hg' 1).2⟩, (htd g hg' 0).2⟩, hc.1⟩

theorem pmReplay460_wires (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (hy : yReg.length = 256) :
    ECDSAAdd.wires (pmReplayDiv460 ck fk fw yReg) ⊆ (pool1078 ++ yReg).toFinset ∧
    ECDSAAdd.wires (pmReplayMul460 ck fk fw yReg) ⊆ (pool1078 ++ yReg).toFinset := by
  have hclean_sub (w : Wire) (hw : w ∈ clean350) : w ∈ (pool1078 ++ yReg).toFinset :=
    List.mem_toFinset.mpr (List.mem_append_left _ (clean350_sub_pool1078 w hw))
  have hwork_sub (w : Wire)
      (hw : w = pmSc0 ∨ w = pmSc1 ∨ w = pmSc2 ∨ w = pmSc3 ∨ w = pmSc4 ∨ w = pmSc5 ∨
        (w ∈ yReg ∨ w ∈ pmRReg) ∨ w ∈ pmCarry) :
      w ∈ (pool1078 ++ yReg).toFinset := by
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | (h | h) | h
    · exact hclean_sub _ pmWork_mem_clean350.2.2.1
    · exact hclean_sub _ pmWork_mem_clean350.2.2.2.1
    · exact hclean_sub _ pmWork_mem_clean350.2.2.2.2.1
    · exact hclean_sub _ pmWork_mem_clean350.2.2.2.2.2.1
    · exact hclean_sub _ pmWork_mem_clean350.2.2.2.2.2.2.1
    · exact hclean_sub _ pmWork_mem_clean350.2.2.2.2.2.2.2.1
    · exact List.mem_toFinset.mpr (List.mem_append_right _ h)
    · exact hclean_sub _ (pmWork_mem_clean350.1 _ h)
    · exact hclean_sub _ (pmWork_mem_clean350.2.1 _ h)
  have hcp_w : ECDSAAdd.wires (copyRegister none yReg pmRReg) ⊆ (pool1078 ++ yReg).toFinset := by
    intro w hw
    rw [copyRegister_wires none yReg pmRReg (by rw [hy, pmRReg_len])] at hw
    split_ifs at hw
    · simp at hw
    · simp only [List.mem_toFinset, List.mem_append, Option.toList_none, List.nil_append] at hw
      rcases hw with h | h
      · exact List.mem_toFinset.mpr (List.mem_append_right _ h)
      · exact hclean_sub _ (pmWork_mem_clean350.1 _ h)
  have htick_w (g : Nat) (hg : g < 91) (j : Fin 5) :
      ECDSAAdd.wires (pmDivTick ck fk fw yReg (5 * g + j.val) (groupMap g ⟨2 * j.val, by omega⟩) (groupMap g ⟨2 * j.val + 1, by omega⟩)) ⊆ (pool1078 ++ yReg).toFinset ∧
      ECDSAAdd.wires (pmMulTick ck fk fw yReg (5 * g + j.val) (groupMap g ⟨2 * j.val, by omega⟩) (groupMap g ⟨2 * j.val + 1, by omega⟩)) ⊆ (pool1078 ++ yReg).toFinset := by
    have hg1 : groupMap g ⟨2 * j.val, by omega⟩ ∈ (pool1078 ++ yReg).toFinset :=
      List.mem_toFinset.mpr (List.mem_append_left _ ((groupMap_props g hg).1 _))
    have hs1 : groupMap g ⟨2 * j.val + 1, by omega⟩ ∈ (pool1078 ++ yReg).toFinset :=
      List.mem_toFinset.mpr (List.mem_append_left _ ((groupMap_props g hg).1 _))
    have hsw_w : ECDSAAdd.wires (swapRegisters (groupMap g ⟨2 * j.val + 1, by omega⟩) pmRReg yReg) ⊆ (pool1078 ++ yReg).toFinset := by
      intro w hw
      have hm := swapRegisters_wires _ pmRReg yReg (by rw [pmRReg_len, hy]) hw
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm
      rcases hm with rfl | h | h
      · exact hs1
      · exact hclean_sub _ (pmWork_mem_clean350.1 _ h)
      · exact List.mem_toFinset.mpr (List.mem_append_right _ h)
    have hx_w : ECDSAAdd.wires [Instr.X (groupMap g ⟨2 * j.val, by omega⟩)] ⊆ (pool1078 ++ yReg).toFinset := by
      intro w hw; simp [ECDSAAdd.wires, Instr.wires] at hw; subst hw; exact hg1
    constructor
    · unfold pmDivTick; split_ifs
      · intro w hw; simp [ECDSAAdd.wires] at hw
      · intro w hw
        have hm := pmStep1Div_wires _ _ yReg pmRReg pmCarry pmSc0 pmSc1 hy pmRReg_len pmCarry_len hw
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | rfl | rfl | rfl | (h | h) | h
        · exact hg1
        · exact hs1
        · exact hclean_sub _ pmWork_mem_clean350.2.2.1
        · exact hclean_sub _ pmWork_mem_clean350.2.2.2.1
        · exact List.mem_toFinset.mpr (List.mem_append_right _ h)
        · exact hclean_sub _ (pmWork_mem_clean350.1 _ h)
        · exact hclean_sub _ (pmWork_mem_clean350.2.1 _ h)
      · have ha := pmAddHalve_wires ck fk fw hck (by omega) hfw_lo (by omega) (groupMap g ⟨2 * j.val, by omega⟩) yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 hy pmRReg_len pmCarry_len
        simp only [ECDSAAdd.wires_append]
        refine Finset.union_subset (Finset.union_subset (Finset.union_subset hx_w ?_) hx_w) hsw_w
        intro w hw; have hm := ha hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | h
        · exact hg1
        · exact hwork_sub w h
    · unfold pmMulTick; split_ifs
      · intro w hw; simp [ECDSAAdd.wires] at hw
      · intro w hw
        have hm := pmStep1Mul_wires _ _ yReg pmRReg pmCarry pmSc0 pmSc1 hy pmRReg_len pmCarry_len hw
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | rfl | rfl | rfl | (h | h) | h
        · exact hg1
        · exact hs1
        · exact hclean_sub _ pmWork_mem_clean350.2.2.1
        · exact hclean_sub _ pmWork_mem_clean350.2.2.2.1
        · exact List.mem_toFinset.mpr (List.mem_append_right _ h)
        · exact hclean_sub _ (pmWork_mem_clean350.1 _ h)
        · exact hclean_sub _ (pmWork_mem_clean350.2.1 _ h)
      · have ha := pmDoubleAdd_wires ck fk fw hck hfk hfw_lo hfw_hi (groupMap g ⟨2 * j.val, by omega⟩) yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 hy pmRReg_len pmCarry_len
        simp only [ECDSAAdd.wires_append]
        refine Finset.union_subset hsw_w ?_
        intro w hw; have hm := ha hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | h
        · exact hg1
        · exact hwork_sub w h
  have hcod_w (g : Nat) (hg : g < 91) :
      ECDSAAdd.wires (MeasuredCodec5.encodeAt (groupMap g)) ⊆ (pool1078 ++ yReg).toFinset ∧
      ECDSAAdd.wires (MeasuredCodec5.decodeAt (groupMap g)) ⊆ (pool1078 ++ yReg).toFinset := by
    have hs := MeasuredCodec5.supportAt (groupMap g)
    constructor <;> (intro w hw; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (by first | exact hs.1 hw | exact hs.2 hw); exact List.mem_toFinset.mpr (List.mem_append_left _ ((groupMap_props g hg).1 r)))
  constructor
  · rw [pmReplayDiv460, ECDSAAdd.wires_append]
    refine Finset.union_subset (wires_flatMap _ _ _ (fun g hg => ?_)) hcp_w
    have hg' := List.mem_range.mp hg
    simp only [pmDivGroup, ECDSAAdd.wires_append]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset (Finset.union_subset (hcod_w g hg').2 (htick_w g hg' 0).1) (htick_w g hg' 1).1)
      (htick_w g hg' 2).1) (htick_w g hg' 3).1) (htick_w g hg' 4).1) (hcod_w g hg').1
  · rw [pmReplayMul460, ECDSAAdd.wires_append]
    refine Finset.union_subset hcp_w (wires_flatMap _ _ _ (fun g hg => ?_))
    have hg' := List.mem_range.mp (List.mem_reverse.mp hg)
    simp only [pmMulGroup, ECDSAAdd.wires_append]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset (Finset.union_subset (hcod_w g hg').2 (htick_w g hg' 4).2) (htick_w g hg' 3).2)
      (htick_w g hg' 2).2) (htick_w g hg' 1).2) (htick_w g hg' 0).2) (hcod_w g hg').1

/-! ## Section 4. Replay Semantics, Goodness Predicates, and Failure Cardinalities -/

def GoodPMDivWalk (ck fk fw : Nat) (x : Nat) (κ : ECDSAAdd.Fp) : Prop :=
  GoodStep1 ((x : ECDSAAdd.Fp) * κ).val ∧
  ∀ t, 2 ≤ t → t < 455 →
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    GoodPMAddHalve ck fk fw (!(decide (z.u % 2 = 0)))
      (((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ).val ((z.v : ECDSAAdd.Fp) * κ).val

def GoodPMMulWalk (ck fk fw : Nat) (x : Nat) (κ : ECDSAAdd.Fp) : Prop :=
  GoodStep1 ((x : ECDSAAdd.Fp) * κ).val ∧
  ∀ t, 2 ≤ t → t < 455 →
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    let z1 := ECDSAAdd.SkywalkNat.step z
    let α1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.u : ECDSAAdd.Fp) else ((2 * z1.u + z1.v : Nat) : ECDSAAdd.Fp)
    let β1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.v : ECDSAAdd.Fp) else (z1.v : ECDSAAdd.Fp)
    GoodPMDoubleAdd ck fk fw (decide (z.u % 2 = 0)) (α1 * κ).val (β1 * κ).val

/-- Single-scalar failure cardinality union bound for `GoodPMDivWalk`:
    for ANY odd `0 < x < p`, at most `3*cNat*2^170 + 453 * B_div` values of `κ ∈ Fp` fail! -/
theorem goodPMDivWalk_bad_card {ck fk fw : Nat} (hck : ck ≤ 85) (hfk : fk ≤ 256) (hfw : 35 ≤ fw) (hfw_hi : fw ≤ 256)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMDivWalk ck fk fw x κ)).card ≤
      3 * cNat * 2 ^ 170 +
      453 * (2 * 2 ^ (256 - ck) + 2 ^ (256 - fk) + 6 * cNat * 2 ^ (256 - fw) + 9 * cNat) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hx_ne : (x : ECDSAAdd.Fp) ≠ 0 := fun h => by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_zero] at hv; omega
  let S0 := Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodStep1 ((x : ECDSAAdd.Fp) * κ).val)
  let St (t : Nat) := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    ¬ GoodPMAddHalve ck fk fw (!(decide (z.u % 2 = 0)))
        (((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ).val ((z.v : ECDSAAdd.Fp) * κ).val)
  have hsub : Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMDivWalk ck fk fw x κ) ⊆
      S0 ∪ (Finset.Ico 2 455).biUnion St := by
    intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodPMDivWalk, not_and, not_forall] at hκ
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, S0, St, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : GoodStep1 ((x : ECDSAAdd.Fp) * κ).val
    · right; obtain ⟨t, ht1, ht2, hbad⟩ := hκ h0; exact ⟨t, ⟨ht1, ht2⟩, hbad⟩
    · left; exact h0
  have hS0 := goodStep1_bad_card hx_ne
  have hSt : ∀ t ∈ Finset.Ico 2 455,
      (St t).card ≤ 2 * 2 ^ (256 - ck) + 2 ^ (256 - fk) + 6 * cNat * 2 ^ (256 - fw) + 9 * cNat := by
    intro t ht
    have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
    have hnd := skywalk_pm_nondeg x hx_odd hx_lt t ht2
    exact pmAddHalve_bad_card hck hfk hfw hfw_hi _ _ _ hnd.1 hnd.2.1
  have hbi : ((Finset.Ico 2 455).biUnion St).card ≤
      453 * (2 * 2 ^ (256 - ck) + 2 ^ (256 - fk) + 6 * cNat * 2 ^ (256 - fw) + 9 * cNat) :=
    (Finset.card_biUnion_le).trans ((Finset.sum_le_card_nsmul _ _ _ hSt).trans (by simp))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hS0 hbi))

/-- Single-scalar failure cardinality union bound for `GoodPMMulWalk`:
    for ANY odd `0 < x < p`, at most `3*cNat*2^170 + 453 * B_mul` values of `κ ∈ Fp` fail! -/
theorem goodPMMulWalk_bad_card {ck fk fw : Nat} (hck : ck ≤ 85) (hfk : fk ≤ 256) (hfw : 35 ≤ fw) (hfw_hi : fw ≤ 256)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMMulWalk ck fk fw x κ)).card ≤
      3 * cNat * 2 ^ 170 +
      453 * (4 * 2 ^ (256 - ck) + 2 * 2 ^ (256 - fk) + 6 * cNat * 2 ^ (256 - fw) + 12 * cNat) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hx_ne : (x : ECDSAAdd.Fp) ≠ 0 := fun h => by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_zero] at hv; omega
  let S0 := Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodStep1 ((x : ECDSAAdd.Fp) * κ).val)
  let St (t : Nat) := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    let z1 := ECDSAAdd.SkywalkNat.step z
    let α1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.u : ECDSAAdd.Fp) else ((2 * z1.u + z1.v : Nat) : ECDSAAdd.Fp)
    let β1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.v : ECDSAAdd.Fp) else (z1.v : ECDSAAdd.Fp)
    ¬ GoodPMDoubleAdd ck fk fw (decide (z.u % 2 = 0)) (α1 * κ).val (β1 * κ).val)
  have hsub : Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMMulWalk ck fk fw x κ) ⊆
      S0 ∪ (Finset.Ico 2 455).biUnion St := by
    intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodPMMulWalk, not_and, not_forall] at hκ
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, S0, St, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : GoodStep1 ((x : ECDSAAdd.Fp) * κ).val
    · right; obtain ⟨t, ht1, ht2, hbad⟩ := hκ h0; exact ⟨t, ⟨ht1, ht2⟩, hbad⟩
    · left; exact h0
  have hS0 := goodStep1_bad_card hx_ne
  have hSt : ∀ t ∈ Finset.Ico 2 455,
      (St t).card ≤ 4 * 2 ^ (256 - ck) + 2 * 2 ^ (256 - fk) + 6 * cNat * 2 ^ (256 - fw) + 12 * cNat := by
    intro t ht
    have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
    have hnd := skywalk_pm_nondeg x hx_odd hx_lt t ht2
    exact pmDoubleAdd_bad_card hck hfk hfw hfw_hi _ _ _ hnd.2.2.1 hnd.2.2.2
  have hbi : ((Finset.Ico 2 455).biUnion St).card ≤
      453 * (4 * 2 ^ (256 - ck) + 2 * 2 ^ (256 - fk) + 6 * cNat * 2 ^ (256 - fw) + 12 * cNat) :=
    (Finset.card_biUnion_le).trans ((Finset.sum_le_card_nsmul _ _ _ hSt).trans (by simp))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hS0 hbi))

private theorem run_X_single (a : Wire) (m : List Bool) (s : State) :
    (ECDSAAdd.run [Instr.X a] m s).phase = s.phase ∧
    (ECDSAAdd.run [Instr.X a] m s).basis a = !s.basis a ∧
    ∀ q, q ≠ a → (ECDSAAdd.run [Instr.X a] m s).basis q = s.basis q := by
  simp only [ECDSAAdd.run, ECDSAAdd.writeBit]
  exact ⟨trivial, by simp, fun q hq => by simp [hq]⟩

/-- Helper: in `History5.allEncode base 91`, group `g < 91` encodes independently of the other 90 groups! -/
private theorem allEncode91_group_eq (rawCl : State) (g : Nat) (hg : g < 91) (r : Fin 10) :
    (ECDSAAdd.run (History5.allEncode base 91) List.nil rawCl).basis (History5.historyMap base (5 * g) r) =
      (ECDSAAdd.run (History5.encode base (5 * g)) List.nil rawCl).basis (History5.historyMap base (5 * g) r) := by
  have hloop : ∀ n, g < n → n ≤ 91 →
      (ECDSAAdd.run (History5.allEncode base n) List.nil rawCl).basis (History5.historyMap base (5 * g) r) =
        (ECDSAAdd.run (History5.encode base (5 * g)) List.nil rawCl).basis (History5.historyMap base (5 * g) r) := by
    intro n hgn hn91
    induction n with
    | zero => omega
    | succ n ih =>
      rw [History5.allEncode, ECDSAAdd.run_append]
      simp only [List.take_nil, List.drop_nil]
      by_cases heq : g = n
      · subst heq
        have hdisj := History5.allEncode_disjoint base MappedCompressed.base_pool_nodup g g (by omega) (le_refl _) (by omega)
        have hsame : ∀ q ∈ ECDSAAdd.wires (History5.encode base (5 * g)),
            (ECDSAAdd.run (History5.allEncode base g) List.nil rawCl).basis q = rawCl.basis q := fun q hq =>
          ECDSAAdd.run_preserves_outside _ List.nil rawCl q (fun hm => Finset.disjoint_left.mp hdisj hm hq)
        exact (run_agrees_on_pool _ _ (Finset.Subset.refl _) List.nil _ rawCl hsame).2.1 _ (History5.history_site_mem base (5 * g) r)
      · have hnot : History5.historyMap base (5 * g) r ∉ ECDSAAdd.wires (History5.encode base (5 * n)) := by
          intro hm
          obtain ⟨r', he⟩ := History5.history_gate_mem base (5 * n) (History5.encode base (5 * n)) (Or.inl rfl) _ hm
          have := MappedCompressed.base_injective he
          have hr := r.isLt; have hr' := r'.isLt; unfold History5.historyId at this; split_ifs at this <;> omega
        rw [ECDSAAdd.run_preserves_outside _ List.nil _ _ hnot]
        exact ih (by omega) (by omega)
  exact hloop 91 hg (le_refl 91)

/-- Generic decode-body-encode wrapper on group `g < 91`:
    if `body` does not touch `groupMap g`, `decodeAt ++ body ++ encodeAt` runs `body` with `groupMap g`
    holding the 10 raw bits of `rawCl` at group `g`, restores all 8 encoded bits + `pmDec0 = pmDec1 = false`,
    and preserves all wires outside `body`'s target wires! -/
private theorem group_decode_body_encode (g : Nat) (hg : g < 91)
    (rawCl s : State) (body : Program) (mD mB mE : List Bool)
    (hleg : MeasuredCodec5.legalAt (History5.historyMap base (5 * g)) rawCl.basis)
    (henc : ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      s.basis (groupMap g r) = (ECDSAAdd.run (History5.allEncode base 91) List.nil rawCl).basis (History5.historyMap base (5 * g) r))
    (hd0 : s.basis pmDec0 = false) (hd1 : s.basis pmDec1 = false)
    (hbody_out : ∀ r : Fin 10, groupMap g r ∉ ECDSAAdd.wires body → True) -- kept minimal; we assume `body` preserves `groupMap g` directly!
    (hbody_pres : ∀ st : State,
      (∀ r : Fin 10, st.basis (groupMap g r) = rawCl.basis (History5.historyMap base (5 * g) r)) →
      (∀ q, (∀ r : Fin 10, q ≠ groupMap g r) → st.basis q = s.basis q) →
      (ECDSAAdd.run body mB st).phase = st.phase ∧
      (∀ r : Fin 10, (ECDSAAdd.run body mB st).basis (groupMap g r) = st.basis (groupMap g r))) :
    let sRaw : State := ⟨s.phase, fun q =>
      if h : ∃ r : Fin 10, groupMap g r = q then rawCl.basis (History5.historyMap base (5 * g) (Classical.choose h)) else s.basis q⟩
    let sMid := ECDSAAdd.run body mB sRaw
    let sFin := ECDSAAdd.run (MeasuredCodec5.encodeAt (groupMap g)) mE
      (ECDSAAdd.run body mB (ECDSAAdd.run (MeasuredCodec5.decodeAt (groupMap g)) mD s))
    sFin.phase = s.phase ∧
    (∀ r : Fin 10, sFin.basis (groupMap g r) = s.basis (groupMap g r)) ∧
    (∀ q, (∀ r : Fin 10, q ≠ groupMap g r) → sFin.basis q = sMid.basis q) := by
  have hinj := (groupMap_props g hg).2.2.1
  let sRaw : State := ⟨s.phase, fun q =>
    if h : ∃ r : Fin 10, groupMap g r = q then rawCl.basis (History5.historyMap base (5 * g) (Classical.choose h)) else s.basis q⟩
  have hsRaw_gm (r : Fin 10) : sRaw.basis (groupMap g r) = rawCl.basis (History5.historyMap base (5 * g) r) := by
    have hex : ∃ r' : Fin 10, groupMap g r' = groupMap g r := ⟨r, rfl⟩
    simp only [sRaw, dif_pos hex]
    rw [hinj (Classical.choose_spec hex)]
  have hsRaw_out (q : Wire) (hq : ∀ r : Fin 10, q ≠ groupMap g r) : sRaw.basis q = s.basis q := by
    have hn : ¬∃ r : Fin 10, groupMap g r = q := fun ⟨r, hr⟩ => hq r hr.symm
    simp only [sRaw, dif_neg hn]
  have hleg_sRaw : MeasuredCodec5.legalAt (groupMap g) sRaw.basis := by
    apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
    rw [hsRaw_gm, hsRaw_gm]; exact (MeasuredCodec5.legalAt_iff _ _).mp hleg j
  -- Prove `ECDSAAdd.run (MeasuredCodec5.encodeAt (groupMap g)) [] sRaw = s`!
  have hs_eq_enc : ECDSAAdd.run (MeasuredCodec5.encodeAt (groupMap g)) List.nil sRaw = s := by
    have h1 := MeasuredCodec5.encodeAt_correct (groupMap g) hinj sRaw List.nil hleg_sRaw
    -- Compare via `run_rename_pool` on `encode` with `label (groupMap g)` and `label (History5.historyMap base (5 * g))`!
    let tLoc : State := ⟨rawCl.phase, fun q => rawCl.basis (MeasuredCodec5.label (History5.historyMap base (5 * g)) q)⟩
    have hlab_inj (f : Fin 10 → Wire) (hf : Function.Injective f) :
        ∀ a ∈ Finset.range 10, ∀ b ∈ Finset.range 10, MeasuredCodec5.label f a = MeasuredCodec5.label f b → a = b := by
      intro a ha b hb e
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      exact congrArg Fin.val (hf (by simpa only [MeasuredCodec5.label, dif_pos ha', dif_pos hb'] using e))
    have hrel_gm := ECDSAAdd.run_rename_pool (MeasuredCodec5.label (groupMap g)) (Finset.range 10)
      (hlab_inj _ hinj) MeasuredCodec5.encode MeasuredCodec5.support.1 List.nil ⟨sRaw.phase, tLoc.basis⟩ sRaw rfl (fun q hq => by
        have hq' := Finset.mem_range.mp hq
        simp only [tLoc, MeasuredCodec5.label, dif_pos hq']; exact (hsRaw_gm ⟨q, hq'⟩).symm)
    have hrel_hi := ECDSAAdd.run_rename_pool (MeasuredCodec5.label (History5.historyMap base (5 * g))) (Finset.range 10)
      (hlab_inj _ (History5.historyMap_injective base MappedCompressed.base_pool_nodup (5 * g) (by omega)))
      MeasuredCodec5.encode MeasuredCodec5.support.1 List.nil tLoc rawCl rfl (fun _ _ => rfl)
    apply ECDSAAdd.State.extensionality
    · exact h1.1
    · funext q
      by_cases hex : ∃ r : Fin 10, groupMap g r = q
      · obtain ⟨r, rfl⟩ := hex
        by_cases h5 : r.val = 5
        · have hr5 : r = 5 := Fin.ext h5
          subst hr5; rw [h1.2.1]; unfold groupMap; simp [hd0]
        · by_cases h9 : r.val = 9
          · have hr9 : r = 9 := Fin.ext h9
            subst hr9; rw [h1.2.2]; unfold groupMap; simp [hd1]
          · rw [henc r h5 h9, allEncode91_group_eq rawCl g hg r, History5.encode]
            have hq10 : r.val ∈ Finset.range 10 := Finset.mem_range.mpr r.isLt
            have hl1 : MeasuredCodec5.label (groupMap g) r.val = groupMap g r := by
              simp [MeasuredCodec5.label, r.isLt]
            have hl2 : MeasuredCodec5.label (History5.historyMap base (5 * g)) r.val = History5.historyMap base (5 * g) r := by
              simp [MeasuredCodec5.label, r.isLt]
            rw [← hl1, ← hl2, MeasuredCodec5.encodeAt, MeasuredCodec5.encodeAt, hrel_gm.2 r.val hq10, hrel_hi.2 r.val hq10]
            exact ECDSAAdd.Arithmetic.run_basis_records _ ⟨sRaw.phase, tLoc.basis⟩ tLoc List.nil List.nil rfl |> (fun h => congrFun h r.val)
      · have hnot : q ∉ ECDSAAdd.wires (MeasuredCodec5.encodeAt (groupMap g)) := by
          intro hm
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ((MeasuredCodec5.supportAt (groupMap g)).1 hm)
          exact hex ⟨r, hr⟩
        rw [ECDSAAdd.run_preserves_outside _ List.nil sRaw q hnot]
        exact hsRaw_out q (fun r hr => hex ⟨r, hr.symm⟩)
  -- Decode takes `s` back to `sRaw`!
  have hdec : ECDSAAdd.run (MeasuredCodec5.decodeAt (groupMap g)) mD s = sRaw := by
    rw [← hs_eq_enc]; exact MeasuredCodec5.roundtripAt (groupMap g) hinj sRaw List.nil mD hleg_sRaw
  -- Body runs on `sRaw` -> `sMid`, preserving `phase` and `groupMap g`!
  have hbp := hbody_pres sRaw hsRaw_gm hsRaw_out
  set sMid := ECDSAAdd.run body mB sRaw
  have hleg_mid : MeasuredCodec5.legalAt (groupMap g) sMid.basis := by
    apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
    rw [hbp.2, hbp.2]; exact (MeasuredCodec5.legalAt_iff _ _).mp hleg_sRaw j
  have hph_enc := MeasuredCodec5.encodeAt_phase (groupMap g) hinj sMid mE hleg_mid
  -- Re-encoding `sMid` agrees on `image (groupMap g)` with `encodeAt [] sRaw = s`!
  have hEnc_ag : ∀ q ∈ ECDSAAdd.wires (MeasuredCodec5.encodeAt (groupMap g)),
      (ECDSAAdd.run (MeasuredCodec5.encodeAt (groupMap g)) mE sMid).basis q =
      (ECDSAAdd.run (MeasuredCodec5.encodeAt (groupMap g)) List.nil sRaw).basis q := by
    have hag := run_agrees_on_pool (MeasuredCodec5.encodeAt (groupMap g)) (Finset.univ.image (groupMap g))
      (MeasuredCodec5.supportAt (groupMap g)).1 mE sMid sRaw (fun q hq => by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq; exact hbp.2 r)
    have hind := MeasuredCodec5.encodeAt_independent (groupMap g) hinj sRaw mE List.nil hleg_sRaw
    intro q hq; rw [hag.2.1 q ((MeasuredCodec5.supportAt (groupMap g)).1 hq), hind]
  refine ⟨?_, fun r => ?_, fun q hq => ?_⟩
  · dsimp only; rw [hdec, hph_enc, hbp.1]
  · rw [hdec, hEnc_ag _ (MeasuredCodec5.site_mem (groupMap g) r), hs_eq_enc]
  · rw [hdec]
    have hnot : q ∉ ECDSAAdd.wires (MeasuredCodec5.encodeAt (groupMap g)) := by
      intro hm; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ((MeasuredCodec5.supportAt (groupMap g)).1 hm)
      exact hq r hr.symm
    exact ECDSAAdd.run_preserves_outside _ mE sMid q hnot

/-- Helper: `skywalkPayloadFor` at `t = 1` for odd `0 < x < p` equals `(0, x * κ)`. -/
private theorem skywalkPayload_step1_start (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp) :
    let z1 := ECDSAAdd.SkywalkNat.step^[1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    skywalkPayloadFor z1.u z1.v κ = (0, (x : ECDSAAdd.Fp) * κ) := by
  have hp_odd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  have hz1 : ECDSAAdd.SkywalkNat.step^[1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) = ⟨(ECDSAAdd.p - x) / 2, x⟩ := by
    simpa only [Function.iterate_one] using skywalk_odd_step0 x hx_odd hx_lt
  dsimp only; rw [hz1, skywalkPayloadFor]
  apply Prod.ext
  · have h2u : 2 * ((ECDSAAdd.p - x) / 2) + x = ECDSAAdd.p := by omega
    rw [show (2 * (((ECDSAAdd.p - x) / 2 : Nat) : ECDSAAdd.Fp) + (x : ECDSAAdd.Fp)) =
        ((2 * ((ECDSAAdd.p - x) / 2) + x : Nat) : ECDSAAdd.Fp) by push_cast; ring, h2u, ZMod.natCast_self, zero_mul]
  · rfl

private theorem skywalkNat_terminal_tail_local {S x k : Nat} (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hfast : (ECDSAAdd.SkywalkNat.step^[S] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0) (hk : S ≤ k) :
    (ECDSAAdd.SkywalkNat.step^[k] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 ∧
    (ECDSAAdd.SkywalkNat.step^[k] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v = 1 := by
  have hstep0 (z : ECDSAAdd.SkywalkNat.State) (hz : z.u = 0) : (ECDSAAdd.SkywalkNat.step z).u = 0 := by
    unfold ECDSAAdd.SkywalkNat.step; simp [hz]
  have hfix : ∀ d, (ECDSAAdd.SkywalkNat.step^[d] (ECDSAAdd.SkywalkNat.step^[S] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p))).u = 0 := by
    intro d; induction d with
    | zero => rw [Function.iterate_zero_apply]; exact hfast
    | succ d ih => rw [Function.iterate_succ_apply']; exact hstep0 _ ih
  have hu : (ECDSAAdd.SkywalkNat.step^[k] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 := by
    have hk' : k = (k - S) + S := by omega
    rw [hk', Function.iterate_add_apply]; exact hfix (k - S)
  have hp0 : 0 < ECDSAAdd.p := p_pos
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  have hval := ECDSAAdd.SkywalkNat.iter_valid k (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hcop : x.Coprime ECDSAAdd.p := arith_coprime x hx0 hx
  have hg : (ECDSAAdd.SkywalkNat.step^[k] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u.gcd
      (ECDSAAdd.SkywalkNat.step^[k] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v = 1 :=
    hval.2.2.trans hcop
  rw [hu, Nat.gcd_zero_left] at hg
  exact ⟨hu, hg⟩

private theorem skywalkFieldNat_lt (G S : Bool) (X Y : Nat) (hY : Y < ECDSAAdd.p) :
    (skywalkFieldNat ECDSAAdd.p G S X Y).1 < ECDSAAdd.p ∧
    (skywalkFieldNat ECDSAAdd.p G S X Y).2 < ECDSAAdd.p := by
  have hp0 : 0 < ECDSAAdd.p := p_pos
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  have hs_lt : skywalkSignedNat ECDSAAdd.p G X Y < ECDSAAdd.p := by
    unfold skywalkSignedNat; split_ifs <;> exact Nat.mod_lt _ hp0
  have hh_lt : halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p G X Y) < ECDSAAdd.p := by
    unfold halveMod; split_ifs <;> omega
  unfold skywalkFieldNat; cases S <;> simp [hh_lt, hY]

private theorem regValue_inj_local (r : List Wire) (hnd : r.Nodup) (b1 b2 : BasisState)
    (heq : ECDSAAdd.regValue r b1 = ECDSAAdd.regValue r b2) :
    ∀ q ∈ r, b1 q = b2 q := by
  induction r with
  | nil => intro q hq; cases hq
  | cons w ws ih =>
    rw [List.nodup_cons] at hnd
    have h1 : ECDSAAdd.regValue (w :: ws) b1 = (b1 w).toNat + 2 * ECDSAAdd.regValue ws b1 := by
      cases h : b1 w <;> simp [ECDSAAdd.regValue, h]
    have h2 : ECDSAAdd.regValue (w :: ws) b2 = (b2 w).toNat + 2 * ECDSAAdd.regValue ws b2 := by
      cases h : b2 w <;> simp [ECDSAAdd.regValue, h]
    rw [h1, h2] at heq
    have hw : b1 w = b2 w := by
      cases h1w : b1 w <;> cases h2w : b2 w <;> simp [h1w, h2w] at heq ⊢ <;> omega
    have hws : ECDSAAdd.regValue ws b1 = ECDSAAdd.regValue ws b2 := by rw [hw] at heq; omega
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hw
    · exact ih hnd.2 hws q hq'

private theorem skywalkFieldNat_fst (pMod : Nat) (G S : Bool) (X Y : Nat) :
    (if S = true then Y else halveMod pMod (skywalkSignedNat pMod G X Y)) =
      (skywalkFieldNat pMod G S X Y).1 := by
  cases S <;> rfl

private theorem skywalkFieldNat_snd (pMod : Nat) (G S : Bool) (X Y : Nat) :
    (if S = true then halveMod pMod (skywalkSignedNat pMod G X Y) else Y) =
      (skywalkFieldNat pMod G S X Y).2 := by
  cases S <;> rfl

/-- Single-tick forward division invariant on `(pmRReg, yReg)`. -/
private theorem pmDivTick_correct (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1078)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMDivWalk ck fk fw x κ)
    (g : Nat) (hg : g < 91) (j : Fin 5) (r0 r1 : Fin 10) (hr0 : r0.val = 2 * j.val) (hr1 : r1.val = 2 * j.val + 1)
    (s : State) (m : List Bool)
    (hbits_g : s.basis (groupMap g r0) =
      (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1)
    (hbits_s : s.basis (groupMap g r1) =
      (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hcar0 : ∀ w ∈ pmCarry, s.basis w = false)
    (hsc0 : s.basis pmSc0 = false) (hsc1 : s.basis pmSc1 = false) (hsc2 : s.basis pmSc2 = false)
    (hsc3 : s.basis pmSc3 = false) (hsc4 : s.basis pmSc4 = false) (hsc5 : s.basis pmSc5 = false)
    (hpay : 5 * g + j.val ≥ 1 →
      let z := ECDSAAdd.SkywalkNat.step^[5 * g + j.val] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue pmRReg s.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z.u z.v κ).2.val)
    (hpay0 : 5 * g + j.val = 0 →
      ECDSAAdd.regValue pmRReg s.basis = 0 ∧ ECDSAAdd.regValue yReg s.basis = ((x : ECDSAAdd.Fp) * κ).val) :
    let t := 5 * g + j.val
    let res := ECDSAAdd.run (pmDivTick ck fk fw yReg t (groupMap g r0) (groupMap g r1)) m s
    let z' := ECDSAAdd.SkywalkNat.step^[t + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ pmRReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue pmRReg res.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z'.u z'.v κ).2.val := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hp0 : 0 < ECDSAAdd.p := p_pos
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  set t := 5 * g + j.val
  set gW := groupMap g r0
  set sW := groupMap g r1
  have hnd : (gW :: sW :: pmSc0 :: pmSc1 :: pmSc2 :: pmSc3 :: pmSc4 :: pmSc5 :: (yReg ++ pmRReg ++ pmCarry)).Nodup :=
    group_nodup_pair yReg hy_nd hy_disj g hg r0 r1 (fun h => by have := congrArg Fin.val h; omega)
  have hcnt := List.nodup_iff_count.mp hnd
  have hcls := SkywalkTrace.iter_code_classified t false false (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hz_valid := ECDSAAdd.SkywalkNat.iter_valid t (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hstep_pay := skywalkPayload_step_record (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)) κ
    (s.basis gW) (s.basis sW) hz_valid.2.1 (hbits_g.trans hcls.1)
    (fun h => hbits_s.trans (hcls.2.1 h)) (fun h1 h2 => hcls.2.2.1 h1 (hbits_s.symm.trans h2))
    (fun h1 h2 => hcls.2.2.2 h1 (hbits_s.symm.trans h2))
  have hz_succ : ECDSAAdd.SkywalkNat.step^[t + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) =
      ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)) :=
    Function.iterate_succ_apply' _ t _
  unfold pmDivTick
  dsimp only
  by_cases ht0 : t = 0
  · rw [if_pos ht0]
    have hrun_nil : ECDSAAdd.run [] m s = s := rfl
    rw [hrun_nil]
    have h01 : t + 1 = 1 := by omega
    rw [h01]
    have h0 := hpay0 ht0
    have hs1 := skywalkPayload_step1_start x hx_odd hx_lt κ
    dsimp only at hs1
    refine ⟨rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · rw [hs1, ZMod.val_zero]; exact h0.1
    · rw [hs1]; exact h0.2
  · by_cases ht1 : t = 1
    · rw [if_neg ht0, if_pos ht1]
      have hnd_s1 : (gW :: sW :: pmSc0 :: pmSc1 :: (yReg ++ pmRReg ++ pmCarry)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
      have h1 := hpay (by omega)
      have hs1 := skywalkPayload_step1_start x hx_odd hx_lt κ
      dsimp only at h1 hs1
      rw [ht1, hs1] at h1
      have hres := pmStep1Div_correct gW sW yReg pmRReg pmCarry pmSc0 pmSc1 hy pmRReg_len pmCarry_len hnd_s1
        s m (by rw [h1.2]; exact ZMod.val_lt _) (by simpa [ZMod.val_zero] using h1.1) hsc0 hsc1 hcar0 (by rw [h1.2]; exact hgood.1)
      refine ⟨hres.1, hres.2.1, ?_, ?_⟩
      · have hf := skywalkFieldNat_field (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
        have hlt := skywalkFieldNat_lt (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
        rw [hres.2.2.1, h1.2, hz_succ]
        have heq1 : ((skywalkFieldNat ECDSAAdd.p (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val).1 : ECDSAAdd.Fp) =
            (skywalkPayloadFor (ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p))).u
              (ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p))).v κ).1 := by
          have hfp := congrArg Prod.fst hf
          simp only [Nat.cast_zero, ZMod.natCast_zmod_val] at hfp
          rw [hfp, ← hs1, ← ht1]; exact congrArg Prod.fst hstep_pay
        have hv := congrArg ZMod.val heq1
        rwa [ZMod.val_natCast_of_lt hlt.1] at hv
      · have hf := skywalkFieldNat_field (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
        have hlt := skywalkFieldNat_lt (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
        rw [hres.2.2.2, h1.2, hz_succ]
        have heq2 : ((skywalkFieldNat ECDSAAdd.p (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val).2 : ECDSAAdd.Fp) =
            (skywalkPayloadFor (ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p))).u
              (ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p))).v κ).2 := by
          have hfp := congrArg Prod.snd hf
          simp only [Nat.cast_zero, ZMod.natCast_zmod_val] at hfp
          rw [hfp, ← hs1, ← ht1]; exact congrArg Prod.snd hstep_pay
        have hv := congrArg ZMod.val heq2
        rwa [ZMod.val_natCast_of_lt hlt.2] at hv
    · -- General tick `2 ≤ t < 455`: `[X gW] ++ pmAddHalve ++ [X gW] ++ swapRegisters`!
      rw [if_neg ht0, if_neg ht1]
      have ht2 : 2 ≤ t := by omega
      have ht_lt : t < 455 := by omega
      have hpay_t := hpay (by omega)
      dsimp only at hpay_t
      set z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      have hnd_pm : (gW :: pmSc0 :: pmSc1 :: pmSc2 :: pmSc3 :: pmSc4 :: pmSc5 :: (yReg ++ pmRReg ++ pmCarry)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hnd_sw : (sW :: (pmRReg ++ yReg)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hgW_not_ry : gW ∉ pmRReg ∧ gW ∉ yReg := by
        constructor <;> intro hm <;>
          (have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt gW; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
      have hgW_ne_sW : gW ≠ sW := fun e => by
        have h2 := hcnt gW; rw [e] at h2; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
      have hgW_ne_sc : gW ≠ pmSc0 ∧ gW ≠ pmSc1 ∧ gW ≠ pmSc2 ∧ gW ≠ pmSc3 ∧ gW ≠ pmSc4 ∧ gW ≠ pmSc5 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; have h2 := hcnt gW; rw [e] at h2; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
      have hgW_not_car : gW ∉ pmCarry := fun hm => by
        have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt gW; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
      have hsplit (p q : Program) (r : List Bool) (st : State) :
          ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
        ⟨_, _, ECDSAAdd.run_append p q r st⟩
      obtain ⟨m123, m4, h'⟩ := hsplit _ _ m s; rw [h']; clear h'
      obtain ⟨m12, m3, h'⟩ := hsplit _ _ m123 s; rw [h']; clear h'
      obtain ⟨m1, m2, h'⟩ := hsplit _ _ m12 s; rw [h']; clear h'
      obtain ⟨s1, hs1⟩ : ∃ st, ECDSAAdd.run [Instr.X gW] m1 s = st := ⟨_, rfl⟩; rw [hs1]
      obtain ⟨s2, hs2⟩ : ∃ st, ECDSAAdd.run (pmAddHalve ck fk fw gW yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5) m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
      obtain ⟨s3, hs3⟩ : ∃ st, ECDSAAdd.run [Instr.X gW] m3 s2 = st := ⟨_, rfl⟩; rw [hs3]
      obtain ⟨s4, hs4⟩ : ∃ st, ECDSAAdd.run (swapRegisters sW pmRReg yReg) m4 s3 = st := ⟨_, rfl⟩; rw [hs4]
      have hx1 := run_X_single gW m1 s; rw [hs1] at hx1
      have hcls1 : (SkywalkTrace.code (SkywalkTrace.next^[t] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 =
          decide (z.u % 2 = 0) := hcls.1
      have hgood_t : GoodPMAddHalve ck fk fw (s1.basis gW) (skywalkPayloadFor z.u z.v κ).1.val (skywalkPayloadFor z.u z.v κ).2.val := by
        rw [hx1.2.1, hbits_g, hcls1]
        have h1 : (skywalkPayloadFor z.u z.v κ).1 = ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ := by
          unfold skywalkPayloadFor; push_cast; ring
        have h2 : (skywalkPayloadFor z.u z.v κ).2 = (z.v : ECDSAAdd.Fp) * κ := rfl
        rw [h1, h2]; exact hgood.2 t ht2 ht_lt
      have hs1_y : ECDSAAdd.regValue yReg s1.basis = (skywalkPayloadFor z.u z.v κ).2.val :=
        (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hx1.2.2 q (fun e => hgW_not_ry.2 (e ▸ hq)))).trans hpay_t.2
      have hs1_r : ECDSAAdd.regValue pmRReg s1.basis = (skywalkPayloadFor z.u z.v κ).1.val :=
        (ECDSAAdd.Arithmetic.regValue_congr pmRReg _ _ (fun q hq => hx1.2.2 q (fun e => hgW_not_ry.1 (e ▸ hq)))).trans hpay_t.1
      have hpm := pmAddHalve_correct ck fk fw hck (by omega) hfw_lo (by omega) gW yReg pmRReg pmCarry
        pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 hy pmRReg_len pmCarry_len hnd_pm s1 m2
        (by rw [hs1_y]; exact ZMod.val_lt _) (by rw [hs1_r]; exact ZMod.val_lt _)
        ((hx1.2.2 _ hgW_ne_sc.1.symm).trans hsc0) ((hx1.2.2 _ hgW_ne_sc.2.1.symm).trans hsc1)
        ((hx1.2.2 _ hgW_ne_sc.2.2.1.symm).trans hsc2) ((hx1.2.2 _ hgW_ne_sc.2.2.2.1.symm).trans hsc3)
        ((hx1.2.2 _ hgW_ne_sc.2.2.2.2.1.symm).trans hsc4) ((hx1.2.2 _ hgW_ne_sc.2.2.2.2.2.symm).trans hsc5)
        (fun w hw => (hx1.2.2 w (fun e => hgW_not_car (e ▸ hw))).trans (hcar0 w hw))
        (by rw [hs1_r, hs1_y]; exact hgood_t)
      rw [hs2] at hpm
      have hx3 := run_X_single gW m3 s2; rw [hs3] at hx3
      have hsw := swapRegisters_correct sW pmRReg yReg (by rw [pmRReg_len, hy]) hnd_sw s3 m4
      rw [hs4] at hsw
      have hs3_out (q : Wire) (hqr : q ∉ pmRReg) : s3.basis q = s.basis q := by
        by_cases hqg : q = gW
        · subst hqg; rw [hx3.2.1, hpm.2.1 gW hqr, hx1.2.1, Bool.not_not]
        · exact (hx3.2.2 q hqg).trans ((hpm.2.1 q hqr).trans (hx1.2.2 q hqg))
      have hs3_sW : s3.basis sW = s.basis sW := hs3_out sW (fun hm => by
        have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt sW; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
      have hs3_r : ECDSAAdd.regValue pmRReg s3.basis =
          halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p (s.basis gW) (skywalkPayloadFor z.u z.v κ).1.val (skywalkPayloadFor z.u z.v κ).2.val) := by
        rw [ECDSAAdd.Arithmetic.regValue_congr pmRReg _ _ (fun q hq => hx3.2.2 q (fun e => hgW_not_ry.1 (e ▸ hq))),
            hpm.2.2, hs1_r, hs1_y, hx1.2.1, Bool.not_not]
      have hs3_y : ECDSAAdd.regValue yReg s3.basis = (skywalkPayloadFor z.u z.v κ).2.val :=
        (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hs3_out q (fun hm => by
          have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hm; have h3 := hcnt q
          simp only [List.count_cons, List.count_append] at h3; omega))).trans hpay_t.2
      have hf := skywalkFieldNat_field (s.basis gW) (s.basis sW)
        (skywalkPayloadFor z.u z.v κ).1.val (skywalkPayloadFor z.u z.v κ).2.val (ZMod.val_lt _)
      have hlt := skywalkFieldNat_lt (s.basis gW) (s.basis sW)
        (skywalkPayloadFor z.u z.v κ).1.val (skywalkPayloadFor z.u z.v κ).2.val (ZMod.val_lt _)
      simp only [ZMod.natCast_zmod_val, Prod.mk.eta, hstep_pay] at hf
      refine ⟨hsw.1.trans (hx3.1.trans (hpm.1.trans hx1.1)),
        fun q hqr hqy => (hsw.2.1 q hqr hqy).trans (hs3_out q hqr), ?_, ?_⟩
      · rw [hsw.2.2.1, hs3_sW, hs3_r, hs3_y, hz_succ]
        rw [skywalkFieldNat_fst ECDSAAdd.p (s.basis gW) (s.basis sW)]
        have hv := congrArg (fun p : ECDSAAdd.Fp × ECDSAAdd.Fp => p.1.val) hf
        dsimp only at hv
        rw [ZMod.val_natCast_of_lt hlt.1] at hv
        exact hv
      · rw [hsw.2.2.2, hs3_sW, hs3_r, hs3_y, hz_succ]
        rw [skywalkFieldNat_snd ECDSAAdd.p (s.basis gW) (s.basis sW)]
        have hv := congrArg (fun p : ECDSAAdd.Fp × ECDSAAdd.Fp => p.2.val) hf
        dsimp only at hv
        rw [ZMod.val_natCast_of_lt hlt.2] at hv
        exact hv

/-- Single-tick reverse multiplication invariant on `(pmRReg, yReg)`. -/
private theorem pmMulTick_correct (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1078)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMMulWalk ck fk fw x κ)
    (g : Nat) (hg : g < 91) (j : Fin 5) (r0 r1 : Fin 10) (hr0 : r0.val = 2 * j.val) (hr1 : r1.val = 2 * j.val + 1)
    (s : State) (m : List Bool)
    (hbits_g : s.basis (groupMap g r0) =
      (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1)
    (hbits_s : s.basis (groupMap g r1) =
      (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hcar0 : ∀ w ∈ pmCarry, s.basis w = false)
    (hsc0 : s.basis pmSc0 = false) (hsc1 : s.basis pmSc1 = false) (hsc2 : s.basis pmSc2 = false)
    (hsc3 : s.basis pmSc3 = false) (hsc4 : s.basis pmSc4 = false) (hsc5 : s.basis pmSc5 = false)
    (hpay : let z' := ECDSAAdd.SkywalkNat.step^[5 * g + j.val + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue pmRReg s.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z'.u z'.v κ).2.val) :
    let t := 5 * g + j.val
    let res := ECDSAAdd.run (pmMulTick ck fk fw yReg t (groupMap g r0) (groupMap g r1)) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ pmRReg → q ∉ yReg → res.basis q = s.basis q) ∧
    (t ≥ 1 →
      let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue pmRReg res.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z.u z.v κ).2.val) ∧
    (t = 0 →
      ECDSAAdd.regValue pmRReg res.basis = 0 ∧ ECDSAAdd.regValue yReg res.basis = ((x : ECDSAAdd.Fp) * κ).val) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hp0 : 0 < ECDSAAdd.p := p_pos
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  set t := 5 * g + j.val
  set gW := groupMap g r0
  set sW := groupMap g r1
  have hnd : (gW :: sW :: pmSc0 :: pmSc1 :: pmSc2 :: pmSc3 :: pmSc4 :: pmSc5 :: (yReg ++ pmRReg ++ pmCarry)).Nodup :=
    group_nodup_pair yReg hy_nd hy_disj g hg r0 r1 (fun h => by have := congrArg Fin.val h; omega)
  have hcnt := List.nodup_iff_count.mp hnd
  have hcls := SkywalkTrace.iter_code_classified t false false (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hz_valid := ECDSAAdd.SkywalkNat.iter_valid t (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hstep_pay := skywalkPayload_step_record (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)) κ
    (s.basis gW) (s.basis sW) hz_valid.2.1 (hbits_g.trans hcls.1)
    (fun h => hbits_s.trans (hcls.2.1 h)) (fun h1 h2 => hcls.2.2.1 h1 (hbits_s.symm.trans h2))
    (fun h1 h2 => hcls.2.2.2 h1 (hbits_s.symm.trans h2))
  have hz_succ : ECDSAAdd.SkywalkNat.step^[t + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) =
      ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)) :=
    Function.iterate_succ_apply' _ t _
  unfold pmMulTick
  dsimp only
  by_cases ht0 : t = 0
  · rw [if_pos ht0]
    have hrun_nil : ECDSAAdd.run [] m s = s := rfl
    rw [hrun_nil]
    dsimp only at hpay
    have h01 : t + 1 = 1 := by omega
    rw [h01] at hpay
    have hs1 := skywalkPayload_step1_start x hx_odd hx_lt κ
    dsimp only at hs1; rw [hs1] at hpay
    exact ⟨rfl, fun _ _ _ => rfl, fun h => by omega, fun _ => ⟨by simpa [ZMod.val_zero] using hpay.1, hpay.2⟩⟩
  · by_cases ht1 : t = 1
    · rw [if_neg ht0, if_pos ht1]
      have hnd_s1 : (gW :: sW :: pmSc0 :: pmSc1 :: (yReg ++ pmRReg ++ pmCarry)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hs1 := skywalkPayload_step1_start x hx_odd hx_lt κ
      dsimp only at hpay hs1
      have hfn := skywalkFieldNat_field (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
      have hfn_lt := skywalkFieldNat_lt (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
      have hin1 : ECDSAAdd.regValue pmRReg s.basis =
          (skywalkFieldNat ECDSAAdd.p (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val).1 := by
        rw [hpay.1, hz_succ]
        have hfp := congrArg Prod.fst hfn
        simp only [Nat.cast_zero, ZMod.natCast_zmod_val] at hfp
        rw [← hs1, ← ht1, hstep_pay] at hfp
        have hv := congrArg ZMod.val hfp
        rw [ZMod.val_natCast_of_lt hfn_lt.1] at hv
        exact hv.symm
      have hin2 : ECDSAAdd.regValue yReg s.basis =
          (skywalkFieldNat ECDSAAdd.p (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val).2 := by
        rw [hpay.2, hz_succ]
        have hfp := congrArg Prod.snd hfn
        simp only [Nat.cast_zero, ZMod.natCast_zmod_val] at hfp
        rw [← hs1, ← ht1, hstep_pay] at hfp
        have hv := congrArg ZMod.val hfp
        rw [ZMod.val_natCast_of_lt hfn_lt.2] at hv
        exact hv.symm
      have hres := pmStep1Mul_correct gW sW yReg pmRReg pmCarry pmSc0 pmSc1 hy pmRReg_len pmCarry_len hnd_s1
        s m ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _) hgood.1 hin1 hin2 hsc0 hsc1 hcar0
      refine ⟨hres.1, hres.2.1, fun _ => ?_, fun h => by omega⟩
      rw [ht1, hs1, ZMod.val_zero]; exact ⟨hres.2.2.1, hres.2.2.2⟩
    · -- General tick `2 ≤ t < 455`: `swapRegisters ++ pmDoubleAdd`!
      rw [if_neg ht0, if_neg ht1]
      have ht2 : 2 ≤ t := by omega
      have ht_lt : t < 455 := by omega
      set z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      set z1 := ECDSAAdd.SkywalkNat.step z
      have hnd_pm : (gW :: pmSc0 :: pmSc1 :: pmSc2 :: pmSc3 :: pmSc4 :: pmSc5 :: (yReg ++ pmRReg ++ pmCarry)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hnd_sw : (sW :: (pmRReg ++ yReg)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hsplit (p q : Program) (r : List Bool) (st : State) :
          ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
        ⟨_, _, ECDSAAdd.run_append p q r st⟩
      obtain ⟨m1, m2, h'⟩ := hsplit _ _ m s; rw [h']; clear h'
      obtain ⟨s1, hs1⟩ : ∃ st, ECDSAAdd.run (swapRegisters sW pmRReg yReg) m1 s = st := ⟨_, rfl⟩; rw [hs1]
      obtain ⟨s2, hs2⟩ : ∃ st, ECDSAAdd.run (pmDoubleAdd ck fk fw gW yReg pmRReg pmCarry pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5) m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
      have hsw := swapRegisters_correct sW pmRReg yReg (by rw [pmRReg_len, hy]) hnd_sw s m1
      rw [hs1] at hsw
      -- Show the unswapped pair `(s1_r, s1_y)` equals `(α1 * κ, β1 * κ)`!
      let α1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.u : ECDSAAdd.Fp) else ((2 * z1.u + z1.v : Nat) : ECDSAAdd.Fp)
      let β1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.v : ECDSAAdd.Fp) else (z1.v : ECDSAAdd.Fp)
      have hunsw :
          (if s.basis sW = true then (skywalkPayloadFor z1.u z1.v κ).2 else (skywalkPayloadFor z1.u z1.v κ).1) = α1 * κ ∧
          (if s.basis sW = true then (skywalkPayloadFor z1.u z1.v κ).1 else (skywalkPayloadFor z1.u z1.v κ).2) = β1 * κ := by
        have hpay1 : (skywalkPayloadFor z1.u z1.v κ).1 = ((2 * z1.u + z1.v : Nat) : ECDSAAdd.Fp) * κ := by
          unfold skywalkPayloadFor; push_cast; ring
        have hpay2 : (skywalkPayloadFor z1.u z1.v κ).2 = (z1.v : ECDSAAdd.Fp) * κ := rfl
        cases hsB : s.basis sW
        · simp only [Bool.false_eq_true, ↓reduceIte, hpay1, hpay2]
          by_cases hcond : z.u % 2 ≠ 0 ∧ z.u ≤ z.v
          · have hge := hcls.2.2.2 hcond.1 (hbits_s.symm.trans hsB)
            have heq : z.u = z.v := by omega
            have hstep : z1 = ⟨0, z.u⟩ := by
              change ECDSAAdd.SkywalkNat.step z = ⟨0, z.u⟩
              unfold ECDSAAdd.SkywalkNat.step
              have hnz : z.u ≠ 0 := by omega
              rw [if_neg hnz, if_neg hcond.1, if_pos (by omega)]
              simp [heq]
            dsimp only [α1, β1]; rw [if_pos hcond, if_pos hcond, hstep]; simp [heq]
          · dsimp only [α1, β1]; rw [if_neg hcond, if_neg hcond]; exact ⟨rfl, rfl⟩
        · simp only [↓reduceIte, hpay1, hpay2]
          have hodd : z.u % 2 ≠ 0 := fun he => by
            have := hbits_s.trans (hcls.2.1 he); rw [hsB] at this; cases this
          have hle : z.u ≤ z.v := hcls.2.2.1 hodd (hbits_s.symm.trans hsB)
          have hcond : z.u % 2 ≠ 0 ∧ z.u ≤ z.v := ⟨hodd, hle⟩
          have hstep : z1 = ⟨(z.v - z.u) / 2, z.u⟩ := by
            change ECDSAAdd.SkywalkNat.step z = ⟨(z.v - z.u) / 2, z.u⟩
            unfold ECDSAAdd.SkywalkNat.step
            have hnz : z.u ≠ 0 := by omega
            rw [if_neg hnz, if_neg hodd]
            by_cases hv : z.v ≤ z.u
            · rw [if_pos hv]
              have heq : z.v = z.u := by omega
              rw [heq]
            · rw [if_neg hv]
          have h2u : 2 * ((z.v - z.u) / 2) + z.u = z.v := by
            have := hz_valid.2.1; omega
          dsimp only [α1, β1]; rw [if_pos hcond, if_pos hcond, hstep]
          exact ⟨rfl, by rw [h2u]⟩
      have hnot_ry (u : Wire) (hu : u = gW ∨ u = pmSc0 ∨ u = pmSc1 ∨ u = pmSc2 ∨ u = pmSc3 ∨ u = pmSc4 ∨ u = pmSc5 ∨ u ∈ pmCarry) :
          u ∉ pmRReg ∧ u ∉ yReg := by
        constructor <;> intro hm <;> (
          have h1 := List.count_pos_iff.mpr hm
          have h2 := hcnt u
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hc <;>
            (try have h3 := List.count_pos_iff.mpr hc) <;>
            simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2 <;> omega)
      have hs1_gW : s1.basis gW = s.basis gW := hsw.2.1 gW (hnot_ry gW (by simp)).1 (hnot_ry gW (by simp)).2
      dsimp only at hpay; rw [hz_succ] at hpay
      have hs1_r : ECDSAAdd.regValue pmRReg s1.basis = (α1 * κ).val := by
        rw [hsw.2.2.1, hpay.1, hpay.2]
        cases hsB : s.basis sW
        · simpa [hsB] using congrArg ZMod.val hunsw.1
        · simpa [hsB] using congrArg ZMod.val hunsw.1
      have hs1_y : ECDSAAdd.regValue yReg s1.basis = (β1 * κ).val := by
        rw [hsw.2.2.2, hpay.1, hpay.2]
        cases hsB : s.basis sW
        · simpa [hsB] using congrArg ZMod.val hunsw.2
        · simpa [hsB] using congrArg ZMod.val hunsw.2
      have hcls1 : (SkywalkTrace.code (SkywalkTrace.next^[t] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 =
          decide (z.u % 2 = 0) := hcls.1
      have hgood_t : GoodPMDoubleAdd ck fk fw (s1.basis gW) (α1 * κ).val (β1 * κ).val := by
        rw [hs1_gW, hbits_g, hcls1]; exact hgood.2 t ht2 ht_lt
      have hpm := pmDoubleAdd_correct ck fk fw hck hfk hfw_lo hfw_hi gW yReg pmRReg pmCarry
        pmSc0 pmSc1 pmSc2 pmSc3 pmSc4 pmSc5 hy pmRReg_len pmCarry_len hnd_pm s1 m2
        (by rw [hs1_y]; exact ZMod.val_lt _) (by rw [hs1_r]; exact ZMod.val_lt _)
        ((hsw.2.1 _ (hnot_ry _ (by simp)).1 (hnot_ry _ (by simp)).2).trans hsc0)
        ((hsw.2.1 _ (hnot_ry _ (by simp)).1 (hnot_ry _ (by simp)).2).trans hsc1)
        ((hsw.2.1 _ (hnot_ry _ (by simp)).1 (hnot_ry _ (by simp)).2).trans hsc2)
        ((hsw.2.1 _ (hnot_ry _ (by simp)).1 (hnot_ry _ (by simp)).2).trans hsc3)
        ((hsw.2.1 _ (hnot_ry _ (by simp)).1 (hnot_ry _ (by simp)).2).trans hsc4)
        ((hsw.2.1 _ (hnot_ry _ (by simp)).1 (hnot_ry _ (by simp)).2).trans hsc5)
        (fun w hw => (hsw.2.1 w (hnot_ry w (by simp [hw])).1 (hnot_ry w (by simp [hw])).2).trans (hcar0 w hw))
        (by rw [hs1_r, hs1_y]; exact hgood_t)
      rw [hs2] at hpm
      have hunc := skywalkPayloadUncell_cell (s.basis gW) (s.basis sW) (skywalkPayloadFor z.u z.v κ)
      rw [hstep_pay] at hunc
      have hfu := skywalkFieldUnnat_field (s.basis gW) (s.basis sW)
        (skywalkPayloadFor z1.u z1.v κ).1.val (skywalkPayloadFor z1.u z1.v κ).2.val (ZMod.val_lt _) (ZMod.val_lt _)
      simp only [ZMod.natCast_zmod_val, Prod.mk.eta, hunc] at hfu
      refine ⟨hpm.1.trans hsw.1, fun q hqr hqy => (hpm.2.1 q hqr).trans (hsw.2.1 q hqr hqy), fun _ => ?_, fun h => by omega⟩
      have hlt_r : (2 * (α1 * κ).val + if s.basis gW = true then ECDSAAdd.p - (β1 * κ).val else (β1 * κ).val) % ECDSAAdd.p < ECDSAAdd.p :=
        Nat.mod_lt _ p_pos
      have hy_eq : ECDSAAdd.regValue yReg s2.basis = (β1 * κ).val :=
        (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hpm.2.1 q (fun hm => by
          have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hm; have h3 := hcnt q
          simp only [List.count_cons, List.count_append] at h3; omega))).trans hs1_y
      have hcast_r : (((2 * (α1 * κ).val + if s.basis gW = true then ECDSAAdd.p - (β1 * κ).val else (β1 * κ).val) % ECDSAAdd.p : Nat) : ECDSAAdd.Fp) =
          (skywalkPayloadFor z.u z.v κ).1 := by
        have h1 : (((2 * (α1 * κ).val + if s.basis gW = true then ECDSAAdd.p - (β1 * κ).val else (β1 * κ).val) % ECDSAAdd.p : Nat) : ECDSAAdd.Fp) =
            2 * (α1 * κ) + (if s.basis gW then -(β1 * κ) else β1 * κ) := by
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
          cases s.basis gW
          · simp [ZMod.natCast_zmod_val]
          · rw [if_pos rfl, if_pos rfl, Nat.cast_sub (le_of_lt (ZMod.val_lt _)), ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
        rw [h1, ← hunsw.1, ← hunsw.2]
        have h2 := congrArg Prod.fst hunc
        unfold skywalkPayloadUncell at h2
        cases hsB : s.basis sW <;> simpa [hsB] using h2
      have hcast_y : β1 * κ = (skywalkPayloadFor z.u z.v κ).2 := by
        rw [← hunsw.2]
        have h2 := congrArg Prod.snd hunc
        unfold skywalkPayloadUncell at h2
        cases hsB : s.basis sW <;> simpa [hsB] using h2
      refine ⟨?_, ?_⟩
      · rw [hpm.2.2, hs1_gW, hs1_r, hs1_y]
        have hv := congrArg ZMod.val hcast_r
        rwa [ZMod.val_natCast_of_lt hlt_r] at hv
      · rw [hy_eq, hcast_y]

/-- End-to-end correctness of `pmReplayDiv460` at `t = 455`! -/
theorem pmReplayDiv460_correct (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1078)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (hgood_env : GoodStack env460 x)
    (κ : ECDSAAdd.Fp) (hgood_pm : GoodPMDivWalk ck fk fw x κ)
    (rawCl s : State) (m : List Bool)
    (henc : ∀ g < 91, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      s.basis (groupMap g r) = (ECDSAAdd.run (History5.allEncode base 91) List.nil rawCl).basis (History5.historyMap base (5 * g) r))
    (hclean : ∀ w ∈ clean350, s.basis w = false)
    (hraw_g : ∀ k < 455,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hraw_leg : ∀ g < 91, MeasuredCodec5.legalAt (History5.historyMap base (5 * g)) rawCl.basis)
    (hry : ECDSAAdd.regValue yReg s.basis = ((x : ECDSAAdd.Fp) * κ).val) :
    let res := ECDSAAdd.run (pmReplayDiv460 ck fk fw yReg) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue yReg res.basis = κ.val := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
    ⟨_, _, ECDSAAdd.run_append p q r st⟩
  have hdisj_g_ry (g : Nat) (hg : g < 91) (r : Fin 10) : groupMap g r ∉ pmRReg ∧ groupMap g r ∉ yReg := by
    have hgp := groupMap_props g hg
    have hnd := hgp.2.1
    have hcnt := List.nodup_iff_count.mp hnd
    refine ⟨fun hm => ?_, fun hm => hy_disj _ hm (hgp.1 r)⟩
    have hm1 : groupMap g r ∈ List.ofFn (groupMap g) := List.mem_ofFn.mpr ⟨r, rfl⟩
    have h1 := List.count_pos_iff.mpr hm1
    have h2 := List.count_pos_iff.mpr hm
    have h3 := hcnt (groupMap g r)
    simp only [List.count_append] at h3; omega
  -- Prove group loop invariant over `List.range n` for `n ≤ 91`!
  have hloop : ∀ n ≤ 91, ∀ (mL : List Bool),
      let st := ECDSAAdd.run ((List.range n).flatMap (pmDivGroup ck fk fw yReg)) mL s
      st.phase = s.phase ∧
      (∀ q, q ∉ pmRReg → q ∉ yReg → st.basis q = s.basis q) ∧
      (n > 0 →
        let z := ECDSAAdd.SkywalkNat.step^[5 * n] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
        ECDSAAdd.regValue pmRReg st.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
        ECDSAAdd.regValue yReg st.basis = (skywalkPayloadFor z.u z.v κ).2.val) ∧
      (n = 0 → ECDSAAdd.regValue pmRReg st.basis = 0 ∧ ECDSAAdd.regValue yReg st.basis = ((x : ECDSAAdd.Fp) * κ).val) := by
    intro n hn
    induction n with
    | zero =>
      intro mL; simp only [List.range_zero, List.flatMap_nil, ECDSAAdd.run]
      refine ⟨trivial, fun _ _ _ => trivial, fun h => by omega, fun _ => ⟨?_, hry⟩⟩
      exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr (fun w hw => hclean w (pmWork_mem_clean350.1 w hw))
    | succ g ih =>
      intro mL
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      obtain ⟨mPrev, mGrp, h'⟩ := hsplit _ _ mL s; rw [h']; clear h'
      obtain ⟨hphP, hfrP, hpayP, hpay0P⟩ := ih (by omega) mPrev
      set sP := ECDSAAdd.run ((List.range g).flatMap (pmDivGroup ck fk fw yReg)) mPrev s
      -- Split `pmDivGroup g` into `decodeAt ++ body ++ encodeAt`!
      let body :=
        pmDivTick ck fk fw yReg (5 * g + 0) (groupMap g 0) (groupMap g 1) ++
        pmDivTick ck fk fw yReg (5 * g + 1) (groupMap g 2) (groupMap g 3) ++
        pmDivTick ck fk fw yReg (5 * g + 2) (groupMap g 4) (groupMap g 5) ++
        pmDivTick ck fk fw yReg (5 * g + 3) (groupMap g 6) (groupMap g 7) ++
        pmDivTick ck fk fw yReg (5 * g + 4) (groupMap g 8) (groupMap g 9)
      have hgrp_eq : pmDivGroup ck fk fw yReg g =
          (MeasuredCodec5.decodeAt (groupMap g) ++ body) ++ MeasuredCodec5.encodeAt (groupMap g) := by
        simp only [pmDivGroup, body, List.append_assoc]
      rw [hgrp_eq]
      obtain ⟨mDB, mE, h'⟩ := hsplit _ _ mGrp sP; rw [h']; clear h'
      obtain ⟨mD, mB, h'⟩ := hsplit _ _ mDB sP; rw [h']; clear h'
      have hbody_step : ∀ st : State,
          (∀ r : Fin 10, st.basis (groupMap g r) = rawCl.basis (History5.historyMap base (5 * g) r)) →
          (∀ q, (∀ r : Fin 10, q ≠ groupMap g r) → st.basis q = sP.basis q) →
          (ECDSAAdd.run body mB st).phase = st.phase ∧
          (∀ q, q ∉ pmRReg → q ∉ yReg → (ECDSAAdd.run body mB st).basis q = st.basis q) ∧
          let z' := ECDSAAdd.SkywalkNat.step^[5 * (g + 1)] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
          ECDSAAdd.regValue pmRReg (ECDSAAdd.run body mB st).basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
          ECDSAAdd.regValue yReg (ECDSAAdd.run body mB st).basis = (skywalkPayloadFor z'.u z'.v κ).2.val := by
        intro st hst_gm hst_out
        have hst_not_gm (w : Wire) (hw : w ∈ pmRReg ∨ w ∈ yReg ∨ w ∈ pmCarry ∨ w = pmSc0 ∨ w = pmSc1 ∨ w = pmSc2 ∨ w = pmSc3 ∨ w = pmSc4 ∨ w = pmSc5)
            (r : Fin 10) : w ≠ groupMap g r := fun e => by
          have hm1 : w ∈ List.ofFn (groupMap g) := e ▸ List.mem_ofFn.mpr ⟨r, rfl⟩
          have h1 := List.count_pos_iff.mpr hm1
          have hcnt := List.nodup_iff_count.mp (groupMap_props g (by omega)).2.1 w
          rcases hw with h | h | h | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hdisj_g_ry g (by omega) r).1 (e ▸ h)
          · exact (hdisj_g_ry g (by omega) r).2 (e ▸ h)
          · have h2 := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
        have hst_sP (w : Wire) (hw : w ∈ pmRReg ∨ w ∈ yReg ∨ w ∈ pmCarry ∨ w = pmSc0 ∨ w = pmSc1 ∨ w = pmSc2 ∨ w = pmSc3 ∨ w = pmSc4 ∨ w = pmSc5) :
            st.basis w = sP.basis w := hst_out w (hst_not_gm w hw)
        have hclean_nry (w : Wire) (hw : w ∈ pmCarry ∨ w = pmSc0 ∨ w = pmSc1 ∨ w = pmSc2 ∨ w = pmSc3 ∨ w = pmSc4 ∨ w = pmSc5) :
            w ∉ pmRReg ∧ w ∉ yReg := by
          have hcnt := List.nodup_iff_count.mp (group_nodup_sub yReg hy_nd hy_disj g (by omega) 0) w
          constructor <;> intro hm <;> (
            have h1 := List.count_pos_iff.mpr hm
            rcases hw with h | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (try have h2 := List.count_pos_iff.mpr h) <;>
              simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt <;> omega)
        have hst_s (w : Wire) (hw : w ∈ pmCarry ∨ w = pmSc0 ∨ w = pmSc1 ∨ w = pmSc2 ∨ w = pmSc3 ∨ w = pmSc4 ∨ w = pmSc5) :
            st.basis w = false := by
          have hnot_ry := hclean_nry w hw
          rw [hst_sP w (Or.inr (Or.inr hw)), hfrP w hnot_ry.1 hnot_ry.2]
          rcases hw with h | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hclean _ (pmWork_mem_clean350.2.1 _ h)
          · exact hclean _ pmWork_mem_clean350.2.2.1
          · exact hclean _ pmWork_mem_clean350.2.2.2.1
          · exact hclean _ pmWork_mem_clean350.2.2.2.2.1
          · exact hclean _ pmWork_mem_clean350.2.2.2.2.2.1
          · exact hclean _ pmWork_mem_clean350.2.2.2.2.2.2.1
          · exact hclean _ pmWork_mem_clean350.2.2.2.2.2.2.2.1
        have hgm_raw (j : Fin 5) (r0 r1 : Fin 10) (hr0 : r0.val = 2 * j.val) (hr1 : r1.val = 2 * j.val + 1) :
            st.basis (groupMap g r0) =
              (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
            st.basis (groupMap g r1) =
              (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2 := by
          rw [hst_gm, hst_gm, History5.historyMap, History5.historyMap]
          have he1 : History5.historyId (5 * g) r0 = 5 * g + j.val := by
            unfold History5.historyId; split_ifs <;> omega
          have he2 : History5.historyId (5 * g) r1 = 1028 + (5 * g + j.val) := by
            unfold History5.historyId; split_ifs <;> omega
          rw [he1, he2]; exact hraw_g (5 * g + j.val) (by omega)
        have hst_r_eq : ECDSAAdd.regValue pmRReg st.basis = ECDSAAdd.regValue pmRReg sP.basis :=
          ECDSAAdd.Arithmetic.regValue_congr pmRReg _ _ (fun q hq => hst_sP q (Or.inl hq))
        have hst_y_eq : ECDSAAdd.regValue yReg st.basis = ECDSAAdd.regValue yReg sP.basis :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hst_sP q (Or.inr (Or.inl hq)))
        obtain ⟨mb0123, mb4, h'⟩ := hsplit _ _ mB st; rw [h']; clear h'
        obtain ⟨mb012, mb3, h'⟩ := hsplit _ _ mb0123 st; rw [h']; clear h'
        obtain ⟨mb01, mb2, h'⟩ := hsplit _ _ mb012 st; rw [h']; clear h'
        obtain ⟨mb0, mb1, h'⟩ := hsplit _ _ mb01 st; rw [h']; clear h'
        have hcl_of {st' : State} (hfr' : ∀ q, q ∉ pmRReg → q ∉ yReg → st'.basis q = st.basis q) :
            (∀ w ∈ pmCarry, st'.basis w = false) ∧
            st'.basis pmSc0 = false ∧ st'.basis pmSc1 = false ∧ st'.basis pmSc2 = false ∧
            st'.basis pmSc3 = false ∧ st'.basis pmSc4 = false ∧ st'.basis pmSc5 = false :=
          ⟨fun w hw => (hfr' w (hclean_nry w (Or.inl hw)).1 (hclean_nry w (Or.inl hw)).2).trans (hst_s w (Or.inl hw)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp))⟩
        have hcl0 := hcl_of (st' := st) (fun _ _ _ => rfl)
        obtain ⟨s0', hs0'⟩ : ∃ u, ECDSAAdd.run (pmDivTick ck fk fw yReg (5 * g + 0) (groupMap g 0) (groupMap g 1)) mb0 st = u := ⟨_, rfl⟩
        obtain ⟨s1', hs1'⟩ : ∃ u, ECDSAAdd.run (pmDivTick ck fk fw yReg (5 * g + 1) (groupMap g 2) (groupMap g 3)) mb1 s0' = u := ⟨_, rfl⟩
        obtain ⟨s2', hs2'⟩ : ∃ u, ECDSAAdd.run (pmDivTick ck fk fw yReg (5 * g + 2) (groupMap g 4) (groupMap g 5)) mb2 s1' = u := ⟨_, rfl⟩
        obtain ⟨s3', hs3'⟩ : ∃ u, ECDSAAdd.run (pmDivTick ck fk fw yReg (5 * g + 3) (groupMap g 6) (groupMap g 7)) mb3 s2' = u := ⟨_, rfl⟩
        rw [hs0', hs1', hs2', hs3']
        have ht0 := pmDivTick_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj x hx_odd hx_lt κ hgood_pm g (by omega) 0 0 1 rfl rfl st mb0
          (hgm_raw 0 0 1 rfl rfl).1 (hgm_raw 0 0 1 rfl rfl).2 hcl0.1 hcl0.2.1 hcl0.2.2.1 hcl0.2.2.2.1 hcl0.2.2.2.2.1 hcl0.2.2.2.2.2.1 hcl0.2.2.2.2.2.2
          (fun hge => by rw [hst_r_eq, hst_y_eq]; exact hpayP (by omega))
          (fun h0 => by rw [hst_r_eq, hst_y_eq]; exact hpay0P (by omega))
        dsimp only [Fin.val_zero] at ht0; rw [hs0'] at ht0
        have hcl1 := hcl_of ht0.2.1
        have ht1 := pmDivTick_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj x hx_odd hx_lt κ hgood_pm g (by omega) 1 2 3 rfl rfl s0' mb1
          ((ht0.2.1 _ (hdisj_g_ry g (by omega) 2).1 (hdisj_g_ry g (by omega) 2).2).trans (hgm_raw 1 2 3 rfl rfl).1)
          ((ht0.2.1 _ (hdisj_g_ry g (by omega) 3).1 (hdisj_g_ry g (by omega) 3).2).trans (hgm_raw 1 2 3 rfl rfl).2)
          hcl1.1 hcl1.2.1 hcl1.2.2.1 hcl1.2.2.2.1 hcl1.2.2.2.2.1 hcl1.2.2.2.2.2.1 hcl1.2.2.2.2.2.2
          (fun _ => ⟨ht0.2.2.1, ht0.2.2.2⟩) (fun h => by omega)
        dsimp only [Fin.val_one] at ht1; rw [hs1'] at ht1
        have hfr1 (q : Wire) (hqr : q ∉ pmRReg) (hqy : q ∉ yReg) : s1'.basis q = st.basis q := (ht1.2.1 q hqr hqy).trans (ht0.2.1 q hqr hqy)
        have hcl2 := hcl_of hfr1
        have ht2 := pmDivTick_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj x hx_odd hx_lt κ hgood_pm g (by omega) 2 4 5 rfl rfl s1' mb2
          ((hfr1 _ (hdisj_g_ry g (by omega) 4).1 (hdisj_g_ry g (by omega) 4).2).trans (hgm_raw 2 4 5 rfl rfl).1)
          ((hfr1 _ (hdisj_g_ry g (by omega) 5).1 (hdisj_g_ry g (by omega) 5).2).trans (hgm_raw 2 4 5 rfl rfl).2)
          hcl2.1 hcl2.2.1 hcl2.2.2.1 hcl2.2.2.2.1 hcl2.2.2.2.2.1 hcl2.2.2.2.2.2.1 hcl2.2.2.2.2.2.2
          (fun _ => ⟨ht1.2.2.1, ht1.2.2.2⟩) (fun h => by omega)
        dsimp only [Fin.val_two] at ht2; rw [hs2'] at ht2
        have hfr2 (q : Wire) (hqr : q ∉ pmRReg) (hqy : q ∉ yReg) : s2'.basis q = st.basis q := (ht2.2.1 q hqr hqy).trans (hfr1 q hqr hqy)
        have hcl3 := hcl_of hfr2
        have ht3 := pmDivTick_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj x hx_odd hx_lt κ hgood_pm g (by omega) 3 6 7 rfl rfl s2' mb3
          ((hfr2 _ (hdisj_g_ry g (by omega) 6).1 (hdisj_g_ry g (by omega) 6).2).trans (hgm_raw 3 6 7 rfl rfl).1)
          ((hfr2 _ (hdisj_g_ry g (by omega) 7).1 (hdisj_g_ry g (by omega) 7).2).trans (hgm_raw 3 6 7 rfl rfl).2)
          hcl3.1 hcl3.2.1 hcl3.2.2.1 hcl3.2.2.2.1 hcl3.2.2.2.2.1 hcl3.2.2.2.2.2.1 hcl3.2.2.2.2.2.2
          (fun _ => ⟨ht2.2.2.1, ht2.2.2.2⟩) (fun h => by omega)
        dsimp only at ht3; rw [show ((3 : Fin 5) : Nat) = 3 from rfl, hs3'] at ht3
        have hfr3 (q : Wire) (hqr : q ∉ pmRReg) (hqy : q ∉ yReg) : s3'.basis q = st.basis q := (ht3.2.1 q hqr hqy).trans (hfr2 q hqr hqy)
        have hcl4 := hcl_of hfr3
        have ht4 := pmDivTick_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj x hx_odd hx_lt κ hgood_pm g (by omega) 4 8 9 rfl rfl s3' mb4
          ((hfr3 _ (hdisj_g_ry g (by omega) 8).1 (hdisj_g_ry g (by omega) 8).2).trans (hgm_raw 4 8 9 rfl rfl).1)
          ((hfr3 _ (hdisj_g_ry g (by omega) 9).1 (hdisj_g_ry g (by omega) 9).2).trans (hgm_raw 4 8 9 rfl rfl).2)
          hcl4.1 hcl4.2.1 hcl4.2.2.1 hcl4.2.2.2.1 hcl4.2.2.2.2.1 hcl4.2.2.2.2.2.1 hcl4.2.2.2.2.2.2
          (fun _ => ⟨ht3.2.2.1, ht3.2.2.2⟩) (fun h => by omega)
        dsimp only at ht4; rw [show ((4 : Fin 5) : Nat) = 4 from rfl] at ht4
        refine ⟨ht4.1.trans (ht3.1.trans (ht2.1.trans (ht1.1.trans ht0.1))),
          fun q hqr hqy => (ht4.2.1 q hqr hqy).trans (hfr3 q hqr hqy), ht4.2.2.1, ht4.2.2.2⟩
      have hd0_P : sP.basis pmDec0 = false :=
        (hfrP pmDec0 (fun hm => by have := List.nodup_iff_count.mp clean350_nodup pmDec0; have h1 := List.count_pos_iff.mpr hm; have h2 := List.count_pos_iff.mpr pmWork_mem_clean350.2.2.2.2.2.2.2.2.1; have h3 := (groupMap_props 0 (by omega)).2.1; have hc := List.nodup_iff_count.mp h3 pmDec0; have hm5 : pmDec0 ∈ List.ofFn (groupMap 0) := List.mem_ofFn.mpr ⟨5, rfl⟩; have h5c := List.count_pos_iff.mpr hm5; simp only [List.count_append] at hc; omega)
          (fun hm => hy_disj _ hm (clean350_sub_pool1078 _ pmWork_mem_clean350.2.2.2.2.2.2.2.2.1))).trans (hclean _ pmWork_mem_clean350.2.2.2.2.2.2.2.2.1)
      have hd1_P : sP.basis pmDec1 = false :=
        (hfrP pmDec1 (fun hm => by have h3 := (groupMap_props 0 (by omega)).2.1; have hc := List.nodup_iff_count.mp h3 pmDec1; have h1 := List.count_pos_iff.mpr hm; have hm9 : pmDec1 ∈ List.ofFn (groupMap 0) := List.mem_ofFn.mpr ⟨9, rfl⟩; have h9c := List.count_pos_iff.mpr hm9; simp only [List.count_append] at hc; omega)
          (fun hm => hy_disj _ hm (clean350_sub_pool1078 _ pmWork_mem_clean350.2.2.2.2.2.2.2.2.2))).trans (hclean _ pmWork_mem_clean350.2.2.2.2.2.2.2.2.2)
      have henc_P : ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
          sP.basis (groupMap g r) = (ECDSAAdd.run (History5.allEncode base 91) List.nil rawCl).basis (History5.historyMap base (5 * g) r) :=
        fun r h5 h9 => (hfrP _ (hdisj_g_ry g (by omega) r).1 (hdisj_g_ry g (by omega) r).2).trans (henc g (by omega) r h5 h9)
      have hde := group_decode_body_encode g (by omega) rawCl sP body mD mB mE (hraw_leg g (by omega)) henc_P hd0_P hd1_P
        (fun _ _ => trivial) (fun st hgm hout => by
          have hb := hbody_step st hgm hout
          exact ⟨hb.1, fun r => hb.2.1 _ (hdisj_g_ry g (by omega) r).1 (hdisj_g_ry g (by omega) r).2⟩)
      -- Conclude group `g` step!
      set sRaw : State := ⟨sP.phase, fun q =>
        if h : ∃ r : Fin 10, groupMap g r = q then rawCl.basis (History5.historyMap base (5 * g) (Classical.choose h)) else sP.basis q⟩
      have hb_raw := hbody_step sRaw (fun r => by
        have hex : ∃ r' : Fin 10, groupMap g r' = groupMap g r := ⟨r, rfl⟩
        simp only [sRaw, dif_pos hex]; rw [(groupMap_props g (by omega)).2.2.1 (Classical.choose_spec hex)])
        (fun q hq => by have hn : ¬∃ r : Fin 10, groupMap g r = q := fun ⟨r, hr⟩ => hq r hr.symm; simp only [sRaw, dif_neg hn])
      refine ⟨hde.1.trans hphP, fun q hqr hqy => ?_, fun _ => ⟨?_, ?_⟩, fun h => by omega⟩
      · by_cases hex : ∃ r : Fin 10, groupMap g r = q
        · obtain ⟨r, rfl⟩ := hex; exact (hde.2.1 r).trans (hfrP _ hqr hqy)
        · have hne : ∀ r : Fin 10, q ≠ groupMap g r := fun r hr => hex ⟨r, hr.symm⟩
          rw [hde.2.2 q hne, hb_raw.2.1 q hqr hqy]
          have hn : ¬∃ r : Fin 10, groupMap g r = q := fun ⟨r, hr⟩ => hne r hr.symm
          exact (by simp only [sRaw, dif_neg hn] : sRaw.basis q = sP.basis q).trans (hfrP q hqr hqy)
      · rw [ECDSAAdd.Arithmetic.regValue_congr pmRReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_g_ry g (by omega) r).1 (hr ▸ hq)))]
        exact hb_raw.2.2.1
      · rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_g_ry g (by omega) r).2 (hr ▸ hq)))]
        exact hb_raw.2.2.2
  -- Now finish with `copyRegister none yReg pmRReg` after the 91-group loop!
  rw [pmReplayDiv460]
  obtain ⟨mL, mC, h'⟩ := hsplit _ _ m s; rw [h']; clear h'
  obtain ⟨hphL, hfrL, hpayL, _⟩ := hloop 91 (le_refl 91) mL
  set sL := ECDSAAdd.run ((List.range 91).flatMap (pmDivGroup ck fk fw yReg)) mL s
  have hterm := skywalkNat_terminal_tail_local (by omega : 0 < x) hx_lt hgood_env.1 (le_refl 455)
  have hpay455 := hpayL (by omega)
  dsimp only at hpay455
  rw [show 5 * 91 = 455 from rfl, hterm.1, hterm.2] at hpay455
  simp only [skywalkPayloadFor, Nat.cast_zero, mul_zero, Nat.cast_one, zero_add, one_mul] at hpay455
  have hnd_cp : (yReg ++ pmRReg).Nodup := by
    have h0 := group_nodup_sub yReg hy_nd hy_disj 0 (by omega) 0
    have hcnt := List.nodup_iff_count.mp h0
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcp := copyRegister_correct none yReg pmRReg (by rw [hy, pmRReg_len]) hnd_cp (by simp) sL mC
  have hR_zero : ECDSAAdd.regValue pmRReg (ECDSAAdd.run (copyRegister none yReg pmRReg) mC sL).basis = 0 := by
    rw [hcp.2.2, hpay455.1, hpay455.2, copyValue, Nat.xor_self]
  refine ⟨hcp.1.trans hphL, fun q hqy => ?_, ?_⟩
  · by_cases hqr : q ∈ pmRReg
    · rw [(ECDSAAdd.Arithmetic.regValue_zero _ _).mp hR_zero q hqr, hclean q (pmWork_mem_clean350.1 q hqr)]
    · exact (hcp.2.1 q hqr).trans (hfrL q hqr hqy)
  · rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hcp.2.1 q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd_cp q
      have := List.count_pos_iff.mpr hq; have := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hcnt; omega)), hpay455.2]

/-- End-to-end correctness of `pmReplayMul460` at `t = 455`! -/
theorem pmReplayMul460_correct (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1078)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (hgood_env : GoodStack env460 x)
    (κ : ECDSAAdd.Fp) (hgood_pm : GoodPMMulWalk ck fk fw x κ)
    (rawCl s : State) (m : List Bool)
    (henc : ∀ g < 91, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      s.basis (groupMap g r) = (ECDSAAdd.run (History5.allEncode base 91) List.nil rawCl).basis (History5.historyMap base (5 * g) r))
    (hclean : ∀ w ∈ clean350, s.basis w = false)
    (hraw_g : ∀ k < 455,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hraw_leg : ∀ g < 91, MeasuredCodec5.legalAt (History5.historyMap base (5 * g)) rawCl.basis)
    (hry : ECDSAAdd.regValue yReg s.basis = κ.val) :
    let res := ECDSAAdd.run (pmReplayMul460 ck fk fw yReg) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue yReg res.basis = ((x : ECDSAAdd.Fp) * κ).val := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
    ⟨_, _, ECDSAAdd.run_append p q r st⟩
  have hdisj_g_ry (g : Nat) (hg : g < 91) (r : Fin 10) : groupMap g r ∉ pmRReg ∧ groupMap g r ∉ yReg := by
    have hgp := groupMap_props g hg
    have hcnt := List.nodup_iff_count.mp hgp.2.1
    refine ⟨fun hm => ?_, fun hm => hy_disj _ hm (hgp.1 r)⟩
    have hm1 : groupMap g r ∈ List.ofFn (groupMap g) := List.mem_ofFn.mpr ⟨r, rfl⟩
    have h1 := List.count_pos_iff.mpr hm1
    have h2 := List.count_pos_iff.mpr hm
    have h3 := hcnt (groupMap g r)
    simp only [List.count_append] at h3; omega
  rw [pmReplayMul460]
  obtain ⟨mC, mL, h'⟩ := hsplit _ _ m s; rw [h']; clear h'
  have hnd_cp : (yReg ++ pmRReg).Nodup := by
    have h0 := group_nodup_sub yReg hy_nd hy_disj 0 (by omega) 0
    have hcnt := List.nodup_iff_count.mp h0
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcp := copyRegister_correct none yReg pmRReg (by rw [hy, pmRReg_len]) hnd_cp (by simp) s mC
  set s0 := ECDSAAdd.run (copyRegister none yReg pmRReg) mC s
  have hs0_r : ECDSAAdd.regValue pmRReg s0.basis = κ.val := by
    rw [hcp.2.2, hry, (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr (fun w hw => hclean w (pmWork_mem_clean350.1 w hw)),
        copyValue, Nat.zero_xor]
  have hs0_y : ECDSAAdd.regValue yReg s0.basis = κ.val :=
    (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hcp.2.1 q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd_cp q
      have := List.count_pos_iff.mpr hq; have := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hcnt; omega))).trans hry
  -- Cleanly state reverse loop for `n` with `n ≥ 1` (base `n = 1`, step `g + 1` -> `g` for `g ≥ 1`)!
  have hloop : ∀ n, 1 ≤ n → n ≤ 91 → ∀ (sIn : State) (mLoop : List Bool),
      (∀ q, q ∉ pmRReg → q ∉ yReg → sIn.basis q = s.basis q) →
      (let z := ECDSAAdd.SkywalkNat.step^[5 * n] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
       ECDSAAdd.regValue pmRReg sIn.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
       ECDSAAdd.regValue yReg sIn.basis = (skywalkPayloadFor z.u z.v κ).2.val) →
      let st := ECDSAAdd.run ((List.range n).reverse.flatMap (pmMulGroup ck fk fw yReg)) mLoop sIn
      st.phase = sIn.phase ∧
      (∀ q, q ∉ pmRReg → q ∉ yReg → st.basis q = s.basis q) ∧
      ECDSAAdd.regValue pmRReg st.basis = 0 ∧
      ECDSAAdd.regValue yReg st.basis = ((x : ECDSAAdd.Fp) * κ).val := by
    -- Helper for a single `pmMulGroup g`: takes `t = 5*(g+1)` to `t = 5*g` (if `g ≥ 1`) or `(0, x*κ)` (if `g = 0`)!
    have hgrp (g : Nat) (hg : g < 91) (sIn : State) (mG : List Bool)
        (hfr : ∀ q, q ∉ pmRReg → q ∉ yReg → sIn.basis q = s.basis q)
        (hpay : let z := ECDSAAdd.SkywalkNat.step^[5 * (g + 1)] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
          ECDSAAdd.regValue pmRReg sIn.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
          ECDSAAdd.regValue yReg sIn.basis = (skywalkPayloadFor z.u z.v κ).2.val) :
        let st := ECDSAAdd.run (pmMulGroup ck fk fw yReg g) mG sIn
        st.phase = sIn.phase ∧
        (∀ q, q ∉ pmRReg → q ∉ yReg → st.basis q = s.basis q) ∧
        (g ≥ 1 →
          let z := ECDSAAdd.SkywalkNat.step^[5 * g] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
          ECDSAAdd.regValue pmRReg st.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
          ECDSAAdd.regValue yReg st.basis = (skywalkPayloadFor z.u z.v κ).2.val) ∧
        (g = 0 → ECDSAAdd.regValue pmRReg st.basis = 0 ∧ ECDSAAdd.regValue yReg st.basis = ((x : ECDSAAdd.Fp) * κ).val) := by
      let body :=
        pmMulTick ck fk fw yReg (5 * g + 4) (groupMap g 8) (groupMap g 9) ++
        pmMulTick ck fk fw yReg (5 * g + 3) (groupMap g 6) (groupMap g 7) ++
        pmMulTick ck fk fw yReg (5 * g + 2) (groupMap g 4) (groupMap g 5) ++
        pmMulTick ck fk fw yReg (5 * g + 1) (groupMap g 2) (groupMap g 3) ++
        pmMulTick ck fk fw yReg (5 * g + 0) (groupMap g 0) (groupMap g 1)
      have hgrp_eq : pmMulGroup ck fk fw yReg g =
          (MeasuredCodec5.decodeAt (groupMap g) ++ body) ++ MeasuredCodec5.encodeAt (groupMap g) := by
        simp only [pmMulGroup, body, List.append_assoc]
      dsimp only; rw [hgrp_eq]
      obtain ⟨mDB, mE, h'⟩ := hsplit _ _ mG sIn; rw [h']; clear h'
      obtain ⟨mD, mB, h'⟩ := hsplit _ _ mDB sIn; rw [h']; clear h'
      have hbody_step : ∀ st : State,
          (∀ r : Fin 10, st.basis (groupMap g r) = rawCl.basis (History5.historyMap base (5 * g) r)) →
          (∀ q, (∀ r : Fin 10, q ≠ groupMap g r) → st.basis q = sIn.basis q) →
          (ECDSAAdd.run body mB st).phase = st.phase ∧
          (∀ q, q ∉ pmRReg → q ∉ yReg → (ECDSAAdd.run body mB st).basis q = st.basis q) ∧
          (g ≥ 1 →
            let z := ECDSAAdd.SkywalkNat.step^[5 * g] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
            ECDSAAdd.regValue pmRReg (ECDSAAdd.run body mB st).basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
            ECDSAAdd.regValue yReg (ECDSAAdd.run body mB st).basis = (skywalkPayloadFor z.u z.v κ).2.val) ∧
          (g = 0 → ECDSAAdd.regValue pmRReg (ECDSAAdd.run body mB st).basis = 0 ∧
            ECDSAAdd.regValue yReg (ECDSAAdd.run body mB st).basis = ((x : ECDSAAdd.Fp) * κ).val) := by
        intro st hst_gm hst_out
        have hst_not_gm (w : Wire) (hw : w ∈ pmRReg ∨ w ∈ yReg ∨ w ∈ pmCarry ∨ w = pmSc0 ∨ w = pmSc1 ∨ w = pmSc2 ∨ w = pmSc3 ∨ w = pmSc4 ∨ w = pmSc5)
            (r : Fin 10) : w ≠ groupMap g r := fun e => by
          have hm1 : w ∈ List.ofFn (groupMap g) := e ▸ List.mem_ofFn.mpr ⟨r, rfl⟩
          have h1 := List.count_pos_iff.mpr hm1
          have hcnt := List.nodup_iff_count.mp (groupMap_props g hg).2.1 w
          rcases hw with h | h | h | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hdisj_g_ry g hg r).1 (e ▸ h)
          · exact (hdisj_g_ry g hg r).2 (e ▸ h)
          · have h2 := List.count_pos_iff.mpr h; simp only [List.count_cons, List.count_append] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
          · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
        have hst_sIn (w : Wire) (hw : w ∈ pmRReg ∨ w ∈ yReg ∨ w ∈ pmCarry ∨ w = pmSc0 ∨ w = pmSc1 ∨ w = pmSc2 ∨ w = pmSc3 ∨ w = pmSc4 ∨ w = pmSc5) :
            st.basis w = sIn.basis w := hst_out w (hst_not_gm w hw)
        have hst_s (w : Wire) (hw : w ∈ pmCarry ∨ w = pmSc0 ∨ w = pmSc1 ∨ w = pmSc2 ∨ w = pmSc3 ∨ w = pmSc4 ∨ w = pmSc5) :
            st.basis w = false := by
          have hnot_ry : w ∉ pmRReg ∧ w ∉ yReg := by
            have hcnt := List.nodup_iff_count.mp (group_nodup_sub yReg hy_nd hy_disj g hg 0) w
            constructor <;> intro hm <;> (
              have h1 := List.count_pos_iff.mpr hm
              rcases hw with h | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (try have h2 := List.count_pos_iff.mpr h) <;>
                simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt <;> omega)
          rw [hst_sIn w (Or.inr (Or.inr hw)), hfr w hnot_ry.1 hnot_ry.2]
          rcases hw with h | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hclean _ (pmWork_mem_clean350.2.1 _ h)
          · exact hclean _ pmWork_mem_clean350.2.2.1
          · exact hclean _ pmWork_mem_clean350.2.2.2.1
          · exact hclean _ pmWork_mem_clean350.2.2.2.2.1
          · exact hclean _ pmWork_mem_clean350.2.2.2.2.2.1
          · exact hclean _ pmWork_mem_clean350.2.2.2.2.2.2.1
          · exact hclean _ pmWork_mem_clean350.2.2.2.2.2.2.2.1
        have hgm_raw (j : Fin 5) (r0 r1 : Fin 10) (hr0 : r0.val = 2 * j.val) (hr1 : r1.val = 2 * j.val + 1) :
            st.basis (groupMap g r0) =
              (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
            st.basis (groupMap g r1) =
              (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2 := by
          rw [hst_gm, hst_gm, History5.historyMap, History5.historyMap]
          have he1 : History5.historyId (5 * g) r0 = 5 * g + j.val := by
            unfold History5.historyId; split_ifs <;> omega
          have he2 : History5.historyId (5 * g) r1 = 1028 + (5 * g + j.val) := by
            unfold History5.historyId; split_ifs <;> omega
          rw [he1, he2]; exact hraw_g (5 * g + j.val) (by omega)
        have hst_r_eq : ECDSAAdd.regValue pmRReg st.basis = ECDSAAdd.regValue pmRReg sIn.basis :=
          ECDSAAdd.Arithmetic.regValue_congr pmRReg _ _ (fun q hq => hst_sIn q (Or.inl hq))
        have hst_y_eq : ECDSAAdd.regValue yReg st.basis = ECDSAAdd.regValue yReg sIn.basis :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hst_sIn q (Or.inr (Or.inl hq)))
        obtain ⟨mb4321, mb0, h'⟩ := hsplit _ _ mB st; rw [h']; clear h'
        obtain ⟨mb432, mb1, h'⟩ := hsplit _ _ mb4321 st; rw [h']; clear h'
        obtain ⟨mb43, mb2, h'⟩ := hsplit _ _ mb432 st; rw [h']; clear h'
        obtain ⟨mb4, mb3, h'⟩ := hsplit _ _ mb43 st; rw [h']; clear h'
        have hclean_nry (w : Wire) (hw : w ∈ pmCarry ∨ w = pmSc0 ∨ w = pmSc1 ∨ w = pmSc2 ∨ w = pmSc3 ∨ w = pmSc4 ∨ w = pmSc5) :
            w ∉ pmRReg ∧ w ∉ yReg := by
          have hcnt := List.nodup_iff_count.mp (group_nodup_sub yReg hy_nd hy_disj g hg 0) w
          constructor <;> intro hm <;> (
            have h1 := List.count_pos_iff.mpr hm
            rcases hw with h | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (try have h2 := List.count_pos_iff.mpr h) <;>
              simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt <;> omega)
        have hcl_of {st' : State} (hfr' : ∀ q, q ∉ pmRReg → q ∉ yReg → st'.basis q = st.basis q) :
            (∀ w ∈ pmCarry, st'.basis w = false) ∧
            st'.basis pmSc0 = false ∧ st'.basis pmSc1 = false ∧ st'.basis pmSc2 = false ∧
            st'.basis pmSc3 = false ∧ st'.basis pmSc4 = false ∧ st'.basis pmSc5 = false :=
          ⟨fun w hw => (hfr' w (hclean_nry w (Or.inl hw)).1 (hclean_nry w (Or.inl hw)).2).trans (hst_s w (Or.inl hw)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp)),
           (hfr' _ (hclean_nry _ (by simp)).1 (hclean_nry _ (by simp)).2).trans (hst_s _ (by simp))⟩
        have hcl4 := hcl_of (st' := st) (fun _ _ _ => rfl)
        obtain ⟨s4', hs4'⟩ : ∃ u, ECDSAAdd.run (pmMulTick ck fk fw yReg (5 * g + 4) (groupMap g 8) (groupMap g 9)) mb4 st = u := ⟨_, rfl⟩
        obtain ⟨s3', hs3'⟩ : ∃ u, ECDSAAdd.run (pmMulTick ck fk fw yReg (5 * g + 3) (groupMap g 6) (groupMap g 7)) mb3 s4' = u := ⟨_, rfl⟩
        obtain ⟨s2', hs2'⟩ : ∃ u, ECDSAAdd.run (pmMulTick ck fk fw yReg (5 * g + 2) (groupMap g 4) (groupMap g 5)) mb2 s3' = u := ⟨_, rfl⟩
        obtain ⟨s1', hs1'⟩ : ∃ u, ECDSAAdd.run (pmMulTick ck fk fw yReg (5 * g + 1) (groupMap g 2) (groupMap g 3)) mb1 s2' = u := ⟨_, rfl⟩
        rw [hs4', hs3', hs2', hs1']
        have ht4 := pmMulTick_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj x hx_odd hx_lt κ hgood_pm g hg 4 8 9 rfl rfl st mb4
          (hgm_raw 4 8 9 rfl rfl).1 (hgm_raw 4 8 9 rfl rfl).2 hcl4.1 hcl4.2.1 hcl4.2.2.1 hcl4.2.2.2.1 hcl4.2.2.2.2.1 hcl4.2.2.2.2.2.1 hcl4.2.2.2.2.2.2
          (by rw [hst_r_eq, hst_y_eq]; exact hpay)
        dsimp only at ht4; rw [show ((4 : Fin 5) : Nat) = 4 from rfl, hs4'] at ht4
        have hcl3 := hcl_of ht4.2.1
        have ht3 := pmMulTick_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj x hx_odd hx_lt κ hgood_pm g hg 3 6 7 rfl rfl s4' mb3
          ((ht4.2.1 _ (hdisj_g_ry g hg 6).1 (hdisj_g_ry g hg 6).2).trans (hgm_raw 3 6 7 rfl rfl).1)
          ((ht4.2.1 _ (hdisj_g_ry g hg 7).1 (hdisj_g_ry g hg 7).2).trans (hgm_raw 3 6 7 rfl rfl).2)
          hcl3.1 hcl3.2.1 hcl3.2.2.1 hcl3.2.2.2.1 hcl3.2.2.2.2.1 hcl3.2.2.2.2.2.1 hcl3.2.2.2.2.2.2
          (ht4.2.2.1 (by omega))
        dsimp only at ht3; rw [show ((3 : Fin 5) : Nat) = 3 from rfl, hs3'] at ht3
        have hfr3 (q : Wire) (hqr : q ∉ pmRReg) (hqy : q ∉ yReg) : s3'.basis q = st.basis q := (ht3.2.1 q hqr hqy).trans (ht4.2.1 q hqr hqy)
        have hcl2 := hcl_of hfr3
        have ht2 := pmMulTick_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj x hx_odd hx_lt κ hgood_pm g hg 2 4 5 rfl rfl s3' mb2
          ((hfr3 _ (hdisj_g_ry g hg 4).1 (hdisj_g_ry g hg 4).2).trans (hgm_raw 2 4 5 rfl rfl).1)
          ((hfr3 _ (hdisj_g_ry g hg 5).1 (hdisj_g_ry g hg 5).2).trans (hgm_raw 2 4 5 rfl rfl).2)
          hcl2.1 hcl2.2.1 hcl2.2.2.1 hcl2.2.2.2.1 hcl2.2.2.2.2.1 hcl2.2.2.2.2.2.1 hcl2.2.2.2.2.2.2
          (ht3.2.2.1 (by omega))
        dsimp only [Fin.val_two] at ht2; rw [hs2'] at ht2
        have hfr2 (q : Wire) (hqr : q ∉ pmRReg) (hqy : q ∉ yReg) : s2'.basis q = st.basis q := (ht2.2.1 q hqr hqy).trans (hfr3 q hqr hqy)
        have hcl1 := hcl_of hfr2
        have ht1 := pmMulTick_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj x hx_odd hx_lt κ hgood_pm g hg 1 2 3 rfl rfl s2' mb1
          ((hfr2 _ (hdisj_g_ry g hg 2).1 (hdisj_g_ry g hg 2).2).trans (hgm_raw 1 2 3 rfl rfl).1)
          ((hfr2 _ (hdisj_g_ry g hg 3).1 (hdisj_g_ry g hg 3).2).trans (hgm_raw 1 2 3 rfl rfl).2)
          hcl1.1 hcl1.2.1 hcl1.2.2.1 hcl1.2.2.2.1 hcl1.2.2.2.2.1 hcl1.2.2.2.2.2.1 hcl1.2.2.2.2.2.2
          (ht2.2.2.1 (by omega))
        dsimp only [Fin.val_one] at ht1; rw [hs1'] at ht1
        have hfr1 (q : Wire) (hqr : q ∉ pmRReg) (hqy : q ∉ yReg) : s1'.basis q = st.basis q := (ht1.2.1 q hqr hqy).trans (hfr2 q hqr hqy)
        have hcl0 := hcl_of hfr1
        have ht0 := pmMulTick_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj x hx_odd hx_lt κ hgood_pm g hg 0 0 1 rfl rfl s1' mb0
          ((hfr1 _ (hdisj_g_ry g hg 0).1 (hdisj_g_ry g hg 0).2).trans (hgm_raw 0 0 1 rfl rfl).1)
          ((hfr1 _ (hdisj_g_ry g hg 1).1 (hdisj_g_ry g hg 1).2).trans (hgm_raw 0 0 1 rfl rfl).2)
          hcl0.1 hcl0.2.1 hcl0.2.2.1 hcl0.2.2.2.1 hcl0.2.2.2.2.1 hcl0.2.2.2.2.2.1 hcl0.2.2.2.2.2.2
          (ht1.2.2.1 (by omega))
        dsimp only [Fin.val_zero] at ht0
        refine ⟨ht0.1.trans (ht1.1.trans (ht2.1.trans (ht3.1.trans ht4.1))),
          fun q hqr hqy => (ht0.2.1 q hqr hqy).trans (hfr1 q hqr hqy),
          fun hg1 => ht0.2.2.1 (by omega), fun hg0 => ht0.2.2.2 (by omega)⟩
      have hd0_In : sIn.basis pmDec0 = false :=
        (hfr pmDec0 (fun hm => by have h3 := (groupMap_props 0 (by omega)).2.1; have hc := List.nodup_iff_count.mp h3 pmDec0; have h1 := List.count_pos_iff.mpr hm; have hm5 : pmDec0 ∈ List.ofFn (groupMap 0) := List.mem_ofFn.mpr ⟨5, rfl⟩; have h5c := List.count_pos_iff.mpr hm5; simp only [List.count_append] at hc; omega)
          (fun hm => hy_disj _ hm (clean350_sub_pool1078 _ pmWork_mem_clean350.2.2.2.2.2.2.2.2.1))).trans (hclean _ pmWork_mem_clean350.2.2.2.2.2.2.2.2.1)
      have hd1_In : sIn.basis pmDec1 = false :=
        (hfr pmDec1 (fun hm => by have h3 := (groupMap_props 0 (by omega)).2.1; have hc := List.nodup_iff_count.mp h3 pmDec1; have h1 := List.count_pos_iff.mpr hm; have hm9 : pmDec1 ∈ List.ofFn (groupMap 0) := List.mem_ofFn.mpr ⟨9, rfl⟩; have h9c := List.count_pos_iff.mpr hm9; simp only [List.count_append] at hc; omega)
          (fun hm => hy_disj _ hm (clean350_sub_pool1078 _ pmWork_mem_clean350.2.2.2.2.2.2.2.2.2))).trans (hclean _ pmWork_mem_clean350.2.2.2.2.2.2.2.2.2)
      have henc_In : ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
          sIn.basis (groupMap g r) = (ECDSAAdd.run (History5.allEncode base 91) List.nil rawCl).basis (History5.historyMap base (5 * g) r) :=
        fun r h5 h9 => (hfr _ (hdisj_g_ry g hg r).1 (hdisj_g_ry g hg r).2).trans (henc g hg r h5 h9)
      have hde := group_decode_body_encode g hg rawCl sIn body mD mB mE (hraw_leg g hg) henc_In hd0_In hd1_In
        (fun _ _ => trivial) (fun st hgm hout => by
          have hb := hbody_step st hgm hout
          exact ⟨hb.1, fun r => hb.2.1 _ (hdisj_g_ry g hg r).1 (hdisj_g_ry g hg r).2⟩)
      set sRaw : State := ⟨sIn.phase, fun q =>
        if h : ∃ r : Fin 10, groupMap g r = q then rawCl.basis (History5.historyMap base (5 * g) (Classical.choose h)) else sIn.basis q⟩
      have hb_raw := hbody_step sRaw (fun r => by
        have hex : ∃ r' : Fin 10, groupMap g r' = groupMap g r := ⟨r, rfl⟩
        simp only [sRaw, dif_pos hex]; rw [(groupMap_props g hg).2.2.1 (Classical.choose_spec hex)])
        (fun q hq => by have hn : ¬∃ r : Fin 10, groupMap g r = q := fun ⟨r, hr⟩ => hq r hr.symm; simp only [sRaw, dif_neg hn])
      refine ⟨hde.1, fun q hqr hqy => ?_, fun hg1 => ?_, fun hg0 => ?_⟩
      · by_cases hex : ∃ r : Fin 10, groupMap g r = q
        · obtain ⟨r, rfl⟩ := hex; exact (hde.2.1 r).trans (hfr _ hqr hqy)
        · have hne : ∀ r : Fin 10, q ≠ groupMap g r := fun r hr => hex ⟨r, hr.symm⟩
          rw [hde.2.2 q hne, hb_raw.2.1 q hqr hqy]
          have hn : ¬∃ r : Fin 10, groupMap g r = q := fun ⟨r, hr⟩ => hne r hr.symm
          exact (by simp only [sRaw, dif_neg hn] : sRaw.basis q = sIn.basis q).trans (hfr q hqr hqy)
      · exact ⟨by rw [ECDSAAdd.Arithmetic.regValue_congr pmRReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_g_ry g hg r).1 (hr ▸ hq)))]; exact (hb_raw.2.2.1 hg1).1,
               by rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_g_ry g hg r).2 (hr ▸ hq)))]; exact (hb_raw.2.2.1 hg1).2⟩
      · exact ⟨by rw [ECDSAAdd.Arithmetic.regValue_congr pmRReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_g_ry g hg r).1 (hr ▸ hq)))]; exact (hb_raw.2.2.2 hg0).1,
               by rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_g_ry g hg r).2 (hr ▸ hq)))]; exact (hb_raw.2.2.2 hg0).2⟩
    intro n hn1 hn91
    induction n with
    | zero => omega
    | succ g ih =>
      intro sIn mLoop hfr hpay
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons]
      obtain ⟨mG, mRest, h'⟩ := hsplit _ _ mLoop sIn; rw [h']; clear h'
      have h1 := hgrp g (by omega) sIn mG hfr hpay
      by_cases hg0 : g = 0
      · subst hg0
        simp only [List.range_zero, List.reverse_nil, List.flatMap_nil, ECDSAAdd.run]
        exact ⟨h1.1, h1.2.1, (h1.2.2.2 rfl).1, (h1.2.2.2 rfl).2⟩
      · have h2 := ih (by omega) (by omega) (ECDSAAdd.run (pmMulGroup ck fk fw yReg g) mG sIn) mRest h1.2.1 (h1.2.2.1 (by omega))
        exact ⟨h2.1.trans h1.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  have hterm := skywalkNat_terminal_tail_local (by omega : 0 < x) hx_lt hgood_env.1 (le_refl 455)
  have hs0_pay : let z := ECDSAAdd.SkywalkNat.step^[5 * 91] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue pmRReg s0.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s0.basis = (skywalkPayloadFor z.u z.v κ).2.val := by
    dsimp only; rw [show 5 * 91 = 455 from rfl, hterm.1, hterm.2]
    simp only [skywalkPayloadFor, Nat.cast_zero, mul_zero, Nat.cast_one, zero_add, one_mul]
    exact ⟨hs0_r, hs0_y⟩
  have hres := hloop 91 (by omega) (le_refl 91) s0 mL (fun q hqr _ => hcp.2.1 q hqr) hs0_pay
  refine ⟨hres.1.trans hcp.1, fun q hqy => ?_, hres.2.2.2⟩
  by_cases hqr : q ∈ pmRReg
  · rw [(ECDSAAdd.Arithmetic.regValue_zero _ _).mp hres.2.2.1 q hqr, hclean q (pmWork_mem_clean350.1 q hqr)]
  · exact hres.2.1 q hqr hqy

/-! ## Section 5. Full `pmDiv460` & `pmMul460` (Odd-Lift + 4-Segment Walk + Replay + Reverse) -/

def pmDiv460 (ck fk fw : Nat) (yReg : List Wire) (isEven : Wire) : Program :=
  pmOddLiftPre pmXReg yReg pmCarry255 isEven pmCin ++
  pmForward460 ++
  pmReplayDiv460 ck fk fw yReg ++
  pmReverse460 ++
  pmOddLiftPost pmXReg pmCarry255 isEven pmCin

def pmMul460 (ck fk fw : Nat) (yReg : List Wire) (isEven : Wire) : Program :=
  pmOddLiftPre pmXReg yReg pmCarry255 isEven pmCin ++
  pmForward460 ++
  pmReplayMul460 ck fk fw yReg ++
  pmReverse460 ++
  pmOddLiftPost pmXReg pmCarry255 isEven pmCin

theorem pmDivMul460_counts (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1078) :
    ECDSAAdd.toffoliCount (pmDiv460 ck fk fw yReg isEven) =
      280181 + 453 * (512 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.measurementCount (pmDiv460 ck fk fw yReg isEven) =
      140691 + 453 * (256 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.toffoliCount (pmMul460 ck fk fw yReg isEven) =
      280181 + 453 * (512 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.measurementCount (pmMul460 ck fk fw yReg isEven) =
      140691 + 453 * (256 + 2 * ck + 3 + (fw - 2) + fk) := by
  have hol := pmOddLift_counts pmXReg yReg pmCarry255 isEven pmCin pmXReg_len hy pmCarry255_len
  have hfr := pmForwardReverse460_counts
  have hrp := pmReplay460_counts ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj
  simp only [pmDiv460, pmMul460, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    hol.1, hol.2.1, hol.2.2.1, hol.2.2.2, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2,
    hrp.1, hrp.2.1, hrp.2.2.1, hrp.2.2.2]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem pmDivMul460_slots (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) :
    ECDSAAdd.Challenge.gateSlots (pmDiv460 ck fk fw yReg isEven) ≤ 15000000 ∧
    ECDSAAdd.Challenge.gateSlots (pmMul460 ck fk fw yReg isEven) ≤ 15000000 := by
  have hol := pmOddLift_slots pmXReg yReg pmCarry255 isEven pmCin pmXReg_len hy
  have hfr := pmForwardReverse460_slots
  have hrp := pmReplay460_slots ck fk fw hck hfk hfw_lo hfw_hi yReg hy
  simp only [pmDiv460, pmMul460, ECDSAAdd.Challenge.gateSlots_append]
  exact ⟨by omega, by omega⟩

theorem pmDivMul460_physical (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1078) (hie_pool : isEven ∉ pool1078) (hie_y : isEven ∉ yReg) :
    GatePhysical (pmDiv460 ck fk fw yReg isEven) ∧ GatePhysical (pmMul460 ck fk fw yReg isEven) := by
  have hnd_ol : (isEven :: pmCin :: (pmXReg ++ yReg ++ pmCarry255)).Nodup := by
    have hpool := pmOddLift_pool_sub
    have hcnt_p := List.nodup_iff_count.mp hpool.2.2.2
    have hcnt_y := List.nodup_iff_count.mp hy_nd
    apply List.nodup_iff_count.mpr; intro w
    have h1 := hcnt_p w; have h2 := hcnt_y w
    by_cases hwy : w ∈ yReg
    · have hnp : w ∉ pmCin :: (pmXReg ++ pmCarry255) := fun hm => by
        simp only [List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | h | h
        · exact hy_disj _ hwy hpool.2.1
        · exact hy_disj _ hwy (hpool.2.2.1 _ h)
        · exact hy_disj _ hwy (hpool.1 _ h)
      have hz := List.count_eq_zero.mpr hnp
      have hne : isEven ≠ w := fun e => hie_y (e ▸ hwy)
      simp only [List.count_cons, List.count_append, beq_iff_eq, if_neg hne] at hz ⊢; omega
    · have hzy : yReg.count w = 0 := List.count_eq_zero.mpr hwy
      by_cases hwi : w = isEven
      · subst w
        have hnp : isEven ∉ pmCin :: (pmXReg ++ pmCarry255) := fun hm => by
          simp only [List.mem_cons, List.mem_append] at hm
          rcases hm with h | h | h
          · exact hie_pool (h ▸ hpool.2.1)
          · exact hie_pool (hpool.2.2.1 _ h)
          · exact hie_pool (hpool.1 _ h)
        have hz := List.count_eq_zero.mpr hnp
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true, hzy] at hz ⊢; omega
      · simp only [List.count_cons, List.count_append, hzy, beq_iff_eq, if_neg (Ne.symm hwi)] at h1 ⊢; omega
  have hol := pmOddLift_physical pmXReg yReg pmCarry255 isEven pmCin pmXReg_len hnd_ol
  have hfr := pmForwardReverse460_physical
  have hrp := pmReplay460_physical ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj
  simp only [pmDiv460, pmMul460, gatePhysical_append]
  exact ⟨⟨⟨⟨⟨hol.1, hfr.1⟩, hrp.1⟩, hfr.2⟩, hol.2⟩, ⟨⟨⟨⟨hol.1, hfr.1⟩, hrp.2⟩, hfr.2⟩, hol.2⟩⟩

theorem pmDivMul460_wires (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) :
    ECDSAAdd.wires (pmDiv460 ck fk fw yReg isEven) ⊆ (isEven :: (pool1078 ++ yReg)).toFinset ∧
    ECDSAAdd.wires (pmMul460 ck fk fw yReg isEven) ⊆ (isEven :: (pool1078 ++ yReg)).toFinset := by
  have hpool := pmOddLift_pool_sub
  have hol := pmOddLift_wires pmXReg yReg pmCarry255 isEven pmCin pmXReg_len
  have hfr := pmForwardReverse460_wires
  have hrp := pmReplay460_wires ck fk fw hck hfk hfw_lo hfw_hi yReg hy
  have hsub_ol1 : (isEven :: pmCin :: (pmXReg ++ yReg ++ pmCarry255)).toFinset ⊆ (isEven :: (pool1078 ++ yReg)).toFinset := by
    intro w hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢
    rcases hw with rfl | rfl | (h | h) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hpool.2.1)
    · exact Or.inr (Or.inl (hpool.2.2.1 _ h))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (hpool.1 _ h))
  have hsub_ol2 : (isEven :: pmCin :: (pmXReg ++ pmCarry255)).toFinset ⊆ (isEven :: (pool1078 ++ yReg)).toFinset := by
    intro w hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢
    rcases hw with rfl | rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hpool.2.1)
    · exact Or.inr (Or.inl (hpool.2.2.1 _ h))
    · exact Or.inr (Or.inl (hpool.1 _ h))
  have hsub_p : pool1078.toFinset ⊆ (isEven :: (pool1078 ++ yReg)).toFinset := fun w hw => by
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢; exact Or.inr (Or.inl hw)
  have hsub_py : (pool1078 ++ yReg).toFinset ⊆ (isEven :: (pool1078 ++ yReg)).toFinset := fun w hw => by
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢; exact Or.inr hw
  simp only [pmDiv460, pmMul460, ECDSAAdd.wires_append]
  exact ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      (hol.1.trans hsub_ol1) (hfr.1.trans hsub_p)) (hrp.1.trans hsub_py)) (hfr.2.trans hsub_p)) (hol.2.trans hsub_ol2),
    Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      (hol.1.trans hsub_ol1) (hfr.1.trans hsub_p)) (hrp.2.trans hsub_py)) (hfr.2.trans hsub_p)) (hol.2.trans hsub_ol2)⟩

/-- End-to-end correctness of `pmDiv460`: maps `(X, Y) ↦ (X, Y / X)` with zero side effects outside `yReg`! -/
theorem pmDiv460_correct (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1078) (hie_pool : isEven ∉ pool1078) (hie_y : isEven ∉ yReg)
    (X Y : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p) (hY0 : 0 < Y) (hY : Y < ECDSAAdd.p)
    (hgood_env : GoodStack env460 (oddLiftNat X))
    (hgood_pm : GoodPMDivWalk ck fk fw (oddLiftNat X) ((Y : ECDSAAdd.Fp) / (X : ECDSAAdd.Fp)))
    (s : State) (m : List Bool)
    (hrx : ECDSAAdd.regValue pmXReg s.basis = X) (hry : ECDSAAdd.regValue yReg s.basis = Y)
    (hie0 : s.basis isEven = false)
    (hcl : ∀ w ∈ pool1078, w ∉ pmXReg → s.basis w = false) :
    let res := ECDSAAdd.run (pmDiv460 ck fk fw yReg isEven) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue yReg res.basis = ((Y : ECDSAAdd.Fp) / (X : ECDSAAdd.Fp)).val := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  have hpool := pmOddLift_pool_sub
  have hnd_ol : (isEven :: pmCin :: (pmXReg ++ yReg ++ pmCarry255)).Nodup := by
    have hcnt_p := List.nodup_iff_count.mp hpool.2.2.2
    have hcnt_y := List.nodup_iff_count.mp hy_nd
    apply List.nodup_iff_count.mpr; intro w
    have h1 := hcnt_p w; have h2 := hcnt_y w
    by_cases hwy : w ∈ yReg
    · have hnp : w ∉ pmCin :: (pmXReg ++ pmCarry255) := fun hm => by
        simp only [List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | h | h
        · exact hy_disj _ hwy hpool.2.1
        · exact hy_disj _ hwy (hpool.2.2.1 _ h)
        · exact hy_disj _ hwy (hpool.1 _ h)
      have hz := List.count_eq_zero.mpr hnp
      have hne : isEven ≠ w := fun e => hie_y (e ▸ hwy)
      simp only [List.count_cons, List.count_append, beq_iff_eq, if_neg hne] at hz ⊢; omega
    · have hzy : yReg.count w = 0 := List.count_eq_zero.mpr hwy
      by_cases hwi : w = isEven
      · subst w
        have hnp : isEven ∉ pmCin :: (pmXReg ++ pmCarry255) := fun hm => by
          simp only [List.mem_cons, List.mem_append] at hm
          rcases hm with h | h | h
          · exact hie_pool (h ▸ hpool.2.1)
          · exact hie_pool (hpool.2.2.1 _ h)
          · exact hie_pool (hpool.1 _ h)
        have hz := List.count_eq_zero.mpr hnp
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true, hzy] at hz ⊢; omega
      · simp only [List.count_cons, List.count_append, hzy, beq_iff_eq, if_neg (Ne.symm hwi)] at h1 ⊢; omega
  have hnd_ol2 : (isEven :: pmCin :: (pmXReg ++ pmCarry255)).Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd_ol
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcin_nx : pmCin ∉ pmXReg := fun hm => by
    have hcnt := List.nodup_iff_count.mp hpool.2.2.2 pmCin; have := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
  have hcar_nx (w : Wire) (hw : w ∈ pmCarry255) : w ∉ pmXReg := fun hm => by
    have hcnt := List.nodup_iff_count.mp hpool.2.2.2 w; have := List.count_pos_iff.mpr hm; have := List.count_pos_iff.mpr hw
    simp only [List.count_cons, List.count_append] at hcnt; omega
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
    ⟨_, _, ECDSAAdd.run_append p q r st⟩
  dsimp only; rw [pmDiv460]
  obtain ⟨m1234, m5, h'⟩ := hsplit _ _ m s; rw [h']; clear h'
  obtain ⟨m123, m4, h'⟩ := hsplit _ _ m1234 s; rw [h']; clear h'
  obtain ⟨m12, m3, h'⟩ := hsplit _ _ m123 s; rw [h']; clear h'
  obtain ⟨m1, m2, h'⟩ := hsplit _ _ m12 s; rw [h']; clear h'
  obtain ⟨s1, hs1⟩ : ∃ u, ECDSAAdd.run (pmOddLiftPre pmXReg yReg pmCarry255 isEven pmCin) m1 s = u := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ u, ECDSAAdd.run pmForward460 m2 s1 = u := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ u, ECDSAAdd.run (pmReplayDiv460 ck fk fw yReg) m3 s2 = u := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ u, ECDSAAdd.run pmReverse460 m4 s3 = u := ⟨_, rfl⟩
  obtain ⟨s5, hs5⟩ : ∃ u, ECDSAAdd.run (pmOddLiftPost pmXReg pmCarry255 isEven pmCin) m5 s4 = u := ⟨_, rfl⟩
  rw [hs1, hs2, hs3, hs4, hs5]
  -- Step 1: `pmOddLiftPre`
  have h1 := pmOddLiftPre_correct pmXReg yReg pmCarry255 isEven pmCin pmXReg_len hy pmCarry255_len hnd_ol s m1 X Y hX0 hX hY0 hY
    hrx hry hie0 (hcl pmCin hpool.2.1 hcin_nx) (fun w hw => hcl w (hpool.1 w hw) (hcar_nx w hw))
  rw [hs1] at h1
  have hodd := oddLiftNat_odd hX0 hX
  -- Step 2: `pmForward460`
  have hs1_cl : ∀ w ∈ pool1078, w ∉ pmXReg → s1.basis w = false := fun w hw hnx =>
    (h1.2.2.2.2 w hnx (fun hyw => hy_disj w hyw hw) (fun e => hie_pool (e ▸ hw))).trans (hcl w hw hnx)
  obtain ⟨rawCl, h2_ph, h2_out, h2_live, h2_clean, h2_raw, h2_leg, h2_rev⟩ :=
    pmForward460_correct (oddLiftNat X) hodd.2.1 hodd.2.2 hgood_env s1 m2 h1.2.2.1 hs1_cl
  rw [hs2] at h2_ph h2_out h2_live h2_clean h2_rev
  -- Step 3: `pmReplayDiv460` with `κ = Y / X`
  set κ : ECDSAAdd.Fp := (Y : ECDSAAdd.Fp) / (X : ECDSAAdd.Fp)
  have hx_ne : (X : ECDSAAdd.Fp) ≠ 0 := fun h => by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt hX, ZMod.val_zero] at hv; omega
  have hs2_y : ECDSAAdd.regValue yReg s2.basis = ((oddLiftNat X : ECDSAAdd.Fp) * κ).val := by
    rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => h2_out q (hy_disj q hq)), h1.2.2.2.1]
    have hprod : ((oddLiftNat X : ECDSAAdd.Fp) * κ) = ((if X % 2 = 0 then ECDSAAdd.p - Y else Y : Nat) : ECDSAAdd.Fp) := by
      unfold oddLiftNat; dsimp only [κ]
      by_cases he : X % 2 = 0
      · simp only [he, ↓reduceIte, Nat.cast_sub (le_of_lt hX), Nat.cast_sub (le_of_lt hY), ZMod.natCast_self]
        field_simp [hx_ne]; ring
      · simp only [he, ↓reduceIte]; field_simp [hx_ne]
    rw [hprod, ZMod.val_natCast_of_lt (by split_ifs <;> omega)]
  have h3 := pmReplayDiv460_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj
    (oddLiftNat X) hodd.1 hodd.2.2 hgood_env κ hgood_pm rawCl s2 m3 h2_live h2_clean h2_raw h2_leg hs2_y
  rw [hs3] at h3
  -- Step 4: `pmReverse460` restores `pool1078` back to `s1` while preserving `yReg` and `isEven`!
  have h4 := h2_rev s3 m4 (fun w hw => h3.2.1 w (fun hyw => hy_disj w hyw hw))
  rw [hs4] at h4
  have hs4_x : ECDSAAdd.regValue pmXReg s4.basis = oddLiftNat X :=
    (ECDSAAdd.Arithmetic.regValue_congr pmXReg _ _ (fun q hq => h4.2.1 q (hpool.2.2.1 q hq))).trans h1.2.2.1
  have hs4_ie : s4.basis isEven = decide (X % 2 = 0) :=
    (h4.2.2 isEven hie_pool).trans ((h3.2.1 isEven hie_y).trans ((h2_out isEven hie_pool).trans h1.2.1))
  have hs4_cin : s4.basis pmCin = false := (h4.2.1 pmCin hpool.2.1).trans (hs1_cl pmCin hpool.2.1 hcin_nx)
  have hs4_car : ∀ w ∈ pmCarry255, s4.basis w = false := fun w hw =>
    (h4.2.1 w (hpool.1 w hw)).trans (hs1_cl w (hpool.1 w hw) (hcar_nx w hw))
  -- Step 5: `pmOddLiftPost` restores `pmXReg` to `X` and `isEven` to `false`!
  have h5 := pmOddLiftPost_correct pmXReg pmCarry255 isEven pmCin pmXReg_len pmCarry255_len hnd_ol2 s4 m5 X hX0 hX
    hs4_x hs4_ie hs4_cin hs4_car
  rw [hs5] at h5
  have h5_x_eq : ∀ q ∈ pmXReg, s5.basis q = s.basis q := by
    have hv : ECDSAAdd.regValue pmXReg s5.basis = ECDSAAdd.regValue pmXReg s.basis := h5.2.2.1.trans hrx.symm
    exact fun q hq => by
      have hnd_x : pmXReg.Nodup := by
        have hcnt := List.nodup_iff_count.mp hpool.2.2.2
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
      exact regValue_inj_local pmXReg hnd_x s5.basis s.basis hv q hq
  refine ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2_ph.trans h1.1))), fun q hqy => ?_, ?_⟩
  · by_cases hqx : q ∈ pmXReg
    · exact h5_x_eq q hqx
    · by_cases hqi : q = isEven
      · subst hqi; rw [h5.2.1, hie0]
      · rw [h5.2.2.2 q hqx hqi]
        by_cases hqp : q ∈ pool1078
        · rw [h4.2.1 q hqp, hs1_cl q hqp hqx, hcl q hqp hqx]
        · exact (h4.2.2 q hqp).trans ((h3.2.1 q hqy).trans ((h2_out q hqp).trans (h1.2.2.2.2 q hqx hqy hqi)))
  · rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq =>
      (h5.2.2.2 q (fun hx' => hy_disj q hq (hpool.2.2.1 q hx')) (fun e => hie_y (e ▸ hq))).trans
        (h4.2.2 q (hy_disj q hq))), h3.2.2]

/-- End-to-end correctness of `pmMul460`: maps `(X, Y) ↦ (X, Y * X)` with zero side effects outside `yReg`! -/
theorem pmMul460_correct (ck fk fw : Nat) (hck : ck ≤ 85) (hfk : fk ≤ 85) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 87)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1078) (hie_pool : isEven ∉ pool1078) (hie_y : isEven ∉ yReg)
    (X Y : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p) (hY0 : 0 < Y) (hY : Y < ECDSAAdd.p)
    (hgood_env : GoodStack env460 (oddLiftNat X))
    (hgood_pm : GoodPMMulWalk ck fk fw (oddLiftNat X) (if X % 2 = 0 then -(Y : ECDSAAdd.Fp) else (Y : ECDSAAdd.Fp)))
    (s : State) (m : List Bool)
    (hrx : ECDSAAdd.regValue pmXReg s.basis = X) (hry : ECDSAAdd.regValue yReg s.basis = Y)
    (hie0 : s.basis isEven = false)
    (hcl : ∀ w ∈ pool1078, w ∉ pmXReg → s.basis w = false) :
    let res := ECDSAAdd.run (pmMul460 ck fk fw yReg isEven) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue yReg res.basis = ((Y : ECDSAAdd.Fp) * (X : ECDSAAdd.Fp)).val := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hpool := pmOddLift_pool_sub
  have hnd_ol : (isEven :: pmCin :: (pmXReg ++ yReg ++ pmCarry255)).Nodup := by
    have hcnt_p := List.nodup_iff_count.mp hpool.2.2.2
    have hcnt_y := List.nodup_iff_count.mp hy_nd
    apply List.nodup_iff_count.mpr; intro w
    have h1 := hcnt_p w; have h2 := hcnt_y w
    by_cases hwy : w ∈ yReg
    · have hnp : w ∉ pmCin :: (pmXReg ++ pmCarry255) := fun hm => by
        simp only [List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | h | h
        · exact hy_disj _ hwy hpool.2.1
        · exact hy_disj _ hwy (hpool.2.2.1 _ h)
        · exact hy_disj _ hwy (hpool.1 _ h)
      have hz := List.count_eq_zero.mpr hnp
      have hne : isEven ≠ w := fun e => hie_y (e ▸ hwy)
      simp only [List.count_cons, List.count_append, beq_iff_eq, if_neg hne] at hz ⊢; omega
    · have hzy : yReg.count w = 0 := List.count_eq_zero.mpr hwy
      by_cases hwi : w = isEven
      · subst w
        have hnp : isEven ∉ pmCin :: (pmXReg ++ pmCarry255) := fun hm => by
          simp only [List.mem_cons, List.mem_append] at hm
          rcases hm with h | h | h
          · exact hie_pool (h ▸ hpool.2.1)
          · exact hie_pool (hpool.2.2.1 _ h)
          · exact hie_pool (hpool.1 _ h)
        have hz := List.count_eq_zero.mpr hnp
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true, hzy] at hz ⊢; omega
      · simp only [List.count_cons, List.count_append, hzy, beq_iff_eq, if_neg (Ne.symm hwi)] at h1 ⊢; omega
  have hnd_ol2 : (isEven :: pmCin :: (pmXReg ++ pmCarry255)).Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd_ol
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcin_nx : pmCin ∉ pmXReg := fun hm => by
    have hcnt := List.nodup_iff_count.mp hpool.2.2.2 pmCin; have := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
  have hcar_nx (w : Wire) (hw : w ∈ pmCarry255) : w ∉ pmXReg := fun hm => by
    have hcnt := List.nodup_iff_count.mp hpool.2.2.2 w; have := List.count_pos_iff.mpr hm; have := List.count_pos_iff.mpr hw
    simp only [List.count_cons, List.count_append] at hcnt; omega
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
    ⟨_, _, ECDSAAdd.run_append p q r st⟩
  dsimp only; rw [pmMul460]
  obtain ⟨m1234, m5, h'⟩ := hsplit _ _ m s; rw [h']; clear h'
  obtain ⟨m123, m4, h'⟩ := hsplit _ _ m1234 s; rw [h']; clear h'
  obtain ⟨m12, m3, h'⟩ := hsplit _ _ m123 s; rw [h']; clear h'
  obtain ⟨m1, m2, h'⟩ := hsplit _ _ m12 s; rw [h']; clear h'
  obtain ⟨s1, hs1⟩ : ∃ u, ECDSAAdd.run (pmOddLiftPre pmXReg yReg pmCarry255 isEven pmCin) m1 s = u := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ u, ECDSAAdd.run pmForward460 m2 s1 = u := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ u, ECDSAAdd.run (pmReplayMul460 ck fk fw yReg) m3 s2 = u := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ u, ECDSAAdd.run pmReverse460 m4 s3 = u := ⟨_, rfl⟩
  obtain ⟨s5, hs5⟩ : ∃ u, ECDSAAdd.run (pmOddLiftPost pmXReg pmCarry255 isEven pmCin) m5 s4 = u := ⟨_, rfl⟩
  rw [hs1, hs2, hs3, hs4, hs5]
  have h1 := pmOddLiftPre_correct pmXReg yReg pmCarry255 isEven pmCin pmXReg_len hy pmCarry255_len hnd_ol s m1 X Y hX0 hX hY0 hY
    hrx hry hie0 (hcl pmCin hpool.2.1 hcin_nx) (fun w hw => hcl w (hpool.1 w hw) (hcar_nx w hw))
  rw [hs1] at h1
  have hodd := oddLiftNat_odd hX0 hX
  have hs1_cl : ∀ w ∈ pool1078, w ∉ pmXReg → s1.basis w = false := fun w hw hnx =>
    (h1.2.2.2.2 w hnx (fun hyw => hy_disj w hyw hw) (fun e => hie_pool (e ▸ hw))).trans (hcl w hw hnx)
  obtain ⟨rawCl, h2_ph, h2_out, h2_live, h2_clean, h2_raw, h2_leg, h2_rev⟩ :=
    pmForward460_correct (oddLiftNat X) hodd.2.1 hodd.2.2 hgood_env s1 m2 h1.2.2.1 hs1_cl
  rw [hs2] at h2_ph h2_out h2_live h2_clean h2_rev
  set κ : ECDSAAdd.Fp := if X % 2 = 0 then -(Y : ECDSAAdd.Fp) else (Y : ECDSAAdd.Fp)
  have hs2_y : ECDSAAdd.regValue yReg s2.basis = κ.val := by
    rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => h2_out q (hy_disj q hq)), h1.2.2.2.1]
    dsimp only [κ]
    by_cases he : X % 2 = 0
    · simp only [he, ↓reduceIte]
      have hneg : -(Y : ECDSAAdd.Fp) = ((ECDSAAdd.p - Y : Nat) : ECDSAAdd.Fp) := by
        rw [Nat.cast_sub (le_of_lt hY), ZMod.natCast_self]; ring
      rw [hneg, ZMod.val_natCast_of_lt (by omega)]
    · simp only [he, ↓reduceIte, ZMod.val_natCast_of_lt hY]
  have h3 := pmReplayMul460_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj
    (oddLiftNat X) hodd.1 hodd.2.2 hgood_env κ hgood_pm rawCl s2 m3 h2_live h2_clean h2_raw h2_leg hs2_y
  rw [hs3] at h3
  have h4 := h2_rev s3 m4 (fun w hw => h3.2.1 w (fun hyw => hy_disj w hyw hw))
  rw [hs4] at h4
  have hs4_x : ECDSAAdd.regValue pmXReg s4.basis = oddLiftNat X :=
    (ECDSAAdd.Arithmetic.regValue_congr pmXReg _ _ (fun q hq => h4.2.1 q (hpool.2.2.1 q hq))).trans h1.2.2.1
  have hs4_ie : s4.basis isEven = decide (X % 2 = 0) :=
    (h4.2.2 isEven hie_pool).trans ((h3.2.1 isEven hie_y).trans ((h2_out isEven hie_pool).trans h1.2.1))
  have hs4_cin : s4.basis pmCin = false := (h4.2.1 pmCin hpool.2.1).trans (hs1_cl pmCin hpool.2.1 hcin_nx)
  have hs4_car : ∀ w ∈ pmCarry255, s4.basis w = false := fun w hw =>
    (h4.2.1 w (hpool.1 w hw)).trans (hs1_cl w (hpool.1 w hw) (hcar_nx w hw))
  have h5 := pmOddLiftPost_correct pmXReg pmCarry255 isEven pmCin pmXReg_len pmCarry255_len hnd_ol2 s4 m5 X hX0 hX
    hs4_x hs4_ie hs4_cin hs4_car
  rw [hs5] at h5
  have h5_x_eq : ∀ q ∈ pmXReg, s5.basis q = s.basis q := by
    have hv : ECDSAAdd.regValue pmXReg s5.basis = ECDSAAdd.regValue pmXReg s.basis := h5.2.2.1.trans hrx.symm
    exact fun q hq => by
      have hnd_x : pmXReg.Nodup := by
        have hcnt := List.nodup_iff_count.mp hpool.2.2.2
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
      exact regValue_inj_local pmXReg hnd_x s5.basis s.basis hv q hq
  have hprod : (oddLiftNat X : ECDSAAdd.Fp) * κ = (Y : ECDSAAdd.Fp) * (X : ECDSAAdd.Fp) := by
    unfold oddLiftNat; dsimp only [κ]
    by_cases he : X % 2 = 0
    · simp only [he, ↓reduceIte, Nat.cast_sub (le_of_lt hX), ZMod.natCast_self]; ring
    · simp only [he, ↓reduceIte]; ring
  refine ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2_ph.trans h1.1))), fun q hqy => ?_, ?_⟩
  · by_cases hqx : q ∈ pmXReg
    · exact h5_x_eq q hqx
    · by_cases hqi : q = isEven
      · subst hqi; rw [h5.2.1, hie0]
      · rw [h5.2.2.2 q hqx hqi]
        by_cases hqp : q ∈ pool1078
        · rw [h4.2.1 q hqp, hs1_cl q hqp hqx, hcl q hqp hqx]
        · exact (h4.2.2 q hqp).trans ((h3.2.1 q hqy).trans ((h2_out q hqp).trans (h1.2.2.2.2 q hqx hqy hqi)))
  · rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq =>
      (h5.2.2.2 q (fun hx' => hy_disj q hq (hpool.2.2.1 q hx')) (fun e => hie_y (e ▸ hq))).trans
        (h4.2.2 q (hy_disj q hq))), h3.2.2, hprod]

end
end ShorECDLP.Entrant.PMFusedWalk
end
end MergePart_PMFusedWalk
