import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum

namespace SunSixty

def localConstraints (z w : Nat) : Prop :=
  z % 2 = w % 2 ∧ (z % 3 = 0 ↔ w % 3 = 0) ∧
    ((z % 5 = 0 ∧ w % 5 = 0) ∨ (z % 5 ≠ 0 ∧ (w % 5 = 2 ∨ w % 5 = 3)))

private theorem residue (m z w : Nat) :
    (11 * (z % m) ^ 4 + (w % m) ^ 2) % m = (11 * z ^ 4 + w ^ 2) % m :=
  (((Nat.mod_modEq z m).pow 4).mul_left 11).add ((Nat.mod_modEq w m).pow 2)

private theorem test4 : ∀ z w : Fin 4,
    (11 * z.val ^ 4 + w.val ^ 2) % 4 = 0 ↔ z.val % 2 = w.val % 2 := by decide +kernel

private theorem test3 : ∀ z w : Fin 3,
    (11 * z.val ^ 4 + w.val ^ 2) % 3 = 0 ↔ (z.val = 0 ↔ w.val = 0) := by decide +kernel

private theorem test5 : ∀ z w : Fin 5,
    (11 * z.val ^ 4 + w.val ^ 2) % 5 = 0 ↔
    ((z.val = 0 ∧ w.val = 0) ∨ (z.val ≠ 0 ∧ (w.val = 2 ∨ w.val = 3))) := by decide +kernel

theorem exactDivisibility (z w : Nat) :
    60 ∣ 11 * z ^ 4 + w ^ 2 ↔ localConstraints z w := by
  have p4 := test4 ⟨z % 4, by omega⟩ ⟨w % 4, by omega⟩
  change (11 * (z % 4) ^ 4 + (w % 4) ^ 2) % 4 = 0 ↔ (z % 4) % 2 = (w % 4) % 2 at p4
  rw [residue, Nat.mod_mod_of_dvd z (by decide : 2 ∣ 4),
    Nat.mod_mod_of_dvd w (by decide : 2 ∣ 4), ← Nat.dvd_iff_mod_eq_zero] at p4
  have p3 := test3 ⟨z % 3, by omega⟩ ⟨w % 3, by omega⟩
  change (11 * (z % 3) ^ 4 + (w % 3) ^ 2) % 3 = 0 ↔ (z % 3 = 0 ↔ w % 3 = 0) at p3
  rw [residue, ← Nat.dvd_iff_mod_eq_zero] at p3
  have p5 := test5 ⟨z % 5, by omega⟩ ⟨w % 5, by omega⟩
  change (11 * (z % 5) ^ 4 + (w % 5) ^ 2) % 5 = 0 ↔
    ((z % 5 = 0 ∧ w % 5 = 0) ∨ (z % 5 ≠ 0 ∧ (w % 5 = 2 ∨ w % 5 = 3))) at p5
  rw [residue, ← Nat.dvd_iff_mod_eq_zero] at p5
  unfold localConstraints
  rw [← p4, ← p3, ← p5]
  constructor
  · intro h
    exact ⟨(show 4 ∣ 60 by decide).trans h, (show 3 ∣ 60 by decide).trans h,
      (show 5 ∣ 60 by decide).trans h⟩
  · rintro ⟨h4, h3, h5⟩
    have prod := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3 h5
    exact (show Nat.Coprime 4 (3 * 5) by decide).mul_dvd_of_dvd_of_dvd h4 prod

private theorem moduloEleven : ∀ y w : Fin 11,
    (60 * y.val ^ 2 + w.val ^ 2) % 11 = 0 → y.val = 0 ∧ w.val = 0 := by decide +kernel

private theorem forbiddenResidues : ∀ z : Fin 11,
    z.val ^ 4 % 11 ∈ ([0,1,3,4,5,9] : List Nat) := by decide +kernel

theorem obstructionAtZero {n y z w : Nat}
    (hn : n % 121 ∈ ([22, 66, 77, 88, 110] : List Nat)) :
    60 * n ≠ 60 * y ^ 2 + 11 * z ^ 4 + w ^ 2 := by
  intro h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
  have q : (60 * y ^ 2 + w ^ 2) % 11 = 0 := by omega
  have eq : (60 * (y % 11) ^ 2 + (w % 11) ^ 2) % 11 = (60 * y ^ 2 + w ^ 2) % 11 :=
    (((Nat.mod_modEq y 11).pow 2).mul_left 60).add ((Nat.mod_modEq w 11).pow 2)
  obtain ⟨hy, hw⟩ := moduloEleven ⟨y % 11, by omega⟩ ⟨w % 11, by omega⟩ (eq.trans q)
  have dy : 11 ∣ y := Nat.dvd_iff_mod_eq_zero.mpr hy
  have dw : 11 ∣ w := Nat.dvd_iff_mod_eq_zero.mpr hw
  have hy2 : y ^ 2 % 121 = 0 := Nat.dvd_iff_mod_eq_zero.mp (by
    simpa [Nat.pow_two] using Nat.mul_dvd_mul dy dy : 121 ∣ y ^ 2)
  have hw2 : w ^ 2 % 121 = 0 := Nat.dvd_iff_mod_eq_zero.mp (by
    simpa [Nat.pow_two] using Nat.mul_dvd_mul dw dw : 121 ∣ w ^ 2)
  have found := forbiddenResidues ⟨z % 11, by omega⟩
  change ((z % 11) ^ 4) % 11 ∈ ([0,1,3,4,5,9] : List Nat) at found
  rw [show ((z % 11) ^ 4) % 11 = (z ^ 4) % 11 from (Nat.mod_modEq z 11).pow 4] at found
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at found
  omega

end SunSixty
