import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

namespace SunSixty

def Exact (a n x y z w : Nat) : Prop :=
  60 * n = 60 * (a * x ^ 8 + y ^ 2) + 11 * z ^ 4 + w ^ 2

def residual (a n x y z : Nat) : Nat :=
  60 * n - (60 * (a * x ^ 8 + y ^ 2) + 11 * z ^ 4)

private def no_small_x (a n : Nat) : Prop :=
  ∀ x : Fin 2, ∀ y : Fin 42, ∀ z : Fin 10,
    ¬ Exact a n x.val y.val z.val (Nat.sqrt (residual a n x.val y.val z.val))

private theorem no_small_1 : no_small_x 1 716 := by
  unfold no_small_x Exact residual
  decide +kernel

private theorem no_small_2 : no_small_x 2 926 := by
  unfold no_small_x Exact residual
  decide +kernel

private theorem no_small_5 : no_small_x 5 1722 := by
  unfold no_small_x Exact residual
  decide +kernel

private theorem threshold {a n : Nat} (bounded : n ≤ 1722)
    (no_small : no_small_x a n) (x y z w : Nat) (equation : Exact a n x y z w) : 2 ≤ x := by
  by_contra hx
  have hx : x < 2 := Nat.lt_of_not_ge hx
  have hy : y < 42 := by
    by_contra! large
    have lower := Nat.pow_le_pow_left large 2
    unfold Exact at equation
    omega
  have hz : z < 10 := by
    by_contra! large
    have lower := Nat.pow_le_pow_left large 4
    unfold Exact at equation
    omega
  have matched : residual a n x y z = w ^ 2 := by unfold residual Exact at *; omega
  have seen := no_small ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  change ¬ Exact a n x y z (Nat.sqrt (residual a n x y z)) at seen
  rw [matched, Nat.sqrt_eq'] at seen
  exact seen equation

theorem need_x_at_least_two (a n x y z w : Nat)
    (sample : (a,n) ∈ ([(1,716),(2,926),(5,1722)] : List (Nat × Nat)))
    (equation : Exact a n x y z w) : 2 ≤ x := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at sample
  rcases sample with case1 | case2 | case5
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj case1
    exact threshold (by decide) no_small_1 x y z w equation
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj case2
    exact threshold (by decide) no_small_2 x y z w equation
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj case5
    exact threshold (by decide) no_small_5 x y z w equation

theorem x_two_attains :
    Exact 1 716 2 7 1 157 ∧ Exact 2 926 2 3 3 153 ∧ Exact 5 1722 2 1 7 7 := by
  unfold Exact
  decide

end SunSixty
