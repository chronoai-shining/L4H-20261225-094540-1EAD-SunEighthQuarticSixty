import SixtyFinite00
import SixtyFinite01
import SixtyFinite02

namespace SunSixtyFinite

theorem sharp_range {a : ℕ} (ha : a ∈ ([1, 2, 5] : List ℕ)) (n : ℕ) (hn : n ≤ 10000000) :
    ∃ x y z w : ℕ, x ≤ 2 ∧ 60 * n = 60 * (a * x ^ 8 + y ^ 2) + 11 * z ^ 4 + w ^ 2 := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact case0 n hn
  · exact case1 n hn
  · exact case2 n hn

end SunSixtyFinite

#print axioms SunSixtyFinite.sharp_range
