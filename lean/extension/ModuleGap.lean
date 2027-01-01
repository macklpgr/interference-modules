import AntennaModules

/-! The mass equation forces an excess of at least one half on the line. -/

noncomputable section
namespace Interference.Antenna
open Module

/-- Even allowing arbitrary finite lists of modules cannot fix the budget. -/
theorem weighted_gap {ι : Type} [Fintype ι] (T : ι → Type)
    [∀ i, AddCommGroup (T i)] [∀ i, Module A (T i)] [∀ i, Module ℚ (T i)]
    [∀ i, IsScalarTower ℚ A (T i)] [∀ i, FiniteDimensional ℚ (T i)]
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (mass : ∑ i, c i * finrank ℚ (T i) = 1) :
    (finrank ℝ line : ℝ) + 1/2 ≤ ∑ i, c i * finrank ℚ (testSpace (T i)) := by
  have step (i : ι) :
      3 * (c i * finrank ℚ (T i)) ≤ 2 * (c i * finrank ℚ (testSpace (T i))) := by
    have h : 3 * (finrank ℚ (T i) : ℝ) ≤ 2 * finrank ℚ (testSpace (T i)) := by
      exact_mod_cast dim_bound (T i)
    linarith only [mul_le_mul_of_nonneg_left h (hc i)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [← Finset.mul_sum, ← Finset.mul_sum, mass] at h
  rw [dimLine, Nat.cast_one]
  linarith only [h]

/-- The full test with the two chain modules already fails at receiver one. -/
theorem module_failure :
    ¬ ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      c₁ * finrank ℚ ℚ + c₂ * finrank ℚ A = 1 ∧
      ∀ U : Submodule ℝ V,
        c₁ * finrank ℚ (K A ℚ ℚ (direct 1) U) +
        c₂ * finrank ℚ (K A ℚ A (direct 1) U) ≤ finrank ℝ U := by
  rintro ⟨c₁,c₂,h₁,_,hm,hb⟩
  have h : c₁ * finrank ℚ (testSpace ℚ) + c₂ * finrank ℚ (testSpace A) ≤
      finrank ℝ line := hb line
  rw [simple_dimension, regular_dimension, dimLine] at h
  rw [finrank_self, dimA] at hm
  push_cast at h hm
  linarith

end Interference.Antenna

#print axioms Interference.Antenna.dim_test
#print axioms Interference.Antenna.weighted_gap
#print axioms Interference.Antenna.module_failure
