import BlockRanks
import ChainTypes
import ModuleGap
import MimoEntropy

/-! Proposition 6 with the finite-entropy region of the released supplement. -/

noncomputable section
namespace Interference.Antenna
open Module LinearMap

/-- The total signals and interference terms in the entropy calculation
are the ones from the algebraic example. -/
theorem signals {Ω : Type} (x y z : Ω → V) (i : Ω) :
    Mimo.plus y z i = y i + z i ∧
    Mimo.plus x z i = x i + z i ∧
    Mimo.skew x y i = x i + cross (y i) ∧
    Mimo.first x y z i = direct 1 (x i) + (y i + z i) ∧
    Mimo.out y (Mimo.plus x z) i = direct (Real.sqrt 2) (y i) + (x i + z i) ∧
    Mimo.out z (Mimo.skew x y) i = direct (Real.sqrt 2) (z i) + (x i + cross (y i)) := by
  simp [Mimo.plus, Mimo.skew, Mimo.first, Mimo.out, direct_apply, cross_apply,
    Prod.ext_iff, sub_eq_add_neg, add_assoc]

/-- All three conclusions. The rank inequality also holds with arbitrary
real lower diagonal entry t. Receiver one suffices to rule out the weights. -/
theorem propositionSix :
    (∀ (t : ℝ) (E : Blocks), E * E = E →
      finrank ℝ (range (block E)) ≤ 2 * finrank ℝ (range ((receive t).comp (block E)))) ∧
    (¬ ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      c₁ * finrank ℚ ℚ + c₂ * finrank ℚ A = 1 ∧
      ∀ U : Submodule ℝ V,
        c₁ * finrank ℚ (K A ℚ ℚ (direct 1) U) +
        c₂ * finrank ℚ (K A ℚ A (direct 1) U) ≤ finrank ℝ U) ∧
    (∀ d : Mimo.Rates, d ∈ Mimo.bitRegion → d.1 + d.2.1 + d.2.2 ≤ 74/27) :=
  ⟨idempotent_rank, module_failure, fun _ => Mimo.sum_dof⟩

end Interference.Antenna

#print axioms Interference.Antenna.generated
#print axioms Interference.Antenna.act_injective
#print axioms Interference.Antenna.inverse_closed
#print axioms Interference.Antenna.projection_closed
#print axioms Interference.Antenna.noncommuting
#print axioms Interference.Antenna.regular_type
#print axioms Interference.Antenna.simple_type
#print axioms Interference.Antenna.distinct_types
#print axioms Interference.Antenna.signals
#print axioms Interference.Antenna.propositionSix
