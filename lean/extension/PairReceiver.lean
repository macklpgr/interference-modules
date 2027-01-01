import AntennaExample
import ReceiverEvaluation

/-! Agreement of the two-argument model of Proposition 6 with the
arbitrary-arity receiver used in the general dimension theorems. -/

noncomputable section
namespace Interference.Antenna
open Module

def pairEquiv (F T : Type) [Field F] [AddCommGroup T] [Module F T] :
    (Fin 2 → T) ≃ₗ[F] T × T where
  toFun z := (z 0, z 1)
  invFun y i := if i = 0 then y.1 else y.2
  left_inv z := by funext i; fin_cases i <;> simp
  right_inv y := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def channel (t : ℝ) : (Fin 2 → V) →ₗ[ℝ] V :=
  (receive t).comp (pairEquiv ℝ V).toLinearMap

variable (T : Type) [AddCommGroup T] [Module A T] [Module ℚ T]

def pairTest (t : ℝ) (U : Submodule ℝ V) :
    receiver A ℚ T (channel t) U ≃ₗ[ℚ] K A ℚ T (direct t) U where
  toFun z := ⟨(pairEquiv ℚ T) z, z.property⟩
  invFun y := ⟨(pairEquiv ℚ T).symm y, by
    intro f
    change f (if (0 : Fin 2) = 0 then y.val.1 else y.val.2) +
      direct t (f (if (1 : Fin 2) = 0 then y.val.1 else y.val.2)) ∈ U
    simpa using (show f y.val.1 + direct t (f y.val.2) ∈ U from y.property f)⟩
  left_inv z := Subtype.ext ((pairEquiv ℚ T).symm_apply_apply z)
  right_inv y := Subtype.ext ((pairEquiv ℚ T).apply_symm_apply y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension_at_line [IsScalarTower ℚ A T] [FiniteDimensional ℚ T] :
    finrank ℚ (receiver A ℚ T (channel 1) line) =
      finrank ℚ T + finrank ℚ (LinearMap.ker (N T)) := by
  rw [(pairTest T 1 line).finrank_eq]
  exact dim_test T

end Interference.Antenna

#print axioms Interference.Antenna.dimension_at_line
