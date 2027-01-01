import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic

/-! The receiver space for two arguments belonging to one component. -/

noncomputable section
namespace Interference

variable (A F : Type) [Ring A] [Field F] (T : Type) [AddCommGroup T]
  [Module A T] [Module F T] [SMulCommClass F A T]
  {V : Type} [AddCommGroup V] [Module A V] [Module ℝ V]

/-- The two arguments are tested by the same module homomorphism.
No compatibility between the actions of F and ℝ on the output is required. -/
def K (D : Module.End ℝ V) (U : Submodule ℝ V) : Submodule F (T × T) where
  carrier := {z | ∀ f : T →ₗ[A] V, f z.1 + D (f z.2) ∈ U}
  zero_mem' := by
    intro f
    simp
  add_mem' := by
    intro x y hx hy f
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    rw [add_add_add_comm]
    exact U.add_mem (hx f) (hy f)
  smul_mem' := by
    intro r x hx f
    exact hx (f.comp (DistribSMul.toLinearMap A T r))

end Interference
