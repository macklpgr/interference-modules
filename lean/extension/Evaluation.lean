import ReceiverSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! Evaluation at a tuple and adding its entries as relations. -/

noncomputable section
namespace Interference
open Module LinearMap

variable (A F : Type) [Ring A] [Field F] (T : Type) [AddCommGroup T]
  [Module A T] [Module F T] [SMulCommClass A F T]
  {P V W : Type} [AddCommGroup V] [Module A V] [Module ℝ V]
  [AddCommGroup W] [Module A W]

/-- The receiver test for a block L with argument set P. -/
def receiver (L : (P → V) →ₗ[ℝ] V) (U : Submodule ℝ V) : Submodule F (P → T) where
  carrier := {z | ∀ f : T →ₗ[A] V, L (fun p => f (z p)) ∈ U}
  zero_mem' := by
    intro f
    simpa only [Pi.zero_apply, map_zero] using
      (show L (fun _ => 0) ∈ U by rw [show (fun _ : P => (0 : V)) = 0 from rfl, map_zero]
                                  exact U.zero_mem)
  add_mem' := by
    intro x y hx hy f
    simp only [Pi.add_apply, map_add]
    exact (map_add L (fun p => f (x p)) (fun p => f (y p))).symm ▸ U.add_mem (hx f) (hy f)
  smul_mem' := by
    intro r x hx f
    exact hx (f.comp (r • LinearMap.id))

def evaluate (z : P → W) : (W →ₗ[A] T) →ₗ[F] (P → T) where
  toFun f p := f (z p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hom_finite (W : Type) [AddCommGroup W] [Module A W]
    [Module.Finite A W] [Module.Finite F T] : Module.Finite F (W →ₗ[A] T) := by
  obtain ⟨_,s,hs⟩ := Module.Finite.exists_fin (R := A) (M := W)
  apply Module.Finite.of_injective (evaluate A F T s)
  exact fun _ _ h => LinearMap.ext_on_range hs (congrFun h)

/-- The kernel consists exactly of the maps descending to the quotient. -/
theorem eval_nullity (z : P → W) :
    finrank F (ker (evaluate A F T z)) =
    finrank F ((W ⧸ Submodule.span A (Set.range z)) →ₗ[A] T) := by
  let S := Submodule.span A (Set.range z)
  let pull := S.mkQ.lcomp F T
  have hi : Function.Injective pull := by
    intro f g h
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := S.mkQ_surjective x
    exact DFunLike.congr_fun h w
  have hk : ker (evaluate A F T z) = range pull := by
    apply le_antisymm
    · intro f hf
      have h : S ≤ ker f := by
        apply Submodule.span_le.mpr
        rintro _ ⟨p, rfl⟩
        exact congrFun (mem_ker.mp hf) p
      exact ⟨S.liftQ f h, S.liftQ_mkQ f h⟩
    · rintro _ ⟨f, rfl⟩
      apply mem_ker.mpr
      funext p
      change f (S.mkQ (z p)) = 0
      have h : z p ∈ S := Submodule.subset_span (Set.mem_range_self p)
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr h, map_zero]
  rw [hk, finrank_range_of_inj hi]

theorem eval_dimension [Module.Finite A W] [Module.Finite F T] (z : P → W) :
    finrank F (range (evaluate A F T z)) +
      finrank F ((W ⧸ Submodule.span A (Set.range z)) →ₗ[A] T) =
      finrank F (W →ₗ[A] T) := by
  let _ := hom_finite A F T W
  rw [← eval_nullity A F T z]
  exact (evaluate A F T z).finrank_range_add_finrank_ker

end Interference
