import Evaluation

/-! The common tuple in Section 6. Each module may have its own field. -/

noncomputable section
namespace Interference
open Module LinearMap
open scoped Classical

variable {ι P V : Type} [Fintype ι] [Fintype P]
  (A : Type) [Ring A] (F T : ι → Type) [∀ i, Field (F i)] [∀ i, AddCommGroup (T i)]
  [∀ i, Module A (T i)] [∀ i, Module (F i) (T i)] [∀ i, SMulCommClass A (F i) (T i)]
  [∀ i, Module.Finite (F i) (T i)]
  [AddCommGroup V] [Module A V] [Module ℝ V]
  (L : (P → V) →ₗ[ℝ] V) (U : Submodule ℝ V)

/-- One slot for each basis element of each receiver space. -/
abbrev Slots := Σ i, Fin (finrank (F i) (receiver A (F i) (T i) L U))

abbrev Assembly := (s : Slots A F T L U) → T s.1

def tuple (p : P) : Assembly A F T L U :=
  fun s => (finBasis (F s.1) (receiver A (F s.1) (T s.1) L U) s.2).val p

/-- After any module map into V, the tuple has received image in U. -/
theorem tuple_received (g : Assembly A F T L U →ₗ[A] V) :
    L (fun p => g (tuple A F T L U p)) ∈ U := by
  let M := fun s : Slots A F T L U => T s.1
  let f := fun s => g.comp (LinearMap.single A M s)
  let y : Slots A F T L U → P → V := fun s p => f s (tuple A F T L U p s)
  have h : (fun p => g (tuple A F T L U p)) = ∑ s, y s := by
    funext p
    rw [Finset.sum_apply]
    change g _ = ∑ s, g (Pi.single s (tuple A F T L U p s))
    rw [← map_sum, LinearMap.sum_single_apply M]
  rw [h, map_sum]
  apply U.sum_mem
  intro s _
  exact (finBasis (F s.1) (receiver A (F s.1) (T s.1) L U) s.2).property (f s)

/-- One and the same tuple recovers all receiver spaces simultaneously. -/
theorem evaluation_range (i : ι) :
    range (evaluate A (F i) (T i) (tuple A F T L U)) = receiver A (F i) (T i) L U := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩ g
    exact tuple_received A F T L U (g.comp f)
  · let Kᵢ := receiver A (F i) (T i) L U
    let b := finBasis (F i) Kᵢ
    change Kᵢ ≤ _
    rw [← Kᵢ.map_subtype_top, ← b.span_eq, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨j,rfl⟩, rfl⟩
    exact ⟨LinearMap.proj (φ := fun s : Slots A F T L U => T s.1) ⟨i,j⟩, rfl⟩

variable [∀ i, Module.Finite A (T i)]

theorem evaluation_dimension (i : ι) :
    finrank (F i) (receiver A (F i) (T i) L U) +
      finrank (F i) ((Assembly A F T L U ⧸ Submodule.span A (Set.range (tuple A F T L U)))
        →ₗ[A] T i) = finrank (F i) (Assembly A F T L U →ₗ[A] T i) := by
  rw [← evaluation_range A F T L U i]
  exact eval_dimension A (F i) (T i) _

/-- The weighted Hom dimension function in the character expansion. -/
def character (c : ι → ℝ) (W : Type) [AddCommGroup W] [Module A W] : ℝ :=
  ∑ i, c i * finrank (F i) (W →ₗ[A] T i)

/-- Section 6, equation (evaluation), for the character given by any weights.
This construction requires no indecomposability or sign condition. -/
theorem evaluation (c : ι → ℝ) :
    character A F T c (Assembly A F T L U) -
    character A F T c (Assembly A F T L U ⧸ Submodule.span A (Set.range (tuple A F T L U))) =
      ∑ i, c i * finrank (F i) (receiver A (F i) (T i) L U) := by
  unfold character
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← evaluation_dimension A F T L U i, Nat.cast_add, mul_add, add_sub_cancel_right]

end Interference

#print axioms Interference.tuple_received
#print axioms Interference.evaluation_range
#print axioms Interference.evaluation
