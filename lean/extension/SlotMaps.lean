import SlotRank

/-! Explicit rational families of seed maps. -/

noncomputable section
namespace Interference
open Module LinearMap

section Family

variable {ρ D M V : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup D] [Module ℚ D]

/-- Rational span of all outputs of J as the parameters vary. -/
def outputs (S : D →ₗ[ℚ] M →ₗ[ℚ] V) (J : Submodule ℚ M) :=
  Submodule.span ℚ (Set.range fun z : D × J => S z.1 z.2)

/-- A pair of bases suffices, even for an ambient space of infinite rational rank. -/
theorem outputs_finite [FiniteDimensional ℚ D] [FiniteDimensional ℚ M]
    (S : D →ₗ[ℚ] M →ₗ[ℚ] V) (J : Submodule ℚ M) : FiniteDimensional ℚ (outputs S J) := by
  let a := finBasis ℚ D
  let b := finBasis ℚ J
  let g := fun z : Fin (finrank ℚ D) × Fin (finrank ℚ J) => S (a z.1) (b z.2)
  let B := Submodule.span ℚ (Set.range g)
  have hf : FiniteDimensional ℚ B := Module.Finite.span_of_finite ℚ (Set.finite_range g)
  have hs : outputs S J ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨d,x⟩,rfl⟩
    change S d x ∈ B
    rw [← a.sum_repr d, map_sum, LinearMap.sum_apply]
    apply B.sum_mem
    intro i _
    rw [map_smul, LinearMap.smul_apply]
    apply B.smul_mem
    rw [← b.sum_repr x, Submodule.coe_sum, map_sum]
    apply B.sum_mem
    intro j _
    rw [Submodule.coe_smul, map_smul]
    apply B.smul_mem
    exact Submodule.subset_span ⟨(i,j),rfl⟩
  exact Module.Finite.of_injective (Submodule.inclusion hs) (Submodule.inclusion_injective hs)

variable [Module ℝ V] [IsScalarTower ℚ ℝ V] [Fintype ρ]

def combine (W : Submodule ℚ ℝ) (s : ρ → M →ₗ[ℚ] V) :
    (ρ → W) →ₗ[ℚ] M →ₗ[ℚ] V where
  toFun w := ∑ i, (w i : ℝ) • s i
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [smul_assoc, Finset.smul_sum]

omit [IsScalarTower ℚ ℝ V] in
theorem activate (W : Submodule ℚ ℝ) (s : ρ → M →ₗ[ℚ] V) (J : Submodule ℚ M)
    (i : ρ) (x : M) (hx : x ∈ J) (w : ℝ) (hw : w ∈ W) :
    w • s i x ∈ outputs (combine W s) J := by
  classical
  apply Submodule.subset_span
  refine ⟨(fun j => if j = i then ⟨w,hw⟩ else 0, ⟨x,hx⟩), ?_⟩
  change (∑ j, ((if j = i then (⟨w,hw⟩ : W) else 0 : W) : ℝ) • s j) x = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

end Family

/-- A single coefficient multiplies one intertwiner applied to every
argument of a grouped slot, including when both arguments are present. -/
def seed {M A T V P : Type} [Ring A] [AddCommGroup M] [Module ℚ M]
    [AddCommGroup T] [Module ℚ T] [Module A T] [AddCommGroup V] [Module A V]
    [Module ℝ V] [Module ℚ V] (L : (P → V) →ₗ[ℝ] V) (f : T →ₗ[A] V)
    (π : M →ₗ[ℚ] (P → T)) : M →ₗ[ℚ] V where
  toFun x := L (fun p => f (π x p))
  map_add' x y := by
    simp only [map_add, Pi.add_apply]
    exact map_add L (fun p => f (π x p)) (fun p => f (π y p))
  map_smul' q x := by
    simp only [map_smul, Pi.smul_apply, map_rat_smul, RingHom.id_apply]
    exact map_rat_smul L q (fun p => f (π x p))

section Construction

variable {ι V M : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] [Module ℚ V]
  [IsScalarTower ℚ ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
  (A F T P : ι → Type) [∀ i, Ring (A i)] [∀ i, Field (F i)]
  [∀ i, Module ℚ (F i)] [∀ i, AddCommGroup (T i)] [∀ i, Module ℚ (T i)]
  [∀ i, Module (A i) (T i)] [∀ i, Module (F i) (T i)]
  [∀ i, SMulCommClass (A i) (F i) (T i)] [∀ i, Module (A i) V]
  [∀ i, SMulCommClass (A i) ℝ V] [∀ i, Fintype (P i)]
  [∀ i, FiniteDimensional (F i) (T i)]

/-- Section 8, the hypothesis of Lemma 4 for the actual parameterized family. -/
theorem no_shrinking {κ β : ι → Type} [∀ i, Fintype (κ i)]
    (L : ∀ i, (P i → V) →ₗ[ℝ] V)
    (f : ∀ i, κ i → T i →ₗ[A i] V)
    (hf : ∀ i, Submodule.span ℝ (Set.range (f i)) = ⊤)
    (C : ∀ i, β i → (P i → T i) →ₗ[F i] F i)
    (sep : ∀ i x, (∀ a, C i a x = 0) → x = 0)
    (E : ∀ i, Submodule ℚ (F i)) [∀ i, FiniteDimensional ℚ (E i)]
    (W : Submodule ℚ ℝ) [FiniteDimensional ℚ W]
    (b : ι → ℕ) (c : ι → ℝ)
    (alloc : ∀ i, (b i : ℝ) * finrank ℚ (E i) ≤ finrank ℚ W * c i)
    (budget : ∀ U : Submodule ℝ V,
      ∑ i, c i * finrank (F i) (receiver (A i) (F i) (T i) (L i) U) ≤ finrank ℝ U)
    (π : ∀ i, Fin (b i) → M →ₗ[ℚ] (P i → T i))
    (hi : ∀ x, (∀ i j, π i j x = 0) → x = 0)
    (box : ∀ i j x a, C i a (π i j x) ∈ E i)
    (J : Submodule ℚ M) :
    finrank ℚ J ≤ finrank ℚ (outputs (combine W
      (fun s : Σ i, Fin (b i) × κ i => seed (L s.1) (f s.1 s.2.2) (π s.1 s.2.1))) J) := by
  let g := fun s : Σ i, Fin (b i) × κ i => seed (L s.1) (f s.1 s.2.2) (π s.1 s.2.1)
  let _ := outputs_finite (combine W g) J
  apply rank_hypothesis A F T P L f hf C sep E W b c alloc budget π hi box J
  intro i j k x hx w hw
  exact activate W g J ⟨i,j,k⟩ x hx w hw

end Construction
end Interference

#print axioms Interference.outputs_finite
#print axioms Interference.no_shrinking
