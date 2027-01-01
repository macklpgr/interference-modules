import AntennaModules

/-! Classification by splitting off a cyclic summand. -/

noncomputable section
namespace Interference.Antenna
open Module DualNumber TrivSqZeroExt LinearMap

/-- Indecomposability in the idempotent endomorphism formulation. -/
def Indecomposable (T : Type) [AddCommGroup T] [Module A T] : Prop :=
  Nontrivial T ∧ ∀ p : End A T, p * p = p → p = 0 ∨ p = 1

theorem regular_type : Indecomposable A := by
  refine ⟨inferInstance, fun p hp => ?_⟩
  have he (a : A) : p a = a * p 1 := by
    simpa only [smul_eq_mul, mul_one] using (map_smul p a (1 : A))
  have h : p 1 * p 1 = p 1 := by
    rw [← he, ← mul_apply_eq_comp, hp]
  have hd : p 1 = 0 ∨ p 1 = 1 := by
    rcases unit_or_square_zero (p 1) with hu | hz
    · exact Or.inr (hu.mul_right_cancel (h.trans (one_mul _).symm))
    · exact Or.inl (h.symm.trans hz)
  rcases hd with hz | hz
  · left
    exact LinearMap.ext fun a => by rw [he, hz, mul_zero]; rfl
  · right
    exact LinearMap.ext fun a => by rw [he, hz, mul_one]; rfl

theorem simple_type : Indecomposable ℚ := by
  refine ⟨inferInstance, fun p hp => ?_⟩
  have he (a : ℚ) : p a = a * p 1 := by
    have e := map_smul p (algebraMap ℚ A a) (1 : ℚ)
    change p (a * 1) = a * p 1 at e
    rwa [mul_one] at e
  have h : p 1 * p 1 = p 1 := by
    rw [← he, ← mul_apply_eq_comp, hp]
  have hd : p 1 = 0 ∨ p 1 = 1 := by
    simpa only [mul_eq_zero, sub_eq_zero] using
      (show p 1 * (p 1 - 1) = 0 by rw [mul_sub, h, mul_one, sub_self])
  rcases hd with hz | hz
  · left
    exact LinearMap.ext fun a => by rw [he, hz, mul_zero]; rfl
  · right
    exact LinearMap.ext fun a => by rw [he, hz, mul_one]; rfl

theorem distinct_types : ¬ Nonempty (ℚ ≃ₗ[A] A) := by
  rintro ⟨e⟩
  obtain ⟨x,hx⟩ := e.surjective 1
  have h := map_smul e (ε : A) x
  change e ((0 : ℚ) * x) = (ε : A) * e x at h
  rw [zero_mul, map_zero, hx, mul_one] at h
  have he := congrArg TrivSqZeroExt.snd h
  simp at he

variable {T : Type} [AddCommGroup T] [Module A T]

/-- A nonzero retract of an indecomposable module exhausts it. -/
theorem exhaust (ht : Indecomposable T) {S : Type} [AddCommGroup S] [Module A S]
    [Nontrivial S] (i : S →ₗ[A] T) (r : T →ₗ[A] S) (h : ∀ x, r (i x) = x) :
    Nonempty (T ≃ₗ[A] S) := by
  have hi : Function.Injective i := Function.LeftInverse.injective (g := r) h
  have hp : (i.comp r) * (i.comp r) = i.comp r := by
    apply LinearMap.ext
    intro x
    change i (r (i (r x))) = i (r x)
    rw [h]
  rcases ht.2 _ hp with hz | ho
  · obtain ⟨x,hx⟩ := exists_ne (0 : S)
    have e := DFunLike.congr_fun hz (i x)
    change i (r (i x)) = 0 at e
    rw [h, ← map_zero i] at e
    exact (hx (hi e)).elim
  · have hs : Function.Surjective i := fun x => ⟨r x, DFunLike.congr_fun ho x⟩
    exact ⟨(LinearEquiv.ofBijective i ⟨hi, hs⟩).symm⟩

variable [Module ℚ T] [IsScalarTower ℚ A T]

theorem classify (ht : Indecomposable T) :
    Nonempty (T ≃ₗ[A] ℚ) ∨ Nonempty (T ≃ₗ[A] A) := by
  by_cases hn : ∀ x, N T x = 0
  · left
    let _ := ht.1
    obtain ⟨x,hx⟩ := exists_ne (0 : T)
    obtain ⟨φ,hφ⟩ := Projective.exists_dual_eq_one ℚ hx
    let i : ℚ →ₗ[A] T :=
      { toFun := fun q => q • x
        map_add' := fun a b => add_smul a b _
        map_smul' := by
          intro a q
          change (a.fst * q) • x = a • q • x
          rw [act_expand T, hn, smul_zero, add_zero, mul_smul] }
    let r : T →ₗ[A] ℚ :=
      { toFun := φ
        map_add' := map_add φ
        map_smul' := by
          intro a y
          change φ (a • y) = a.fst * φ y
          rw [act_expand T, hn, smul_zero, add_zero, map_smul, smul_eq_mul] }
    apply exhaust ht i r
    intro q
    change φ (q • x) = q
    rw [map_smul, hφ, smul_eq_mul, mul_one]
  · right
    push Not at hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨φ,hφ⟩ := Projective.exists_dual_eq_one ℚ hx
    let r := prolong T φ
    have hu : (r x).fst ≠ 0 := by
      change φ (N T x) ≠ 0
      rw [hφ]
      exact one_ne_zero
    apply exhaust ht (toSpanSingleton A T ((r x)⁻¹ • x)) r
    intro a
    change r (a • (r x)⁻¹ • x) = a
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, TrivSqZeroExt.inv_mul_cancel hu,
      mul_one]

end Interference.Antenna

#print axioms Interference.Antenna.classify
