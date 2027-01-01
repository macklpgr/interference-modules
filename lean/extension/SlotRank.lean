import BoxDimension
import Evaluation
import Mathlib.Tactic.Linarith

/-! The no-shrinking hypothesis in the simultaneous construction (Section 8). -/

noncomputable section
namespace Interference
open Module LinearMap

section Estimates

variable {M ι : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
  [Fintype ι] {T : ι → Type} [∀ i, AddCommGroup (T i)] [∀ i, Module ℚ (T i)]

/-- Bound the dimension by the sum over the grouped slot projections. -/
theorem slots_le (b : ι → ℕ) (π : ∀ i, Fin (b i) → M →ₗ[ℚ] T i)
    (hi : ∀ x, (∀ i j, π i j x = 0) → x = 0) (J : Submodule ℚ M)
    (d : ι → ℕ) (hd : ∀ i j, finrank ℚ (J.map (π i j)) ≤ d i) :
    finrank ℚ J ≤ ∑ i, b i * d i := by
  let g (i : ι) (j : Fin (b i)) : J →ₗ[ℚ] J.map (π i j) :=
    ((π i j).comp J.subtype).codRestrict _ fun x => ⟨x, x.property, rfl⟩
  let G := LinearMap.pi fun i => LinearMap.pi (g i)
  have hin : Function.Injective G := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact hi x (fun i j => congrArg Subtype.val (congrFun (congrFun hx i) j))
  have h := finrank_le_finrank_of_injective hin
  rw [finrank_pi_fintype] at h
  apply h.trans
  apply Finset.sum_le_sum
  intro i _
  rw [finrank_pi_fintype]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hd i j)

/-- A basis of intertwiners suffices in the definition of the test. -/
theorem test_on_generators {A F T V P κ : Type} [Ring A] [Field F]
    [AddCommGroup T] [Module A T] [Module F T] [SMulCommClass A F T]
    [AddCommGroup V] [Module A V] [Module ℝ V] [SMulCommClass A ℝ V]
    (L : (P → V) →ₗ[ℝ] V) (U : Submodule ℝ V) (f : κ → T →ₗ[A] V)
    (hf : Submodule.span ℝ (Set.range f) = ⊤) (x : P → T)
    (hx : ∀ k, L (fun p => f k (x p)) ∈ U) : x ∈ receiver A F T L U := by
  intro g
  have hg : g ∈ Submodule.span ℝ (Set.range f) := by rw [hf]; exact Submodule.mem_top
  let e : (T →ₗ[A] V) →ₗ[ℝ] V := L.comp (evaluate A ℝ V x)
  have h : Submodule.span ℝ (Set.range f) ≤ U.comap e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact hx k
  exact h hg

end Estimates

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

/-- At one receiver let J be any rational subspace of the message domain.
Every finite-dimensional rational Y containing the outputs from J, even
just the individually activated coefficients, has dimension at least dim J.
The index i runs over participating module types, j over repeated slots. -/
theorem rank_hypothesis {κ β : ι → Type}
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
    (J : Submodule ℚ M) (Y : Submodule ℚ V) [FiniteDimensional ℚ Y]
    (active : ∀ i j k, ∀ x ∈ J, ∀ w ∈ W,
      w • L i (fun p => f i k (π i j x p)) ∈ Y) :
    finrank ℚ J ≤ finrank ℚ Y := by
  let σ := Σ i, Fin (b i) × κ i × J
  let v : σ → V := fun s =>
    L s.1 (fun p => f s.1 s.2.2.1 (π s.1 s.2.1 s.2.2.2 p))
  let U := Submodule.span ℝ (Set.range v)
  let K := fun i => receiver (A i) (F i) (T i) (L i) U
  have hu : finrank ℚ W * finrank ℝ U ≤ finrank ℚ Y :=
    copies_dimension W v Y (fun ⟨i,j,k,x⟩ => active i j k x x.property)
  have hl : finrank ℚ J ≤ ∑ i, b i * (finrank ℚ (E i) * finrank (F i) (K i)) := by
    refine slots_le b π hi J _ fun i j => ?_
    apply box_dimension (E i) (C i) (sep i) (K i)
    · rintro _ ⟨x,hx,rfl⟩
      apply test_on_generators (L i) U (f i) (hf i)
      exact fun k => Submodule.subset_span ⟨⟨i,j,k,⟨x,hx⟩⟩,rfl⟩
    · rintro _ ⟨x,_,rfl⟩
      exact box i j x
  refine hl.trans (le_trans ?_ hu)
  have h : ∑ i, (b i : ℝ) * (finrank ℚ (E i) * (finrank (F i) (K i) : ℝ)) ≤
      (finrank ℚ W : ℝ) * finrank ℝ U := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (budget U) (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (alloc i) (Nat.cast_nonneg _)
  exact_mod_cast h

end Construction
end Interference

#print axioms Interference.rank_hypothesis
