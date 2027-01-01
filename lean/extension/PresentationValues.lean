import ExactEntropy

/-! Independence of presentation and the value of a free generator. -/

noncomputable section
namespace Interference
open Module LinearMap Filter Topology Mimo

variable {A V W Y : Type} [Ring A] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup Y] [Module A Y] {p q : ℕ}

theorem remaining_zero (X : Inputs A V p) :
    remaining X (0 : (Fin p → A) →ₗ[A] Y) = 0 := by
  apply sub_eq_zero.mpr
  apply X.law.equal
  intro i j
  constructor
  · exact fun h => congrArg (relations (0 : (Fin p → A) →ₗ[A] Y)) h
  · intro h
    apply LinearMap.ext
    intro v
    exact DFunLike.congr_fun h ⟨v,rfl⟩

theorem value_of_surjection (N : ℕ → ℝ) (hn : ∀ n, 0 < N n) (X : ∀ q, ℕ → Inputs A V q)
    (hm : SmallMasks N X)
    {π : (Fin p → A) →ₗ[A] Y} {σ : (Fin q → A) →ₗ[A] W}
    (hp : Function.Surjective π) (hs : Function.Surjective σ)
    (f : W →ₗ[A] Y) (hf : Function.Surjective f)
    {a b : ℝ} (ha : Value N X σ a) (hb : Value N X π b) : 0 ≤ b ∧ b ≤ a := by
  have hz : Value N X ((0 : Y →ₗ[A] Y).comp π) 0 := by
    simp only [Value, zero_comp, remaining_zero, zero_div]
    exact tendsto_const_nhds
  have he := exact_value N hn X hm hp hs f _ (by rw [ker_zero, range_eq_top.mpr hf]) ha hb hz
  rwa [sub_zero] at he

/-- Change the number of generators and the presentation, even through
an isomorphic copy of the module. Both limits are taken on the same sequence. -/
theorem presentation_independent (N : ℕ → ℝ) (hn : ∀ n, 0 < N n)
    (X : ∀ q, ℕ → Inputs A V q) (hm : SmallMasks N X)
    {π : (Fin p → A) →ₗ[A] Y} {σ : (Fin q → A) →ₗ[A] W}
    (hp : Function.Surjective π) (hs : Function.Surjective σ)
    (e : W ≃ₗ[A] Y) {a b : ℝ} (ha : Value N X σ a) (hb : Value N X π b) : a = b :=
  le_antisymm
    (value_of_surjection N hn X hm hs hp e.symm.toLinearMap e.symm.surjective hb ha).2
    (value_of_surjection N hn X hm hp hs e.toLinearMap e.surjective ha hb).2

theorem free_value (N : ℕ → ℝ) (X : ∀ q, ℕ → Inputs A V q) {h : ℝ}
    (hx : Tendsto (fun n => (X 1 n).H / N n) atTop (𝓝 h)) :
    Value N X (LinearMap.proj 0 : (Fin 1 → A) →ₗ[A] A) h := by
  let π : (Fin 1 → A) →ₗ[A] A := LinearMap.proj 0
  have hr (n : ℕ) : remaining (X 1 n) π = (X 1 n).H := by
    have he : relations π ∘ (X 1 n).val = fun _ => (0 : ker π →ₗ[A] V) := by
      funext ω
      apply LinearMap.ext
      rintro ⟨v,hv⟩
      change (X 1 n).val ω v = 0
      have hz : v = 0 := by
        funext i
        rw [Subsingleton.elim i 0]
        exact hv
      rw [hz,map_zero]
    rw [remaining, he, Law.const, sub_zero]
  change Tendsto (fun n => remaining (X 1 n) π / N n) _ _
  simp only [hr]
  exact hx

end Interference

#print axioms Interference.exact_finite
#print axioms Interference.exact_value
#print axioms Interference.presentation_independent
#print axioms Interference.free_value
