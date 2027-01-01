import AdditiveValues

/-! Lemma 3 on arbitrary presentations. A single convergent presentation
per module suffices. -/

noncomputable section
namespace Interference
open Module LinearMap Filter Topology Mimo

variable {A V W Y Z : Type} [Ring A] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup Y] [Module A Y]
  [AddCommGroup Z] [Module A Z] {p q r : ℕ}

theorem compare_presentations {π : (Fin p → A) →ₗ[A] Y} {σ : (Fin q → A) →ₗ[A] W}
    (hp : Function.Surjective π) (hs : Function.Surjective σ) (e : W ≃ₗ[A] Y) :
    ∃ G : (Fin q → A) →ₗ[A] (Fin p → A), ∀ (D : Inputs A V p) (B : Inputs A V q),
      remaining D π ≤ remaining B σ + excess D B G := by
  obtain ⟨G,hg⟩ := Module.projective_lifting_property π (e.toLinearMap.comp σ) hp
  refine ⟨G, fun D B => ?_⟩
  have h := (exact_finite D B hp hs e.toLinearMap (0 : Y →ₗ[A] Y)
    (by rw [ker_zero, range_eq_top.mpr e.surjective]) G hg).2
  rwa [zero_comp, remaining_zero, sub_zero] at h

variable (N : ℕ → ℝ) (hn : ∀ n, 0 < N n) (X : ∀ q, ℕ → Inputs A V q)
  (hm : SmallMasks N X)

include hn hm in
theorem transfer_value {π : (Fin p → A) →ₗ[A] Y} {σ : (Fin q → A) →ₗ[A] W}
    (hp : Function.Surjective π) (hs : Function.Surjective σ)
    (e : W ≃ₗ[A] Y) {a : ℝ} (ha : Value N X σ a) : Value N X π a := by
  obtain ⟨G,hG⟩ := compare_presentations (V := V) hp hs e
  obtain ⟨H,hH⟩ := compare_presentations (V := V) hs hp e.symm
  unfold Value at ha ⊢
  have lo := ha.sub (hm q p H)
  have hi := ha.add (hm p q G)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi ?_ ?_
  · intro n
    simp only [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (hH _ _)) (hn n).le
  · intro n
    simp only [← add_div]
    exact div_le_div_of_nonneg_right (hG _ _) (hn n).le

include hn hm in
theorem exact_sequence {π : (Fin p → A) →ₗ[A] Y} {σ : (Fin q → A) →ₗ[A] W}
    {τ : (Fin r → A) →ₗ[A] Z} (hp : Function.Surjective π) (hs : Function.Surjective σ)
    (ht : Function.Surjective τ) (f : W →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (he : ker g = range f) (hg : Function.Surjective g)
    {a b c : ℝ} (ha : Value N X σ a) (hb : Value N X π b) (hc : Value N X τ c) :
    0 ≤ b - c ∧ b - c ≤ a :=
  exact_value N hn X hm hp hs f g he ha hb
    (transfer_value N hn X hm (π := g.comp π) (hg.comp hp) ht (LinearEquiv.refl A Z) hc)

/-- The samples for a concatenated generator list are independent block
samples, up to a weight-preserving relabeling of the atoms. -/
def ProductSamples (X : ∀ q, ℕ → Inputs A V q) :=
  ∀ p q n, ∃ e : (X (p+q) n).Ω ≃ (independentSum (X p n) (X q n)).Ω,
    (∀ i, (X (p+q) n).law.w i = (independentSum (X p n) (X q n)).law.w (e i)) ∧
    ∀ i, (X (p+q) n).val i = (independentSum (X p n) (X q n)).val (e i)

theorem relabel {D B U : Type} [Fintype D] [Fintype B] (μ : Law D) (ν : Law B)
    (e : D ≃ B) (hw : ∀ i, μ.w i = ν.w (e i)) (x : D → U) (y : B → U)
    (hx : ∀ i, x i = y (e i)) : μ.ent x = ν.ent y := by
  have hh (i) : μ.mass (obs x) i = ν.mass (obs y) (e i) := by
    rw [μ.cells, ν.cells]
    exact Fintype.sum_equiv e _ _ fun j => by rw [hw,hx,hx]
  unfold Law.ent Weights.H
  exact Fintype.sum_equiv e _ _ fun i => by rw [hw,hh]

include hn hm in
theorem direct_sum (hprod : ProductSamples X)
    {π : (Fin p → A) →ₗ[A] Y} {σ : (Fin q → A) →ₗ[A] W}
    {τ : (Fin r → A) →ₗ[A] (Y × W)} (hp : Function.Surjective π)
    (hs : Function.Surjective σ) (ht : Function.Surjective τ)
    {a b : ℝ} (ha : Value N X π a) (hb : Value N X σ b) : Value N X τ (a + b) := by
  apply transfer_value N hn X hm ht (block_surjective hp hs) (LinearEquiv.refl A _)
  have he (n : ℕ) : remaining (X (p+q) n) (blockPresentation π σ) =
      remaining (independentSum (X p n) (X q n)) (blockPresentation π σ) := by
    obtain ⟨e,hw,hx⟩ := hprod p q n
    unfold remaining Draw.H
    exact congrArg₂ (· - ·) (relabel _ _ e hw _ _ hx)
      (relabel _ _ e hw _ _ fun i => congrArg (relations (blockPresentation π σ)) (hx i))
  unfold Value
  simp only [he]
  exact additive_value N X ha hb

end Interference

#print axioms Interference.transfer_value
#print axioms Interference.exact_sequence
#print axioms Interference.direct_sum
