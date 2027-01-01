import ReceiverConverse

/-! Entropy lost by a quotient, with coordinate bounds only. -/

noncomputable section
namespace Interference
open Module LinearMap Mimo Filter Topology

variable {V P κ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (coord : κ → V →ₗ[ℝ] ℝ) (sep : ∀ v, (∀ i, coord i v = 0) → v = 0)

include sep in
/-- Each step needs only one original coordinate nonzero on the current kernel. -/
theorem quotient_loss {Ω : Type} [Fintype Ω] (μ : Law Ω) (Y : Ω → V)
    (M : ℝ) (hm : 0 ≤ M) (hc : ∀ i, μ.ent (fun ω => coord i (Y ω)) ≤ M)
    (U : Submodule ℝ V) :
    μ.ent Y ≤ μ.ent (fun ω => U.mkQ (Y ω)) + finrank ℝ U * M := by
  generalize hd : finrank ℝ U = d
  induction d using Nat.strong_induction_on generalizing U with
  | ind d ih =>
    by_cases h : ∀ i, U ≤ ker (coord i)
    · have hu : U ≤ ⊥ := by
        intro v hv
        exact sep v (fun i => h i hv)
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm))
      apply μ.mono
      intro i j he
      exact sub_eq_zero.mp (hu ((Submodule.Quotient.eq U).mp he))
    push Not at h
    obtain ⟨i,hi⟩ := h
    let S := U ⊓ ker (coord i)
    have hs : finrank ℝ S < d := hd ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr hi)
    have h₁ := ih _ hs S rfl
    have h₂ : μ.ent (fun ω => S.mkQ (Y ω)) ≤
        μ.ent (fun ω => U.mkQ (Y ω)) + μ.ent (fun ω => coord i (Y ω)) := by
      apply μ.pair_le
      intro a b hu hv
      apply (Submodule.Quotient.eq S).mpr
      exact ⟨(Submodule.Quotient.eq U).mp hu, mem_ker.mpr (by rw [map_sub, hv, sub_self])⟩
    have h₃ : (finrank ℝ S : ℝ) + 1 ≤ d := by exact_mod_cast hs
    linarith only [h₁,h₂,hc i,mul_le_mul_of_nonneg_right h₃ hm]

include sep in
theorem projects_of_saturation (N M : ℕ → ℝ) (hn : ∀ n, 0 < N n) (hm : ∀ n, 0 ≤ M n)
    (Z : ℕ → Draw (P → V)) (L : (P → V) →ₗ[ℝ] V) (m : ℝ)
    (hc : ∀ n i, (Z n).law.ent (fun ω => coord i (L ((Z n).val ω))) ≤ M n)
    (hM : Tendsto (fun n => M n / N n) atTop (𝓝 1))
    (hy : Tendsto (fun n => (Z n).law.ent (fun ω => L ((Z n).val ω)) / N n)
      atTop (𝓝 m)) : Projects m N Z L := by
  intro U δ hd
  have ht := hy.sub (hM.const_mul (finrank ℝ U : ℝ))
  rw [mul_one] at ht
  filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hd))] with n h
  have e := quotient_loss coord sep (Z n).law (fun ω => L ((Z n).val ω)) (M n) (hm n) (hc n) U
  apply h.le.trans
  unfold projected
  rw [← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [e]) (hn n).le

variable {A ι : Type} [Ring A] [Module A V] [Fintype ι] [Fintype P] (F T : ι → Type)
  [∀ i, Field (F i)] [∀ i, AddCommGroup (T i)] [∀ i, Module A (T i)]
  [∀ i, Module (F i) (T i)] [∀ i, SMulCommClass A (F i) (T i)]
  [∀ i, Module.Finite (F i) (T i)] [∀ i, Module.Finite A (T i)]

include sep in
/-- Theorem 2, mass and all subspace inequalities for a shared component,
given the character limits and the Section 4 entropy hypotheses. -/
theorem shared_necessity (c : ι → ℝ) (N M : ℕ → ℝ) (hn : ∀ n, 0 < N n)
    (hm : ∀ n, 0 ≤ M n) (X : ∀ q, ℕ → Inputs A V q) (Z : ℕ → Draw (P → V))
    (L : (P → V) →ₗ[ℝ] V) (m h : ℝ)
    (hp : Profile F T c N X) (hmask : Mask m N X Z)
    (hx : Tendsto (fun n => (X 1 n).H / N n) atTop (𝓝 h))
    (hc : ∀ n i, (Z n).law.ent (fun ω => coord i (L ((Z n).val ω))) ≤ M n)
    (hM : Tendsto (fun n => M n / N n) atTop (𝓝 1))
    (hy : Tendsto (fun n => (Z n).law.ent (fun ω => L ((Z n).val ω)) / N n)
      atTop (𝓝 m)) :
    (∑ i, c i * finrank (F i) (T i) = h) ∧
    ∀ U : Submodule ℝ V,
      ∑ i, c i * finrank (F i) (receiver A (F i) (T i) L U) ≤ finrank ℝ U :=
  ⟨profile_mass F T c N X hp hx, receiver_budget F T c N hn X Z L m hp hmask
    (projects_of_saturation coord sep N M hn hm Z L m hc hM hy)⟩

end Interference

#print axioms Interference.quotient_loss
#print axioms Interference.shared_necessity
