import PairReceiver
import SaturatedOutput

/-! The local obstruction applied to the general shared-component converse. -/

noncomputable section
namespace Interference.Antenna
open Module Filter Topology

/-- Even an arbitrary finite list of modules cannot realize the shared
receiver-one hypotheses at input mass one and saturated output two. -/
theorem no_half_profile {ι : Type} [Fintype ι] (T : ι → Type)
    [∀ i, AddCommGroup (T i)] [∀ i, Module A (T i)] [∀ i, Module ℚ (T i)]
    [∀ i, IsScalarTower ℚ A (T i)] [∀ i, FiniteDimensional ℚ (T i)]
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (nrm cap : ℕ → ℝ) (hn : ∀ n, 0 < nrm n) (hm : ∀ n, 0 ≤ cap n)
    (X : ∀ q, ℕ → Inputs A V q) (Z : ℕ → Draw (Fin 2 → V))
    (mask : Mask 2 nrm X Z)
    (hx : Tendsto (fun n => (X 1 n).H / nrm n) atTop (𝓝 1))
    (hcap : Tendsto (fun n => cap n / nrm n) atTop (𝓝 1))
    (h₁ : ∀ n, (Z n).law.ent (fun ω => (channel 1 ((Z n).val ω)).1) ≤ cap n)
    (h₂ : ∀ n, (Z n).law.ent (fun ω => (channel 1 ((Z n).val ω)).2) ≤ cap n)
    (hy : Tendsto (fun n => (Z n).law.ent (fun ω => channel 1 ((Z n).val ω)) / nrm n)
      atTop (𝓝 2)) :
    ¬ Profile (fun _ => ℚ) T c nrm X := by
  intro hp
  let C : Bool → V →ₗ[ℝ] ℝ := fun b =>
    if b then LinearMap.fst ℝ ℝ ℝ else LinearMap.snd ℝ ℝ ℝ
  have sep : ∀ v, (∀ i, C i v = 0) → v = 0 :=
    fun _ h => Prod.ext (h true) (h false)
  have bounds (n : ℕ) (i : Bool) :
      (Z n).law.ent (fun ω => C i (channel 1 ((Z n).val ω))) ≤ cap n := by
    cases i
    · exact h₂ n
    · exact h₁ n
  let _ : ∀ i, Module.Finite A (T i) := fun i => Module.Finite.of_restrictScalars_finite ℚ A _
  obtain ⟨mass,budget⟩ := shared_necessity C sep (fun _ => ℚ) T c nrm cap hn hm X Z
    (channel 1) 2 1 hp mask hx bounds hcap hy
  have hl := weighted_gap T c hc mass
  have hb := budget line
  have he (i : ι) : finrank ℚ (receiver A ℚ (T i) (channel 1) line) =
      finrank ℚ (testSpace (T i)) := (pairTest (T i) 1 line).finrank_eq
  simp only [he] at hb
  linarith only [hl,hb]

end Interference.Antenna

#print axioms Interference.Antenna.no_half_profile
