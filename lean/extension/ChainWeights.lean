import CharacterLaws
import ModuleGap

/-! The two coefficients from the presentation values of the two chains. -/

noncomputable section
namespace Interference.Antenna
open LinearMap Module TrivSqZeroExt DualNumber Filter Topology

def reduce : A →ₗ[A] ℚ := toSpanSingleton A ℚ 1

theorem reduce_apply (a : A) : reduce a = a.fst := mul_one _

def radical : ℚ →ₗ[A] A where
  toFun x := pairA 0 x
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_smul' a x := by
    change pairA 0 (a.fst * x) = a * pairA 0 x
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul]
      simp

theorem radical_exact : ker reduce = range radical := by
  ext a
  rw [LinearMap.mem_ker, reduce_apply]
  constructor
  · intro h
    refine ⟨a.snd, TrivSqZeroExt.ext h.symm rfl⟩
  · rintro ⟨x,rfl⟩
    rfl

theorem reduction_onto : Function.Surjective reduce :=
  fun x => ⟨pairA x 0, reduce_apply _⟩

/-- For the dual numbers the exact sequence ℚ → A → ℚ → 0 forces both
coefficients to be nonnegative. The two values determine them uniquely. -/
theorem chain_weights {p : ℕ} (π : (Fin p → A) →ₗ[A] ℚ) (hp : Function.Surjective π)
    (N : ℕ → ℝ) (hn : ∀ n, 0 < N n) (X : ∀ q, ℕ → Inputs A V q)
    (hm : SmallMasks N X) {s h : ℝ} (hs : Value N X π s)
    (hh : Tendsto (fun n => (X 1 n).H / N n) atTop (𝓝 h)) :
    let c₁ := 2*s - h
    let c₂ := h - s
    0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ = s ∧ c₁ * finrank ℚ ℚ + c₂ * finrank ℚ A = h ∧
    3*h/2 ≤ c₁ * finrank ℚ (testSpace ℚ) + c₂ * finrank ℚ (testSpace A) := by
  have he := exact_sequence N hn X hm (π := (LinearMap.proj 0 : (Fin 1 → A) →ₗ[A] A))
    (fun a => ⟨fun _ => a,rfl⟩) hp hp radical reduce radical_exact reduction_onto
    hs (free_value N X hh) hs
  dsimp only
  rw [finrank_self, dimA, simple_dimension, regular_dimension]
  push_cast
  constructor
  · linarith only [he.2]
  refine ⟨he.1, by ring, by ring, ?_⟩
  linarith only [he.2]

end Interference.Antenna

#print axioms Interference.Antenna.radical_exact
#print axioms Interference.Antenna.chain_weights
