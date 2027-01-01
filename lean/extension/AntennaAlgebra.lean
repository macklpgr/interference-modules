import ReceiverSpace
import Mathlib.Algebra.DualNumber
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rational interference algebra acting on the two real antennas. -/

noncomputable section
namespace Interference.Antenna
open Module DualNumber TrivSqZeroExt

abbrev A := DualNumber ℚ
abbrev V := ℝ × ℝ

def coords : A ≃ₗ[ℚ] ℚ × ℚ where
  toFun a := (a.fst, a.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance finiteA : FiniteDimensional ℚ A := Module.Finite.equiv coords.symm

theorem dimA : finrank ℚ A = 2 := by
  rw [coords.finrank_eq, finrank_prod, finrank_self]

theorem dimV : finrank ℝ V = 2 := by
  rw [finrank_prod, finrank_self]

def J : End ℝ V := (LinearMap.inl ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ ℝ)

theorem J_apply (v : V) : J v = (v.2, 0) := rfl

theorem square_zero : J * J = 0 := by
  apply LinearMap.ext
  intro x
  rfl

/-- The action of a + bε is aI + bJ. -/
def act : A →ₐ[ℚ] End ℝ V :=
  DualNumber.lift ⟨(Algebra.ofId ℚ _, J), square_zero,
    fun a => (Algebra.commutes a J).symm⟩

theorem act_apply (a : A) (x : V) :
    act a x = (a.fst * x.1 + a.snd * x.2, a.fst * x.2) := by
  change ((algebraMap ℚ (End ℝ V) a.fst + algebraMap ℚ (End ℝ V) a.snd * J) : End ℝ V) x = _
  simp [Algebra.algebraMap_eq_smul_one, J_apply,
    Prod.ext_iff, Rat.smul_def]

scoped instance action : Module A V := Module.compHom V act.toRingHom

theorem smul_apply (a : A) (x : V) :
    a • x = (a.fst * x.1 + a.snd * x.2, a.fst * x.2) := act_apply a x

theorem act_eps : act ε = J := DualNumber.lift_apply_eps _

theorem eps_smul (x : V) : (ε : A) • x = (x.2, 0) := by
  change act ε x = _
  rw [act_eps, J_apply]

def cross : End ℝ V := -1 + J

theorem cross_apply (x : V) : cross x = (-x.1 + x.2, -x.2) := by
  simp [cross, J_apply, Prod.ext_iff]

theorem act_injective : Function.Injective act := by
  intro a b h
  have e := DFunLike.congr_fun h ((0,1) : V)
  simp [act_apply, Prod.ext_iff] at e
  exact TrivSqZeroExt.ext e.2 e.1

theorem generated : Algebra.adjoin ℚ {cross} = act.range := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ (rfl : _ = cross)
    exact ⟨-1 + ε, by simp [act_eps, cross]⟩
  · rintro _ ⟨a, rfl⟩
    let B := Algebra.adjoin ℚ ({cross} : Set (End ℝ V))
    have h : J ∈ B := by
      have hc : cross ∈ B := Algebra.subset_adjoin (Set.mem_singleton _)
      simpa [cross] using B.add_mem B.one_mem hc
    change algebraMap ℚ (End ℝ V) a.fst + algebraMap ℚ (End ℝ V) a.snd * J ∈ B
    exact B.add_mem (B.algebraMap_mem _) (B.mul_mem (B.algebraMap_mem _) h)

theorem unit_or_square_zero (a : A) : IsUnit a ∨ a * a = 0 := by
  by_cases h : a.fst = 0
  · right
    apply TrivSqZeroExt.ext <;> simp [h]
  · exact Or.inl (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h))

theorem inverse_closed {x y : End ℝ V} (hx : x ∈ act.range) (h : x * y = 1) :
    y ∈ act.range := by
  obtain ⟨a, rfl⟩ := hx
  change act a * y = 1 at h
  rcases unit_or_square_zero a with ⟨u, rfl⟩ | hz
  · refine ⟨↑u⁻¹, ?_⟩
    calc
      _ = act (↑u⁻¹ : A) * (act (↑u : A) * y) := by rw [h, mul_one]; rfl
      _ = y := by rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · have he : act a = 0 := by
      calc
        _ = act a * (act a * y) := by rw [h, mul_one]
        _ = 0 := by rw [← mul_assoc, ← map_mul, hz, map_zero, zero_mul]
    rw [he, zero_mul] at h
    exact (zero_ne_one h).elim

/-- Closure under the optional projection onto im x² along ker x². -/
theorem projection_closed {x P : End ℝ V} (hx : x ∈ act.range)
    (fixes : ∀ v, P ((x * x) v) = (x * x) v)
    (kills : ∀ v, (x * x) v = 0 → P v = 0) : P ∈ act.range := by
  obtain ⟨a, rfl⟩ := hx
  change ∀ v, P ((act a * act a) v) = (act a * act a) v at fixes
  change ∀ v, (act a * act a) v = 0 → P v = 0 at kills
  rcases unit_or_square_zero a with hu | hz
  · obtain ⟨u, he⟩ := ((hu.mul hu).map act)
    rw [map_mul] at he
    have hp : P = 1 := by
      apply LinearMap.ext
      intro v
      rw [← he] at fixes
      have h := fixes ((↑u⁻¹ : End ℝ V) v)
      rw [← mul_apply_eq_comp (↑u : End ℝ V), Units.mul_inv, one_apply_eq_self] at h
      exact h
    rw [hp]
    exact act.range.one_mem
  · rw [← map_mul, hz, map_zero] at kills
    have hp : P = 0 := LinearMap.ext fun v => kills v rfl
    rw [hp]
    exact act.range.zero_mem

/-- Parameter 1 gives receiver one, and √2 gives receivers two and three. -/
def direct (t : ℝ) : End ℝ V :=
  ((Real.sqrt 2) • LinearMap.fst ℝ ℝ ℝ).prod (t • LinearMap.snd ℝ ℝ ℝ)

theorem direct_apply (t : ℝ) (x : V) : direct t x = (Real.sqrt 2 * x.1, t * x.2) := rfl

theorem noncommuting : direct 1 * cross ≠ cross * direct 1 := by
  intro h
  have e := congrArg Prod.fst (DFunLike.congr_fun h ((0,1) : V))
  simp [direct_apply, cross_apply] at e

end Interference.Antenna
