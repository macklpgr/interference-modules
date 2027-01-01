import AntennaAlgebra
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The obstructing line for arbitrary modules over the rational dual numbers. -/

noncomputable section
namespace Interference.Antenna
open Module DualNumber TrivSqZeroExt LinearMap

def line : Submodule ℝ V := ker (LinearMap.snd ℝ ℝ ℝ)

theorem dimLine : finrank ℝ line = 1 := by
  have h := (LinearMap.snd ℝ ℝ ℝ).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (fun x => ⟨(0,x), rfl⟩), finrank_prod, finrank_self,
    finrank_top, finrank_self] at h
  unfold line
  exact Nat.add_left_cancel h

variable (T : Type) [AddCommGroup T] [Module A T] [Module ℚ T]

def N : End ℚ T := DistribSMul.toLinearMap ℚ T (ε : A)

theorem N_apply (x : T) : N T x = (ε : A) • x := rfl

theorem N_sq (x : T) : N T (N T x) = 0 := by
  rw [N_apply, N_apply, ← mul_smul, eps_mul_eps, zero_smul]

def testSpace := K A ℚ T (direct 1) line

variable [IsScalarTower ℚ A T]

theorem act_expand (a : A) (x : T) : a • x = a.fst • x + a.snd • N T x := by
  conv => lhs; rw [← a.inl_fst_add_inr_snd_eq]
  rw [add_smul, inr_eq_smul_eps, smul_assoc]
  change algebraMap ℚ A a.fst • x + _ = _
  rw [IsScalarTower.algebraMap_smul]
  rfl

def pairA (a b : ℚ) : A := (a,b)

@[simp] theorem first_pair (a b : ℚ) : (pairA a b).fst = a := rfl
@[simp] theorem second_pair (a b : ℚ) : (pairA a b).snd = b := rfl

/-- Any rational functional supplies an A-linear map to the regular module. -/
def prolong (φ : T →ₗ[ℚ] ℚ) : T →ₗ[A] A where
  toFun x := pairA (φ (N T x)) (φ x)
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp
  map_smul' a x := by
    change (pairA (φ (N T (a • x))) (φ (a • x)) : A) =
      a * (pairA (φ (N T x)) (φ x) : A)
    rw [act_expand T]
    apply TrivSqZeroExt.ext
    · simp [N_sq]
    · rw [DualNumber.snd_mul]
      simp

def witness (φ : T →ₗ[ℚ] ℚ) : T →ₗ[A] V :=
  (toSpanSingleton A V (0,1)).comp (prolong T φ)

theorem witness_low (φ : T →ₗ[ℚ] ℚ) (x : T) :
    (witness T φ x).2 = ↑(φ (N T x)) := by
  change (prolong T φ x • ((0,1) : V)).2 = _
  rw [smul_apply]
  simp only [mul_one]; rfl

/-- The quantifier over all intertwiners is exactly one kernel condition. -/
theorem mem_test (z : T × T) : z ∈ testSpace T ↔ N T (z.1 + z.2) = 0 := by
  have low (f : T →ₗ[A] V) :
      f z.1 + direct 1 (f z.2) ∈ line ↔ (f (z.1 + z.2)).2 = 0 := by
    change (f z.1 + direct 1 (f z.2)).2 = 0 ↔ _
    simp [direct_apply]
  constructor
  · intro h
    by_contra hn
    obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one ℚ hn
    have hz := (low (witness T φ)).mp (h _)
    rw [witness_low, hφ, Rat.cast_one] at hz
    exact one_ne_zero hz
  · intro h f
    apply (low f).mpr
    have he := congrArg f h
    rw [N_apply, map_smul, eps_smul, map_zero] at he
    exact congrArg Prod.fst he

variable [FiniteDimensional ℚ T]

theorem dim_test : finrank ℚ (testSpace T) = finrank ℚ T + finrank ℚ (ker (N T)) := by
  let s := LinearMap.fst ℚ T T + LinearMap.snd ℚ T T
  have hr : range s = ⊤ := range_eq_top.mpr (fun x => ⟨(x,0), add_zero x⟩)
  have hk : testSpace T = ker ((N T).comp s) := by
    ext z
    exact mem_test T z
  have he := ((N T).comp s).finrank_range_add_finrank_ker
  rw [range_comp_of_range_eq_top _ hr, ← hk, finrank_prod] at he
  have hn := (N T).finrank_range_add_finrank_ker
  omega

theorem dim_bound : 3 * finrank ℚ T ≤ 2 * finrank ℚ (testSpace T) := by
  have h : range (N T) ≤ ker (N T) := by
    rintro _ ⟨x,rfl⟩
    exact N_sq T x
  have hl := Submodule.finrank_mono h
  have hn := (N T).finrank_range_add_finrank_ker
  rw [dim_test]
  omega

scoped instance residue : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ

theorem simple_dimension : finrank ℚ (testSpace ℚ) = 2 := by
  have hn : N ℚ = 0 := LinearMap.ext fun x => show (0:ℚ) * x = 0 from zero_mul _
  rw [dim_test, hn, ker_zero, finrank_top, finrank_self]

theorem regular_dimension : finrank ℚ (testSpace A) = 3 := by
  have he : N A 1 ≠ 0 := by
    change (ε : A) * 1 ≠ 0
    intro h
    have e := congrArg TrivSqZeroExt.snd h
    simp at e
  have hp : 0 < finrank ℚ (range (N A)) :=
    finrank_pos_iff.mpr ⟨⟨⟨_, ⟨1,rfl⟩⟩,0, fun h => he (congrArg Subtype.val h)⟩⟩
  have hd := dim_bound A
  rw [dim_test, dimA] at hd ⊢
  have hn := (N A).finrank_range_add_finrank_ker
  rw [dimA] at hn
  omega

end Interference.Antenna
