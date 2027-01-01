import AntennaAlgebra
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin

/-! Real ranks of rational dual-number block idempotents. -/

noncomputable section
namespace Interference.Antenna
open Module LinearMap

abbrev Blocks := Matrix (Fin 2) (Fin 2) A

/-- Act on the two column vectors in the two real antenna planes. -/
def block (E : Blocks) : End ℝ (V × V) :=
  ((act (E 0 0)).coprod (act (E 0 1))).prod ((act (E 1 0)).coprod (act (E 1 1)))

theorem block_apply (E : Blocks) (x : V × V) :
    block E x = (E 0 0 • x.1 + E 0 1 • x.2, E 1 0 • x.1 + E 1 1 • x.2) := rfl

theorem block_mul (E F : Blocks) : block (E * F) = block E * block F := by
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp, block_apply, Matrix.mul_apply, Fin.sum_univ_two,
    add_smul, mul_smul, smul_add, Prod.mk.injEq]
  exact ⟨add_add_add_comm _ _ _ _, add_add_add_comm _ _ _ _⟩

theorem block_one : block 1 = 1 := by
  apply LinearMap.ext
  intro x
  simp [block_apply]

theorem block_sub (E F : Blocks) : block (E - F) = block E - block F := by
  apply LinearMap.ext
  intro x
  simp only [block_apply, Matrix.sub_apply, sub_smul, LinearMap.sub_apply, Prod.mk_sub_mk,
    Prod.mk.injEq]
  constructor <;> abel

theorem unit_column {E : Blocks} (he : E * E = E) (hn : E ≠ 0) :
    ∃ j, (E 0 j).fst ≠ 0 ∨ (E 1 j).fst ≠ 0 := by
  by_contra! h
  apply hn
  have hz (i j : Fin 2) : (E i j).fst = 0 := by
    fin_cases i
    · exact (h j).1
    · exact (h j).2
  have hp (i k j : Fin 2) : E i k * E k j = 0 := by
    apply TrivSqZeroExt.ext <;> simp [hz]
  rw [← he]
  ext i j : 1
  simp [Matrix.mul_apply, hp]

def insertColumn (j : Fin 2) : V →ₗ[ℝ] V × V :=
  if j = 0 then LinearMap.inl ℝ V V else LinearMap.inr ℝ V V

theorem column_apply (E : Blocks) (j : Fin 2) (x : V) :
    block E (insertColumn j x) = (E 0 j • x, E 1 j • x) := by
  fin_cases j <;> simp [block_apply, insertColumn]

theorem injective_entry {a : A} (ha : a.fst ≠ 0) :
    Function.Injective (fun x : V => a • x) := by
  intro x y h
  have e := congrArg (fun v : V => a⁻¹ • v) h
  simpa only [← mul_smul, TrivSqZeroExt.inv_mul_cancel ha, one_smul] using e

/-- A nonzero idempotent has a column with an invertible entry. -/
theorem two_le_rank {E : Blocks} (he : E * E = E) (hn : E ≠ 0) :
    2 ≤ finrank ℝ (range (block E)) := by
  obtain ⟨j,hj⟩ := unit_column he hn
  have hi : Function.Injective ((block E).comp (insertColumn j)) := by
    intro x y h
    rw [comp_apply, comp_apply, column_apply, column_apply] at h
    rcases hj with h₀ | h₁
    · exact injective_entry h₀ (congrArg Prod.fst h)
    · exact injective_entry h₁ (congrArg Prod.snd h)
  have h := Submodule.finrank_mono (range_comp_le_range (insertColumn j) (block E))
  rw [finrank_range_of_inj hi, dimV] at h
  exact h

/-- Any proper nonzero idempotent has real rank exactly two. -/
theorem proper_rank {E : Blocks} (he : E * E = E) (hn : E ≠ 0) (hp : E ≠ 1) :
    finrank ℝ (range (block E)) = 2 := by
  have hc : (1 - E) * (1 - E) = 1 - E := by
    rw [sub_mul, one_mul, mul_sub, mul_one, he, sub_self, sub_zero]
  have hl := two_le_rank hc (sub_ne_zero.mpr (Ne.symm hp))
  have hle : range (block (1 - E)) ≤ ker (block E) := by
    apply range_le_ker_iff.mpr
    change block E * block (1 - E) = 0
    rw [block_sub, block_one, mul_sub, mul_one, ← block_mul, he, sub_self]
  have hk := hl.trans (Submodule.finrank_mono hle)
  have hr := (block E).finrank_range_add_finrank_ker
  rw [finrank_prod, dimV] at hr
  have hm := two_le_rank he hn
  omega

def receive (t : ℝ) : V × V →ₗ[ℝ] V := LinearMap.coprod LinearMap.id (direct t)

theorem receive_apply (t : ℝ) (z : V × V) : receive t z = z.1 + direct t z.2 := rfl

theorem irrational_pair (a b : ℚ) (h : a ≠ 0 ∨ b ≠ 0) :
    (a : ℝ) + Real.sqrt 2 * b ≠ 0 := by
  by_cases hb : b = 0
  · simp [hb, h.resolve_right (not_not.mpr hb)]
  · exact ((irrational_sqrt_two.mul_ratCast hb).ratCast_add a).ne_zero

theorem received_positive (t : ℝ) {E : Blocks} (he : E * E = E) (hn : E ≠ 0) :
    0 < finrank ℝ (range ((receive t).comp (block E))) := by
  obtain ⟨j,hj⟩ := unit_column he hn
  let v := insertColumn j (1,0)
  apply finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨_, ⟨v,rfl⟩⟩, ?_⟩
  intro h
  have e : (receive t (block E (insertColumn j (1,0)))).1 = 0 :=
    congrArg (fun x => (Subtype.val x : V).1) h
  apply irrational_pair _ _ hj
  simpa [column_apply, receive_apply, direct_apply, smul_apply] using e

/-- Every block idempotent passes the rank test, for either direct gain
and in fact for any real value on the lower diagonal. -/
theorem idempotent_rank (t : ℝ) (E : Blocks) (he : E * E = E) :
    finrank ℝ (range (block E)) ≤ 2 * finrank ℝ (range ((receive t).comp (block E))) := by
  by_cases hn : E = 0
  · have hz : block 0 = 0 := by
      apply LinearMap.ext
      intro x
      simp [block_apply]
    rw [hn, hz, range_eq_bot.mpr rfl, finrank_bot]
    simp
  by_cases hp : E = 1
  · have hs : Function.Surjective (receive t) := fun v => ⟨(v,0), by simp [receive_apply]⟩
    rw [hp, block_one]
    have hr : range (1 : End ℝ (V × V)) = ⊤ := range_eq_top.mpr fun v => ⟨v,rfl⟩
    rw [range_comp_of_range_eq_top _ hr, hr, range_eq_top.mpr hs,
      finrank_top, finrank_top, finrank_prod, dimV]
  · rw [proper_rank he hn hp]
    have h := received_positive t he hn
    omega

end Interference.Antenna

#print axioms Interference.Antenna.proper_rank
#print axioms Interference.Antenna.idempotent_rank
