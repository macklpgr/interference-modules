import ReceiverSpace
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Rational dimensions across a change of field in Section 8. -/

noncomputable section
namespace Interference
open Module LinearMap Submodule

/-- A k-dimensional F-space meets the coordinate box over E in rational
dimension at most k dim E. The coordinates need only separate points. -/
theorem box_dimension {F T κ : Type} [Field F] [Module ℚ F]
    [AddCommGroup T] [Module F T] [Module ℚ T] [FiniteDimensional F T]
    (E : Submodule ℚ F) [FiniteDimensional ℚ E]
    (coord : κ → T →ₗ[F] F) (sep : ∀ v, (∀ i, coord i v = 0) → v = 0)
    (K : Submodule F T) (B : Submodule ℚ T) [FiniteDimensional ℚ B]
    (inside : ∀ x ∈ B, x ∈ K) (box : ∀ x ∈ B, ∀ i, coord i x ∈ E) :
    finrank ℚ B ≤ finrank ℚ E * finrank F K := by
  generalize hd : finrank F K = d
  induction d using Nat.strong_induction_on generalizing K B with
  | ind d ih =>
    by_cases h : ∀ i, K ≤ ker (coord i)
    · have hb : B = ⊥ := bot_unique fun x hx => sep x fun i => h i (inside x hx)
      rw [hb, finrank_bot]
      exact Nat.zero_le _
    push Not at h
    obtain ⟨i,hi⟩ := h
    let S := K ⊓ ker (coord i)
    have hs : finrank F S < d := hd ▸ finrank_lt_finrank_of_lt (inf_lt_left.mpr hi)
    let f : T →ₗ[ℚ] F :=
      { toFun := coord i
        map_add' := map_add _
        map_smul' := fun r x => map_rat_smul (coord i) r x }
    let D := B ⊓ ker f
    have hf : D ≤ B := inf_le_left
    have : FiniteDimensional ℚ D := Module.Finite.of_injective
      (Submodule.inclusion hf) (Submodule.inclusion_injective hf)
    have hD := ih _ hs S D (fun x hx => ⟨inside x hx.1, hx.2⟩)
      (fun x hx => box x hx.1) rfl
    let g := f.comp B.subtype
    have him : range g ≤ E := by
      rintro _ ⟨x,rfl⟩
      exact box x x.property i
    have hr := Submodule.finrank_mono him
    let inc := B.subtype.comp (ker g).subtype
    have hi : Function.Injective inc := B.subtype_injective.comp (ker g).subtype_injective
    have hd' : range inc ≤ D := by
      rintro _ ⟨x,rfl⟩
      exact ⟨x.val.property,x.property⟩
    have hk := Submodule.finrank_mono hd'
    rw [finrank_range_of_inj hi] at hk
    have he := g.finrank_range_add_finrank_ker
    have hn := Nat.mul_le_mul_left (finrank ℚ E) (Nat.succ_le_of_lt hs)
    rw [Nat.mul_succ] at hn
    omega

/-- A rational space containing W times each generator contains an
independent copy of W for every member of a real basis chosen among them. -/
theorem copies_dimension {V σ : Type} [AddCommGroup V] [Module ℝ V] [Module ℚ V]
    [IsScalarTower ℚ ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℚ ℝ) [FiniteDimensional ℚ W]
    (v : σ → V) (B : Submodule ℚ V) [FiniteDimensional ℚ B]
    (hw : ∀ i, ∀ r ∈ W, r • v i ∈ B) :
    finrank ℚ W * finrank ℝ (span ℝ (Set.range v)) ≤ finrank ℚ B := by
  classical
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℝ v
  let _ := hi.finite
  let _ := Fintype.ofFinite κ
  let f : (κ → W) →ₗ[ℚ] V :=
    { toFun := fun x => ∑ i, (x i : ℝ) • v (a i)
      map_add' := by
        intro x y
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro q x
        simp [Finset.smul_sum, smul_assoc] }
  have hf : Function.Injective f := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro x hx
    have e := Fintype.linearIndependent_iff.mp hi (fun i => (x i : ℝ)) hx
    exact funext fun i => Subtype.ext (e i)
  have hb : range f ≤ B := by
    rintro _ ⟨x,rfl⟩
    exact B.sum_mem fun i _ => hw (a i) _ (x i).property
  have he := Submodule.finrank_mono hb
  rw [finrank_range_of_inj hf, finrank_pi_fintype] at he
  rw [← hs, finrank_span_eq_card hi, Nat.mul_comm]
  simpa using he

end Interference

#print axioms Interference.box_dimension
#print axioms Interference.copies_dimension
