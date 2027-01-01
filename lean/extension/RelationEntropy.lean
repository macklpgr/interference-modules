import MimoEntropy
import Mathlib.RingTheory.Finiteness.Cardinality

/-! A finite-law inequality for a presentation and a further quotient. -/

noncomputable section
namespace Interference

open LinearMap Mimo

section Entropy

variable {Ω Γ B C D Y : Type} [Fintype Ω] [Fintype Γ] [AddCommGroup Y]
  (μ : Law Ω) (ν : Law Γ)

/-- Q is the old observation, R the refined observation, and H a projection.
The sum uses independent samples from the two laws. -/
theorem masked_observation [AddCommGroup D] (H : Y →+ D)
    (Q : Ω → B) (R : Ω → C) (y : Ω → Y) (z : Γ → Y)
    (visible : ∀ i j, Q i = Q j → H (y i) = H (y j))
    (recover : ∀ i j, Q i = Q j → y i = y j → R i = R j) :
    μ.ent R - μ.ent Q + ν.ent (H ∘ z) ≤
      (μ.prod ν).ent (fun p => y p.1 + z p.2) := by
  let S := fun p : Ω × Γ => y p.1 + z p.2
  let q := Q ∘ (@Prod.fst Ω Γ)
  have hs := (μ.prod ν).shannon (x := q ⋈ S) (y := q ⋈ (z ∘ Prod.snd))
    (z := q ⋈ ((H ∘ z) ∘ Prod.snd)) (t := (R ∘ Prod.fst) ⋈ (z ∘ Prod.snd))
    (by
      intro i j h
      have hq : Q i.1 = Q j.1 := congrArg Prod.fst h
      have he : y i.1 + z i.2 = y j.1 + z j.2 := congrArg Prod.snd h
      apply Prod.ext hq
      have hm := congrArg H he
      rw [map_add, map_add, visible _ _ hq] at hm
      exact add_left_cancel hm)
    (by
      intro i j h
      have hq : Q i.1 = Q j.1 := congrArg Prod.fst h
      have hz : z i.2 = z j.2 := congrArg Prod.snd h
      exact Prod.ext hq (congrArg H hz))
    (by
      intro i j hx hy
      have he : y i.1 + z i.2 = y j.1 + z j.2 := congrArg Prod.snd hx
      have hz : z i.2 = z j.2 := congrArg Prod.snd hy
      rw [hz] at he
      exact Prod.ext (recover _ _ (congrArg Prod.fst hx) (add_right_cancel he)) hz)
  have hb := (μ.prod ν).subadd q S
  have hq : (μ.prod ν).ent q = μ.ent Q := μ.prod_left ν Q
  unfold q at hs
  rw [μ.prod_joint, μ.prod_joint, μ.prod_joint] at hs
  change _ ≤ (μ.prod ν).ent S
  linarith only [hs,hb,hq]

end Entropy

section Presentation

variable {A X W V P : Type} [Ring A] [AddCommGroup X] [Module A X]
  [AddCommGroup W] [Module A W] [AddCommGroup V] [Module A V]

/-- Observing the values of an assignment on the whole relation submodule
gives precisely the partition obtained from any generating family of relations. -/
def relations (π : X →ₗ[A] W) (x : X →ₗ[A] V) := x.comp (ker π).subtype

theorem factor_difference {π : X →ₗ[A] W} (hp : Function.Surjective π)
    {x y : X →ₗ[A] V} (h : relations π x = relations π y) :
    ∃ f : W →ₗ[A] V, ∀ v, f (π v) = x v - y v := by
  have hk : ker π ≤ ker (x - y) := by
    intro v hv
    exact mem_ker.mpr (sub_eq_zero.mpr (DFunLike.congr_fun h ⟨v,hv⟩))
  refine ⟨((ker π).liftQ (x - y) hk).comp
    (π.quotKerEquivOfSurjective hp).symm.toLinearMap, ?_⟩
  intro v
  rw [comp_apply, LinearEquiv.coe_toLinearMap, quotKerEquivOfSurjective_symm_apply,
    Submodule.liftQ_apply, LinearMap.sub_apply]

def impose (π : X →ₗ[A] W) (z : P → W) :=
  (Submodule.span A (Set.range z)).mkQ.comp π

theorem impose_surjective {π : X →ₗ[A] W} (hp : Function.Surjective π) (z : P → W) :
    Function.Surjective (impose π z) := (Submodule.mkQ_surjective _).comp hp

theorem imposed_recovery {π : X →ₗ[A] W} (hp : Function.Surjective π)
    {z : P → W} {G : P → X} (hg : ∀ p, π (G p) = z p)
    {x y : X →ₗ[A] V} (h : relations π x = relations π y)
    (he : (fun p => x (G p)) = fun p => y (G p)) :
    relations (impose π z) x = relations (impose π z) y := by
  obtain ⟨f,hf⟩ := factor_difference hp h
  have hk : Submodule.span A (Set.range z) ≤ ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    rw [SetLike.mem_coe, mem_ker, ← hg p, hf, sub_eq_zero]
    exact congrFun he p
  apply LinearMap.ext
  rintro ⟨v,hv⟩
  change x v = y v
  change (Submodule.span A (Set.range z)).mkQ (π v) = 0 at hv
  have hh := mem_ker.mp (hk ((Submodule.Quotient.mk_eq_zero _).mp hv))
  rw [hf] at hh
  exact sub_eq_zero.mp hh

variable [Module ℝ V] {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

/-- The Section 6 inequality before division by N, for arbitrary finite laws,
with the two deterministic reconstruction conditions discharged algebraically. -/
theorem presentation_bound (μ : Law Ω) (ν : Law Γ)
    (x : Ω → X →ₗ[A] V) (Z : Γ → P → V)
    {π : X →ₗ[A] W} (hp : Function.Surjective π)
    {z : P → W} {G : P → X} (hg : ∀ p, π (G p) = z p)
    (L : (P → V) →ₗ[ℝ] V) (U : Submodule ℝ V)
    (hz : ∀ f : W →ₗ[A] V, L (fun p => f (z p)) ∈ U) :
    μ.ent (relations (impose π z) ∘ x) - μ.ent (relations π ∘ x) +
      ν.ent (fun j => U.mkQ (L (Z j))) ≤
      (μ.prod ν).ent (fun ij => (fun p => x ij.1 (G p)) + Z ij.2) := by
  apply masked_observation μ ν (U.mkQ.comp L).toAddMonoidHom (relations π ∘ x)
    (relations (impose π z) ∘ x) (fun i p => x i (G p)) Z
  · intro i j h
    obtain ⟨f,hf⟩ := factor_difference hp (x := x i) (y := x j) h
    apply (Submodule.Quotient.eq U).mpr
    rw [← map_sub]
    have he : (fun p => x i (G p)) - (fun p => x j (G p)) = (fun p => f (z p)) := by
      funext p
      rw [← hg, hf]
      rfl
    rw [he]
    exact hz f
  · exact fun i j h he => imposed_recovery hp hg h he

end Presentation
end Interference

#print axioms Interference.presentation_bound
