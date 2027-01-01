import ReceiverConverse
import Mathlib.Algebra.Module.Projective

/-! Section 5. Exact sequences and changes of presentation from independent
finite assignments. The error at finite scale is the excess in the mask. -/

noncomputable section
namespace Interference
open Module LinearMap Filter Topology Mimo

variable {A V W Y Z : Type} [Ring A] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup Y] [Module A Y]
  [AddCommGroup Z] [Module A Z] {p q : ℕ}

def excess (X : Inputs A V p) (B : Inputs A V q) (G : (Fin q → A) →ₗ[A] (Fin p → A)) :=
  (X.law.prod B.law).ent (fun ij => (X.val ij.1).comp G + B.val ij.2) - B.H

theorem exact_finite (X : Inputs A V p) (B : Inputs A V q)
    {π : (Fin p → A) →ₗ[A] Y} {σ : (Fin q → A) →ₗ[A] W}
    (hp : Function.Surjective π) (hs : Function.Surjective σ)
    (f : W →ₗ[A] Y) (g : Y →ₗ[A] Z) (he : ker g = range f)
    (G : (Fin q → A) →ₗ[A] (Fin p → A)) (hg : π.comp G = f.comp σ) :
    0 ≤ remaining X π - remaining X (g.comp π) ∧
    remaining X π - remaining X (g.comp π) ≤ remaining B σ + excess X B G := by
  let Q := relations π ∘ X.val
  let R := relations (g.comp π) ∘ X.val
  have hle : X.law.ent Q ≤ X.law.ent R := by
    apply X.law.mono
    intro i j h
    apply LinearMap.ext
    intro v
    exact DFunLike.congr_fun h ⟨v.val,ker_le_ker_comp π g v.property⟩
  have hd : remaining X π - remaining X (g.comp π) = X.law.ent R - X.law.ent Q := by
    unfold remaining R Q
    ring
  rw [hd]
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  let H : ((Fin q → A) →ₗ[A] V) →+ (ker σ →ₗ[A] V) :=
    { toFun := relations σ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have step (i j) (h : Q i = Q j) :
      ∃ t : Y →ₗ[A] V, (∀ v, t (π v) = X.val i v - X.val j v) ∧
        ∀ u, t (f (σ u)) = X.val i (G u) - X.val j (G u) := by
    obtain ⟨t,ht⟩ := factor_difference hp (x := X.val i) (y := X.val j) h
    refine ⟨t, ht, fun u => ?_⟩
    rw [← show π (G u) = f (σ u) from DFunLike.congr_fun hg u, ht]
  have hm := masked_observation X.law B.law H Q R (fun i => (X.val i).comp G) B.val
    (by
      intro i j h
      obtain ⟨t,_,ht⟩ := step i j h
      apply LinearMap.ext
      intro v
      change X.val i (G v) = X.val j (G v)
      rw [← sub_eq_zero, ← ht, mem_ker.mp v.property, map_zero, map_zero])
    (by
      intro i j h e
      obtain ⟨t,ht,ht'⟩ := step i j h
      apply LinearMap.ext
      intro v
      change X.val i v = X.val j v
      have hv : π v ∈ ker g := v.property
      rw [he] at hv
      obtain ⟨w,hw⟩ := hv
      obtain ⟨u,rfl⟩ := hs w
      rw [← sub_eq_zero, ← ht, ← hw, ht', sub_eq_zero]
      exact DFunLike.congr_fun e u)
  change X.law.ent R - X.law.ent Q + B.law.ent (relations σ ∘ B.val) ≤ _ at hm
  unfold remaining excess
  linarith only [hm]

/-- A common vanishing relative mask error for each fixed matrix. -/
def SmallMasks (N : ℕ → ℝ) (X : ∀ q, ℕ → Inputs A V q) :=
  ∀ (p q : ℕ) (G : (Fin q → A) →ₗ[A] (Fin p → A)),
    Tendsto (fun n => excess (X p n) (X q n) G / N n) atTop (𝓝 0)

def Value (N : ℕ → ℝ) (X : ∀ q, ℕ → Inputs A V q) (π : (Fin p → A) →ₗ[A] Y) (a : ℝ) :=
  Tendsto (fun n => remaining (X p n) π / N n) atTop (𝓝 a)

/-- Lemma 3, equation (exact). Neither additivity nor the character expansion
is used. The map on free generators is obtained by lifting along π. -/
theorem exact_value (N : ℕ → ℝ) (hn : ∀ n, 0 < N n) (X : ∀ q, ℕ → Inputs A V q)
    (hm : SmallMasks N X)
    {π : (Fin p → A) →ₗ[A] Y} {σ : (Fin q → A) →ₗ[A] W}
    (hp : Function.Surjective π) (hs : Function.Surjective σ)
    (f : W →ₗ[A] Y) (g : Y →ₗ[A] Z) (he : ker g = range f)
    {a b c : ℝ} (ha : Value N X σ a) (hb : Value N X π b)
    (hc : Value N X (g.comp π) c) : 0 ≤ b - c ∧ b - c ≤ a := by
  obtain ⟨G,hg⟩ := Module.projective_lifting_property π (f.comp σ) hp
  have h (n : ℕ) := exact_finite (X p n) (X q n) hp hs f g he G hg
  unfold Value at ha hb hc
  constructor
  · apply ge_of_tendsto (hb.sub hc)
    apply Eventually.of_forall
    intro n
    rw [← sub_div]
    exact div_nonneg (h n).1 (hn n).le
  · have hu := ha.add (hm p q G)
    rw [add_zero] at hu
    apply le_of_tendsto_of_tendsto (hb.sub hc) hu
    apply Eventually.of_forall
    intro n
    simp only [← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (h n).2 (hn n).le

end Interference
