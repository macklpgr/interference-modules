import PresentationValues

/-! Additivity by actual independent samples on the two lists of generators. -/

noncomputable section
namespace Interference
open LinearMap Filter Topology Mimo

variable {A V W Y : Type} [Ring A] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup Y] [Module A Y] {p q : ℕ}

def splitFree (A : Type) [Ring A] (p q : ℕ) :
    (Fin (p+q) → A) ≃ₗ[A] (Fin p → A) × (Fin q → A) :=
  (LinearEquiv.funCongrLeft A A finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin q) A A)

def blockPresentation (π : (Fin p → A) →ₗ[A] Y) (σ : (Fin q → A) →ₗ[A] W) :=
  (π.prodMap σ).comp (splitFree A p q).toLinearMap

theorem block_surjective {π : (Fin p → A) →ₗ[A] Y} {σ : (Fin q → A) →ₗ[A] W}
    (hp : Function.Surjective π) (hs : Function.Surjective σ) :
    Function.Surjective (blockPresentation π σ) := by
  rintro ⟨y,w⟩
  obtain ⟨u,rfl⟩ := hp y
  obtain ⟨v,rfl⟩ := hs w
  exact ⟨(splitFree A p q).symm (u,v), by simp [blockPresentation]⟩

def merge (x : (Fin p → A) →ₗ[A] V) (y : (Fin q → A) →ₗ[A] V) :=
  (x.coprod y).comp (splitFree A p q).toLinearMap

theorem merged_relations (π : (Fin p → A) →ₗ[A] Y) (σ : (Fin q → A) →ₗ[A] W)
    (x x' : (Fin p → A) →ₗ[A] V) (y y' : (Fin q → A) →ₗ[A] V) :
    relations (blockPresentation π σ) (merge x y) =
      relations (blockPresentation π σ) (merge x' y') ↔
    relations π x = relations π x' ∧ relations σ y = relations σ y' := by
  constructor
  · intro h
    have he (u v) (hu : π u = 0) (hv : σ v = 0) : x u + y v = x' u + y' v := by
      let z := (splitFree A p q).symm (u,v)
      have hz : z ∈ ker (blockPresentation π σ) := by
        simp [z, blockPresentation, hu, hv]
      have hm := DFunLike.congr_fun h ⟨z,hz⟩
      change merge x y z = merge x' y' z at hm
      simpa only [merge, z, comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, coprod_apply] using hm
    constructor
    · apply LinearMap.ext
      intro u
      change x u = x' u
      simpa using he u 0 u.property (map_zero σ)
    · apply LinearMap.ext
      intro v
      change y v = y' v
      simpa using he 0 v (map_zero π) v.property
  · rintro ⟨hx,hy⟩
    apply LinearMap.ext
    rintro ⟨v,hv⟩
    let z := splitFree A p q v
    change (π z.1, σ z.2) = (0,0) at hv
    change x z.1 + y z.2 = x' z.1 + y' z.2
    exact congrArg₂ (· + ·) (DFunLike.congr_fun hx ⟨z.1, (Prod.mk.inj hv).1⟩)
      (DFunLike.congr_fun hy ⟨z.2, (Prod.mk.inj hv).2⟩)

def independentSum (X : Inputs A V p) (B : Inputs A V q) : Inputs A V (p+q) where
  Ω := X.Ω × B.Ω
  law := X.law.prod B.law
  val ij := merge (X.val ij.1) (B.val ij.2)

theorem remaining_add (X : Inputs A V p) (B : Inputs A V q)
    (π : (Fin p → A) →ₗ[A] Y) (σ : (Fin q → A) →ₗ[A] W) :
    remaining (independentSum X B) (blockPresentation π σ) =
      remaining X π + remaining B σ := by
  have hr : (independentSum X B).law.ent
      (relations (blockPresentation π σ) ∘ (independentSum X B).val) =
      X.law.ent (relations π ∘ X.val) + B.law.ent (relations σ ∘ B.val) := by
    rw [← X.law.prod_joint]
    apply (X.law.prod B.law).equal
    intro i j
    exact (merged_relations π σ (X.val i.1) (X.val j.1) (B.val i.2) (B.val j.2)).trans
      (iff_of_eq (Prod.mk.injEq _ _ _ _)).symm
  have hh : (independentSum X B).H = X.H + B.H := by
    unfold Draw.H
    rw [← X.law.prod_joint]
    apply (X.law.prod B.law).equal
    intro i j
    change merge (X.val i.1) (B.val i.2) = merge (X.val j.1) (B.val j.2) ↔
      (X.val i.1, B.val i.2) = (X.val j.1, B.val j.2)
    constructor
    · intro h
      apply Prod.ext
      · apply LinearMap.ext
        intro x
        have e := DFunLike.congr_fun h ((splitFree A p q).symm (x,0))
        simpa [merge] using e
      · apply LinearMap.ext
        intro y
        have e := DFunLike.congr_fun h ((splitFree A p q).symm (0,y))
        simpa [merge] using e
    · intro h
      exact congrArg₂ merge (Prod.mk.inj h).1 (Prod.mk.inj h).2
  unfold remaining
  rw [hr,hh]
  ring

/-- Independent concatenation of assignments at each scale. The product
presentation can then be replaced using presentation_independent. -/
theorem additive_value (N : ℕ → ℝ) (X : ∀ q, ℕ → Inputs A V q)
    {π : (Fin p → A) →ₗ[A] Y} {σ : (Fin q → A) →ₗ[A] W}
    {a b : ℝ} (ha : Value N X π a) (hb : Value N X σ b) :
    Tendsto (fun n => remaining (independentSum (X p n) (X q n))
      (blockPresentation π σ) / N n) atTop (𝓝 (a + b)) := by
  simp only [remaining_add, add_div]
  exact Filter.Tendsto.add ha hb

end Interference

#print axioms Interference.remaining_add
#print axioms Interference.additive_value
