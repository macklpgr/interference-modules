import ReceiverEvaluation
import RelationEntropy

/-! The receiver budget for a single participating component, starting
from the presentation limits, masking and projection estimates. -/

noncomputable section
namespace Interference
open Mimo Module LinearMap Filter Topology

/-- A finite random variable with an arbitrary sample space and law. -/
structure Draw (Y : Type) where
  Ω : Type
  [finite : Fintype Ω]
  law : Law Ω
  val : Ω → Y

attribute [instance] Draw.finite

def Draw.H {Y : Type} (d : Draw Y) := d.law.ent d.val

variable {A V P : Type} [Ring A] [AddCommGroup V] [Module A V] [Module ℝ V]

/-- Hom from the free module on q generators is the assignment of q input
vectors. Applying an assignment to a row gives its linear combination. -/
abbrev Inputs (A V : Type) [Ring A] [AddCommGroup V] [Module A V] (q : ℕ) :=
  Draw ((Fin q → A) →ₗ[A] V)

def remaining {q : ℕ} (X : Inputs A V q) {W : Type} [AddCommGroup W] [Module A W]
    (π : (Fin q → A) →ₗ[A] W) :=
  X.H - X.law.ent (relations π ∘ X.val)

def masked {q : ℕ} (X : Inputs A V q) (Z : Draw (P → V)) (G : P → Fin q → A) :=
  (X.law.prod Z.law).ent (fun ij => (fun p => X.val ij.1 (G p)) + Z.val ij.2)

def projected (L : (P → V) →ₗ[ℝ] V) (U : Submodule ℝ V) (Z : Draw (P → V)) :=
  Z.law.ent (fun i => U.mkQ (L (Z.val i)))

variable {ι : Type} [Fintype ι] (F T : ι → Type)
  [∀ i, Field (F i)] [∀ i, AddCommGroup (T i)] [∀ i, Module A (T i)]
  [∀ i, Module (F i) (T i)] [∀ i, SMulCommClass A (F i) (T i)]

/-- Equations (value) and (expand) of Section 5 on every finite set of generators. -/
def Profile (c : ι → ℝ) (N : ℕ → ℝ) (X : ∀ q, ℕ → Inputs A V q) : Prop :=
  ∀ (q : ℕ) (W : Type) [AddCommGroup W] [Module A W] (π : (Fin q → A) →ₗ[A] W),
    Function.Surjective π →
    Tendsto (fun n => remaining (X q n) π / N n) atTop (𝓝 (character A F T c W))

omit [Module ℝ V] in
/-- Evaluation at the free module on one generator recovers the mass. -/
theorem profile_mass (c : ι → ℝ) (N : ℕ → ℝ) (X : ∀ q, ℕ → Inputs A V q)
    (hp : Profile F T c N X) {h : ℝ}
    (hx : Tendsto (fun n => (X 1 n).H / N n) atTop (𝓝 h)) :
    ∑ i, c i * finrank (F i) (T i) = h := by
  let π : (Fin 1 → A) →ₗ[A] A := LinearMap.proj 0
  have hi : Function.Injective π := by
    intro a b he
    funext i
    rw [Subsingleton.elim i 0]
    exact he
  have hs : Function.Surjective π := fun a => ⟨fun _ => a,rfl⟩
  have hr (n : ℕ) : remaining (X 1 n) π = (X 1 n).H := by
    have he : relations π ∘ (X 1 n).val = fun _ => (0 : ker π →ₗ[A] V) := by
      funext ω
      apply LinearMap.ext
      rintro ⟨v,hv⟩
      change (X 1 n).val ω v = 0
      rw [show v = 0 from hi ((mem_ker.mp hv).trans (map_zero π).symm), map_zero]
    rw [remaining, he, Law.const, sub_zero]
  have ht := hp 1 A π hs
  simp only [hr] at ht
  refine Eq.trans ?_ (tendsto_nhds_unique ht hx)
  apply Finset.sum_congr rfl
  intro i _
  rw [(ringLmapEquivSelf A (F i) (T i)).finrank_eq]

/-- Upper masking estimate of Section 4, for each fixed list of rows. -/
def Mask (m : ℝ) (N : ℕ → ℝ) (X : ∀ q, ℕ → Inputs A V q) (Z : ℕ → Draw (P → V)) :=
  ∀ (q : ℕ) (G : P → Fin q → A) (δ : ℝ), 0 < δ →
    ∀ᶠ n in atTop, masked (X q n) (Z n) G / N n ≤ m + δ

/-- Projected output lower estimate after replacement by reference inputs. -/
def Projects (m : ℝ) (N : ℕ → ℝ) (Z : ℕ → Draw (P → V)) (L : (P → V) →ₗ[ℝ] V) :=
  ∀ (U : Submodule ℝ V) (δ : ℝ), 0 < δ →
    ∀ᶠ n in atTop, m - finrank ℝ U - δ ≤ projected L U (Z n) / N n

variable [Fintype P] [∀ i, Module.Finite (F i) (T i)] [∀ i, Module.Finite A (T i)]

/-- Section 6 for one participating component. No growth of N is assumed. -/
theorem receiver_budget (c : ι → ℝ) (N : ℕ → ℝ) (hn : ∀ n, 0 < N n)
    (X : ∀ q, ℕ → Inputs A V q) (Z : ℕ → Draw (P → V))
    (L : (P → V) →ₗ[ℝ] V) (m : ℝ)
    (hp : Profile F T c N X) (hm : Mask m N X Z) (hl : Projects m N Z L)
    (U : Submodule ℝ V) :
    ∑ i, c i * finrank (F i) (receiver A (F i) (T i) L U) ≤ finrank ℝ U := by
  obtain ⟨q,π,hπ⟩ := Module.Finite.exists_fin' A (Assembly A F T L U)
  let z := tuple A F T L U
  choose G hg using fun p => hπ (z p)
  have ht := (hp q _ π hπ).sub (hp q _ (impose π z) (impose_surjective hπ z))
  rw [← evaluation A F T L U c]
  by_contra! h
  let δ := (character A F T c (Assembly A F T L U) -
    character A F T c (Assembly A F T L U ⧸ Submodule.span A (Set.range z)) -
      finrank ℝ U) / 3
  have hd : 0 < δ := div_pos (sub_pos.mpr h) (by norm_num)
  have hb : character A F T c (Assembly A F T L U) -
      character A F T c (Assembly A F T L U ⧸ Submodule.span A (Set.range z)) ≤
      finrank ℝ U + 2 * δ := by
    apply le_of_tendsto ht
    filter_upwards [hm q G δ hd, hl U δ hd] with n h₁ h₂
    have e := presentation_bound (X q n).law (Z n).law (X q n).val (Z n).val hπ hg L U
      (tuple_received A F T L U)
    have he : remaining (X q n) π - remaining (X q n) (impose π z) +
        projected L U (Z n) ≤ masked (X q n) (Z n) G := by
      unfold remaining projected masked Draw.H
      linarith only [e]
    have he' := div_le_div_of_nonneg_right he (hn n).le
    rw [add_div, sub_div] at he'
    linarith only [he',h₁,h₂]
  unfold δ at hd hb
  linarith only [hd,hb]

end Interference

#print axioms Interference.profile_mass
#print axioms Interference.receiver_budget
