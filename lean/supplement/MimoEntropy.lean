import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The 74/27 entropy converse for the two-antenna nilpotent example

The finite-partition definitions and proof through Weights.shannon
are adapted from Mack Grenfell's Curved Intersections Lean development,
Entropy.lean (OpenAI Codex). Natural logarithms are used throughout. -/
noncomputable section
open scoped Classical
open Finset

namespace Mimo

abbrev Obs (Ω : Type) := OrderDual (Setoid Ω)

section FiniteLaw

variable {Ω : Type}

def same (P : Obs Ω) (a b : Ω) : Prop := (OrderDual.ofDual P).r a b

lemma refl (P : Obs Ω) (a : Ω) : same P a a := (OrderDual.ofDual P).refl a
lemma sym {P : Obs Ω} {a b : Ω} (h : same P a b) : same P b a :=
  (OrderDual.ofDual P).symm h
lemma trans {P : Obs Ω} {a b c : Ω} (h : same P a b) (h' : same P b c) :
    same P a c := (OrderDual.ofDual P).trans h h'
lemma coarsen {P Q : Obs Ω} {a b : Ω} (h : Q ≤ P) (h' : same P a b) :
    same Q a b := Setoid.le_def.mp h h'
lemma both (P Q : Obs Ω) (a b : Ω) :
    same (P ⊔ Q) a b ↔ same P a b ∧ same Q a b := Iff.rfl

variable [Fintype Ω]

def cell (P : Obs Ω) (a : Ω) := univ.filter (fun b => same P b a)

@[simp] lemma mem_cell (P : Obs Ω) (a b : Ω) : b ∈ cell P a ↔ same P b a := by
  simp [cell]

/-- Work on the positive support of the conditional law. Normalization
    to total mass one is not needed for any of the inequalities. -/
structure Weights (Ω : Type) where
  w : Ω → ℝ
  pos : ∀ i, 0 < w i

namespace Weights

variable (μ : Weights Ω)

def mass (P : Obs Ω) (a : Ω) := ∑ b ∈ cell P a, μ.w b
def H (P : Obs Ω) := ∑ a, -(μ.w a * Real.log (μ.mass P a))

lemma mass_pos (P : Obs Ω) (a : Ω) : 0 < μ.mass P a :=
  (μ.pos a).trans_le (single_le_sum (f := μ.w) (fun b _ => (μ.pos b).le)
    ((mem_cell P a a).mpr (refl P a)))

lemma mass_eq {P : Obs Ω} {a b : Ω} (h : same P a b) : μ.mass P a = μ.mass P b := by
  have hc : cell P a = cell P b := by
    ext j
    rw [mem_cell, mem_cell]
    exact ⟨fun h' => trans h' h, fun h' => trans h' (sym h)⟩
  rw [mass, mass, hc]

/-- Independent sampling inside the R-cell gives mass w(a)w(b)/m_R(a)
    to the pair a,b when they have the same R-label. The kernel below
    redistributes it over the intersection of their P and Q cells. -/
def allocation (R P Q : Obs Ω) (i a b : Ω) : ℝ :=
  if same P a i ∧ same Q b i then
    (μ.w a * μ.w b / μ.mass R a) * (μ.w i / μ.mass (P ⊔ Q) i)
  else 0

lemma pair_total {R P Q : Obs Ω} (hp : R ≤ P) (hq : R ≤ Q) (a b : Ω) :
    ∑ i, μ.allocation R P Q i a b ≤
      if same R b a then μ.w a * μ.w b / μ.mass R a else 0 := by
  by_cases hex : ∃ i, same P a i ∧ same Q b i
  · obtain ⟨x, hx, hy⟩ := hex
    have hba : same R b a := trans (coarsen hq hy) (sym (coarsen hp hx))
    rw [ite_eq_left hba]
    have equiv : ∀ i, (same P a i ∧ same Q b i) ↔ same (P ⊔ Q) i x := by
      intro i
      rw [both]
      exact ⟨fun h => ⟨trans (sym h.1) hx, trans (sym h.2) hy⟩,
        fun h => ⟨trans hx (sym h.1), trans hy (sym h.2)⟩⟩
    let c := μ.w a * μ.w b / μ.mass R a
    calc
      _ = ∑ i ∈ cell (P ⊔ Q) x, c * (μ.w i / μ.mass (P ⊔ Q) x) := by
        unfold cell
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        unfold allocation
        by_cases hi : same (P ⊔ Q) i x
        · rw [ite_eq_left ((equiv i).mpr hi), ite_eq_left hi, μ.mass_eq hi]
        · rw [ite_eq_right (mt (equiv i).mp hi), ite_eq_right hi]
      _ = c * (μ.mass (P ⊔ Q) x / μ.mass (P ⊔ Q) x) := by
        rw [← mul_sum]; simp only [div_eq_mul_inv, ← sum_mul, mass]
      _ ≤ _ := by rw [div_self (μ.mass_pos _ _).ne', mul_one]
  · have hn : ∀ i, ¬(same P a i ∧ same Q b i) := fun i h => hex ⟨i,h⟩
    simp only [allocation, ite_eq_right (hn _), sum_const_zero]
    split
    · exact div_nonneg (mul_nonneg (μ.pos a).le (μ.pos b).le) (μ.mass_pos _ _).le
    · exact le_rfl

lemma point_total {R P Q : Obs Ω} (hp : R ≤ P) (i : Ω) :
    ∑ a, ∑ b, μ.allocation R P Q i a b =
      μ.w i * (μ.mass P i * μ.mass Q i / (μ.mass (P ⊔ Q) i * μ.mass R i)) := by
  let c := (μ.w i / μ.mass (P ⊔ Q) i) / μ.mass R i
  calc
    _ = ∑ a ∈ cell P i, ∑ b ∈ cell Q i, μ.w a * (μ.w b * c) := by
      unfold cell
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases ha : same P a i
      · rw [ite_eq_left ha, sum_filter]
        apply sum_congr rfl
        intro b _
        by_cases hb : same Q b i
        · rw [allocation, ite_eq_left (And.intro ha hb), ite_eq_left hb,
            μ.mass_eq (coarsen hp ha)]
          unfold c
          ring
        · simp [allocation, hb]
      · simp [allocation, ha]
    _ = μ.mass P i * (μ.mass Q i * c) := by
      simp only [← mul_sum, ← sum_mul, mass]
    _ = _ := by unfold c; ring

lemma alloc_sum {R P Q : Obs Ω} (hp : R ≤ P) (hq : R ≤ Q) :
    ∑ i, ∑ a, ∑ b, μ.allocation R P Q i a b ≤ ∑ i, μ.w i := by
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  refine (sum_le_sum (fun b _ => μ.pair_total hp hq a b)).trans ?_
  rw [← sum_filter]
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
  rw [← div_eq_mul_inv]
  change μ.w a * μ.mass R a / μ.mass R a ≤ μ.w a
  rw [mul_div_cancel_right₀ _ (μ.mass_pos R a).ne']

/-- Shannon submodularity, with any common function R on the left.
    This proof works directly for real atom weights, including irrational
    ones. It does not use an independence or rational approximation axiom. -/
theorem shannon {R P Q : Obs Ω} (hp : R ≤ P) (hq : R ≤ Q) :
    μ.H (P ⊔ Q) + μ.H R ≤ μ.H P + μ.H Q := by
  have step : ∀ i,
      -(μ.w i * Real.log (μ.mass (P ⊔ Q) i)) + -(μ.w i * Real.log (μ.mass R i))
      ≤ (-(μ.w i * Real.log (μ.mass P i)) + -(μ.w i * Real.log (μ.mass Q i))) +
        ((∑ a, ∑ b, μ.allocation R P Q i a b) - μ.w i) := by
    intro i
    have ha := μ.mass_pos P i
    have hb := μ.mass_pos Q i
    have hc := μ.mass_pos (P ⊔ Q) i
    have hd := μ.mass_pos R i
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hb) (mul_pos hc hd))) (μ.pos i).le
    rw [Real.log_div (mul_pos ha hb).ne' (mul_pos hc hd).ne',
      Real.log_mul ha.ne' hb.ne', Real.log_mul hc.ne' hd.ne'] at h
    rw [μ.point_total hp]
    linarith only [h]
  unfold H
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply (sum_le_sum (fun i _ => step i)).trans
  rw [sum_add_distrib, sum_sub_distrib]
  exact add_le_of_nonpos_right (sub_nonpos.mpr (μ.alloc_sum hp hq))

end Weights
end FiniteLaw

set_option autoImplicit false
variable {Ω Γ Δ A B C D : Type}

def obs (x : Ω → A) : Obs Ω := OrderDual.toDual (Setoid.ker x)

def join (x : Ω → A) (y : Ω → B) (i : Ω) : A × B := (x i,y i)
infixr:68 " ⋈ " => join

structure Law (Ω : Type) [Fintype Ω] extends Weights Ω where
  total : ∑ i, w i = 1

namespace Law
variable [Fintype Ω] [Fintype Γ] (P : Law Ω)

def ent (x : Ω → A) : ℝ := P.toWeights.H (obs x)

theorem cells (x : Ω → A) (i : Ω) :
    P.mass (obs x) i = ∑ j, if x j = x i then P.w j else 0 := by
  rw [Weights.mass, cell, sum_filter]
  exact Finset.sum_congr rfl fun j _ => by
    change (if same (obs x) j i then P.w j else 0) = _
    simp only [show same (obs x) j i ↔ x j = x i from Iff.rfl]

theorem mono {x : Ω → A} {y : Ω → B} (h : ∀ i j, y i = y j → x i = x j) :
    P.ent x ≤ P.ent y := by
  apply Finset.sum_le_sum
  intro i _
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ (P.pos i).le
  apply Real.log_le_log (P.mass_pos _ _)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun j hj => (mem_cell _ _ _).mpr (h j i ((mem_cell _ _ _).mp hj))
  · exact fun j _ _ => (P.pos j).le

theorem equal {x : Ω → A} {y : Ω → B} (h : ∀ i j, x i = x j ↔ y i = y j) :
    P.ent x = P.ent y :=
  le_antisymm (P.mono fun i j => (h i j).mpr) (P.mono fun i j => (h i j).mp)

theorem const (a : A) : P.ent (fun _ => a) = 0 := by
  have hm (i : Ω) : P.mass (obs (fun _ => a)) i = 1 := by
    rw [P.cells]
    simp [P.total]
  unfold ent Weights.H
  simp [hm]

/-- Functional form of submodularity. Both x and y determine z, and
    together they determine t. -/
theorem shannon {x : Ω → A} {y : Ω → B} {z : Ω → C} {t : Ω → D}
    (hx : ∀ i j, x i = x j → z i = z j)
    (hy : ∀ i j, y i = y j → z i = z j)
    (ht : ∀ i j, x i = x j → y i = y j → t i = t j) :
    P.ent t + P.ent z ≤ P.ent x + P.ent y := by
  have he : obs (x ⋈ y) = obs x ⊔ obs y := by
    apply le_antisymm
    · exact Setoid.le_def.mpr fun {_ _} h => Prod.ext h.1 h.2
    · exact Setoid.le_def.mpr fun {_ _} h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have hh := P.toWeights.shannon (R := obs z) (P := obs x) (Q := obs y)
    (Setoid.le_def.mpr fun {i j} h => hx i j h) (Setoid.le_def.mpr fun {i j} h => hy i j h)
  rw [← he] at hh
  have hm : P.ent t ≤ P.ent (x ⋈ y) := P.mono fun i j h =>
    ht i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact (add_le_add_left hm _).trans hh

theorem pair_le {x : Ω → A} {y : Ω → B} {z : Ω → C}
    (h : ∀ i j, x i = x j → y i = y j → z i = z j) :
    P.ent z ≤ P.ent x + P.ent y := by
  have hh := P.shannon (z := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h
  rwa [P.const, add_zero] at hh

theorem subadd (x : Ω → A) (y : Ω → B) : P.ent (x ⋈ y) ≤ P.ent x + P.ent y :=
  P.pair_le fun _ _ h k => Prod.ext h k

def prod (Q : Law Γ) : Law (Ω × Γ) where
  w ij := P.w ij.1 * Q.w ij.2
  pos ij := mul_pos (P.pos _) (Q.pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,Q.total,mul_one,P.total]

theorem prod_joint (Q : Law Γ) (x : Ω → A) (y : Γ → B) :
    (P.prod Q).ent ((x ∘ Prod.fst) ⋈ (y ∘ Prod.snd)) = P.ent x + Q.ent y := by
  let f : Ω × Γ → A × B := (x ∘ Prod.fst) ⋈ (y ∘ Prod.snd)
  have hm (i : Ω) (j : Γ) :
      (P.prod Q).mass (obs f) (i,j) = P.mass (obs x) i * Q.mass (obs y) j := by
    rw [cells, Fintype.sum_prod_type, cells, cells, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : x a = x i <;> by_cases k : y b = y j <;>
      simp [f, join, h, k, prod]
  change (P.prod Q).toWeights.H (obs f) = _
  rw [Weights.H, Fintype.sum_prod_type]
  calc
    _ = ∑ i, ∑ j, ((-(P.w i * Real.log (P.mass (obs x) i))) * Q.w j +
        P.w i * (-(Q.w j * Real.log (Q.mass (obs y) j)))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hm, Real.log_mul (P.mass_pos _ _).ne' (Q.mass_pos _ _).ne']
      change -(P.w i * Q.w j * _) = _
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, P.total,Q.total,mul_one,one_mul]
      rfl

theorem prod_left (Q : Law Γ) (x : Ω → A) :
    (P.prod Q).ent (fun p => x p.1) = P.ent x := by
  have h := P.prod_joint Q x (fun _ => ())
  rw [Q.const,add_zero] at h
  exact Eq.trans ((P.prod Q).equal fun i j => by simp [join]) h

theorem prod_right (Q : Law Γ) (y : Γ → B) :
    (P.prod Q).ent (fun p => y p.2) = Q.ent y := by
  have h := P.prod_joint Q (fun _ => ()) y
  rw [P.const,zero_add] at h
  exact Eq.trans ((P.prod Q).equal fun i j => by simp [join]) h

theorem permute (e : Ω ≃ Ω) (he : ∀ i, P.w (e i) = P.w i) (f : Ω → A) :
    P.ent (fun i => f (e i)) = P.ent f := by
  have h (i : Ω) : P.mass (obs (fun j => f (e j))) i = P.mass (obs f) (e i) := by
    rw [cells,cells]
    exact Fintype.sum_equiv e _ _ fun j => by rw [he]
  unfold ent Weights.H
  exact Fintype.sum_equiv e _ _ fun i => by rw [h,he]

end Law
end Mimo

namespace Mimo
open Finset
variable {Ω Γ Δ A B C D E G H I J : Type}
variable [Fintype Ω] [Fintype Γ] [Fintype Δ]

def Split (P : Law Ω) (x : Ω → A) (y : Ω → B) (z : Ω → C) : Prop :=
  P.ent x + P.ent y + P.ent z ≤ P.ent ((x ⋈ y) ⋈ z)

theorem prod_split (P : Law Ω) (Q : Law Γ) (R : Law Δ)
    (x : Ω → A) (y : Γ → B) (z : Δ → C) :
    Split ((P.prod Q).prod R) (fun p => x p.1.1) (fun p => y p.1.2) (fun p => z p.2) := by
  let f : Ω × Γ → A := fun p => x p.1
  let g : Ω × Γ → B := fun p => y p.2
  have hx := (P.prod Q).prod_left R f
  have hy := (P.prod Q).prod_left R g
  have hz := (P.prod Q).prod_right R z
  have he := (P.prod Q).prod_joint R (f ⋈ g) z
  have hf : (P.prod Q).ent (f ⋈ g) = (P.prod Q).ent f + (P.prod Q).ent g := by
    unfold f g
    rw [P.prod_left, P.prod_right]
    exact P.prod_joint Q x y
  rw [hf, ← hx, ← hy, ← hz] at he
  exact he.symm.le

namespace Split
variable {P : Law Ω} {x : Ω → A} {y : Ω → B} {z : Ω → C}

theorem swap (h : Split P x y z) : Split P y x z := by
  have hm : P.ent ((x ⋈ y) ⋈ z) ≤ P.ent ((y ⋈ x) ⋈ z) := by
    apply P.mono
    simp only [join,Prod.mk.injEq]
    tauto
  unfold Split at *
  linarith only [h,hm]

theorem rot (h : Split P x y z) : Split P y z x := by
  have hm : P.ent ((x ⋈ y) ⋈ z) ≤ P.ent ((y ⋈ z) ⋈ x) := by
    apply P.mono
    simp only [join,Prod.mk.injEq]
    tauto
  unfold Split at *
  linarith only [h,hm]

theorem pair (h : Split P x y z) : P.ent x + P.ent y ≤ P.ent (x ⋈ y) := by
  unfold Split at h
  linarith only [h,P.subadd (x ⋈ y) z]

theorem local_obs (h : Split P x y z) (v : Ω → D)
    (hv : ∀ i j, x i = x j → v i = v j) :
    P.ent v + P.ent y + P.ent z ≤ P.ent (v ⋈ (y ⋈ z)) := by
  have hr : P.ent ((x ⋈ y) ⋈ z) + P.ent v ≤ P.ent x + P.ent (v ⋈ (y ⋈ z)) := by
    apply P.shannon hv
    · exact fun i j e => congrArg Prod.fst e
    · simp only [join,Prod.mk.injEq]
      tauto
  unfold Split at h
  linarith only [hr,h]

/-- Adding y to x through a projected channel with independent noise z.
u is the full observation of x and y, invertible in x for each y.
The target t can be reconstructed either from (u,z) or from (r,y). -/
theorem processing (h : Split P x y z) (u : Ω → D) (r : Ω → E) (t : Ω → G)
    (inv : ∀ i j, u i = u j → y i = y j → x i = x j)
    (one : ∀ i j, u i = u j → z i = z j → t i = t j)
    (two : ∀ i j, r i = r j → y i = y j → t i = t j) :
    P.ent t ≤ P.ent r + P.ent u - P.ent x := by
  have hs : P.ent ((x ⋈ y) ⋈ z) + P.ent t ≤ P.ent (u ⋈ z) + P.ent (r ⋈ y) := by
    apply P.shannon
    · exact fun i j e => one i j (congrArg Prod.fst e) (congrArg Prod.snd e)
    · exact fun i j e => two i j (congrArg Prod.fst e) (congrArg Prod.snd e)
    · intro i j hu hr
      have hy : y i = y j := congrArg Prod.snd hr
      have hz : z i = z j := congrArg Prod.snd hu
      exact Prod.ext (Prod.ext (inv i j (congrArg Prod.fst hu) hy) hy) hz
  unfold Split at h
  linarith only [hs,h,P.subadd u z,P.subadd r y]

/-- Two observations u,v share the input x. Their combination w is a
shift of a clean joint signal r. The statistic b of the shared input
can be decoded after the other inputs y and z are given. The statistic
k of the other inputs is visible in w alone. -/
theorem shared_input (h : Split P x y z)
    (u : Ω → D) (v : Ω → E) (r : Ω → G) (w : Ω → H) (b : Ω → I) (k : Ω → J)
    (hb : ∀ i j, x i = x j → b i = b j)
    (combine : ∀ i j, u i = u j → v i = v j → w i = w j)
    (invert : ∀ i j, u i = u j → v i = v j → x i = x j → y i = y j ∧ z i = z j)
    (shift : ∀ i j, r i = r j → x i = x j → w i = w j)
    (see : ∀ i j, w i = w j → k i = k j)
    (known : ∀ i j, y i = y j → z i = z j → k i = k j)
    (reveal : ∀ i j, w i = w j → y i = y j → z i = z j → b i = b j) :
    P.ent k + P.ent b ≤ P.ent w ∧
    P.ent w ≤ P.ent u + P.ent v + P.ent r - P.ent y - P.ent z := by
  have hlo : P.ent (b ⋈ (y ⋈ z)) + P.ent k ≤ P.ent w + P.ent (y ⋈ z) := by
    apply P.shannon see
    · exact fun i j e => known i j (congrArg Prod.fst e) (congrArg Prod.snd e)
    · exact fun i j hw e => Prod.ext (reveal i j hw (congrArg Prod.fst e)
        (congrArg Prod.snd e)) e
  have hup : P.ent ((x ⋈ y) ⋈ z) + P.ent w ≤ P.ent (u ⋈ v) + P.ent (r ⋈ x) := by
    apply P.shannon
    · exact fun i j e => combine i j (congrArg Prod.fst e) (congrArg Prod.snd e)
    · exact fun i j e => shift i j (congrArg Prod.fst e) (congrArg Prod.snd e)
    · intro i j e e'
      have hx : x i = x j := congrArg Prod.snd e'
      have h' := invert i j (congrArg Prod.fst e) (congrArg Prod.snd e) hx
      exact Prod.ext (Prod.ext hx h'.1) h'.2
  constructor
  · linarith only [hlo,P.subadd y z,h.local_obs b hb]
  · unfold Split at h
    linarith only [hup,h,P.subadd u v,P.subadd r x]

end Split
end Mimo

namespace Mimo
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

/-- A fresh independent copy z of x is used only through two entropy
identities. The proof first derives the entropy triangle inequality. -/
theorem sum_difference_three {P : Law Ω} {x y z : Ω → ℝ} (h : Split P x y z)
    (hz : P.ent z = P.ent x) (hd : P.ent (z-y) = P.ent (x-y)) :
    P.ent (x+y) + P.ent x + P.ent y ≤ 3*P.ent (x-y) := by
  have tri : P.ent ((x ⋈ y) ⋈ z) + P.ent (x-z) ≤
      P.ent ((x-y) ⋈ (z-y)) + P.ent (x ⋈ z) := by
    apply P.shannon
    · intro i j h'
      simp only [join, Prod.mk.injEq, Pi.sub_apply] at h' ⊢
      linarith only [h'.1,h'.2]
    · intro i j h'
      simp only [join, Prod.mk.injEq] at h'
      simp only [Pi.sub_apply, h'.1,h'.2]
    · intro i j h' hx
      simp only [join, Prod.mk.injEq, Pi.sub_apply] at h' hx ⊢
      exact ⟨⟨hx.1,by linarith only [h'.1,hx.1]⟩,hx.2⟩
  have lower : P.ent ((x ⋈ y) ⋈ z) + P.ent (x+y) ≤
      P.ent (x ⋈ y) + P.ent ((x+y-z) ⋈ z) := by
    apply P.shannon
    · intro i j h'
      simp only [join, Prod.mk.injEq] at h'
      simp only [Pi.add_apply,h'.1,h'.2]
    · intro i j h'
      simp only [join, Prod.mk.injEq, Pi.sub_apply, Pi.add_apply] at h' ⊢
      linarith only [h'.1,h'.2]
    · intro i j h' hz'
      exact Prod.ext h' (show z i = z j from congrArg Prod.snd hz')
  have upper : P.ent ((x ⋈ y) ⋈ z) + P.ent (x+y-z) ≤
      P.ent ((x-z) ⋈ y) + P.ent ((z-y) ⋈ x) := by
    apply P.shannon
    · intro i j h'
      simp only [join, Prod.mk.injEq, Pi.sub_apply, Pi.add_apply] at h' ⊢
      linarith only [h'.1,h'.2]
    · intro i j h'
      simp only [join, Prod.mk.injEq, Pi.sub_apply, Pi.add_apply] at h' ⊢
      linarith only [h'.1,h'.2]
    · intro i j h' hx
      simp only [join, Prod.mk.injEq, Pi.sub_apply] at h' hx ⊢
      exact ⟨⟨hx.2,h'.2⟩,by linarith only [h'.1,hx.2]⟩
  unfold Split at h
  have rt : P.ent (x-z) + P.ent y ≤ P.ent (x-y) + P.ent (z-y) := by
    linarith only [h,tri,P.subadd (x-y) (z-y),P.subadd x z]
  have lo : P.ent (x+y) ≤ P.ent (x+y-z) := by
    linarith only [h,lower,P.subadd x y,P.subadd (x+y-z) z]
  linarith only [lo,upper,P.subadd (x-z) y,P.subadd (z-y) x,rt,h,hz,hd]

/-- Tao (23) for arbitrary independent finite-support real-valued laws.
The auxiliary copy is constructed on the product and then eliminated. -/
theorem tao (P : Law Ω) (Q : Law Γ) (a : Ω → ℝ) (b : Γ → ℝ) :
    (P.prod Q).ent (fun p => a p.1 + b p.2) +
    (P.prod Q).ent (fun p => a p.1) + (P.prod Q).ent (fun p => b p.2) ≤
    3*(P.prod Q).ent (fun p => a p.1 - b p.2) := by
  let e : ((Ω × Γ) × Ω) ≃ ((Ω × Γ) × Ω) :=
    ⟨fun p => ((p.2,p.1.2),p.1.1),fun p => ((p.2,p.1.2),p.1.1),
      fun _ => rfl,fun _ => rfl⟩
  have he (i : (Ω × Γ) × Ω) : ((P.prod Q).prod P).w (e i) = ((P.prod Q).prod P).w i := by
    change P.w i.2 * Q.w i.1.2 * P.w i.1.1 = P.w i.1.1 * Q.w i.1.2 * P.w i.2
    ring
  have h := sum_difference_three (prod_split P Q P a b a)
    (((P.prod Q).prod P).permute e he (fun p => a p.1.1))
    (((P.prod Q).prod P).permute e he (fun p => a p.1.1 - b p.1.2))
  rw [← (P.prod Q).prod_left P (fun p => a p.1 + b p.2),
      ← (P.prod Q).prod_left P (fun p => a p.1),
      ← (P.prod Q).prod_left P (fun p => b p.2),
      ← (P.prod Q).prod_left P (fun p => a p.1 - b p.2)]
  exact h

end Mimo

namespace Mimo
abbrev Vec := ℝ × ℝ
variable {Ω : Type} [Fintype Ω] {P : Law Ω}
variable {A B C : Ω → Vec}

/-- Recording the second coordinate. -/
def low (x : Ω → Vec) (i : Ω) : ℝ := (x i).2

def plus (x y : Ω → Vec) (i : Ω) : Vec :=
  ((x i).1+(y i).1,(x i).2+(y i).2)

/-- A − B + J B, with J(x,y) = (y,0). -/
def skew (x y : Ω → Vec) (i : Ω) : Vec :=
  ((x i).1-(y i).1+(y i).2,(x i).2-(y i).2)

def bump (x : Ω → Vec) (s : Ω → ℝ) (i : Ω) : Vec := ((x i).1+s i,(x i).2)

def total (x y z : Ω → Vec) (i : Ω) : ℝ := (x i).2+(y i).2+(z i).2

/-- All recoveries in the three data-processing bounds reduce to equalities
of real coordinates. This tactic splits product equalities before elimination. -/
local macro "coordinates" : tactic =>
  `(tactic| (intros
             simp only [plus,skew,low,bump,total,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,
               Prod.ext_iff] at *
             repeat' apply And.intro
             all_goals linarith))

/-- Shared B. Adding the two observations exposes A+C+JB. -/
theorem shared_B (h : Split P A B C) :
    P.ent (low A + low C) + P.ent (low B) ≤ P.ent (bump (plus A C) (low B)) ∧
    P.ent (bump (plus A C) (low B)) ≤
      P.ent (plus B C) + P.ent (skew A B) + P.ent (plus A C) - P.ent A - P.ent C := by
  apply h.swap.shared_input <;> coordinates

/-- Shared A. The combination is (A+C)−(I+J)(A−B+JB) = B+C−JA. -/
theorem shared_A (h : Split P A B C) :
    P.ent (low B + low C) + P.ent (low A) ≤ P.ent (bump (plus B C) (-low A)) ∧
    P.ent (bump (plus B C) (-low A)) ≤
      P.ent (plus A C) + P.ent (skew A B) + P.ent (plus B C) - P.ent B - P.ent C := by
  apply h.shared_input <;> coordinates

/-- Shared C. The combination is (A+C)−(I−J)(B+C) = A−B+JB+JC. -/
theorem shared_C (h : Split P A B C) :
    P.ent (low A - low B) + P.ent (low C) ≤ P.ent (bump (skew A B) (low C)) ∧
    P.ent (bump (skew A B) (low C)) ≤
      P.ent (plus A C) + P.ent (plus B C) + P.ent (skew A B) - P.ent A - P.ent B := by
  apply h.rot.rot.shared_input <;> coordinates

theorem proj_pair (h : Split P A B C) :
    P.ent (low A + low B) ≤ P.ent (low A) + P.ent (plus A B) - P.ent A := by
  have h₁ := h.processing (plus A B) (low A) (low A + low B)
    (by coordinates) (by coordinates) (by coordinates)
  exact h₁

/-- The six possible starting observations for the entropy of a+b+c.
The signed observation at receiver three is handled by the sum-difference step. -/
theorem six_increments (h : Split P A B C) :
    P.ent (total A B C) ≤ P.ent (low A + low C) + P.ent (plus B C) - P.ent C ∧
    P.ent (total A B C) ≤ P.ent (low B) + P.ent (plus B C) - P.ent B +
      P.ent (plus A C) - P.ent C ∧
    P.ent (total A B C) ≤ P.ent (low B + low C) + P.ent (plus A C) - P.ent C ∧
    P.ent (total A B C) ≤ P.ent (low A) + P.ent (plus A C) - P.ent A +
      P.ent (plus B C) - P.ent C ∧
    P.ent (total A B C) ≤ P.ent (low A + low B) + P.ent (plus B C) - P.ent B ∧
    P.ent (total A B C) ≤ P.ent (low C) + P.ent (plus B C) +
      P.ent (plus A C) - 2*P.ent C := by
  have hac := h.rot.rot.swap
  have hcb := h.rot.swap
  have hca := h.rot.rot
  have hbc := h.rot
  have h₁ := hcb.processing (plus B C) (low A + low C) (total A B C)
    (by coordinates) (by coordinates) (by coordinates)
  have h₃ := hca.processing (plus A C) (low B + low C) (total A B C)
    (by coordinates) (by coordinates) (by coordinates)
  have h₅ := hbc.processing (plus B C) (low A + low B) (total A B C)
    (by coordinates) (by coordinates) (by coordinates)
  have h₆ := hcb.processing (plus B C) (low C) (low B + low C)
    (by coordinates) (by coordinates) (by coordinates)
  exact ⟨h₁,by linarith only [h₃,proj_pair hbc],h₃,by linarith only [h₁,proj_pair hac],
    h₅,by linarith only [h₃,h₆]⟩

end Mimo

namespace Mimo
variable {Ω Γ Δ : Type} [Fintype Ω] [Fintype Γ] [Fintype Δ]
variable {P : Law Ω} {A B C : Ω → Vec}

/-- Add independent copies in the first two factors. The third input
has no effect on Tao's one-dimensional inequality. -/
theorem tao_inputs (p : Law Ω) (q : Law Γ) (r : Law Δ) (x : Ω → Vec) (y : Γ → Vec) :
    let μ := (p.prod q).prod r
    let a : (Ω × Γ) × Δ → ℝ := fun i => (x i.1.1).2
    let b : (Ω × Γ) × Δ → ℝ := fun i => (y i.1.2).2
    μ.ent (a+b) + μ.ent a + μ.ent b ≤ 3*μ.ent (a-b) := by
  have ht := tao p q (low x) (low y)
  rw [← (p.prod q).prod_left r (fun i => low x i.1 + low y i.2),
    ← (p.prod q).prod_left r (fun i => low x i.1),
    ← (p.prod q).prod_left r (fun i => low y i.2),
    ← (p.prod q).prod_left r (fun i => low x i.1 - low y i.2)] at ht
  exact ht

/-- Three bounds on the projected output entropy, in nats before normalization. -/
theorem three_t_bounds (h : Split P A B C)
    (ht : P.ent (low A + low B) + P.ent (low A) + P.ent (low B) ≤
      3 * P.ent (low A - low B)) :
    let t := P.ent (total A B C)
    let u := P.ent (plus B C)
    let v := P.ent (plus A C)
    let w := P.ent (skew A B)
    let a := P.ent A
    let b := P.ent B
    let c := P.ent C
    2*t ≤ 3*u+2*v+w-a-b-3*c ∧
    2*t ≤ 2*u+3*v+w-a-b-3*c ∧
    6*t ≤ 9*u+8*v+3*w-4*a-5*b-8*c := by
  obtain ⟨hac,hb,hbc,ha,hab,hc⟩ := six_increments h
  have hi := (shared_B h).1.trans (shared_B h).2
  have hj := (shared_A h).1.trans (shared_A h).2
  have hk := (shared_C h).1.trans (shared_C h).2
  dsimp only
  exact ⟨by linarith only [hi,hac,hb],by linarith only [hj,hbc,ha],
    by linarith only [hk,ht,hab,ha,hb,hc]⟩

/-- Direct links diag(√2,1), √2 I, √2 I. The cross terms are I except
for the third receiver's second cross input, where the link is −I+J. -/
def first (x y z : Ω → Vec) (i : Ω) : Vec :=
  (Real.sqrt 2 * (x i).1 + (plus y z i).1, (x i).2 + (plus y z i).2)

def out (x s : Ω → Vec) (i : Ω) : Vec :=
  (Real.sqrt 2 * (x i).1 + (s i).1, Real.sqrt 2 * (x i).2 + (s i).2)

def high (x : Ω → Vec) (i : Ω) : ℝ := (x i).1

def level (μ : Law Ω) (x : Ω → Vec) := max (μ.ent (high x)) (μ.ent (low x))

def normalizer (μ : Law Ω) (x y z : Ω → Vec) :=
  max (level μ (first x y z))
    (max (level μ (out y (plus x z))) (level μ (out z (skew x y))))

theorem split_output (P : Law Ω) (x : Ω → Vec) :
    P.ent x ≤ P.ent (high x) + P.ent (low x) :=
  P.pair_le fun _ _ h₁ h₂ => Prod.ext h₁ h₂

theorem limit_output {y : Ω → Vec} {N : ℝ} (h : level P y ≤ N) : P.ent y ≤ 2*N := by
  obtain ⟨hh,hl⟩ := max_le_iff.mp h
  linarith only [hh,hl,split_output P y]

theorem clean_first (P : Law Ω) (A B C : Ω → Vec) :
    P.ent (first A B C) ≤ P.ent A + P.ent (plus B C) := by
  apply P.pair_le
  intro i j hx hs
  unfold first
  rw [hx,hs]

theorem clean_out (P : Law Ω) (x s : Ω → Vec) :
    P.ent (out x s) ≤ P.ent x + P.ent s := by
  apply P.pair_le
  intro i j hx hs
  unfold out
  rw [hx,hs]

theorem first_projection {N : ℝ} (h : level P (first A B C) ≤ N) :
    P.ent (first A B C) ≤ N + P.ent (total A B C) := by
  have he : low (first A B C) = total A B C := by
    funext i
    simp [low,first,total,plus,add_assoc]
  have hs := split_output P (first A B C)
  rw [he] at hs
  exact hs.trans (add_le_add_left (max_le_iff.mp h).1 _)

abbrev Rates := ℝ × ℝ × ℝ

def increases (P : Law Ω) (A B C : Ω → Vec) : Rates :=
  (P.ent (first A B C) - P.ent (plus B C),
   P.ent (out B (plus A C)) - P.ent (plus A C),
   P.ent (out C (skew A B)) - P.ent (skew A B))

theorem eliminate {u v w t a b c N x y z : ℝ}
    (h₁ : 2*t ≤ 3*u+2*v+w-a-b-3*c)
    (h₂ : 2*t ≤ 2*u+3*v+w-a-b-3*c)
    (h₃ : 6*t ≤ 9*u+8*v+3*w-4*a-5*b-8*c)
    (hu : x+u ≤ 2*N) (hv : y+v ≤ 2*N) (hw : z+w ≤ 2*N)
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) (hp : x+u ≤ N+t) :
    4*x+3*y+4*z ≤ 10*N ∧ 3*x+4*y+4*z ≤ 10*N ∧ 13*x+13*y+11*z ≤ 34*N := by
  exact ⟨by linarith only [h₁,hu,hv,hw,ha,hb,hc,hp],
    by linarith only [h₂,hv,hw,ha,hb,hc,hp],
    by linarith only [h₃,hu,hv,hw,ha,hb,hc,hp]⟩

theorem information_bound (h : Split P A B C)
    (ht : P.ent (low A + low B) + P.ent (low A) + P.ent (low B) ≤
      3 * P.ent (low A - low B)) :
    let s := increases P A B C
    27*(s.1+s.2.1+s.2.2) ≤ 74*normalizer P A B C := by
  let N := normalizer P A B C
  have hn : normalizer P A B C ≤ N := le_rfl
  unfold normalizer at hn
  rw [max_le_iff,max_le_iff] at hn
  obtain ⟨h₁,h₂,h₃⟩ := three_t_bounds h ht
  have hu := limit_output hn.1
  have hv := limit_output hn.2.1
  have hw := limit_output hn.2.2
  have hp := first_projection hn.1
  let s := increases P A B C
  have hx : s.1 ≤ P.ent A := sub_le_iff_le_add.mpr (clean_first P A B C)
  have hy : s.2.1 ≤ P.ent B := sub_le_iff_le_add.mpr (clean_out P B _)
  have hz : s.2.2 ≤ P.ent C := sub_le_iff_le_add.mpr (clean_out P C _)
  have hh := eliminate h₁ h₂ h₃ (N := N) (x := s.1) (y := s.2.1) (z := s.2.2)
    (by simpa only [s,increases,sub_add_cancel] using hu)
    (by simpa only [s,increases,sub_add_cancel] using hv)
    (by simpa only [s,increases,sub_add_cancel] using hw)
    hx hy hz (by simpa only [s,increases,sub_add_cancel] using hp)
  change 27*(s.1+s.2.1+s.2.2) ≤ 74*N
  linarith only [hh.1,hh.2.1,hh.2.2]

end Mimo

namespace Mimo

/-- Arbitrary independent finite-support inputs. The three functions
can identify many atoms, and weights need not be rational. -/
structure Experiment where
  U : Type
  V : Type
  W : Type
  [finU : Fintype U]
  [finV : Fintype V]
  [finW : Fintype W]
  p : Law U
  q : Law V
  r : Law W
  x : U → Vec
  y : V → Vec
  z : W → Vec

attribute [instance] Experiment.finU Experiment.finV Experiment.finW

namespace Experiment
variable (e : Experiment)

abbrev Ω := (e.U × e.V) × e.W
def μ : Law e.Ω := (e.p.prod e.q).prod e.r
def A (i : e.Ω) := e.x i.1.1
def B (i : e.Ω) := e.y i.1.2
def C (i : e.Ω) := e.z i.2

def N := normalizer e.μ e.A e.B e.C
def gain := increases e.μ e.A e.B e.C
def rates : Rates := (e.gain.1/e.N, e.gain.2.1/e.N, e.gain.2.2/e.N)

theorem raw : 27*(e.gain.1+e.gain.2.1+e.gain.2.2) ≤ 74*e.N :=
  information_bound (prod_split e.p e.q e.r e.x e.y e.z) (tao_inputs e.p e.q e.r e.x e.y)

theorem bound (hn : 0 < e.N) : e.rates.1 + e.rates.2.1 + e.rates.2.2 ≤ 74/27 := by
  unfold rates
  dsimp only
  rw [← add_div, ← add_div, div_le_iff₀ hn]
  linarith only [e.raw]

end Experiment

/-- The downward boxes, the origin and topological closure in the
finite-entropy formula. No normalized tuple is used at N=0. -/
def region : Set Rates := closure (insert 0
  {d | ∃ e : Experiment, 0 < e.N ∧ 0 ≤ d ∧ d ≤ e.rates})

theorem converse {d : Rates} (h : d ∈ region) : d.1 + d.2.1 + d.2.2 ≤ 74/27 := by
  let halfspace : Set Rates := {a | a.1 + a.2.1 + a.2.2 ≤ 74/27}
  have closed : IsClosed halfspace :=
    isClosed_le ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)) continuous_const
  have hsub : region ⊆ halfspace := by
    refine closure_minimal ?_ closed
    rintro a (rfl | ⟨e,hn,_,ha⟩)
    · change (0:ℝ)+0+0 ≤ 74/27
      norm_num
    · exact (add_le_add (add_le_add ha.1 ha.2.1) ha.2.2).trans (e.bound hn)
  exact hsub h

end Mimo

namespace Mimo

/-- Conversion to the precise base-two entropy convention in the paper. -/
def bits {Ω A : Type} [Fintype Ω] (P : Law Ω) (x : Ω → A) : ℝ :=
  P.ent x / Real.log 2

def bitLevel {Ω : Type} [Fintype Ω] (P : Law Ω) (x : Ω → Vec) :=
  max (bits P (high x)) (bits P (low x))

theorem logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)

theorem maximum_bits (a b : ℝ) :
    max (a/Real.log 2) (b/Real.log 2) = max a b / Real.log 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h logTwo.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h logTwo.le)]

namespace Experiment
variable (e : Experiment)

def bitN := max (bitLevel e.μ (first e.A e.B e.C))
  (max (bitLevel e.μ (out e.B (plus e.A e.C))) (bitLevel e.μ (out e.C (skew e.A e.B))))

def bitRates : Rates :=
  ((bits e.μ (first e.A e.B e.C) - bits e.μ (plus e.B e.C)) / e.bitN,
   (bits e.μ (out e.B (plus e.A e.C)) - bits e.μ (plus e.A e.C)) / e.bitN,
   (bits e.μ (out e.C (skew e.A e.B)) - bits e.μ (skew e.A e.B)) / e.bitN)

theorem bitN_eq : e.bitN = e.N / Real.log 2 := by
  simp only [bitN, bitLevel, bits, maximum_bits]
  rfl

theorem bitRates_eq : e.bitRates = e.rates := by
  have hc (a b : ℝ) :
      (a / Real.log 2 - b / Real.log 2) / (e.N / Real.log 2) = (a-b)/e.N := by
    rw [← sub_div, div_div_div_cancel_right₀ logTwo.ne']
  simp only [bitRates,bits,e.bitN_eq,hc]
  rfl

end Experiment

def bitRegion : Set Rates := closure (insert 0
  {d | ∃ e : Experiment, 0 < e.bitN ∧ 0 ≤ d ∧ d ≤ e.bitRates})

theorem bitRegion_eq : bitRegion = region := by
  have h (e : Experiment) : 0 < e.bitN ↔ 0 < e.N := by
    rw [e.bitN_eq, lt_div_iff₀ logTwo, zero_mul]
  simp only [bitRegion, region, h, Experiment.bitRates_eq]

/-- Proposition 6, numerical converse, with the finite-entropy formula
as the sole interface to the operational channel. -/
theorem sum_dof {d : Rates} (h : d ∈ bitRegion) : d.1 + d.2.1 + d.2.2 ≤ 74/27 := by
  rw [bitRegion_eq] at h
  exact converse h

end Mimo

#print axioms Mimo.Weights.shannon
#print axioms Mimo.tao
#print axioms Mimo.shared_A
#print axioms Mimo.shared_B
#print axioms Mimo.shared_C
#print axioms Mimo.six_increments
#print axioms Mimo.three_t_bounds
#print axioms Mimo.Experiment.raw
#print axioms Mimo.sum_dof
