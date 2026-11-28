/-
Eighty-sixth Lean file (after version 4). A step towards Theorem LB on a curved manifold: pointwise, in a chart, at
the population level, CONDITIONAL on the expansion of the squared distance. Namespace `CTG.CurvedLB`. Written by a
subagent of the author-side session (task A198), checked here.

`alg` (the fourth Gaussian moments of the cubic term of the distance plus the gradient of the density give the Koszul
contraction), `model_LB` (limit for a model kernel under the hypothesis structures `GMom`, `ModelHyp`), `stein`,
`gauss_GMom` (exp(−G₀(u,u)/2) has the Isserlis moments with G₀⁻¹), `dist_model`, `Q2_eq_lapB`, `curved_LB`:
for L_ξ f = (2/ξ²)(f(0) − ∫k_ξ w f / ∫k_ξ w), k_ξ = 1_{‖v‖≤r} exp(−ρ(v)/(2ξ²)) (Gaussian profile, c_h = 1),
|L_ξ f + lapB G f 0 + 2 g^{ij} ∂_i f ℓᵐ_j| ≤ C ξ for small ξ, with `lapB` of `CorrelationsToGeometryLaplaceBeltrami`.

HYPOTHESES of `curved_LB`: (distance) |ρ(v) − G(0)(v,v) − ½ DG(v)(v,v)| ≤ C_R‖v‖⁴ near 0 — NOT proved for the
Riemannian distance; (density) |w(v)/w₀ − (1 + ℓ(v))| ≤ C_S‖v‖² with ℓ_j = ½ tr(G⁻¹ ∂_j G) + ℓᵐ_j — that this is
∂_j log √det g is not used; (f) a local Taylor bound of third order; G(0) symmetric and positive, DG symmetric;
a smallness condition on the truncation radius; measurability.
NOT shown: the error O(ξ²) (only O(ξ)); profiles other than the Gaussian; the normalisation by q of the paper;
an explicit constant. NOTE: `(mat B)⁻¹` at the expected type `Fin n → Fin n → ℝ` elaborates as the POINTWISE
inverse; the definition `hinv` avoids this. No sorry, no axiom, no native_decide.
-/
import Mathlib
import CorrelationsToGeometryLaplaceBeltrami

open MeasureTheory Set CTG.LaplaceBeltrami

noncomputable section
namespace CTG.CurvedLB

variable {n : ℕ}

theorem sum4 (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ x : Fin n × Fin n × Fin n × Fin n, F x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- S1 -/
theorem S1 (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) (g : Fin n → Fin n → Fin n → ℝ)
    (hg : ∀ c a b, g c a b = g c b a) (d : Fin n → ℝ) :
    ∑ i, ∑ a, ∑ b, ∑ c, d i * g c a b * (h i a * h b c)
      = ∑ i, ∑ j, h i j * ∑ k, (∑ l, h k l * d l) * g i j k := by
  have e : ∑ i, ∑ j, h i j * ∑ k, (∑ l, h k l * d l) * g i j k
      = ∑ i, ∑ j, ∑ k, ∑ l, h i j * h k l * d l * g i j k := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
  rw [e, sum4, sum4]
  refine Fintype.sum_equiv
    ⟨fun x => (x.2.2.2, x.2.2.1, x.2.1, x.1), fun x => (x.2.2.2, x.2.2.1, x.2.1, x.1),
      fun x => rfl, fun x => rfl⟩ _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  rw [hg x.2.2.2 x.2.1 x.2.2.1, hs x.2.2.2 x.2.2.1, hs x.2.1 x.1]; ring

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem expand_z (h : Fin n → Fin n → ℝ) (g : Fin n → Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (P : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, h i j * ∑ k, (∑ l, h k l * d l) * P i j k
      = ∑ i, ∑ j, ∑ k, ∑ l, h i j * h k l * d l * P i j k := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring

theorem S2 (h : Fin n → Fin n → ℝ) (g : Fin n → Fin n → Fin n → ℝ)
    (hg : ∀ c a b, g c a b = g c b a) (d : Fin n → ℝ) :
    ∑ i, ∑ a, ∑ b, ∑ c, d i * g c a b * (h i b * h a c)
      = ∑ i, ∑ a, ∑ b, ∑ c, d i * g c a b * (h i a * h b c) := by
  rw [sum4, sum4]
  refine Fintype.sum_equiv
    ⟨fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2), fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2),
      fun x => rfl, fun x => rfl⟩ _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  rw [hg x.2.2.2 x.2.1 x.2.2.1]

theorem S3 (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) (g : Fin n → Fin n → Fin n → ℝ)
    (d : Fin n → ℝ) :
    ∑ i, ∑ a, ∑ b, ∑ c, d i * g c a b * (h i c * h a b)
      = ∑ i, ∑ j, h i j * ∑ k, (∑ l, h k l * d l) * g k i j := by
  rw [expand_z h g d (fun i j k => g k i j), sum4, sum4]
  refine Fintype.sum_equiv
    ⟨fun x => (x.2.1, x.2.2.1, x.2.2.2, x.1), fun x => (x.2.2.2, x.1, x.2.1, x.2.2.1),
      fun x => rfl, fun x => rfl⟩ _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  rw [hs x.2.2.2 x.1]; ring

theorem S4 (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) (g : Fin n → Fin n → Fin n → ℝ)
    (d : Fin n → ℝ) :
    ∑ i, ∑ j, h i j * d i * (∑ a, ∑ b, h a b * g j a b)
      = ∑ i, ∑ j, h i j * ∑ k, (∑ l, h k l * d l) * g k i j := by
  have e : ∑ i, ∑ j, h i j * d i * (∑ a, ∑ b, h a b * g j a b)
      = ∑ i, ∑ j, ∑ a, ∑ b, h i j * d i * (h a b * g j a b) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  rw [e, expand_z h g d (fun i j k => g k i j), sum4, sum4]
  refine Fintype.sum_equiv
    ⟨fun x => (x.2.2.1, x.2.2.2, x.2.1, x.1), fun x => (x.2.2.2, x.2.2.1, x.1, x.2.1),
      fun x => rfl, fun x => rfl⟩ _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  rw [hs x.1 x.2.1]; ring

theorem S5 (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) (P : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, h i j * P j i = ∑ i, ∑ j, h i j * P i j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs]

theorem lin4 (P Q R S : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (P i j - (Q i j + R i j - S i j) / 2)
      = (∑ i, ∑ j, P i j) - ((∑ i, ∑ j, Q i j) + (∑ i, ∑ j, R i j) - (∑ i, ∑ j, S i j)) / 2 := by
  simp only [sub_div, add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]

/-- **Algebraic core**: Gauss moments of the cubic distance term and of the density gradient give the
Christoffel contraction (Koszul form). -/
theorem alg (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) (g : Fin n → Fin n → Fin n → ℝ)
    (hg : ∀ c a b, g c a b = g c b a) (d : Fin n → ℝ) (D : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, h i j * D i j) + 2 * (∑ i, ∑ j, h i j * d i * (∑ a, ∑ b, h a b * g j a b / 2))
      - ∑ i, ∑ a, ∑ b, ∑ c, d i * (g c a b / 2) * (h i a * h b c + h i b * h a c + h i c * h a b)
    = ∑ i, ∑ j, h i j * (D i j - ((∑ k, (∑ l, h k l * d l) * g i j k)
        + (∑ k, (∑ l, h k l * d l) * g j i k) - (∑ k, (∑ l, h k l * d l) * g k i j)) / 2) := by
  set z : Fin n → ℝ := fun k => ∑ l, h k l * d l with hz
  have s1 := S1 h hs g hg d
  have s2 := S2 h g hg d
  have s3 := S3 h hs g d
  have s4 := S4 h hs g d
  have s5 := S5 h hs (fun i j => ∑ k, z k * g i j k)
  simp only at s5
  have eL1 : ∑ i, ∑ j, h i j * d i * (∑ a, ∑ b, h a b * g j a b / 2)
      = (∑ i, ∑ j, h i j * d i * (∑ a, ∑ b, h a b * g j a b)) / 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ a, ∑ b, h a b * g j a b / 2 = (∑ a, ∑ b, h a b * g j a b) / 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
    rw [this]; ring
  have eL2 : ∑ i, ∑ a, ∑ b, ∑ c, d i * (g c a b / 2) * (h i a * h b c + h i b * h a c + h i c * h a b)
      = ((∑ i, ∑ a, ∑ b, ∑ c, d i * g c a b * (h i a * h b c))
        + (∑ i, ∑ a, ∑ b, ∑ c, d i * g c a b * (h i b * h a c))
        + (∑ i, ∑ a, ∑ b, ∑ c, d i * g c a b * (h i c * h a b))) / 2 := by
    simp only [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have eR : ∑ i, ∑ j, h i j * (D i j - ((∑ k, z k * g i j k)
        + (∑ k, z k * g j i k) - (∑ k, z k * g k i j)) / 2)
      = (∑ i, ∑ j, h i j * D i j) - ((∑ i, ∑ j, h i j * ∑ k, z k * g i j k)
        + (∑ i, ∑ j, h i j * ∑ k, z k * g j i k) - (∑ i, ∑ j, h i j * ∑ k, z k * g k i j)) / 2 := by
    have hl := lin4 (fun i j => h i j * D i j) (fun i j => h i j * ∑ k, z k * g i j k)
      (fun i j => h i j * ∑ k, z k * g j i k) (fun i j => h i j * ∑ k, z k * g k i j)
    simp only at hl
    rw [← hl]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [eL1, eL2, eR, s2, s1, s3, s4, s5]
  ring
/-! ### Part B: the expansion of the averaging ratio for a model kernel -/

/-- HYPOTHESES on the reference kernel `γ` (in the rescaled variable `u = v/ξ`): measurable, `≥ 0`,
`‖u‖ᵏ γ` integrable for `k ≤ 6`, mass `K₀ > 0`, first moments `0`, second moments `K₀ h`, fourth
moments `K₀ (h h + h h + h h)` (Isserlis form).  For `γ = exp(-G(u,u)/2)` these hold with `h = G⁻¹`;
this instance is NOT proved here. -/
structure GMom (n : ℕ) (γ : E n → ℝ) (K₀ : ℝ) (h : Fin n → Fin n → ℝ) : Prop where
  meas : AEStronglyMeasurable γ volume
  nonneg : ∀ u, 0 ≤ γ u
  intk : ∀ k ≤ 6, Integrable (fun u => ‖u‖ ^ k * γ u) volume
  mass : ∫ u, γ u = K₀
  mass_pos : 0 < K₀
  m1 : ∀ i, ∫ u, u i * γ u = 0
  m2 : ∀ i j, ∫ u, u i * u j * γ u = K₀ * h i j
  m4 : ∀ i j k l, ∫ u, u i * u j * u k * u l * γ u
    = K₀ * (h i j * h k l + h i k * h j l + h i l * h j k)

theorem abs_coord_le (u : E n) (i : Fin n) : |u i| ≤ ‖u‖ := by
  have := norm_le_pi_norm u i; rwa [Real.norm_eq_abs] at this

theorem GMom.int_of_le {γ : E n → ℝ} {K₀ : ℝ} {h : Fin n → Fin n → ℝ} (hγ : GMom n γ K₀ h)
    {F : E n → ℝ} (hF : Continuous F) (k : ℕ) (hk : k ≤ 6) (c : ℝ) (hb : ∀ u, |F u| ≤ c * ‖u‖ ^ k) :
    Integrable (fun u => F u * γ u) volume := by
  refine Integrable.mono' ((hγ.intk k hk).const_mul c) (hF.aestronglyMeasurable.mul hγ.meas)
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hγ.nonneg u), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb u) (hγ.nonneg u)

theorem GMom.int1 {γ : E n → ℝ} {K₀ : ℝ} {h : Fin n → Fin n → ℝ} (hγ : GMom n γ K₀ h) (i : Fin n) :
    Integrable (fun u : E n => u i * γ u) volume :=
  hγ.int_of_le (continuous_apply i) 1 (by norm_num) 1 fun u => by simpa using abs_coord_le u i

theorem GMom.int2 {γ : E n → ℝ} {K₀ : ℝ} {h : Fin n → Fin n → ℝ} (hγ : GMom n γ K₀ h) (i j : Fin n) :
    Integrable (fun u : E n => u i * u j * γ u) volume :=
  hγ.int_of_le ((continuous_apply i).mul (continuous_apply j)) 2 (by norm_num) 1 fun u => by
    rw [abs_mul, one_mul, pow_two]
    exact mul_le_mul (abs_coord_le u i) (abs_coord_le u j) (abs_nonneg _) (norm_nonneg _)

theorem GMom.int4 {γ : E n → ℝ} {K₀ : ℝ} {h : Fin n → Fin n → ℝ} (hγ : GMom n γ K₀ h)
    (i j k l : Fin n) : Integrable (fun u : E n => u i * u j * u k * u l * γ u) volume :=
  hγ.int_of_le ((((continuous_apply i).mul (continuous_apply j)).mul (continuous_apply k)).mul
    (continuous_apply l)) 4 (by norm_num) 1 fun u => by
    rw [abs_mul, abs_mul, abs_mul, one_mul,
      show ‖u‖ ^ 4 = ‖u‖ * ‖u‖ * ‖u‖ * ‖u‖ by ring]
    have := abs_coord_le u i; have := abs_coord_le u j; have := abs_coord_le u k
    have := abs_coord_le u l
    gcongr

/-- The linear and quadratic Taylor polynomials and the first-order kernel correction
`lam(u) = ℓ(u) - T(u)/2`. -/
def p1 (d : Fin n → ℝ) (u : E n) : ℝ := ∑ i, u i * d i
def p2 (D : Fin n → Fin n → ℝ) (u : E n) : ℝ := ∑ i, ∑ j, u i * u j * D i j
def cubic (t : Fin n → Fin n → Fin n → ℝ) (u : E n) : ℝ := ∑ a, ∑ b, ∑ c, t a b c * u a * u b * u c
def lam (ℓ : Fin n → ℝ) (t : Fin n → Fin n → Fin n → ℝ) (u : E n) : ℝ := p1 ℓ u - cubic t u / 2

theorem cont_p1 (d : Fin n → ℝ) : Continuous (p1 d) := by unfold p1; fun_prop
theorem cont_p2 (D : Fin n → Fin n → ℝ) : Continuous (p2 D) := by unfold p2; fun_prop
theorem cont_lam (ℓ : Fin n → ℝ) (t : Fin n → Fin n → Fin n → ℝ) : Continuous (lam ℓ t) := by
  unfold lam p1 cubic; fun_prop

theorem p1_bound (d : Fin n → ℝ) (u : E n) : |p1 d u| ≤ (∑ i, |d i|) * ‖u‖ := by
  unfold p1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_coord_le u i) (abs_nonneg _)

theorem p2_bound (D : Fin n → Fin n → ℝ) (u : E n) :
    |p2 D u| ≤ (∑ i, ∑ j, |D i j|) * ‖u‖ ^ 2 := by
  unfold p2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_mul, pow_two]
  have := abs_coord_le u i; have := abs_coord_le u j
  have : 0 ≤ |D i j| := abs_nonneg _
  calc |u i| * |u j| * |D i j| ≤ ‖u‖ * ‖u‖ * |D i j| := by gcongr
    _ = |D i j| * (‖u‖ * ‖u‖) := by ring

theorem cubic_bound (t : Fin n → Fin n → Fin n → ℝ) (u : E n) :
    |cubic t u| ≤ (∑ a, ∑ b, ∑ c, |t a b c|) * ‖u‖ ^ 3 := by
  unfold cubic
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [abs_mul, abs_mul, abs_mul]
  have := abs_coord_le u a; have := abs_coord_le u b; have := abs_coord_le u c
  have : 0 ≤ |t a b c| := abs_nonneg _
  calc |t a b c| * |u a| * |u b| * |u c| ≤ |t a b c| * ‖u‖ * ‖u‖ * ‖u‖ := by gcongr
    _ = |t a b c| * ‖u‖ ^ 3 := by ring

theorem lam_bound (ℓ : Fin n → ℝ) (t : Fin n → Fin n → Fin n → ℝ) (u : E n) :
    |lam ℓ t u| ≤ ((∑ i, |ℓ i|) + ∑ a, ∑ b, ∑ c, |t a b c|) * (‖u‖ + ‖u‖ ^ 3) := by
  unfold lam
  have h1 := p1_bound ℓ u
  have h2 := cubic_bound t u
  have hA : 0 ≤ ∑ i, |ℓ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB : 0 ≤ ∑ a, ∑ b, ∑ c, |t a b c| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  have hu := norm_nonneg u
  calc |p1 ℓ u - cubic t u / 2| ≤ |p1 ℓ u| + |cubic t u| / 2 := by
        rw [show |cubic t u| / 2 = |cubic t u / 2| by rw [abs_div]; norm_num]
        exact abs_sub _ _
    _ ≤ (∑ i, |ℓ i|) * ‖u‖ + (∑ a, ∑ b, ∑ c, |t a b c|) * ‖u‖ ^ 3 := by
        have := mul_nonneg hB (pow_nonneg hu 3); linarith
    _ ≤ _ := by nlinarith [pow_nonneg hu 3]
section Moments
variable {γ : E n → ℝ} {K₀ : ℝ} {h : Fin n → Fin n → ℝ}

theorem GMom.mom_lin (hγ : GMom n γ K₀ h) (c : Fin n → ℝ) :
    ∫ u, (∑ i, c i * (u i * γ u)) = 0 := by
  rw [integral_finset_sum _ fun i _ => (hγ.int1 i).const_mul _]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hγ.m1 i, mul_zero]

theorem GMom.mom_quad (hγ : GMom n γ K₀ h) (c : Fin n → Fin n → ℝ) :
    ∫ u, (∑ i, ∑ j, c i j * (u i * u j * γ u)) = K₀ * ∑ i, ∑ j, c i j * h i j := by
  have hi : ∀ i, Integrable (fun u : E n => ∑ j, c i j * (u i * u j * γ u)) volume := fun i =>
    integrable_finset_sum _ fun j _ => (hγ.int2 i j).const_mul _
  rw [integral_finset_sum _ fun i _ => hi i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => (hγ.int2 i j).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, hγ.m2]; ring

theorem GMom.mom_quart (hγ : GMom n γ K₀ h) (c : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∫ u, (∑ i, ∑ j, ∑ k, ∑ l, c i j k l * (u i * u j * u k * u l * γ u))
      = K₀ * ∑ i, ∑ j, ∑ k, ∑ l, c i j k l * (h i j * h k l + h i k * h j l + h i l * h j k) := by
  have h3 : ∀ i j k, Integrable (fun u : E n => ∑ l, c i j k l * (u i * u j * u k * u l * γ u))
      volume := fun i j k => integrable_finset_sum _ fun l _ => (hγ.int4 i j k l).const_mul _
  have h2 : ∀ i j, Integrable (fun u : E n => ∑ k, ∑ l, c i j k l * (u i * u j * u k * u l * γ u))
      volume := fun i j => integrable_finset_sum _ fun k _ => h3 i j k
  have h1 : ∀ i, Integrable
      (fun u : E n => ∑ j, ∑ k, ∑ l, c i j k l * (u i * u j * u k * u l * γ u)) volume :=
    fun i => integrable_finset_sum _ fun j _ => h2 i j
  rw [integral_finset_sum _ fun i _ => h1 i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => h2 i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun k _ => h3 i j k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finset_sum _ fun l _ => (hγ.int4 i j k l).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, hγ.m4]; ring

theorem GMom.int_p1 (hγ : GMom n γ K₀ h) (d : Fin n → ℝ) :
    Integrable (fun u => p1 d u * γ u) volume :=
  hγ.int_of_le (cont_p1 d) 1 (by norm_num) _ fun u => by simpa using p1_bound d u

theorem GMom.int_p2 (hγ : GMom n γ K₀ h) (D : Fin n → Fin n → ℝ) :
    Integrable (fun u => p2 D u * γ u) volume :=
  hγ.int_of_le (cont_p2 D) 2 (by norm_num) _ fun u => p2_bound D u

theorem GMom.int_lam_p1 (hγ : GMom n γ K₀ h) (ℓ : Fin n → ℝ) (t : Fin n → Fin n → Fin n → ℝ)
    (d : Fin n → ℝ) : Integrable (fun u => lam ℓ t u * p1 d u * γ u) volume := by
  have e : (fun u => lam ℓ t u * p1 d u * γ u)
      = fun u => p1 ℓ u * p1 d u * γ u - (cubic t u * p1 d u * γ u) / 2 := by
    funext u; unfold lam; ring
  rw [e]
  refine Integrable.sub ?_ (Integrable.div_const ?_ _)
  · refine hγ.int_of_le ((cont_p1 ℓ).mul (cont_p1 d)) 2 (by norm_num) ((∑ i, |ℓ i|) * ∑ i, |d i|)
      fun u => ?_
    rw [abs_mul]
    have a := p1_bound ℓ u; have b := p1_bound d u
    calc |p1 ℓ u| * |p1 d u| ≤ ((∑ i, |ℓ i|) * ‖u‖) * ((∑ i, |d i|) * ‖u‖) :=
          mul_le_mul a b (abs_nonneg _) (le_trans (abs_nonneg _) a)
      _ = _ := by ring
  · have hc : Continuous (cubic t) := by unfold cubic; fun_prop
    refine hγ.int_of_le (hc.mul (cont_p1 d)) 4 (by norm_num)
      ((∑ a, ∑ b, ∑ c, |t a b c|) * ∑ i, |d i|) fun u => ?_
    rw [abs_mul]
    have a := cubic_bound t u; have b := p1_bound d u
    calc |cubic t u| * |p1 d u| ≤ ((∑ a, ∑ b, ∑ c, |t a b c|) * ‖u‖ ^ 3) * ((∑ i, |d i|) * ‖u‖) :=
          mul_le_mul a b (abs_nonneg _) (le_trans (abs_nonneg _) a)
      _ = _ := by ring

theorem GMom.mom_p1 (hγ : GMom n γ K₀ h) (d : Fin n → ℝ) : ∫ u, p1 d u * γ u = 0 := by
  have e : (fun u => p1 d u * γ u) = fun u => ∑ i, d i * (u i * γ u) := by
    funext u; unfold p1; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]; exact hγ.mom_lin d

theorem GMom.mom_p2 (hγ : GMom n γ K₀ h) (D : Fin n → Fin n → ℝ) :
    ∫ u, p2 D u * γ u = K₀ * ∑ i, ∑ j, h i j * D i j := by
  have e : (fun u => p2 D u * γ u) = fun u => ∑ i, ∑ j, D i j * (u i * u j * γ u) := by
    funext u; unfold p2; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hγ.mom_quad]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The fourth-moment contraction. -/
theorem GMom.mom_lam_p1 (hγ : GMom n γ K₀ h) (hs : ∀ i j, h i j = h j i) (ℓ : Fin n → ℝ)
    (t : Fin n → Fin n → Fin n → ℝ) (d : Fin n → ℝ) :
    ∫ u, lam ℓ t u * p1 d u * γ u
      = K₀ * ((∑ i, ∑ j, h i j * d i * ℓ j)
        - (∑ i, ∑ a, ∑ b, ∑ c, d i * t a b c * (h i a * h b c + h i b * h a c + h i c * h a b)) / 2) := by
  have e1 : (fun u => p1 ℓ u * p1 d u * γ u)
      = fun u => ∑ j, ∑ i, (ℓ j * d i) * (u j * u i * γ u) := by
    funext u; unfold p1; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : (fun u => cubic t u * p1 d u * γ u)
      = fun u => ∑ a, ∑ b, ∑ c, ∑ i, (t a b c * d i) * (u a * u b * u c * u i * γ u) := by
    funext u; unfold cubic p1; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have i1 : Integrable (fun u => p1 ℓ u * p1 d u * γ u) volume := by
    rw [e1]; exact integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun i _ =>
      (hγ.int2 j i).const_mul _
  have i2 : Integrable (fun u => cubic t u * p1 d u * γ u) volume := by
    rw [e2]; exact integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
      integrable_finset_sum _ fun c _ => integrable_finset_sum _ fun i _ => (hγ.int4 a b c i).const_mul _
  have e : (fun u => lam ℓ t u * p1 d u * γ u)
      = fun u => p1 ℓ u * p1 d u * γ u - (cubic t u * p1 d u * γ u) / 2 := by
    funext u; unfold lam; ring
  rw [e, integral_sub i1 (i2.div_const _), integral_div]
  have q1 : ∫ u, p1 ℓ u * p1 d u * γ u = K₀ * ∑ i, ∑ j, h i j * d i * ℓ j := by
    rw [e1, hγ.mom_quad, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]; ring
  have q2 : ∫ u, cubic t u * p1 d u * γ u
      = K₀ * ∑ i, ∑ a, ∑ b, ∑ c, d i * t a b c * (h i a * h b c + h i b * h a c + h i c * h a b) := by
    rw [e2, hγ.mom_quart]
    congr 1
    rw [sum4, sum4]
    refine Fintype.sum_equiv
      ⟨fun x => (x.2.2.2, x.1, x.2.1, x.2.2.1), fun x => (x.2.1, x.2.2.1, x.2.2.2, x.1),
        fun x => rfl, fun x => rfl⟩ _ _ fun x => ?_
    simp only [Equiv.coe_fn_mk]
    rw [hs x.1 x.2.2.2, hs x.2.1 x.2.2.2, hs x.2.2.1 x.2.2.2]; ring
  rw [q1, q2]; ring

end Moments
/-! ### Real-number step: from numerator and denominator bounds to the operator bound -/

theorem ratio_bound {K₀ ξ Dn Nn f0 Q C1 C2 : ℝ} (hK : 0 < K₀) (hξ : 0 < ξ) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) (hD : |Dn - K₀| ≤ ξ * C1) (hsm : ξ * C1 ≤ K₀ / 2)
    (hN : |Nn - f0 * Dn - ξ ^ 2 * K₀ * Q| ≤ ξ ^ 3 * C2) :
    |2 / ξ ^ 2 * (f0 - Nn / Dn) + 2 * Q| ≤ (4 * C2 + 4 * |Q| * C1) / K₀ * ξ := by
  have hDp : K₀ / 2 ≤ Dn := by
    have := neg_abs_le (Dn - K₀); linarith
  have hDpos : 0 < Dn := by linarith
  have hξ2 : 0 < ξ ^ 2 := by positivity
  have e : 2 / ξ ^ 2 * (f0 - Nn / Dn) + 2 * Q
      = (-2 * (Nn - f0 * Dn - ξ ^ 2 * K₀ * Q) + 2 * Q * ξ ^ 2 * (Dn - K₀)) / (ξ ^ 2 * Dn) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < ξ ^ 2 * Dn), div_le_iff₀ (by positivity)]
  have hn : |-2 * (Nn - f0 * Dn - ξ ^ 2 * K₀ * Q) + 2 * Q * ξ ^ 2 * (Dn - K₀)|
      ≤ 2 * (ξ ^ 3 * C2) + 2 * |Q| * ξ ^ 2 * (ξ * C1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hξ2]
    norm_num
    have := abs_nonneg Q
    gcongr
  have hc : 0 ≤ (4 * C2 + 4 * |Q| * C1) / K₀ * ξ := by positivity
  calc _ ≤ 2 * (ξ ^ 3 * C2) + 2 * |Q| * ξ ^ 2 * (ξ * C1) := hn
    _ = (4 * C2 + 4 * |Q| * C1) / K₀ * ξ * (ξ ^ 2 * (K₀ / 2)) := by field_simp; ring
    _ ≤ (4 * C2 + 4 * |Q| * C1) / K₀ * ξ * (ξ ^ 2 * Dn) := by gcongr

/-! ### The model expansion -/

section Model
variable {γ : E n → ℝ} {K₀ : ℝ} {h : Fin n → Fin n → ℝ}

/-- The limit functional: `tr(h D²f) + 2 h(df, ℓ) − Σ dᵢ t_abc (h h + h h + h h)`. -/
def Q2 (h : Fin n → Fin n → ℝ) (ℓ : Fin n → ℝ) (t : Fin n → Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (D : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, h i j * D i j) + 2 * (∑ i, ∑ j, h i j * d i * ℓ j)
    - ∑ i, ∑ a, ∑ b, ∑ c, d i * t a b c * (h i a * h b c + h i b * h a c + h i c * h a b)

/-- HYPOTHESES of the model: the rescaled weight `W ξ u` (kernel times density, in `u = v/ξ`) is
`γ(u)(1 + ξ lam(u))` up to `ξ² B(u)`, with `B ≥ 0` and `‖u‖ᵏ B` integrable for `k ≤ 3`. -/
structure ModelHyp (n : ℕ) (γ : E n → ℝ) (ℓ : Fin n → ℝ) (t : Fin n → Fin n → Fin n → ℝ)
    (W : ℝ → E n → ℝ) (B : E n → ℝ) : Prop where
  B_nonneg : ∀ u, 0 ≤ B u
  B_int : ∀ k ≤ 3, Integrable (fun u => ‖u‖ ^ k * B u) volume
  W_meas : ∀ ξ, AEStronglyMeasurable (W ξ) volume
  W_approx : ∀ ξ, 0 < ξ → ξ ≤ 1 → ∀ u, |W ξ u - γ u * (1 + ξ * lam ℓ t u)| ≤ ξ ^ 2 * B u

theorem W_abs_le {ℓ t W B} (hm : ModelHyp n γ ℓ t W B) (hγ0 : ∀ u, 0 ≤ γ u) {ξ : ℝ} (hξ : 0 < ξ)
    (hξ1 : ξ ≤ 1) (u : E n) :
    |W ξ u - γ u| ≤ ξ * (((∑ i, |ℓ i|) + ∑ a, ∑ b, ∑ c, |t a b c|) * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u)
      + B u) ∧
    |W ξ u| ≤ γ u + ((∑ i, |ℓ i|) + ∑ a, ∑ b, ∑ c, |t a b c|) * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u) + B u := by
  have h1 := hm.W_approx ξ hξ hξ1 u
  have hl := lam_bound ℓ t u
  have hg := hγ0 u
  have hb := hm.B_nonneg u
  set cl := (∑ i, |ℓ i|) + ∑ a, ∑ b, ∑ c, |t a b c|
  have hγl : |γ u * lam ℓ t u| ≤ cl * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u) := by
    rw [abs_mul, abs_of_nonneg hg]
    calc γ u * |lam ℓ t u| ≤ γ u * (cl * (‖u‖ + ‖u‖ ^ 3)) := mul_le_mul_of_nonneg_left hl hg
      _ = _ := by ring
  have hξ2 : ξ ^ 2 * B u ≤ ξ * B u :=
    mul_le_mul_of_nonneg_right (by nlinarith : ξ ^ 2 ≤ ξ) hb
  have hcl0 : 0 ≤ cl * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u) := le_trans (abs_nonneg _) hγl
  have e : W ξ u - γ u = (W ξ u - γ u * (1 + ξ * lam ℓ t u)) + ξ * (γ u * lam ℓ t u) := by ring
  have hA : |W ξ u - γ u| ≤ ξ * (cl * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u) + B u) := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hξ]
    nlinarith
  refine ⟨hA, ?_⟩
  have : |W ξ u| ≤ |γ u| + |W ξ u - γ u| := by
    have := abs_add_le (γ u) (W ξ u - γ u); simpa using this
  rw [abs_of_nonneg hg] at this
  nlinarith

end Model
section Model2
variable {γ : E n → ℝ} {K₀ : ℝ} {h : Fin n → Fin n → ℝ}

/-- Integrable majorant of the numerator remainder. -/
def bnd (γ B : E n → ℝ) (cl cd cD M : ℝ) (u : E n) : ℝ :=
  M * (‖u‖ ^ 3 * γ u + cl * (‖u‖ ^ 4 * γ u + ‖u‖ ^ 6 * γ u) + ‖u‖ ^ 3 * B u)
    + cl * cD / 2 * (‖u‖ ^ 3 * γ u + ‖u‖ ^ 5 * γ u) + cd * (‖u‖ * B u) + cD / 2 * (‖u‖ ^ 2 * B u)

theorem bnd_int {ℓ t W B} (hγ : GMom n γ K₀ h) (hm : ModelHyp n γ ℓ t W B) (cl cd cD M : ℝ) :
    Integrable (bnd γ B cl cd cD M) volume := by
  have g3 := hγ.intk 3 (by norm_num); have g4 := hγ.intk 4 (by norm_num)
  have g5 := hγ.intk 5 (by norm_num); have g6 := hγ.intk 6 (by norm_num)
  have b1 : Integrable (fun u : E n => ‖u‖ * B u) volume := by
    have := hm.B_int 1 (by norm_num); simpa using this
  have b2 := hm.B_int 2 (by norm_num); have b3 := hm.B_int 3 (by norm_num)
  unfold bnd
  exact ((((g3.add ((g4.add g6).const_mul cl)).add b3).const_mul M).add
    ((g3.add g5).const_mul _)).add (b1.const_mul cd) |>.add (b2.const_mul _)

set_option maxHeartbeats 1000000 in
theorem num_bound (hγ : GMom n γ K₀ h) (hs : ∀ i j, h i j = h j i) {ℓ t W B}
    (hm : ModelHyp n γ ℓ t W B) (d : Fin n → ℝ) (D : Fin n → Fin n → ℝ) (f : E n → ℝ)
    (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (hTay : ∀ ξ, 0 < ξ → ξ ≤ 1 → ∀ u, W ξ u ≠ 0 →
      |f (ξ • u) - f 0 - ξ * p1 d u - ξ ^ 2 / 2 * p2 D u| ≤ M * ξ ^ 3 * ‖u‖ ^ 3)
    {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    Integrable (fun u => W ξ u * (f (ξ • u) - f 0)) volume ∧
    |(∫ u, W ξ u * (f (ξ • u) - f 0)) - ξ ^ 2 * K₀ * (Q2 h ℓ t d D / 2)|
      ≤ ξ ^ 3 * ∫ u, bnd γ B ((∑ i, |ℓ i|) + ∑ a, ∑ b, ∑ c, |t a b c|) (∑ i, |d i|)
          (∑ i, ∑ j, |D i j|) M u := by
  set cl := (∑ i, |ℓ i|) + ∑ a, ∑ b, ∑ c, |t a b c| with hcl
  set cd := ∑ i, |d i| with hcd
  set cD := ∑ i, ∑ j, |D i j| with hcD
  have hcl0 : 0 ≤ cl := add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      abs_nonneg _)
  have hcd0 : 0 ≤ cd := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hcD0 : 0 ≤ cD := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set Pp : E n → ℝ := fun u => ξ * (p1 d u * γ u)
    + ξ ^ 2 * (p2 D u * γ u / 2 + lam ℓ t u * p1 d u * γ u) with hPp
  have iPp : Integrable Pp volume :=
    ((hγ.int_p1 d).const_mul ξ).add
      (((hγ.int_p2 D).div_const 2).add (hγ.int_lam_p1 ℓ t d) |>.const_mul _)
  have ePp : ∫ u, Pp u = ξ ^ 2 * K₀ * (Q2 h ℓ t d D / 2) := by
    have i1 := hγ.int_p1 d; have i2 := hγ.int_p2 D; have i3 := hγ.int_lam_p1 ℓ t d
    have s1 : ∫ u, Pp u = (∫ u, ξ * (p1 d u * γ u))
        + ∫ u, ξ ^ 2 * (p2 D u * γ u / 2 + lam ℓ t u * p1 d u * γ u) :=
      integral_add (i1.const_mul ξ) (((i2.div_const 2).add i3).const_mul _)
    have s2 : ∫ u, (p2 D u * γ u / 2 + lam ℓ t u * p1 d u * γ u)
        = (∫ u, p2 D u * γ u / 2) + ∫ u, lam ℓ t u * p1 d u * γ u :=
      integral_add (i2.div_const 2) i3
    rw [s1, integral_const_mul, integral_const_mul, s2, integral_div, hγ.mom_p1, hγ.mom_p2,
      hγ.mom_lam_p1 hs]
    unfold Q2; ring
  -- pointwise bound
  have hpt : ∀ u, |W ξ u * (f (ξ • u) - f 0) - Pp u| ≤ ξ ^ 3 * bnd γ B cl cd cD M u := by
    intro u
    have hg := hγ.nonneg u
    have hb := hm.B_nonneg u
    have hu := norm_nonneg u
    obtain ⟨-, hWA⟩ := W_abs_le hm hγ.nonneg hξ hξ1 u
    have he := hm.W_approx ξ hξ hξ1 u
    set e := W ξ u - γ u * (1 + ξ * lam ℓ t u) with he_def
    set r := f (ξ • u) - f 0 - ξ * p1 d u - ξ ^ 2 / 2 * p2 D u with hr_def
    set A := γ u + cl * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u) + B u with hA
    have hid : W ξ u * (f (ξ • u) - f 0) - Pp u
        = W ξ u * r + ξ ^ 3 / 2 * (γ u * lam ℓ t u * p2 D u)
          + e * (ξ * p1 d u + ξ ^ 2 / 2 * p2 D u) := by
      simp only [hPp, he_def, hr_def]; ring
    have hξ3 : 0 < ξ ^ 3 := by positivity
    have hWr : |W ξ u * r| ≤ ξ ^ 3 * (M * (‖u‖ ^ 3 * A)) := by
      by_cases hW0 : W ξ u = 0
      · rw [hW0, zero_mul, abs_zero]; positivity
      · rw [abs_mul]
        have hr := hTay ξ hξ hξ1 u hW0
        calc |W ξ u| * |r| ≤ A * (M * ξ ^ 3 * ‖u‖ ^ 3) :=
              mul_le_mul hWA hr (abs_nonneg _) (le_trans (abs_nonneg _) hWA)
          _ = ξ ^ 3 * (M * (‖u‖ ^ 3 * A)) := by ring
    have hlp : |ξ ^ 3 / 2 * (γ u * lam ℓ t u * p2 D u)|
        ≤ ξ ^ 3 * (cl * cD / 2 * (‖u‖ ^ 3 * γ u + ‖u‖ ^ 5 * γ u)) := by
      have hl := lam_bound ℓ t u
      have hp := p2_bound D u
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hg, abs_of_pos (by positivity : 0 < ξ ^ 3 / 2)]
      calc ξ ^ 3 / 2 * (γ u * |lam ℓ t u| * |p2 D u|)
          ≤ ξ ^ 3 / 2 * (γ u * (cl * (‖u‖ + ‖u‖ ^ 3)) * (cD * ‖u‖ ^ 2)) := by
            gcongr
        _ = ξ ^ 3 * (cl * cD / 2 * (‖u‖ ^ 3 * γ u + ‖u‖ ^ 5 * γ u)) := by ring
    have hep : |e * (ξ * p1 d u + ξ ^ 2 / 2 * p2 D u)|
        ≤ ξ ^ 3 * (cd * (‖u‖ * B u) + cD / 2 * (‖u‖ ^ 2 * B u)) := by
      have h1 := p1_bound d u
      have h2 := p2_bound D u
      have hq : |ξ * p1 d u + ξ ^ 2 / 2 * p2 D u| ≤ ξ * (cd * ‖u‖ + cD / 2 * ‖u‖ ^ 2) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hξ, abs_of_pos (by positivity : 0 < ξ ^ 2 / 2)]
        have h3 : ξ ^ 2 / 2 * |p2 D u| ≤ ξ / 2 * (cD * ‖u‖ ^ 2) := by
          have : ξ ^ 2 ≤ ξ := by nlinarith
          have h0 : 0 ≤ |p2 D u| := abs_nonneg _
          calc ξ ^ 2 / 2 * |p2 D u| ≤ ξ / 2 * |p2 D u| := by gcongr
            _ ≤ ξ / 2 * (cD * ‖u‖ ^ 2) := by gcongr
        have h1' : ξ * |p1 d u| ≤ ξ * (cd * ‖u‖) := mul_le_mul_of_nonneg_left h1 hξ.le
        calc ξ * |p1 d u| + ξ ^ 2 / 2 * |p2 D u| ≤ ξ * (cd * ‖u‖) + ξ / 2 * (cD * ‖u‖ ^ 2) :=
              add_le_add h1' h3
          _ = ξ * (cd * ‖u‖ + cD / 2 * ‖u‖ ^ 2) := by ring
      rw [abs_mul]
      calc |e| * |ξ * p1 d u + ξ ^ 2 / 2 * p2 D u|
          ≤ (ξ ^ 2 * B u) * (ξ * (cd * ‖u‖ + cD / 2 * ‖u‖ ^ 2)) :=
            mul_le_mul he hq (abs_nonneg _) (by positivity)
        _ = ξ ^ 3 * (cd * (‖u‖ * B u) + cD / 2 * (‖u‖ ^ 2 * B u)) := by ring
    rw [hid]
    calc _ ≤ |W ξ u * r| + |ξ ^ 3 / 2 * (γ u * lam ℓ t u * p2 D u)|
          + |e * (ξ * p1 d u + ξ ^ 2 / 2 * p2 D u)| := abs_add_three _ _ _
      _ ≤ ξ ^ 3 * (M * (‖u‖ ^ 3 * A)) + ξ ^ 3 * (cl * cD / 2 * (‖u‖ ^ 3 * γ u + ‖u‖ ^ 5 * γ u))
          + ξ ^ 3 * (cd * (‖u‖ * B u) + cD / 2 * (‖u‖ ^ 2 * B u)) := by linarith
      _ = ξ ^ 3 * bnd γ B cl cd cD M u := by simp only [bnd, hA]; ring
  -- measurability and integrability
  have hfm : AEStronglyMeasurable (fun u : E n => f (ξ • u) - f 0) volume :=
    ((hf.comp (measurable_const_smul ξ)).sub_const _).aestronglyMeasurable
  have hΦm : AEStronglyMeasurable (fun u => W ξ u * (f (ξ • u) - f 0) - Pp u) volume :=
    ((hm.W_meas ξ).mul hfm).sub iPp.aestronglyMeasurable
  have iΦ : Integrable (fun u => W ξ u * (f (ξ • u) - f 0) - Pp u) volume :=
    Integrable.mono' ((bnd_int hγ hm cl cd cD M).const_mul (ξ ^ 3)) hΦm
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hpt u)
  have iN : Integrable (fun u => W ξ u * (f (ξ • u) - f 0)) volume := by
    refine (iΦ.add iPp).congr (ae_of_all _ fun u => ?_)
    simp only [Pi.add_apply]; ring
  refine ⟨iN, ?_⟩
  have eN : ∫ u, W ξ u * (f (ξ • u) - f 0)
      = (∫ u, (W ξ u * (f (ξ • u) - f 0) - Pp u)) + ∫ u, Pp u := by
    rw [← integral_add iΦ iPp]; exact integral_congr_ae (ae_of_all _ fun u => by simp only; ring)
  rw [eN, ePp, add_sub_cancel_right]
  calc |∫ u, (W ξ u * (f (ξ • u) - f 0) - Pp u)|
      ≤ ∫ u, |W ξ u * (f (ξ • u) - f 0) - Pp u| := abs_integral_le_integral_abs
    _ ≤ ∫ u, ξ ^ 3 * bnd γ B cl cd cD M u :=
        integral_mono iΦ.abs ((bnd_int hγ hm cl cd cD M).const_mul _) hpt
    _ = ξ ^ 3 * ∫ u, bnd γ B cl cd cD M u := integral_const_mul _ _

end Model2
section Model3
variable {γ : E n → ℝ} {K₀ : ℝ} {h : Fin n → Fin n → ℝ}

theorem den_bound (hγ : GMom n γ K₀ h) {ℓ t W B} (hm : ModelHyp n γ ℓ t W B) {ξ : ℝ} (hξ : 0 < ξ)
    (hξ1 : ξ ≤ 1) :
    Integrable (W ξ) volume ∧
    |(∫ u, W ξ u) - K₀| ≤ ξ * ∫ u, (((∑ i, |ℓ i|) + ∑ a, ∑ b, ∑ c, |t a b c|)
      * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u) + B u) := by
  set cl := (∑ i, |ℓ i|) + ∑ a, ∑ b, ∑ c, |t a b c|
  have iF : Integrable (fun u : E n => cl * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u) + B u) volume := by
    have g1 : Integrable (fun u : E n => ‖u‖ * γ u) volume := by
      have := hγ.intk 1 (by norm_num); simpa using this
    have b0 : Integrable B volume := by have := hm.B_int 0 (by norm_num); simpa using this
    exact ((g1.add (hγ.intk 3 (by norm_num))).const_mul cl).add b0
  have hb : ∀ u, |W ξ u - γ u| ≤ ξ * (cl * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u) + B u) := fun u =>
    (W_abs_le hm hγ.nonneg hξ hξ1 u).1
  have iD : Integrable (fun u => W ξ u - γ u) volume :=
    Integrable.mono' (iF.const_mul ξ) ((hm.W_meas ξ).sub hγ.meas)
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hb u)
  have iγ : Integrable γ volume := by have := hγ.intk 0 (by norm_num); simpa using this
  have iW : Integrable (W ξ) volume := (iD.add iγ).congr (ae_of_all _ fun u => by simp)
  refine ⟨iW, ?_⟩
  have e : (∫ u, W ξ u) - K₀ = ∫ u, (W ξ u - γ u) := by
    rw [integral_sub iW iγ, hγ.mass]
  rw [e]
  calc |∫ u, (W ξ u - γ u)| ≤ ∫ u, |W ξ u - γ u| := abs_integral_le_integral_abs
    _ ≤ ∫ u, ξ * (cl * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u) + B u) := integral_mono iD.abs (iF.const_mul ξ) hb
    _ = _ := integral_const_mul _ _

/-- **Model `thm:LB` at a point.**  For a weight `W ξ u` in the rescaled chart variable that agrees with
`γ(u)(1 + ξ lam(u))` up to `ξ² B(u)` (`ModelHyp`), a reference kernel `γ` with Isserlis moments
(`GMom`), and `f` with a third-order Taylor bound on the support of `W ξ`:
`|(2/ξ²)(f(0) − ∫ W f(ξ·) / ∫ W) + Q2| ≤ C ξ` for small `ξ`. -/
theorem model_LB (hγ : GMom n γ K₀ h) (hs : ∀ i j, h i j = h j i) {ℓ t W B}
    (hm : ModelHyp n γ ℓ t W B) (d : Fin n → ℝ) (D : Fin n → Fin n → ℝ) (f : E n → ℝ)
    (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (hTay : ∀ ξ, 0 < ξ → ξ ≤ 1 → ∀ u, W ξ u ≠ 0 →
      |f (ξ • u) - f 0 - ξ * p1 d u - ξ ^ 2 / 2 * p2 D u| ≤ M * ξ ^ 3 * ‖u‖ ^ 3) :
    ∃ C ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      |2 / ξ ^ 2 * (f 0 - (∫ u, W ξ u * f (ξ • u)) / ∫ u, W ξ u) + Q2 h ℓ t d D| ≤ C * ξ := by
  set cl := (∑ i, |ℓ i|) + ∑ a, ∑ b, ∑ c, |t a b c|
  set C1 := ∫ u, (cl * (‖u‖ * γ u + ‖u‖ ^ 3 * γ u) + B u)
  set C2 := ∫ u, bnd γ B cl (∑ i, |d i|) (∑ i, ∑ j, |D i j|) M u
  have hcl0 : 0 ≤ cl := add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      abs_nonneg _)
  have hC1 : 0 ≤ C1 := integral_nonneg fun u => by
    have := hγ.nonneg u; have := hm.B_nonneg u; positivity
  have hC2 : 0 ≤ C2 := integral_nonneg fun u => by
    have := hγ.nonneg u; have := hm.B_nonneg u
    have : 0 ≤ ∑ i, |d i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have : 0 ≤ ∑ i, ∑ j, |D i j| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      abs_nonneg _
    unfold bnd; positivity
  have hK := hγ.mass_pos
  refine ⟨(4 * C2 + 4 * |Q2 h ℓ t d D / 2| * C1) / K₀, min 1 (K₀ / (2 * (C1 + 1))),
    lt_min one_pos (by positivity), fun ξ hξ hξ0 => ?_⟩
  have hξ1 : ξ ≤ 1 := hξ0.trans (min_le_left _ _)
  have hξ2 : ξ ≤ K₀ / (2 * (C1 + 1)) := hξ0.trans (min_le_right _ _)
  obtain ⟨iW, hD⟩ := den_bound hγ hm hξ hξ1
  obtain ⟨iN, hN⟩ := num_bound hγ hs hm d D f hf M hM hTay hξ hξ1
  have hsm : ξ * C1 ≤ K₀ / 2 := by
    have : ξ * (C1 + 1) ≤ K₀ / 2 := by
      rw [le_div_iff₀ (by positivity)] at hξ2; nlinarith
    nlinarith
  have iWf : Integrable (fun u => W ξ u * f (ξ • u)) volume :=
    (iN.add (iW.mul_const (f 0))).congr (ae_of_all _ fun u => by simp only [Pi.add_apply]; ring)
  have eN : (∫ u, W ξ u * (f (ξ • u) - f 0)) = (∫ u, W ξ u * f (ξ • u)) - f 0 * ∫ u, W ξ u := by
    rw [← integral_const_mul, ← integral_sub iWf (iW.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun u => by simp only; ring)
  rw [eN] at hN
  have := ratio_bound hK hξ hC1 hC2 hD hsm hN
  rwa [show 2 * (Q2 h ℓ t d D / 2) = Q2 h ℓ t d D by ring] at this

end Model3
/-! ### Identification with the Laplace–Beltrami operator -/

/-- The inverse Gram matrix as a function of two indices (Matrix inverse, NOT the pointwise inverse).
CAUTION: writing `(mat B)⁻¹` at a place whose expected type is `Fin n → Fin n → ℝ` makes Lean elaborate
`⁻¹` with the instance `Pi.instInv`, i.e. the ENTRYWISE inverse `i j ↦ (B(eᵢ,eⱼ))⁻¹`, which would silently
give a false statement.  Applied as `(mat B)⁻¹ i j` the Matrix inverse is used.  Hence this definition. -/
def hinv (B : Bil n) : Fin n → Fin n → ℝ := fun i j => (mat B)⁻¹ i j

theorem inv_symm' {g : Matrix (Fin n) (Fin n) ℝ} (hs : ∀ i j, g i j = g j i) (i j : Fin n) :
    g⁻¹ i j = g⁻¹ j i := by
  have hT : Matrix.transpose g = g := by ext a b; exact hs b a
  have := congrFun (congrFun (Matrix.transpose_nonsing_inv g) j) i
  rw [hT] at this
  simpa [Matrix.transpose_apply] using this

theorem LB_expand (G : Bil n) (DG : E n →L[ℝ] Bil n) (du : E n →L[ℝ] ℝ)
    (D2u : E n →L[ℝ] E n →L[ℝ] ℝ) :
    LB G DG du D2u = ∑ i, ∑ j, (mat G)⁻¹ i j * (D2u (ev i) (ev j)
      - ((∑ k, (∑ l, (mat G)⁻¹ k l * du (ev l)) * DG (ev i) (ev j) (ev k))
        + (∑ k, (∑ l, (mat G)⁻¹ k l * du (ev l)) * DG (ev j) (ev i) (ev k))
        - (∑ k, (∑ l, (mat G)⁻¹ k l * du (ev l)) * DG (ev k) (ev i) (ev j))) / 2) := by
  have hz : ∀ (z : E n) (i j : Fin n), DG z (ev i) (ev j) = ∑ k, z k * DG (ev k) (ev i) (ev j) := by
    intro z i j
    conv_lhs => rw [vec_expand z]
    simp [map_sum, map_smul, ContinuousLinearMap.sum_apply]
  have hgr : ∀ k, grad G du k = ∑ l, (mat G)⁻¹ k l * du (ev l) := fun k => by
    simp [grad, Matrix.mulVec, dotProduct, dvec]
  unfold LB hessG koszul
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [lin_expand (DG (ev i) (ev j)) (grad G du), lin_expand (DG (ev j) (ev i)) (grad G du),
    hz (grad G du) i j]
  simp only [hgr]

/-- **The limit functional is the Laplace–Beltrami operator** (plus the density drift): with
`t_abc = ½ ∂_c g_ab` (i.e. the cubic distance term `T(v) = ½ DG(v)(v,v)`, HYPOTHESIS on the
distance in the main theorem) and `ℓ_j = ½ g^{ab} ∂_j g_ab + ℓᵐ_j`
(volume density `√det g` plus a density `m` with `ℓᵐ = D log m`):
`Q2 = lapB G f 0 + 2 g^{ij} ∂_i f ℓᵐ_j`. -/
theorem Q2_eq_lapB (G : E n → Bil n) (f : E n → ℝ) (hsym : ∀ v w, G 0 v w = G 0 w v)
    (hDGs : ∀ c v w, fderiv ℝ G 0 c v w = fderiv ℝ G 0 c w v) (ℓm : Fin n → ℝ) :
    Q2 (hinv (G 0))
      (fun j => (∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b)) / 2 + ℓm j)
      (fun a b c => fderiv ℝ G 0 (ev c) (ev a) (ev b) / 2)
      (fun i => fderiv ℝ f 0 (ev i)) (fun i j => fderiv ℝ (fderiv ℝ f) 0 (ev i) (ev j))
    = lapB G f 0 + 2 * ∑ i, ∑ j, (mat (G 0))⁻¹ i j * fderiv ℝ f 0 (ev i) * ℓm j := by
  have hs : ∀ i j, hinv (G 0) i j = hinv (G 0) j i :=
    inv_symm' (fun i j => hsym (ev i) (ev j))
  have hg : ∀ c a b : Fin n, fderiv ℝ G 0 (ev c) (ev a) (ev b) = fderiv ℝ G 0 (ev c) (ev b) (ev a) :=
    fun c a b => hDGs _ _ _
  have ha := alg (hinv (G 0)) hs (fun c a b => fderiv ℝ G 0 (ev c) (ev a) (ev b)) hg
    (fun i => fderiv ℝ f 0 (ev i)) (fun i j => fderiv ℝ (fderiv ℝ f) 0 (ev i) (ev j))
  have hl := LB_expand (G 0) (fderiv ℝ G 0) (fderiv ℝ f 0) (fderiv ℝ (fderiv ℝ f) 0)
  have e : ∑ i, ∑ j, (mat (G 0))⁻¹ i j * fderiv ℝ f 0 (ev i)
        * ((∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b)) / 2 + ℓm j)
      = ∑ i, ∑ j, (mat (G 0))⁻¹ i j * fderiv ℝ f 0 (ev i)
          * (∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b) / 2)
        + ∑ i, ∑ j, (mat (G 0))⁻¹ i j * fderiv ℝ f 0 (ev i) * ℓm j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b)) / 2
        = ∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b) / 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
    rw [this]; ring
  have e2 : ∑ i, ∑ a, ∑ b, ∑ c, fderiv ℝ f 0 (ev i) * (fderiv ℝ G 0 (ev c) (ev a) (ev b) / 2)
        * ((mat (G 0))⁻¹ i a * (mat (G 0))⁻¹ b c + (mat (G 0))⁻¹ i b * (mat (G 0))⁻¹ a c
          + (mat (G 0))⁻¹ i c * (mat (G 0))⁻¹ a b)
      = ∑ i, ∑ a, ∑ b, ∑ c, fderiv ℝ f 0 (ev i) * (fderiv ℝ G 0 (ev c) (ev a) (ev b) / 2)
        * ((mat (G 0))⁻¹ i a * (mat (G 0))⁻¹ b c + (mat (G 0))⁻¹ i b * (mat (G 0))⁻¹ a c
          + (mat (G 0))⁻¹ i c * (mat (G 0))⁻¹ a b) := rfl
  unfold Q2 lapB
  simp only [hinv] at ha ⊢
  beta_reduce at ha ⊢
  rw [hl]
  linarith [ha, e]
/-! ### Stage 1: the Gaussian `exp(-G(u,u)/2)` has the Isserlis moments (via Gaussian integration by parts) -/

theorem int_pow_gauss (hn : 0 < n) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : E n => ‖u‖ ^ m * Real.exp (-c * ‖u‖ ^ 2)) volume := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hI := integrableOn_rpow_mul_exp_neg_mul_sq hc
    (s := ((Module.finrank ℝ (E n) - 1 + m : ℕ) : ℝ)) (by
      have : (0 : ℝ) ≤ ((Module.finrank ℝ (E n) - 1 + m : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  refine (integrable_fun_norm_addHaar (volume : Measure (E n))
    (f := fun y : ℝ => y ^ m * Real.exp (-c * y ^ 2))).2 ?_
  refine hI.congr_fun (fun y hy => ?_) measurableSet_Ioi
  simp only [smul_eq_mul, Real.rpow_natCast, pow_add]
  ring

/-- The Gaussian weight of a bilinear form. -/
def gauss (G0 : Bil n) (u : E n) : ℝ := Real.exp (-(G0 u u) / 2)

theorem gauss_cont (G0 : Bil n) : Continuous (gauss G0) := by
  unfold gauss; fun_prop

theorem gauss_le (G0 : Bil n) {c0 : ℝ} (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G0 u u) (u : E n) :
    gauss G0 u ≤ Real.exp (-(c0 / 2) * ‖u‖ ^ 2) := by
  unfold gauss; apply Real.exp_le_exp.2; have := hpos u; linarith

theorem gauss_int_of_le (hn : 0 < n) (G0 : Bil n) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G0 u u) {F : E n → ℝ} (hF : Continuous F) (k : ℕ) (c : ℝ)
    (hb : ∀ u, |F u| ≤ c * ‖u‖ ^ k) : Integrable (fun u => F u * gauss G0 u) volume := by
  refine Integrable.mono' ((int_pow_gauss hn k (by positivity : 0 < c0 / 2)).const_mul c)
    (hF.mul (gauss_cont G0)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have hg : 0 ≤ gauss G0 u := (Real.exp_pos _).le
  have hc : 0 ≤ c * ‖u‖ ^ k := le_trans (abs_nonneg _) (hb u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg]
  calc |F u| * gauss G0 u ≤ (c * ‖u‖ ^ k) * Real.exp (-(c0 / 2) * ‖u‖ ^ 2) :=
        mul_le_mul (hb u) (gauss_le G0 hpos u) hg hc
    _ = c * (‖u‖ ^ k * Real.exp (-(c0 / 2) * ‖u‖ ^ 2)) := by ring

theorem gauss_hasFDerivAt (G0 : Bil n) (hsym : ∀ v w, G0 v w = G0 w v) (u : E n) (k : Fin n) :
    fderiv ℝ (gauss G0) u (ev k) = -(G0 u (ev k) * gauss G0 u) := by
  have hq : HasFDerivAt (fun y : E n => G0 y y)
      (G0.precompR (E n) u (ContinuousLinearMap.id ℝ (E n))
        + G0.precompL (E n) (ContinuousLinearMap.id ℝ (E n)) u) u :=
    G0.hasFDerivAt_of_bilinear (hasFDerivAt_id u) (hasFDerivAt_id u)
  have hγ := (hq.const_mul (-1 / 2 : ℝ)).exp
  have e : gauss G0 = fun y => Real.exp ((-1 / 2 : ℝ) * G0 y y) := by
    funext y; unfold gauss; congr 1; ring
  have e2 : gauss G0 u = Real.exp ((-1 / 2 : ℝ) * G0 u u) := by rw [e]
  rw [e2, e, hγ.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.id_apply]
  rw [hsym (ev k) u]
  have hc : ((ContinuousLinearMap.compL ℝ (E n) (E n) ℝ) (G0 u)) (ContinuousLinearMap.id ℝ (E n)) (ev k)
      = G0 u (ev k) := rfl
  rw [hc]
  ring

theorem bil_left_expand (G0 : Bil n) (u : E n) (k : Fin n) :
    G0 u (ev k) = ∑ m, u m * G0 (ev m) (ev k) := by
  conv_lhs => rw [vec_expand u]
  simp [map_sum, map_smul, ContinuousLinearMap.sum_apply]

theorem bil_left_bound (G0 : Bil n) (u : E n) (k : Fin n) :
    |G0 u (ev k)| ≤ (∑ m, |G0 (ev m) (ev k)|) * ‖u‖ := by
  rw [bil_left_expand]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_coord_le u m) (abs_nonneg _)

/-- **Gaussian integration by parts (Stein).**  For differentiable `F` with polynomial bounds on `F`
and on `∂_k F`: `∫ F(u) G(u, e_k) γ(u) du = ∫ ∂_k F(u) γ(u) du`. -/
theorem stein (hn : 0 < n) (G0 : Bil n) (hsym : ∀ v w, G0 v w = G0 w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G0 u u) (F : E n → ℝ) (hFd : Differentiable ℝ F)
    (k : Fin n) (hFc : Continuous fun u => fderiv ℝ F u (ev k)) (m : ℕ) (c : ℝ)
    (hb : ∀ u, |F u| ≤ c * ‖u‖ ^ m) (m' : ℕ) (c' : ℝ)
    (hb' : ∀ u, |fderiv ℝ F u (ev k)| ≤ c' * ‖u‖ ^ m') :
    ∫ u, F u * (G0 u (ev k) * gauss G0 u) = ∫ u, fderiv ℝ F u (ev k) * gauss G0 u := by
  have hgd : Differentiable ℝ (gauss G0) := by unfold gauss; fun_prop
  have hGc : Continuous fun u : E n => G0 u (ev k) := by fun_prop
  have i1 : Integrable (fun u => fderiv ℝ F u (ev k) * gauss G0 u) volume :=
    gauss_int_of_le hn G0 hc0 hpos hFc m' c' hb'
  have i2 : Integrable (fun u => F u * fderiv ℝ (gauss G0) u (ev k)) volume := by
    have : Integrable (fun u => (F u * G0 u (ev k)) * gauss G0 u) volume :=
      gauss_int_of_le hn G0 hc0 hpos (hFd.continuous.mul hGc) (m + 1)
        (c * ∑ j, |G0 (ev j) (ev k)|) fun u => by
          rw [abs_mul]
          have a := hb u; have b := bil_left_bound G0 u k
          calc |F u| * |G0 u (ev k)| ≤ (c * ‖u‖ ^ m) * ((∑ j, |G0 (ev j) (ev k)|) * ‖u‖) :=
                mul_le_mul a b (abs_nonneg _) (le_trans (abs_nonneg _) a)
            _ = _ := by ring
    refine this.neg.congr (ae_of_all _ fun u => ?_)
    simp only [Pi.neg_apply, gauss_hasFDerivAt G0 hsym u k]; ring
  have i3 : Integrable (fun u => F u * gauss G0 u) volume :=
    gauss_int_of_le hn G0 hc0 hpos hFd.continuous m c hb
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := ev k)
    i1 i2 i3 (fun x _ => hFd x) (fun x _ => hgd x)
  simp only [gauss_hasFDerivAt G0 hsym _ k] at hibp
  have e : ∫ u, F u * -(G0 u (ev k) * gauss G0 u) = -∫ u, F u * (G0 u (ev k) * gauss G0 u) := by
    rw [← integral_neg]; congr 1; funext u; ring
  rw [e] at hibp
  linarith
theorem sum_ev (h : Fin n → Fin n → ℝ) (j l : Fin n) : ∑ k, (ev k : E n) j * h k l = h j l := by
  simp [ev, Pi.single_apply]

theorem solve (g h : Matrix (Fin n) (Fin n) ℝ) (hgh : g * h = 1) (c r : Fin n → ℝ)
    (hc : ∀ k, ∑ m, c m * g m k = r k) (l : Fin n) : c l = ∑ k, r k * h k l := by
  have e : ∑ k, r k * h k l = ∑ m, c m * (g * h) m l := by
    simp only [← hc, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e, hgh]
  simp [Matrix.one_apply]

theorem det_ne_zero_of_pos (G0 : Bil n) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G0 u u) : (mat G0).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have e : G0 v v = 0 := by rw [bil_expand, hmv, dotProduct_zero]
  have := hpos v
  rw [e] at this
  have hn : ‖v‖ ^ 2 ≤ 0 := by nlinarith
  have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact hv (norm_eq_zero.1 this)

theorem ev_abs_le (k i : Fin n) : |(ev k : E n) i| ≤ 1 := by
  simp only [ev, Pi.single_apply]; split_ifs <;> simp


theorem fd1 (j : Fin n) (u : E n) (k : Fin n) :
    fderiv ℝ (fun u : E n => u j) u (ev k) = (ev k : E n) j := by
  rw [(hasFDerivAt_apply j u).fderiv]; rfl


theorem fd3 (i j a : Fin n) (u : E n) (k : Fin n) :
    fderiv ℝ (fun u : E n => u i * u j * u a) u (ev k)
      = (ev k : E n) i * u j * u a + u i * (ev k : E n) j * u a + u i * u j * (ev k : E n) a := by
  have hi : HasFDerivAt (fun u : E n => u i) (ContinuousLinearMap.proj i : E n →L[ℝ] ℝ) u :=
    hasFDerivAt_apply i u
  have hj : HasFDerivAt (fun u : E n => u j) (ContinuousLinearMap.proj j : E n →L[ℝ] ℝ) u :=
    hasFDerivAt_apply j u
  have ha : HasFDerivAt (fun u : E n => u a) (ContinuousLinearMap.proj a : E n →L[ℝ] ℝ) u :=
    hasFDerivAt_apply a u
  have hd := (hi.mul hj).mul ha
  have h2 : fderiv ℝ (fun u : E n => u i * u j * u a) u = _ := hd.fderiv
  rw [h2]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Pi.mul_apply]
  ring


section GaussMoments
variable (hn : 0 < n) (G0 : Bil n) (hsym : ∀ v w, G0 v w = G0 w v) {c0 : ℝ} (hc0 : 0 < c0)
  (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G0 u u)
include hn hsym hc0 hpos

theorem gauss_mono_int (F : E n → ℝ) (hF : Continuous F) (k : ℕ) (c : ℝ)
    (hb : ∀ u, |F u| ≤ c * ‖u‖ ^ k) (m : Fin n) :
    Integrable (fun u => F u * u m * gauss G0 u) volume :=
  gauss_int_of_le hn G0 hc0 hpos (hF.mul (continuous_apply m)) (k + 1) c fun u => by
    rw [abs_mul, pow_succ]
    have := abs_coord_le u m; have := hb u
    calc |F u| * |u m| ≤ (c * ‖u‖ ^ k) * ‖u‖ :=
          mul_le_mul (hb u) (abs_coord_le u m) (abs_nonneg _) (le_trans (abs_nonneg _) (hb u))
      _ = c * (‖u‖ ^ k * ‖u‖) := by ring

theorem lin_left (F : E n → ℝ) (hF : Continuous F) (k : ℕ) (c : ℝ)
    (hb : ∀ u, |F u| ≤ c * ‖u‖ ^ k) (j : Fin n) :
    ∫ u, F u * (G0 u (ev j) * gauss G0 u)
      = ∑ m, (∫ u, F u * u m * gauss G0 u) * G0 (ev m) (ev j) := by
  have e : (fun u => F u * (G0 u (ev j) * gauss G0 u))
      = fun u => ∑ m, G0 (ev m) (ev j) * (F u * u m * gauss G0 u) := by
    funext u; rw [bil_left_expand, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e, integral_finset_sum _ fun m _ =>
    (gauss_mono_int hn G0 hsym hc0 hpos F hF k c hb m).const_mul _]
  exact Finset.sum_congr rfl fun m _ => by rw [integral_const_mul]; ring

theorem gauss_mom1 (i : Fin n) : ∫ u, u i * gauss G0 u = 0 := by
  have hk : ∀ k, ∑ m, (∫ u, u m * gauss G0 u) * mat G0 m k = 0 := fun k => by
    have hs := stein hn G0 hsym hc0 hpos (fun _ => (1 : ℝ)) (differentiable_const _) k
      (by simp; exact continuous_const) 0 1 (fun u => by simp) 0 1 (fun u => by simp)
    have hl := lin_left hn G0 hsym hc0 hpos (fun _ => (1 : ℝ)) continuous_const 0 1 (fun u => by simp) k
    simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_mul,
      integral_zero, one_mul] at hs hl
    rw [hl] at hs
    simpa [mat] using hs
  have := solve (mat G0) (mat G0)⁻¹
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_pos G0 hc0 hpos)))
    (fun m => ∫ u, u m * gauss G0 u) (fun _ => 0) hk i
  simpa using this

theorem gauss_mom2 (i l : Fin n) :
    ∫ u, u i * u l * gauss G0 u = (∫ u, gauss G0 u) * (mat G0)⁻¹ i l := by
  have hk : ∀ k, ∑ m, (∫ u, u i * u m * gauss G0 u) * mat G0 m k
      = (ev k : E n) i * ∫ u, gauss G0 u := fun k => by
    have hs := stein hn G0 hsym hc0 hpos (fun u => u i) (differentiable_apply i) k
      (by simp only [fd1]; exact continuous_const) 1 1 (fun u => by simpa using abs_coord_le u i)
      0 1 (fun u => by rw [fd1]; simpa using ev_abs_le k i)
    have hl := lin_left hn G0 hsym hc0 hpos (fun u => u i) (continuous_apply i) 1 1
      (fun u => by simpa using abs_coord_le u i) k
    simp only [fd1, integral_const_mul] at hs
    rw [hl] at hs
    simpa [mat] using hs
  rw [solve (mat G0) (mat G0)⁻¹
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_pos G0 hc0 hpos)))
    (fun m => ∫ u, u i * u m * gauss G0 u) _ hk l]
  have := sum_ev (fun k l => (∫ u, gauss G0 u) * (mat G0)⁻¹ k l) i l
  simp only at this
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem gauss_int2 (i j : Fin n) : Integrable (fun u => u i * u j * gauss G0 u) volume :=
  gauss_mono_int hn G0 hsym hc0 hpos (fun u => u i) (continuous_apply i) 1 1
    (fun u => by simpa using abs_coord_le u i) j

theorem gauss_mom4 (i j a l : Fin n) :
    ∫ u, u i * u j * u a * u l * gauss G0 u = (∫ u, gauss G0 u) *
      ((mat G0)⁻¹ i j * (mat G0)⁻¹ a l + (mat G0)⁻¹ i a * (mat G0)⁻¹ j l
        + (mat G0)⁻¹ i l * (mat G0)⁻¹ j a) := by
  have hF : Continuous fun u : E n => u i * u j * u a := by fun_prop
  have hbF : ∀ u : E n, |u i * u j * u a| ≤ 1 * ‖u‖ ^ 3 := fun u => by
    rw [abs_mul, abs_mul, one_mul, pow_three]
    have := abs_coord_le u i; have := abs_coord_le u j; have := abs_coord_le u a
    calc |u i| * |u j| * |u a| ≤ ‖u‖ * ‖u‖ * ‖u‖ := by gcongr
      _ = ‖u‖ * (‖u‖ * ‖u‖) := by ring
  have hk : ∀ k, ∑ m, (∫ u, u i * u j * u a * u m * gauss G0 u) * mat G0 m k
      = (ev k : E n) i * (∫ u, u j * u a * gauss G0 u) + (ev k : E n) j * (∫ u, u i * u a * gauss G0 u)
        + (ev k : E n) a * (∫ u, u i * u j * gauss G0 u) := fun k => by
    have hs := stein hn G0 hsym hc0 hpos (fun u => u i * u j * u a) (by fun_prop) k
      (by simp only [fd3]; fun_prop) 3 1 hbF 2 3 (fun u => by
        rw [fd3]
        have h1 := ev_abs_le k i; have h2 := ev_abs_le k j; have h3 := ev_abs_le k a
        have := abs_coord_le u i; have := abs_coord_le u j; have := abs_coord_le u a
        have hu := norm_nonneg u
        have t1 : |(ev k : E n) i * u j * u a| ≤ ‖u‖ ^ 2 := by
          rw [abs_mul, abs_mul, pow_two]
          calc |(ev k : E n) i| * |u j| * |u a| ≤ 1 * ‖u‖ * ‖u‖ := by gcongr
            _ = ‖u‖ * ‖u‖ := by ring
        have t2 : |u i * (ev k : E n) j * u a| ≤ ‖u‖ ^ 2 := by
          rw [abs_mul, abs_mul, pow_two]
          calc |u i| * |(ev k : E n) j| * |u a| ≤ ‖u‖ * 1 * ‖u‖ := by gcongr
            _ = ‖u‖ * ‖u‖ := by ring
        have t3 : |u i * u j * (ev k : E n) a| ≤ ‖u‖ ^ 2 := by
          rw [abs_mul, abs_mul, pow_two]
          calc |u i| * |u j| * |(ev k : E n) a| ≤ ‖u‖ * ‖u‖ * 1 := by gcongr
            _ = ‖u‖ * ‖u‖ := by ring
        calc _ ≤ |(ev k : E n) i * u j * u a| + |u i * (ev k : E n) j * u a|
              + |u i * u j * (ev k : E n) a| := abs_add_three _ _ _
          _ ≤ 3 * ‖u‖ ^ 2 := by linarith)
    have hl := lin_left hn G0 hsym hc0 hpos (fun u => u i * u j * u a) hF 3 1 hbF k
    rw [hl] at hs
    simp only [fd3] at hs
    have i1 : Integrable (fun u => (ev k : E n) i * (u j * u a * gauss G0 u)) volume :=
      (gauss_int2 hn G0 hsym hc0 hpos j a).const_mul _
    have i2 : Integrable (fun u => (ev k : E n) j * (u i * u a * gauss G0 u)) volume :=
      (gauss_int2 hn G0 hsym hc0 hpos i a).const_mul _
    have i3 : Integrable (fun u => (ev k : E n) a * (u i * u j * gauss G0 u)) volume :=
      (gauss_int2 hn G0 hsym hc0 hpos i j).const_mul _
    have i12 : Integrable (fun u => (ev k : E n) i * (u j * u a * gauss G0 u)
        + (ev k : E n) j * (u i * u a * gauss G0 u)) volume := i1.add i2
    have s1 : ∫ u, ((ev k : E n) i * (u j * u a * gauss G0 u) + (ev k : E n) j * (u i * u a * gauss G0 u)
        + (ev k : E n) a * (u i * u j * gauss G0 u))
        = (∫ u, ((ev k : E n) i * (u j * u a * gauss G0 u) + (ev k : E n) j * (u i * u a * gauss G0 u)))
          + ∫ u, (ev k : E n) a * (u i * u j * gauss G0 u) := integral_add i12 i3
    have s2 : ∫ u, ((ev k : E n) i * (u j * u a * gauss G0 u) + (ev k : E n) j * (u i * u a * gauss G0 u))
        = (∫ u, (ev k : E n) i * (u j * u a * gauss G0 u))
          + ∫ u, (ev k : E n) j * (u i * u a * gauss G0 u) := integral_add i1 i2
    have e : ∀ u : E n, ((ev k : E n) i * u j * u a + u i * (ev k : E n) j * u a
        + u i * u j * (ev k : E n) a) * gauss G0 u
        = (ev k : E n) i * (u j * u a * gauss G0 u) + (ev k : E n) j * (u i * u a * gauss G0 u)
          + (ev k : E n) a * (u i * u j * gauss G0 u) := fun u => by ring
    simp only [e] at hs
    rw [s1, s2, integral_const_mul, integral_const_mul, integral_const_mul] at hs
    simpa [mat] using hs
  rw [solve (mat G0) (mat G0)⁻¹
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_pos G0 hc0 hpos)))
    (fun m => ∫ u, u i * u j * u a * u m * gauss G0 u) _ hk l]
  simp only [gauss_mom2 hn G0 hsym hc0 hpos, add_mul, Finset.sum_add_distrib]
  have s1 := sum_ev (fun k l => (∫ u, gauss G0 u) * (mat G0)⁻¹ j a * (mat G0)⁻¹ k l) i l
  have s2 := sum_ev (fun k l => (∫ u, gauss G0 u) * (mat G0)⁻¹ i a * (mat G0)⁻¹ k l) j l
  have s3 := sum_ev (fun k l => (∫ u, gauss G0 u) * (mat G0)⁻¹ i j * (mat G0)⁻¹ k l) a l
  simp only at s1 s2 s3
  have r1 : ∑ k, (ev k : E n) i * ((∫ u, gauss G0 u) * (mat G0)⁻¹ j a) * (mat G0)⁻¹ k l
      = ∑ k, (ev k : E n) i * ((∫ u, gauss G0 u) * (mat G0)⁻¹ j a * (mat G0)⁻¹ k l) :=
    Finset.sum_congr rfl fun k _ => by ring
  have r2 : ∑ k, (ev k : E n) j * ((∫ u, gauss G0 u) * (mat G0)⁻¹ i a) * (mat G0)⁻¹ k l
      = ∑ k, (ev k : E n) j * ((∫ u, gauss G0 u) * (mat G0)⁻¹ i a * (mat G0)⁻¹ k l) :=
    Finset.sum_congr rfl fun k _ => by ring
  have r3 : ∑ k, (ev k : E n) a * ((∫ u, gauss G0 u) * (mat G0)⁻¹ i j) * (mat G0)⁻¹ k l
      = ∑ k, (ev k : E n) a * ((∫ u, gauss G0 u) * (mat G0)⁻¹ i j * (mat G0)⁻¹ k l) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [r1, r2, r3, s1, s2, s3]
  ring

/-- **Stage 1: the Gaussian of a positive definite symmetric form satisfies `GMom`** with
`K₀ = ∫ γ` and `h = G⁻¹`. -/
theorem gauss_GMom : GMom n (gauss G0) (∫ u, gauss G0 u) (hinv G0) where
  meas := (gauss_cont G0).aestronglyMeasurable
  nonneg := fun u => (Real.exp_pos _).le
  intk := fun k _ => by
    have := gauss_int_of_le hn G0 hc0 hpos (F := fun u : E n => ‖u‖ ^ k) (by fun_prop) k 1
      (fun u => by rw [abs_of_nonneg (by positivity), one_mul])
    exact this
  mass := rfl
  mass_pos := by
    have hi := gauss_int_of_le hn G0 hc0 hpos (F := fun _ : E n => (1 : ℝ)) continuous_const 0 1
      (fun u => by simp)
    simp only [one_mul] at hi
    exact integral_exp_pos hi
  m1 := gauss_mom1 hn G0 hsym hc0 hpos
  m2 := fun i j => gauss_mom2 hn G0 hsym hc0 hpos i j
  m4 := fun i j k l => gauss_mom4 hn G0 hsym hc0 hpos i j k l

end GaussMoments
/-! ### Stage 3: the kernel `exp(-d²/(2ξ²))` of a squared distance with a cubic term, truncated -/

theorem exp_sub_one_sub_le (x : ℝ) : |Real.exp x - 1 - x| ≤ 2 * x ^ 2 * Real.exp |x| := by
  have h0 : 0 ≤ Real.exp x - 1 - x := by have := Real.add_one_le_exp x; linarith
  rw [abs_of_nonneg h0]
  by_cases hx : |x| ≤ 1
  · have h1 := Real.abs_exp_sub_one_sub_id_le hx
    rw [abs_of_nonneg h0] at h1
    have : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    nlinarith [sq_nonneg x]
  · push_neg at hx
    have hx2 : 1 ≤ x ^ 2 := by
      have : 1 ≤ |x| ^ 2 := by nlinarith
      rwa [sq_abs] at this
    have e1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.2 (le_abs_self x)
    have e2 : |x| + 1 ≤ Real.exp |x| := Real.add_one_le_exp _
    have e3 : -x ≤ |x| := neg_le_abs x
    have hE : 0 ≤ Real.exp |x| := (Real.exp_pos _).le
    nlinarith

theorem cubic_smul (t : Fin n → Fin n → Fin n → ℝ) (ξ : ℝ) (u : E n) :
    cubic t (ξ • u) = ξ ^ 3 * cubic t u := by
  unfold cubic; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

theorem p1_smul (d : Fin n → ℝ) (ξ : ℝ) (u : E n) : p1 d (ξ • u) = ξ * p1 d u := by
  unfold p1; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem p2_smul (D : Fin n → Fin n → ℝ) (ξ : ℝ) (u : E n) : p2 D (ξ • u) = ξ ^ 2 * p2 D u := by
  unfold p2; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem bil_smul (G0 : Bil n) (ξ : ℝ) (u : E n) : G0 (ξ • u) (ξ • u) = ξ ^ 2 * G0 u u := by
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

theorem pow_le_T {s : ℝ} (hs : 0 ≤ s) {j m : ℕ} (hjm : j ≤ m) : s ^ j ≤ (1 + s) ^ m :=
  (pow_le_pow_left₀ hs (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hjm)

/-- The truncated rescaled weight: `W ξ u = 1_{‖ξu‖ ≤ r} exp(-ρ(ξu)/(2ξ²)) w(ξu)/w₀`. -/
def Wdist (ρ w : E n → ℝ) (w0 r : ℝ) (ξ : ℝ) (u : E n) : ℝ :=
  if ‖ξ • u‖ ≤ r then Real.exp (-(ρ (ξ • u)) / (2 * ξ ^ 2)) * (w (ξ • u) / w0) else 0

/-- The majorant of stage 3. -/
def Bdist (c0 Cb : ℝ) (u : E n) : ℝ := Cb * (1 + ‖u‖) ^ 9 * Real.exp (-(c0 / 4) * ‖u‖ ^ 2)

set_option maxHeartbeats 8000000 in
/-- **Stage 3.** HYPOTHESES: `G₀` symmetric with `c₀‖v‖² ≤ G₀(v,v)`; the squared distance satisfies
`|ρ(v) − G₀(v,v) − T(v)| ≤ C_R ‖v‖⁴` for `‖v‖ ≤ r₀`; the density satisfies
`|w(v)/w₀ − (1 + ℓ(v))| ≤ C_S ‖v‖²` for `‖v‖ ≤ r₀`; `ρ`, `w` measurable; the truncation radius
`r ≤ r₀` satisfies `c_t r + C_R r² ≤ c₀/2`.  Then the rescaled truncated weight satisfies `ModelHyp`
with the Gaussian `exp(-G₀(u,u)/2)` and `lam = ℓ − T/2`. -/
theorem dist_model (hn : 0 < n) (G0 : Bil n) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G0 u u) (t : Fin n → Fin n → Fin n → ℝ) (ℓ : Fin n → ℝ)
    (ρ w : E n → ℝ) (hρm : Measurable ρ) (hwm : Measurable w) {w0 r r0 CR CS : ℝ} (hw0 : 0 < w0)
    (hr : 0 < r) (hrr : r ≤ r0) (hCR : 0 ≤ CR) (hCS : 0 ≤ CS)
    (hρ : ∀ v, ‖v‖ ≤ r0 → |ρ v - G0 v v - cubic t v| ≤ CR * ‖v‖ ^ 4)
    (hw : ∀ v, ‖v‖ ≤ r0 → |w v / w0 - (1 + p1 ℓ v)| ≤ CS * ‖v‖ ^ 2)
    (hsmall : (∑ a, ∑ b, ∑ c, |t a b c|) * r + CR * r ^ 2 ≤ c0 / 2) :
    ModelHyp n (gauss G0) ℓ t (Wdist ρ w w0 r)
      (Bdist c0 ((((∑ a, ∑ b, ∑ c, |t a b c|) + CR) ^ 2 / 2 + CR / 2) * (1 + ∑ i, |ℓ i|)
        + (∑ a, ∑ b, ∑ c, |t a b c|) * (∑ i, |ℓ i|) / 2 + CS
        + (1 + 2 * ((∑ i, |ℓ i|) + ∑ a, ∑ b, ∑ c, |t a b c|)) / r ^ 2)) := by
  set ct := ∑ a, ∑ b, ∑ c, |t a b c| with hct
  set cℓ := ∑ i, |ℓ i| with hcℓ
  have hct0 : 0 ≤ ct := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => abs_nonneg _
  have hcℓ0 : 0 ≤ cℓ := Finset.sum_nonneg fun i _ => abs_nonneg _
  set Cb := ((ct + CR) ^ 2 / 2 + CR / 2) * (1 + cℓ) + ct * cℓ / 2 + CS
    + (1 + 2 * (cℓ + ct)) / r ^ 2 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  refine ⟨fun u => by unfold Bdist; positivity, fun k hk => ?_, fun ξ => ?_, ?_⟩
  · -- integrability of ‖u‖ᵏ B
    have hm : ∀ u : E n, ‖u‖ ^ k * Bdist c0 Cb u
        ≤ Cb * 2 ^ 9 * (‖u‖ ^ k * Real.exp (-(c0 / 4) * ‖u‖ ^ 2)
          + ‖u‖ ^ (k + 9) * Real.exp (-(c0 / 4) * ‖u‖ ^ 2)) := fun u => by
      have hs := norm_nonneg u
      have hT : (1 + ‖u‖) ^ 9 ≤ 2 ^ 9 * (1 + ‖u‖ ^ 9) := by
        by_cases h1 : ‖u‖ ≤ 1
        · have : (1 + ‖u‖) ^ 9 ≤ 2 ^ 9 := pow_le_pow_left₀ (by positivity) (by linarith) 9
          have : 0 ≤ ‖u‖ ^ 9 := by positivity
          nlinarith
        · push_neg at h1
          have : (1 + ‖u‖) ^ 9 ≤ (2 * ‖u‖) ^ 9 := pow_le_pow_left₀ (by positivity) (by linarith) 9
          rw [mul_pow] at this; nlinarith
      have hE : 0 ≤ Real.exp (-(c0 / 4) * ‖u‖ ^ 2) := (Real.exp_pos _).le
      unfold Bdist
      have hk0 : 0 ≤ ‖u‖ ^ k := by positivity
      calc ‖u‖ ^ k * (Cb * (1 + ‖u‖) ^ 9 * Real.exp (-(c0 / 4) * ‖u‖ ^ 2))
          = Cb * (‖u‖ ^ k * (1 + ‖u‖) ^ 9) * Real.exp (-(c0 / 4) * ‖u‖ ^ 2) := by ring
        _ ≤ Cb * (‖u‖ ^ k * (2 ^ 9 * (1 + ‖u‖ ^ 9))) * Real.exp (-(c0 / 4) * ‖u‖ ^ 2) := by gcongr
        _ = _ := by ring
    have hc4 : 0 < c0 / 4 := by positivity
    refine Integrable.mono' (((int_pow_gauss hn k hc4).add (int_pow_gauss hn (k + 9) hc4)).const_mul
      (Cb * 2 ^ 9)) (by unfold Bdist; fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold Bdist; positivity)]
    exact hm u
  · -- measurability
    unfold Wdist
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
    exact ((hρm.comp (measurable_const_smul ξ)).neg.div_const _).exp.mul
      ((hwm.comp (measurable_const_smul ξ)).div_const _)
  · intro ξ hξ hξ1 u
    have hs : 0 ≤ ‖u‖ := norm_nonneg u
    set s := ‖u‖ with hs_def
    set E := Real.exp (-(c0 / 4) * s ^ 2) with hE_def
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hγE : gauss G0 u ≤ E := by
      refine (gauss_le G0 hpos u).trans (Real.exp_le_exp.2 ?_)
      show -(c0 / 2) * s ^ 2 ≤ -(c0 / 4) * s ^ 2
      have : 0 ≤ s ^ 2 := by positivity
      have := mul_nonneg hc0.le this
      linarith
    have hγ0 : 0 ≤ gauss G0 u := (Real.exp_pos _).le
    have hT1 : 1 ≤ 1 + s := by linarith
    have Tj : ∀ j m : ℕ, j ≤ m → s ^ j ≤ (1 + s) ^ m := fun j m h => pow_le_T hs h
    have T89 : (1 + s) ^ 8 * (1 + s) ≤ (1 + s) ^ 9 := le_of_eq (by ring)
    have hcl := lam_bound ℓ t u
    have hp := p1_bound ℓ u
    have hc := cubic_bound t u
    unfold Bdist Wdist
    rw [← hs_def, ← hE_def]
    by_cases hin : ‖ξ • u‖ ≤ r
    · rw [if_pos hin]
      have hx : ‖ξ • u‖ = ξ * s := by rw [norm_smul, Real.norm_of_nonneg hξ.le]
      have hξs : ξ * s ≤ r := hx ▸ hin
      have hρx := hρ (ξ • u) (hin.trans hrr)
      have hwx := hw (ξ • u) (hin.trans hrr)
      rw [hx, bil_smul, cubic_smul] at hρx
      rw [hx, p1_smul] at hwx
      set R := ρ (ξ • u) - ξ ^ 2 * G0 u u - ξ ^ 3 * cubic t u with hR
      set cu := cubic t u with hcu
      set pp := p1 ℓ u with hpp
      set b := ξ * cu / 2 + R / (2 * ξ ^ 2) with hb
      have hξ2 : 0 < ξ ^ 2 := by positivity
      have hRb : |R / (2 * ξ ^ 2)| ≤ CR * ξ ^ 2 * s ^ 4 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ξ ^ 2), div_le_iff₀ (by positivity)]
        calc |R| ≤ CR * (ξ * s) ^ 4 := hρx
          _ = CR * ξ ^ 2 * s ^ 4 / 2 * (2 * ξ ^ 2) := by ring
      have hcub : |ξ * cu / 2| ≤ ξ * ct * s ^ 3 / 2 := by
        have h' : ξ * |cu| ≤ ξ * (ct * s ^ 3) := mul_le_mul_of_nonneg_left hc hξ.le
        rw [abs_div, abs_mul, abs_of_pos hξ, abs_two]
        linarith
      have hbabs : |b| ≤ ξ * ct * s ^ 3 / 2 + CR * ξ ^ 2 * s ^ 4 / 2 :=
        (abs_add_le _ _).trans (add_le_add hcub hRb)
      have hbq : |b| ≤ c0 / 4 * s ^ 2 := by
        have h1 : ct * (ξ * s) ≤ ct * r := mul_le_mul_of_nonneg_left hξs hct0
        have h2 : CR * (ξ * s) ^ 2 ≤ CR * r ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hξs 2) hCR
        have h3 : 0 ≤ s ^ 2 := by positivity
        calc |b| ≤ s ^ 2 / 2 * (ct * (ξ * s) + CR * (ξ * s) ^ 2) := by
              refine hbabs.trans (le_of_eq ?_); ring
          _ ≤ s ^ 2 / 2 * (c0 / 2) := by gcongr; linarith
          _ = c0 / 4 * s ^ 2 := by ring
      set β := (ct * s ^ 3 + CR * s ^ 4) / 2 with hβ
      have hβ0 : 0 ≤ β := by positivity
      have hbβ : |b| ≤ ξ * β := by
        have hξξ : ξ ^ 2 ≤ ξ := by rw [pow_two]; exact mul_le_of_le_one_left hξ.le hξ1
        have : CR * ξ ^ 2 * s ^ 4 / 2 ≤ CR * ξ * s ^ 4 / 2 := by
          calc CR * ξ ^ 2 * s ^ 4 / 2 = (CR * s ^ 4 / 2) * ξ ^ 2 := by ring
            _ ≤ (CR * s ^ 4 / 2) * ξ := mul_le_mul_of_nonneg_left hξξ (by positivity)
            _ = CR * ξ * s ^ 4 / 2 := by ring
        calc |b| ≤ ξ * ct * s ^ 3 / 2 + CR * ξ ^ 2 * s ^ 4 / 2 := hbabs
          _ ≤ ξ * ct * s ^ 3 / 2 + CR * ξ * s ^ 4 / 2 := by linarith
          _ = ξ * β := by rw [hβ]; ring
      -- the exponential
      have hexp : -ρ (ξ • u) / (2 * ξ ^ 2) = -(G0 u u) / 2 + -b := by
        rw [hb, hR]; field_simp; ring
      set K := Real.exp (-ρ (ξ • u) / (2 * ξ ^ 2)) with hK
      have hKγ : K = gauss G0 u * Real.exp (-b) := by
        rw [hK, hexp, Real.exp_add]; rfl
      have hγeb : gauss G0 u * Real.exp |b| ≤ E := by
        unfold gauss
        rw [← Real.exp_add, hE_def]
        apply Real.exp_le_exp.2
        have hp := hpos u
        rw [← hs_def] at hp
        linarith
      have hK0 : 0 ≤ K := (Real.exp_pos _).le
      have hKE : K ≤ E := by
        rw [hKγ]
        calc gauss G0 u * Real.exp (-b) ≤ gauss G0 u * Real.exp |b| :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_abs b)) hγ0
          _ ≤ E := hγeb
      have hKmain : |K - gauss G0 u * (1 - ξ * cu / 2)|
          ≤ ξ ^ 2 * E * (2 * β ^ 2 + CR * s ^ 4 / 2) := by
        have e : K - gauss G0 u * (1 - ξ * cu / 2)
            = gauss G0 u * (Real.exp (-b) - 1 - -b) + gauss G0 u * -(R / (2 * ξ ^ 2)) := by
          rw [hKγ, hb]; ring
        rw [e]
        have t1 : |gauss G0 u * (Real.exp (-b) - 1 - -b)| ≤ ξ ^ 2 * E * (2 * β ^ 2) := by
          have h := exp_sub_one_sub_le (-b)
          rw [abs_neg, neg_sq] at h
          rw [abs_mul, abs_of_nonneg hγ0]
          have hb2 : b ^ 2 ≤ (ξ * β) ^ 2 := by
            rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hbβ 2
          calc gauss G0 u * |Real.exp (-b) - 1 - -b|
              ≤ gauss G0 u * (2 * b ^ 2 * Real.exp |b|) := mul_le_mul_of_nonneg_left h hγ0
            _ = 2 * b ^ 2 * (gauss G0 u * Real.exp |b|) := by ring
            _ ≤ 2 * (ξ * β) ^ 2 * E := by gcongr
            _ = ξ ^ 2 * E * (2 * β ^ 2) := by ring
        have t2 : |gauss G0 u * -(R / (2 * ξ ^ 2))| ≤ ξ ^ 2 * E * (CR * s ^ 4 / 2) := by
          rw [abs_mul, abs_neg, abs_of_nonneg hγ0]
          calc gauss G0 u * |R / (2 * ξ ^ 2)| ≤ E * (CR * ξ ^ 2 * s ^ 4 / 2) :=
                mul_le_mul hγE hRb (abs_nonneg _) hE0
            _ = ξ ^ 2 * E * (CR * s ^ 4 / 2) := by ring
        calc _ ≤ _ := abs_add_le _ _
          _ ≤ ξ ^ 2 * E * (2 * β ^ 2) + ξ ^ 2 * E * (CR * s ^ 4 / 2) := add_le_add t1 t2
          _ = _ := by ring
      set S := w (ξ • u) / w0 - (1 + ξ * pp) with hS
      have hSb : |S| ≤ CS * ξ ^ 2 * s ^ 2 := by
        calc |S| ≤ CS * (ξ * s) ^ 2 := hwx
          _ = CS * ξ ^ 2 * s ^ 2 := by ring
      have hlam : lam ℓ t u = pp - cu / 2 := rfl
      have e : K * (w (ξ • u) / w0) - gauss G0 u * (1 + ξ * lam ℓ t u)
          = (K - gauss G0 u * (1 - ξ * cu / 2)) * (1 + ξ * pp)
            - ξ ^ 2 * (gauss G0 u * cu * pp / 2) + K * S := by
        rw [hS, hlam]; ring
      rw [e]
      have q1 : |(K - gauss G0 u * (1 - ξ * cu / 2)) * (1 + ξ * pp)|
          ≤ ξ ^ 2 * E * (2 * β ^ 2 + CR * s ^ 4 / 2) * (1 + cℓ * s) := by
        rw [abs_mul]
        have : |1 + ξ * pp| ≤ 1 + cℓ * s := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_one, abs_mul, abs_of_pos hξ]
          have : ξ * |pp| ≤ |pp| := mul_le_of_le_one_left (abs_nonneg pp) hξ1
          linarith
        exact mul_le_mul hKmain this (abs_nonneg _) (by positivity)
      have q2 : |ξ ^ 2 * (gauss G0 u * cu * pp / 2)| ≤ ξ ^ 2 * E * (ct * cℓ / 2 * s ^ 4) := by
        rw [abs_mul, abs_of_pos hξ2, abs_div, abs_mul, abs_mul, abs_of_nonneg hγ0]
        have : gauss G0 u * |cu| * |pp| ≤ E * (ct * s ^ 3) * (cℓ * s) := by
          gcongr
        calc ξ ^ 2 * (gauss G0 u * |cu| * |pp| / |(2:ℝ)|) ≤ ξ ^ 2 * (E * (ct * s ^ 3) * (cℓ * s) / 2) := by
              norm_num; gcongr
          _ = _ := by ring
      have q3 : |K * S| ≤ ξ ^ 2 * E * (CS * s ^ 2) := by
        rw [abs_mul, abs_of_nonneg hK0]
        calc K * |S| ≤ E * (CS * ξ ^ 2 * s ^ 2) := mul_le_mul hKE hSb (abs_nonneg _) hE0
          _ = _ := by ring
      have hP : (2 * β ^ 2 + CR * s ^ 4 / 2) * (1 + cℓ * s)
          ≤ ((ct + CR) ^ 2 / 2 + CR / 2) * (1 + cℓ) * (1 + s) ^ 9 := by
        have hβT : β ≤ (ct + CR) / 2 * (1 + s) ^ 4 := by
          have a := mul_le_mul_of_nonneg_left (Tj 3 4 (by norm_num)) hct0
          have b' := mul_le_mul_of_nonneg_left (Tj 4 4 le_rfl) hCR
          rw [hβ]; linarith
        have hβ2 : β ^ 2 ≤ ((ct + CR) / 2) ^ 2 * (1 + s) ^ 8 := by
          calc β ^ 2 ≤ ((ct + CR) / 2 * (1 + s) ^ 4) ^ 2 := pow_le_pow_left₀ hβ0 hβT 2
            _ = ((ct + CR) / 2) ^ 2 * (1 + s) ^ 8 := by ring
        have hs4 : s ^ 4 ≤ (1 + s) ^ 8 := Tj 4 8 (by norm_num)
        have hA : 2 * β ^ 2 + CR * s ^ 4 / 2 ≤ ((ct + CR) ^ 2 / 2 + CR / 2) * (1 + s) ^ 8 := by
          have := mul_le_mul_of_nonneg_left hs4 hCR
          linarith
        have hB' : 1 + cℓ * s ≤ (1 + cℓ) * (1 + s) := by linarith
        calc (2 * β ^ 2 + CR * s ^ 4 / 2) * (1 + cℓ * s)
            ≤ (((ct + CR) ^ 2 / 2 + CR / 2) * (1 + s) ^ 8) * ((1 + cℓ) * (1 + s)) := by
              gcongr
          _ = ((ct + CR) ^ 2 / 2 + CR / 2) * (1 + cℓ) * ((1 + s) ^ 8 * (1 + s)) := by ring
          _ ≤ ((ct + CR) ^ 2 / 2 + CR / 2) * (1 + cℓ) * (1 + s) ^ 9 := by gcongr
      have hQ : ct * cℓ / 2 * s ^ 4 ≤ ct * cℓ / 2 * (1 + s) ^ 9 := by
        gcongr; exact Tj 4 9 (by norm_num)
      have hQ3 : CS * s ^ 2 ≤ CS * (1 + s) ^ 9 := by gcongr; exact Tj 2 9 (by norm_num)
      have hr2 : 0 ≤ (1 + 2 * (cℓ + ct)) / r ^ 2 * (1 + s) ^ 9 := by positivity
      have hξE : 0 ≤ ξ ^ 2 * E := by positivity
      calc _ ≤ |(K - gauss G0 u * (1 - ξ * cu / 2)) * (1 + ξ * pp)|
            + |ξ ^ 2 * (gauss G0 u * cu * pp / 2)| + |K * S| := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            exact abs_sub _ _
        _ ≤ ξ ^ 2 * E * (2 * β ^ 2 + CR * s ^ 4 / 2) * (1 + cℓ * s)
            + ξ ^ 2 * E * (ct * cℓ / 2 * s ^ 4) + ξ ^ 2 * E * (CS * s ^ 2) := by linarith
        _ = ξ ^ 2 * E * ((2 * β ^ 2 + CR * s ^ 4 / 2) * (1 + cℓ * s) + ct * cℓ / 2 * s ^ 4
            + CS * s ^ 2) := by ring
        _ ≤ ξ ^ 2 * E * (Cb * (1 + s) ^ 9) := by
            gcongr
            rw [hCb]; linarith
        _ = ξ ^ 2 * (Cb * (1 + s) ^ 9 * E) := by ring
    · rw [if_neg hin]
      push_neg at hin
      have hx : ‖ξ • u‖ = ξ * s := by rw [norm_smul, Real.norm_of_nonneg hξ.le]
      rw [hx] at hin
      have h1 : 1 ≤ ξ ^ 2 * (s ^ 2 / r ^ 2) := by
        rw [show ξ ^ 2 * (s ^ 2 / r ^ 2) = (ξ * s / r) ^ 2 by field_simp]
        have : 1 ≤ ξ * s / r := by rw [le_div_iff₀ hr]; linarith
        exact one_le_pow₀ this
      have hlam : |1 + ξ * lam ℓ t u| ≤ 1 + (cℓ + ct) * (s + s ^ 3) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_mul, abs_of_pos hξ]
        have : ξ * |lam ℓ t u| ≤ |lam ℓ t u| := mul_le_of_le_one_left (abs_nonneg _) hξ1
        linarith
      have hpol : s ^ 2 * (1 + (cℓ + ct) * (s + s ^ 3)) ≤ (1 + 2 * (cℓ + ct)) * (1 + s) ^ 9 := by
        have a := Tj 2 9 (by norm_num); have b' := Tj 3 9 (by norm_num)
        have c' := Tj 5 9 (by norm_num)
        have : s ^ 2 * (1 + (cℓ + ct) * (s + s ^ 3)) = s ^ 2 + (cℓ + ct) * s ^ 3 + (cℓ + ct) * s ^ 5 := by
          ring
        rw [this]
        have hc0' : 0 ≤ cℓ + ct := by positivity
        have m1 := mul_le_mul_of_nonneg_left b' hc0'
        have m2 := mul_le_mul_of_nonneg_left c' hc0'
        linarith
      rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg hγ0]
      have hrest : 0 ≤ ((ct + CR) ^ 2 / 2 + CR / 2) * (1 + cℓ) + ct * cℓ / 2 + CS := by positivity
      have hr2 : 0 < r ^ 2 := by positivity
      calc gauss G0 u * |1 + ξ * lam ℓ t u| ≤ E * (1 + (cℓ + ct) * (s + s ^ 3)) :=
            mul_le_mul hγE hlam (abs_nonneg _) hE0
        _ ≤ ξ ^ 2 * (s ^ 2 / r ^ 2) * (E * (1 + (cℓ + ct) * (s + s ^ 3))) := by
            have : 0 ≤ E * (1 + (cℓ + ct) * (s + s ^ 3)) := by positivity
            exact le_mul_of_one_le_left this h1
        _ = ξ ^ 2 * E * ((s ^ 2 * (1 + (cℓ + ct) * (s + s ^ 3))) / r ^ 2) := by ring
        _ ≤ ξ ^ 2 * E * ((1 + 2 * (cℓ + ct)) * (1 + s) ^ 9 / r ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpol hr2.le) (by positivity)
        _ ≤ ξ ^ 2 * E * (Cb * (1 + s) ^ 9) := by
            have e2 : (1 + 2 * (cℓ + ct)) * (1 + s) ^ 9 / r ^ 2
                = (1 + 2 * (cℓ + ct)) / r ^ 2 * (1 + s) ^ 9 := by ring
            have hfin : (1 + 2 * (cℓ + ct)) * (1 + s) ^ 9 / r ^ 2 ≤ Cb * (1 + s) ^ 9 := by
              rw [e2, hCb]
              have := mul_nonneg hrest (by positivity : (0:ℝ) ≤ (1 + s) ^ 9)
              linarith
            exact mul_le_mul_of_nonneg_left hfin (by positivity)
        _ = ξ ^ 2 * (Cb * (1 + s) ^ 9 * E) := by ring
/-! ### Assembly: the curved pointwise `thm:LB` in a chart, conditional on the distance expansion -/

/-- The truncated kernel times the density, in the chart variable `v`. -/
def kw (ρ w : E n → ℝ) (r ξ : ℝ) (v : E n) : ℝ :=
  if ‖v‖ ≤ r then Real.exp (-(ρ v) / (2 * ξ ^ 2)) * w v else 0

theorem change_var (ρ w f : E n → ℝ) {w0 r ξ : ℝ} (hw0 : w0 ≠ 0) (hξ : 0 < ξ) :
    (∫ u, Wdist ρ w w0 r ξ u * f (ξ • u)) / (∫ u, Wdist ρ w w0 r ξ u)
      = (∫ v, kw ρ w r ξ v * f v) / ∫ v, kw ρ w r ξ v := by
  have h1 := Measure.integral_comp_smul (μ := (volume : Measure (E n)))
    (fun v => kw ρ w r ξ v / w0 * f v) ξ
  have h2 := Measure.integral_comp_smul (μ := (volume : Measure (E n)))
    (fun v => kw ρ w r ξ v / w0) ξ
  have e1 : (fun u => Wdist ρ w w0 r ξ u * f (ξ • u)) = fun u => kw ρ w r ξ (ξ • u) / w0 * f (ξ • u) := by
    funext u; unfold Wdist kw; split_ifs <;> ring
  have e2 : (fun u => Wdist ρ w w0 r ξ u) = fun u => kw ρ w r ξ (ξ • u) / w0 := by
    funext u; unfold Wdist kw; split_ifs <;> ring
  have hc : |(ξ ^ Module.finrank ℝ (E n))⁻¹| ≠ 0 := by positivity
  rw [show (∫ u, Wdist ρ w w0 r ξ u * f (ξ • u)) = ∫ u, kw ρ w r ξ (ξ • u) / w0 * f (ξ • u) by
      rw [e1],
    show (∫ u, Wdist ρ w w0 r ξ u) = ∫ u, kw ρ w r ξ (ξ • u) / w0 by rw [e2], h1, h2,
    smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc]
  have e3 : (fun v => kw ρ w r ξ v / w0 * f v) = fun v => kw ρ w r ξ v * f v / w0 := by
    funext v; ring
  rw [e3, integral_div, integral_div, div_div_div_cancel_right₀ hw0]

/-- **Curved `thm:LB` at a point, in a chart, conditional on the distance expansion.**
Chart around `x = 0`, metric `G`, `h = G(0)⁻¹`.  HYPOTHESES:
* `G 0` symmetric with `c₀|v|² ≤ G 0 (v,v)`, `DG = fderiv G 0` symmetric in the last two slots;
* (distance) `|ρ(v) − G₀(v,v) − ½ DG(v)(v,v)| ≤ C_R |v|⁴` for `|v| ≤ r₀`, written with the cubic
  coefficients `t_abc = ½ DG(e_c)(e_a)(e_b)`; for the Riemannian distance this is the standard
  expansion of `d(0,v)²` (NOT proved here);
* (density) `|w(v)/w₀ − (1 + ℓ(v))| ≤ C_S |v|²` for `|v| ≤ r₀` with
  `ℓ_j = ½ Σ_ab h_ab ∂_j g_ab + ℓᵐ_j` (i.e. `w = m √det g`, `ℓᵐ = D log m(0)`; that `½ tr(h ∂_j G)`
  is `∂_j log √det g` is NOT used and NOT proved here);
* (truncation) `c_t r + C_R r² ≤ c₀/2`, `0 < r ≤ r₀`;
* (`f`) measurable, `|f(v) − f(0) − Df(0)v − ½D²f(0)(v,v)| ≤ M|v|³` for `|v| ≤ r₀`.
Then for the operator `L_ξ f = (2/ξ²)(f(0) − ∫ k_ξ w f / ∫ k_ξ w)`, `k_ξ = 1_{|v|≤r} e^{-ρ/(2ξ²)}`:
`|L_ξ f + Δ_g f(0) + 2 g^{ij} ∂_i f ℓᵐ_j| ≤ C ξ` for small `ξ` (Gauss profile, `c_h = 1`). -/
theorem curved_LB (hn : 0 < n) (G : E n → Bil n) (hsym : ∀ v w, G 0 v w = G 0 w v)
    (hDGs : ∀ c v w, fderiv ℝ G 0 c v w = fderiv ℝ G 0 c w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G 0 u u)
    (ρ w f : E n → ℝ) (hρm : Measurable ρ) (hwm : Measurable w) (hf : Measurable f)
    (ℓm : Fin n → ℝ) {w0 r r0 CR CS M : ℝ} (hw0 : 0 < w0) (hr : 0 < r) (hrr : r ≤ r0)
    (hCR : 0 ≤ CR) (hCS : 0 ≤ CS) (hM : 0 ≤ M)
    (hρ : ∀ v, ‖v‖ ≤ r0 → |ρ v - G 0 v v
      - cubic (fun a b c => fderiv ℝ G 0 (ev c) (ev a) (ev b) / 2) v| ≤ CR * ‖v‖ ^ 4)
    (hw : ∀ v, ‖v‖ ≤ r0 → |w v / w0 - (1 + p1 (fun j =>
      (∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b)) / 2 + ℓm j) v)|
        ≤ CS * ‖v‖ ^ 2)
    (hsmall : (∑ a, ∑ b, ∑ c, |fderiv ℝ G 0 (ev c) (ev a) (ev b) / 2|) * r + CR * r ^ 2 ≤ c0 / 2)
    (hTay : ∀ v, ‖v‖ ≤ r0 → |f v - f 0 - p1 (fun i => fderiv ℝ f 0 (ev i)) v
      - p2 (fun i j => fderiv ℝ (fderiv ℝ f) 0 (ev i) (ev j)) v / 2| ≤ M * ‖v‖ ^ 3) :
    ∃ C ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      |2 / ξ ^ 2 * (f 0 - (∫ v, kw ρ w r ξ v * f v) / ∫ v, kw ρ w r ξ v)
        + (lapB G f 0 + 2 * ∑ i, ∑ j, (mat (G 0))⁻¹ i j * fderiv ℝ f 0 (ev i) * ℓm j)| ≤ C * ξ := by
  have hm := dist_model hn (G 0) hc0 hpos _ _ ρ w hρm hwm hw0 hr hrr hCR hCS hρ hw hsmall
  have hγ := gauss_GMom hn (G 0) hsym hc0 hpos
  have hs : ∀ i j, hinv (G 0) i j = hinv (G 0) j i := inv_symm' (fun i j => hsym (ev i) (ev j))
  have hT : ∀ ξ, 0 < ξ → ξ ≤ 1 → ∀ u, Wdist ρ w w0 r ξ u ≠ 0 →
      |f (ξ • u) - f 0 - ξ * p1 (fun i => fderiv ℝ f 0 (ev i)) u
        - ξ ^ 2 / 2 * p2 (fun i j => fderiv ℝ (fderiv ℝ f) 0 (ev i) (ev j)) u|
        ≤ M * ξ ^ 3 * ‖u‖ ^ 3 := by
    intro ξ hξ _ u hW
    have hin : ‖ξ • u‖ ≤ r := by
      by_contra hc; exact hW (by unfold Wdist; rw [if_neg hc])
    have h := hTay (ξ • u) (hin.trans hrr)
    rw [p1_smul, p2_smul, norm_smul, Real.norm_of_nonneg hξ.le] at h
    calc _ = |f (ξ • u) - f 0 - ξ * p1 (fun i => fderiv ℝ f 0 (ev i)) u
          - ξ ^ 2 * p2 (fun i j => fderiv ℝ (fderiv ℝ f) 0 (ev i) (ev j)) u / 2| := by ring_nf
      _ ≤ M * (ξ * ‖u‖) ^ 3 := h
      _ = M * ξ ^ 3 * ‖u‖ ^ 3 := by ring
  obtain ⟨C, ξ₀, hξ₀, hb⟩ := model_LB hγ hs hm _ _ f hf M hM hT
  refine ⟨C, ξ₀, hξ₀, fun ξ hξ hξ' => ?_⟩
  have h := hb ξ hξ hξ'
  rw [change_var ρ w f hw0.ne' hξ, Q2_eq_lapB G f hsym hDGs ℓm] at h
  exact h
end CTG.CurvedLB

