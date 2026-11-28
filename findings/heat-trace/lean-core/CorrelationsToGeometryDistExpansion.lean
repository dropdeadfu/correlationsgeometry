/-
Eighty-seventh Lean file. Expansion of the squared Riemannian distance in a chart WITHOUT geodesics or the
exponential map, and the corollary `curved_LB_dist` (= `CTG.CurvedLB.curved_LB` with ρ = d(0,·)², without the
distance hypothesis). Namespace `CTG.DistExpansion`. Written by a subagent session (A200), checked by the
author-side session; read by no person.

OWN DEFINITION of the distance (`dG`): infimum over C¹ maps γ : ℝ → E n with γ 0 = 0, γ 1 = v of
len γ = ∫₀¹ √(G_{γ t}(γ' t, γ' t)) dt. The equality with Mathlib's `Manifold.riemannianEDist` is NOT proved.

Method: calibration with ψ = √(ρ₀ + δ), ρ₀(x) = G(0)(x,x) + ½ DG(0)(x)(x,x). Eikonal inequality
Dρ₀(x)(w) ≤ 2√ρ₀(x)(1 + κ‖x‖²)√(G_x(w,w)) near 0 (`eikonal`, via a Riesz vector of G(0) and Cauchy–Schwarz);
lower bound for every path by antitonicity plus first exit time (`calib`, `exit_time`, `lower_bound`);
upper bound by the straight segment (`upper_bound`).

HYPOTHESES of `dist_expansion`: G : E n → Bil n of class C² on ALL of E n, G x symmetric for every x,
G 0 positive definite. Positivity of G away from 0 is NOT assumed (the square root is 0 for negative arguments).
NOT proved: a metric defined only locally (cut-off and extension); explicit constants; the density
hypothesis `hw` and the Taylor hypothesis `hTay` of `curved_LB_dist` remain hypotheses; the error stays O(ξ).
No sorry, no axiom, no native_decide.
NOTE: the binder type `E n →L[ℝ] Bil n` elaborates with `Pi.topologicalSpace`; then `Norm`, `IsBoundedSMul`,
`HasFDerivAt.comp` are not found. Hence `TL n` (the type of `fderiv`) and the explicit bound `tN`.
-/
import Mathlib
import CorrelationsToGeometryCurvedLB

open MeasureTheory Set CTG.LaplaceBeltrami Matrix

noncomputable section
namespace CTG.DistExpansion

variable {n : ℕ}

/-- The type of `DG(0)`. Written via `fderiv` so that the normed instances are the ones of `fderiv`
(the binder `E n →L[ℝ] Bil n` elaborates with `Pi.topologicalSpace` and the norm is then not found). -/
abbrev TL (n : ℕ) := type_of% (fderiv ℝ (fun _ : E n => (0 : Bil n)) (0 : E n))

theorem bil_le (B : Bil n) (a b : E n) : |B a b| ≤ ‖B‖ * ‖a‖ * ‖b‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖B a b‖ ≤ ‖B a‖ * ‖b‖ := (B a).le_opNorm b
    _ ≤ ‖B‖ * ‖a‖ * ‖b‖ := by gcongr; exact B.le_opNorm a

theorem bil_sum (Q : Bil n) (v w : E n) :
    Q v w = ∑ i, ∑ j, v i * w j * Q (ev i) (ev j) := by
  have h0 := lin_expand (Q.flip w) v
  simp only [ContinuousLinearMap.flip_apply] at h0
  rw [h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lin_expand (Q (ev i)) w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem tri_sum (T : TL n) (a b c : E n) :
    T a b c = ∑ i, ∑ j, ∑ k, a i * b j * c k * T (ev i) (ev j) (ev k) := by
  have h0 := lin_expand ((T.flip b).flip c) a
  simp only [ContinuousLinearMap.flip_apply] at h0
  rw [h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bil_sum (T (ev i)) b c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- An explicit bound for a trilinear map (the operator norm of `E n →L[ℝ] Bil n` is not used:
its instance is not found in this setting). -/
def tN (T : TL n) : ℝ := ∑ i, ∑ j, ∑ k, |T (ev i) (ev j) (ev k)|

theorem tN_nonneg (T : TL n) : 0 ≤ tN T :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    abs_nonneg _

theorem coord_le (a : E n) (i : Fin n) : |a i| ≤ ‖a‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a i

theorem tri_le (T : TL n) (a b c : E n) :
    |T a b c| ≤ tN T * ‖a‖ * ‖b‖ * ‖c‖ := by
  rw [tri_sum, tN, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul, abs_mul]
  have h1 := coord_le a i; have h2 := coord_le b j; have h3 := coord_le c k
  have := abs_nonneg (T (ev i) (ev j) (ev k))
  calc |a i| * |b j| * |c k| * |T (ev i) (ev j) (ev k)|
      ≤ ‖a‖ * ‖b‖ * ‖c‖ * |T (ev i) (ev j) (ev k)| := by gcongr
    _ = _ := by ring

/-- Second-order Taylor bound of a scalar `C²` function at `0`, as an eventual statement. -/
theorem taylor_scalar (f : E n → ℝ) (hf : ContDiff ℝ 2 f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in nhds (0 : E n), |f x - f 0 - fderiv ℝ f 0 x| ≤ K * ‖x‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht, hL⟩ := (h1.contDiffAt (x := (0 : E n))).exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨K, K.2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E n) (half_pos hε)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hsub : Metric.closedBall (0 : E n) ‖x‖ ⊆ t := fun y hy => hεt (by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith)
  have h0 : (0 : E n) ∈ t := hsub (Metric.mem_closedBall_self (norm_nonneg x))
  have hx' : x ∈ Metric.closedBall (0 : E n) ‖x‖ := by simp
  have key := (convex_closedBall (0 : E n) ‖x‖).norm_image_sub_le_of_norm_fderiv_le'
    (f := f) (φ := fderiv ℝ f 0) (C := (K : ℝ) * ‖x‖) (fun y _ => hdiff y) (fun y hy => by
      have := hL.dist_le_mul y (hsub hy) 0 h0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at this
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      calc _ ≤ (K : ℝ) * ‖y‖ := this
        _ ≤ (K : ℝ) * ‖x‖ := by gcongr)
    (Metric.mem_closedBall_self (norm_nonneg x)) hx'
  rw [← Real.norm_eq_abs, pow_two]
  simpa [mul_assoc] using key

/-- Derivative of `y ↦ G y v w`. -/
theorem fderiv_apply2 (G : E n → Bil n) (hG : DifferentiableAt ℝ G 0) (v w x : E n) :
    fderiv ℝ (fun y => G y v w) 0 x = fderiv ℝ G 0 x v w := by
  have h := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const v (0 : E n))).clm_apply
    (hasFDerivAt_const w (0 : E n))
  rw [h.fderiv]; simp

/-- The derivative of a pointwise symmetric field of bilinear forms is symmetric. -/
theorem fderiv_sym (G : E n → Bil n) (hG : DifferentiableAt ℝ G 0)
    (hsym : ∀ x v w, G x v w = G x w v) (c v w : E n) :
    fderiv ℝ G 0 c v w = fderiv ℝ G 0 c w v := by
  have e : (fun y => G y v w) = fun y => G y w v := funext fun y => hsym y v w
  have h := fderiv_apply2 G hG v w c
  rw [e, fderiv_apply2 G hG w v c] at h
  exact h.symm

/-- **Taylor bound for the metric** (bilinear form of the remainder): from `C²`,
`|G x v w − G 0 v w − DG(0)(x)(v,w)| ≤ K‖x‖²‖v‖‖w‖` near `0`. -/
theorem taylor_bil (G : E n → Bil n) (hG : ContDiff ℝ 2 G) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ ∀ x : E n, ‖x‖ ≤ R → ∀ v w : E n,
      |G x v w - G 0 v w - fderiv ℝ G 0 x v w| ≤ K * ‖x‖ ^ 2 * ‖v‖ * ‖w‖ := by
  have hd0 : DifferentiableAt ℝ G 0 := (hG.differentiable (by norm_num)) 0
  have hij : ∀ i j : Fin n, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in nhds (0 : E n),
      |G x (ev i) (ev j) - G 0 (ev i) (ev j) - fderiv ℝ G 0 x (ev i) (ev j)| ≤ K * ‖x‖ ^ 2 := by
    intro i j
    have hc : ContDiff ℝ 2 (fun y => G y (ev i) (ev j)) :=
      (hG.clm_apply contDiff_const).clm_apply contDiff_const
    obtain ⟨K, hK, h⟩ := taylor_scalar _ hc
    refine ⟨K, hK, h.mono fun x hx => ?_⟩
    rwa [fderiv_apply2 G hd0] at hx
  choose K hK hev using hij
  have hall : ∀ᶠ x in nhds (0 : E n), ∀ i j,
      |G x (ev i) (ev j) - G 0 (ev i) (ev j) - fderiv ℝ G 0 x (ev i) (ev j)| ≤ K i j * ‖x‖ ^ 2 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hev i j
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨∑ i, ∑ j, K i j, ε / 2, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK i j,
    by positivity, fun x hx v w => ?_⟩
  have hb := hball (show dist x 0 < ε by rw [dist_zero_right]; linarith)
  have e : G x v w - G 0 v w - fderiv ℝ G 0 x v w = (G x - G 0 - fderiv ℝ G 0 x) v w := by simp
  rw [e, bil_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h3 := hb i j
  simp only [ContinuousLinearMap.sub_apply] at h3 ⊢
  rw [abs_mul, abs_mul]
  have h1 := coord_le v i; have h2 := coord_le w j
  calc |v i| * |w j| * |G x (ev i) (ev j) - G 0 (ev i) (ev j) - fderiv ℝ G 0 x (ev i) (ev j)|
      ≤ ‖v‖ * ‖w‖ * (K i j * ‖x‖ ^ 2) := by gcongr
    _ = _ := by ring
/-! ### Cauchy–Schwarz for a symmetric positive semidefinite form -/

theorem cs (P : Bil n) (hs : ∀ v w, P v w = P w v) (hp : ∀ w, 0 ≤ P w w) (X w : E n) :
    P X w ^ 2 ≤ P X X * P w w := by
  have h : ∀ s : ℝ, 0 ≤ P w w * (s * s) + (2 * P X w) * s + P X X := fun s => by
    have := hp (X + s • w)
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul] at this
    rw [hs w X] at this
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

/-! ### The Riesz vector of a positive definite form -/

theorem det_ne_zero (B : Bil n) {c0 : ℝ} (hc0 : 0 < c0) (hB : ∀ w, c0 * ‖w‖ ^ 2 ≤ B w w) :
    (mat B).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h
  have h1 : B v v = 0 := by rw [bil_expand, hMv]; simp
  have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have := hB v
  nlinarith [sq_pos_of_pos h2]

/-- `riesz B ℓ := (mat B)⁻¹ *ᵥ (ℓ(e_j))_j` (Matrix inverse). -/
def riesz (B : Bil n) (ℓ : E n →L[ℝ] ℝ) : E n := (mat B)⁻¹ *ᵥ dvec ℓ

theorem riesz_spec (B : Bil n) (hBs : ∀ v w, B v w = B w v) (hdet : (mat B).det ≠ 0)
    (ℓ : E n →L[ℝ] ℝ) (w : E n) : B (riesz B ℓ) w = ℓ w := by
  rw [hBs, bil_expand, riesz, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec, lin_expand ℓ w]
  simp [dotProduct, dvec]

/-- The constant of the Riesz map. -/
def rC (B : Bil n) : ℝ := ∑ i, ∑ j, |(mat B)⁻¹ i j|

theorem ev_norm_le (j : Fin n) : ‖(ev j : E n)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [ev]
  · simp [ev, Pi.single_apply, h]

theorem riesz_norm (B : Bil n) (ℓ : E n →L[ℝ] ℝ) : ‖riesz B ℓ‖ ≤ rC B * ‖ℓ‖ := by
  have hr : 0 ≤ rC B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have hl : ∀ j, |dvec ℓ j| ≤ ‖ℓ‖ := fun j => by
    rw [dvec, ← Real.norm_eq_abs]
    calc ‖ℓ (ev j)‖ ≤ ‖ℓ‖ * ‖(ev j : E n)‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * 1 := by gcongr; exact ev_norm_le j
      _ = ‖ℓ‖ := mul_one _
  calc |riesz B ℓ i| = |∑ j, (mat B)⁻¹ i j * dvec ℓ j| := by simp [riesz, Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, |(mat B)⁻¹ i j * dvec ℓ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(mat B)⁻¹ i j| * ‖ℓ‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hl j) (abs_nonneg _)
    _ = (∑ j, |(mat B)⁻¹ i j|) * ‖ℓ‖ := by rw [Finset.sum_mul]
    _ ≤ rC B * ‖ℓ‖ := by
        gcongr
        exact Finset.single_le_sum (f := fun i => ∑ j, |(mat B)⁻¹ i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)

/-! ### The approximate squared distance and its derivative -/

/-- `ρ₀(x) = B(x,x) + ½ T(x)(x,x)`. -/
def rho0 (B : Bil n) (T : TL n) (x : E n) : ℝ := B x x + T x x x / 2

/-- `Dρ₀(x)(w) = 2B(x,w) + ½T(w)(x,x) + T(x)(x,w)` (for symmetric `B`, `T x`). -/
def Lw (B : Bil n) (T : TL n) (x w : E n) : ℝ := 2 * B x w + T w x x / 2 + T x x w

/-- The linear form `w ↦ T(w)(x,x)/4 − T(x)(x,w)/2`. -/
def ellx (T : TL n) (x : E n) : E n →L[ℝ] ℝ :=
  (1 / 4 : ℝ) • (T.flip x).flip x - (1 / 2 : ℝ) • T x x

theorem ellx_apply (T : TL n) (x w : E n) :
    ellx T x w = T w x x / 4 - T x x w / 2 := by
  simp [ellx]; ring

theorem ellx_norm (T : TL n) (x : E n) : ‖ellx T x‖ ≤ (3 / 4 * tN T) * ‖x‖ ^ 2 := by
  have htN := tN_nonneg T
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [ellx_apply, Real.norm_eq_abs]
  have h1 := tri_le T w x x
  have h2 := tri_le T x x w
  have := tN_nonneg T; have := norm_nonneg x; have := norm_nonneg w
  have h3 : |T w x x / 4 - T x x w / 2| ≤ |T w x x| / 4 + |T x x w| / 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div]; norm_num
  calc |T w x x / 4 - T x x w / 2| ≤ |T w x x| / 4 + |T x x w| / 2 := h3
    _ ≤ _ := by nlinarith


/-! ### The eikonal inequality for `ρ₀` -/

set_option maxHeartbeats 1600000 in
/-- **Eikonal inequality.** Near `0`, `Dρ₀(x)(w) ≤ 2 √ρ₀(x) (1 + κ‖x‖²) √(G_x(w,w))`; together with the
lower bounds `ρ₀(x) ≥ c₀‖x‖²/2`, `G_x(w,w) ≥ c₀‖w‖²/2`. HYPOTHESES: `G x` symmetric for every `x`,
`B`, `T x` symmetric, `B ≥ c₀`, Taylor bound `‖G x − B − T x‖ ≤ K‖x‖²` for `‖x‖ ≤ R₁`. -/
theorem eikonal (G : E n → Bil n) (B : Bil n) (T : TL n)
    (hGs : ∀ x v w, G x v w = G x w v) (hBs : ∀ v w, B v w = B w v)
    (hTs : ∀ x v w, T x v w = T x w v) {c0 K R1 : ℝ} (hc0 : 0 < c0) (hK : 0 ≤ K) (hR1 : 0 < R1)
    (hB : ∀ w, c0 * ‖w‖ ^ 2 ≤ B w w)
    (hTay : ∀ x, ‖x‖ ≤ R1 → ∀ v w, |G x v w - B v w - T x v w| ≤ K * ‖x‖ ^ 2 * ‖v‖ * ‖w‖) :
    ∃ R0 κ : ℝ, 0 < R0 ∧ R0 ≤ R1 ∧ 0 ≤ κ ∧ ∀ x, ‖x‖ ≤ R0 →
      c0 / 2 * ‖x‖ ^ 2 ≤ rho0 B T x ∧ (∀ w, c0 / 2 * ‖w‖ ^ 2 ≤ G x w w) ∧
      ∀ w, Lw B T x w ≤ 2 * √(rho0 B T x) * (1 + κ * ‖x‖ ^ 2) * √(G x w w) := by
  have hdet := det_ne_zero B hc0 hB
  have htN0 : 0 ≤ tN T := tN_nonneg T
  have hbN0 : 0 ≤ ‖B‖ := ContinuousLinearMap.opNorm_nonneg B
  have hrC : 0 ≤ rC B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨CZ, hCZ⟩ : ∃ CZ, CZ = rC B * (3 / 4 * tN T) := ⟨_, rfl⟩
  have hCZ0 : 0 ≤ CZ := by rw [hCZ]; positivity
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 2 * tN T * CZ + 2 * K * (1 + CZ) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = ‖B‖ * CZ ^ 2 + 2 * tN T * CZ + tN T * CZ ^ 2 + K * (1 + CZ) ^ 2 :=
    ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hc20 : 0 ≤ c2 := by rw [hc2]; positivity
  refine ⟨min R1 (min 1 (c0 / (2 * (K + tN T + 1)))), (c1 + c2) / c0,
    lt_min hR1 (lt_min one_pos (by positivity)), min_le_left _ _, by positivity, ?_⟩
  intro x hx
  have hs0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hsR1 : ‖x‖ ≤ R1 := hx.trans (min_le_left _ _)
  have hs1 : ‖x‖ ≤ 1 := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsc : ‖x‖ ≤ c0 / (2 * (K + tN T + 1)) := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsc' : (K + tN T + 1) * ‖x‖ ≤ c0 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hsc; linarith
  set s := ‖x‖ with hs
  have hss : s ^ 2 ≤ s := by nlinarith
  have hTs' : tN T * s ≤ c0 / 2 := by nlinarith
  have hKTs : (K + tN T) * s ≤ c0 / 2 := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = G x - B - T x := ⟨_, rfl⟩
  have hGx : G x = B + T x + D := by rw [hD]; abel
  have hDle : ∀ a b, |D a b| ≤ K * s ^ 2 * ‖a‖ * ‖b‖ := fun a b => by
    rw [hD]; simpa using hTay x hsR1 a b
  -- lower bound for ρ₀
  have hrho : c0 / 2 * s ^ 2 ≤ rho0 B T x := by
    have h1 := hB x
    have h2 := neg_abs_le (T x x x)
    have h3 := tri_le T x x x
    have h4 : tN T * s * s * s ≤ c0 / 2 * s ^ 2 := by
      have := mul_le_mul_of_nonneg_right hTs' (sq_nonneg s); nlinarith
    unfold rho0; rw [← hs] at h1; nlinarith
  -- lower bound for G x
  have hGpos : ∀ w, c0 / 2 * ‖w‖ ^ 2 ≤ G x w w := fun w => by
    have h1 := hB w
    have h2 := neg_abs_le (T x w w)
    have h3 := tri_le T x w w
    have h5 := neg_abs_le (D w w)
    have h6 := hDle w w
    have hw2 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    have h7 : (K * s ^ 2 + tN T * s) * ‖w‖ ^ 2 ≤ c0 / 2 * ‖w‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hw2
      nlinarith
    rw [hGx]; simp only [ContinuousLinearMap.add_apply]
    rw [← hs] at h3
    nlinarith
  have hG0 : ∀ w, 0 ≤ G x w w := fun w => le_trans (by positivity) (hGpos w)
  refine ⟨hrho, hGpos, fun w => ?_⟩
  -- the Riesz vector
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = riesz B (ellx T x) := ⟨_, rfl⟩
  have hZ : ∀ w, B Z w = T w x x / 4 - T x x w / 2 := fun w => by
    rw [hZd, riesz_spec B hBs hdet, ellx_apply]
  have hZn : ‖Z‖ ≤ CZ * s ^ 2 := by
    rw [hZd]
    calc _ ≤ rC B * ‖ellx T x‖ := riesz_norm B _
      _ ≤ rC B * ((3 / 4 * tN T) * s ^ 2) := by gcongr; exact ellx_norm T x
      _ = CZ * s ^ 2 := by rw [hCZ]; ring
  have hXn : ‖x + Z‖ ≤ (1 + CZ) * s := by
    calc ‖x + Z‖ ≤ s + CZ * s ^ 2 := (norm_add_le _ _).trans (by linarith)
      _ ≤ s + CZ * s := by gcongr
      _ = (1 + CZ) * s := by ring
  -- the two identities
  have id1 : 2 * G x (x + Z) w = Lw B T x w + 2 * T x Z w + 2 * D (x + Z) w := by
    rw [hGx]; simp only [map_add, ContinuousLinearMap.add_apply]; rw [hZ w]; unfold Lw; ring
  have id2 : G x (x + Z) (x + Z) = rho0 B T x + (B Z Z + 2 * T x x Z + T x Z Z)
      + D (x + Z) (x + Z) := by
    rw [hGx]; simp only [map_add, ContinuousLinearMap.add_apply]
    rw [hBs x Z, hZ x, hTs x Z x]; unfold rho0; ring
  -- error bounds
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have he1 : |2 * T x Z w + 2 * D (x + Z) w| ≤ c1 * s ^ 3 * ‖w‖ := by
    have a1 : |T x Z w| ≤ tN T * s * (CZ * s ^ 2) * ‖w‖ :=
      (tri_le T x Z w).trans (by rw [← hs]; gcongr)
    have a2 : |D (x + Z) w| ≤ K * s ^ 2 * ((1 + CZ) * s) * ‖w‖ :=
      (hDle _ _).trans (by gcongr)
    calc _ ≤ |2 * T x Z w| + |2 * D (x + Z) w| := abs_add_le _ _
      _ = 2 * |T x Z w| + 2 * |D (x + Z) w| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ 2 * (tN T * s * (CZ * s ^ 2) * ‖w‖) + 2 * (K * s ^ 2 * ((1 + CZ) * s) * ‖w‖) := by
          linarith
      _ = c1 * s ^ 3 * ‖w‖ := by rw [hc1]; ring
  have he2 : |B Z Z + 2 * T x x Z + T x Z Z + D (x + Z) (x + Z)| ≤ c2 * s ^ 4 := by
    have hZ0 : 0 ≤ ‖Z‖ := norm_nonneg Z
    have a1 : |B Z Z| ≤ ‖B‖ * (CZ * s ^ 2) * (CZ * s ^ 2) := (bil_le B Z Z).trans (by gcongr)
    have a2 : |T x x Z| ≤ tN T * s * s * (CZ * s ^ 2) := (tri_le T x x Z).trans (by rw [← hs]; gcongr)
    have a3 : |T x Z Z| ≤ tN T * s * (CZ * s ^ 2) * (CZ * s ^ 2) :=
      (tri_le T x Z Z).trans (by rw [← hs]; gcongr)
    have a4 : |D (x + Z) (x + Z)| ≤ K * s ^ 2 * ((1 + CZ) * s) * ((1 + CZ) * s) :=
      (hDle _ _).trans (by gcongr)
    have hs5 : s ^ 5 ≤ s ^ 4 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
    have a3' : tN T * s * (CZ * s ^ 2) * (CZ * s ^ 2) ≤ tN T * CZ ^ 2 * s ^ 4 := by
      have : tN T * s * (CZ * s ^ 2) * (CZ * s ^ 2) = tN T * CZ ^ 2 * s ^ 5 := by ring
      rw [this]; gcongr
    calc _ ≤ |B Z Z| + |2 * T x x Z| + |T x Z Z| + |D (x + Z) (x + Z)| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ = |B Z Z| + 2 * |T x x Z| + |T x Z Z| + |D (x + Z) (x + Z)| := by
          rw [abs_mul]; norm_num
      _ ≤ c2 * s ^ 4 := by
          rw [hc2]; nlinarith
  -- Cauchy–Schwarz
  have hcs := cs (G x) (hGs x) hG0 (x + Z) w
  set a := √(rho0 B T x) with ha
  set b := √(G x w w) with hb
  have hrho0 : 0 ≤ rho0 B T x := le_trans (by positivity) hrho
  have ha2 : a ^ 2 = rho0 B T x := Real.sq_sqrt hrho0
  have hb2 : b ^ 2 = G x w w := Real.sq_sqrt (hG0 w)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  obtain ⟨u, hu⟩ : ∃ u, u = c2 * s ^ 2 / c0 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hs2 : s ^ 2 ≤ 2 * rho0 B T x / c0 := by
    rw [le_div_iff₀ hc0]; linarith
  have hGXX : G x (x + Z) (x + Z) ≤ (a * (1 + u)) ^ 2 := by
    have h1 : G x (x + Z) (x + Z) ≤ rho0 B T x + c2 * s ^ 4 := by
      rw [id2]; have := (abs_le.1 he2).2; linarith
    have h2 : c2 * s ^ 4 ≤ 2 * rho0 B T x * u := by
      have : c2 * s ^ 4 = (c2 * s ^ 2) * s ^ 2 := by ring
      rw [this, hu]
      calc (c2 * s ^ 2) * s ^ 2 ≤ (c2 * s ^ 2) * (2 * rho0 B T x / c0) := by gcongr
        _ = 2 * rho0 B T x * (c2 * s ^ 2 / c0) := by ring
    have h3 : (a * (1 + u)) ^ 2 = rho0 B T x + 2 * rho0 B T x * u + rho0 B T x * u ^ 2 := by
      rw [mul_pow, ha2]; ring
    have h4 : 0 ≤ rho0 B T x * u ^ 2 := by positivity
    linarith
  have hsq : √(G x (x + Z) (x + Z)) ≤ a * (1 + u) :=
    (Real.sqrt_le_sqrt hGXX).trans (Real.sqrt_sq (by positivity)).le
  have hGXw : G x (x + Z) w ≤ √(G x (x + Z) (x + Z)) * b := by
    have := Real.abs_le_sqrt hcs
    rw [Real.sqrt_mul (hG0 _)] at this
    exact (le_abs_self _).trans this
  have hsw : s * ‖w‖ ≤ 2 * a * b / c0 := by
    have hw2 : ‖w‖ ^ 2 ≤ 2 * b ^ 2 / c0 := by
      rw [le_div_iff₀ hc0, hb2]; have := hGpos w; linarith
    have hs2' : s ^ 2 ≤ 2 * a ^ 2 / c0 := by rw [ha2]; exact hs2
    have : (s * ‖w‖) ^ 2 ≤ (2 * a * b / c0) ^ 2 := by
      calc (s * ‖w‖) ^ 2 = s ^ 2 * ‖w‖ ^ 2 := by ring
        _ ≤ (2 * a ^ 2 / c0) * (2 * b ^ 2 / c0) := by gcongr
        _ = (2 * a * b / c0) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
  have hLw : Lw B T x w ≤ 2 * (a * (1 + u)) * b + c1 * s ^ 2 * (s * ‖w‖) := by
    have h1 := (abs_le.1 he1).1
    have h2 : 2 * G x (x + Z) w ≤ 2 * (a * (1 + u)) * b := by
      have := mul_le_mul_of_nonneg_right hsq hb0
      linarith
    nlinarith
  have hfin : c1 * s ^ 2 * (s * ‖w‖) ≤ c1 * s ^ 2 * (2 * a * b / c0) := by gcongr
  calc Lw B T x w ≤ 2 * (a * (1 + u)) * b + c1 * s ^ 2 * (2 * a * b / c0) := by linarith
    _ = 2 * a * (1 + (c1 + c2) / c0 * s ^ 2) * b := by
        rw [hu]; field_simp; ring

/-! ### Paths, length, distance -/

/-- Length of a path on `[0,1]` for the field `G`: `∫₀¹ √(G_{γ t}(γ' t, γ' t)) dt`. -/
def len (G : E n → Bil n) (γ : ℝ → E n) : ℝ :=
  ∫ t in (0 : ℝ)..1, √(G (γ t) (deriv γ t) (deriv γ t))

/-- Admissible paths from `0` to `v`: `C¹` maps `ℝ → E n` with `γ 0 = 0`, `γ 1 = v`. -/
def paths (v : E n) : Set (ℝ → E n) := {γ | ContDiff ℝ 1 γ ∧ γ 0 = 0 ∧ γ 1 = v}

/-- OWN DEFINITION of the Riemannian distance from `0`: infimum of the lengths of admissible paths. -/
def dG (G : E n → Bil n) (v : E n) : ℝ := sInf (len G '' paths v)

theorem len_nonneg (G : E n → Bil n) (γ : ℝ → E n) : 0 ≤ len G γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

theorem integrand_cont {G : E n → Bil n} (hGc : Continuous G) {γ : ℝ → E n}
    (hγ : ContDiff ℝ 1 γ) : Continuous fun t => √(G (γ t) (deriv γ t) (deriv γ t)) := by
  have h1 : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  exact (((hGc.comp hγ.continuous).clm_apply h1).clm_apply h1).sqrt

theorem line_mem (v : E n) : (fun t : ℝ => t • v) ∈ paths v :=
  ⟨contDiff_id.smul contDiff_const, by simp, by simp⟩

theorem paths_nonempty (v : E n) : (len G '' paths v).Nonempty := ⟨_, ⟨_, line_mem v, rfl⟩⟩

theorem bdd (G : E n → Bil n) (v : E n) : BddBelow (len G '' paths v) :=
  ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact len_nonneg G γ⟩

theorem dG_nonneg (G : E n → Bil n) (v : E n) : 0 ≤ dG G v :=
  le_csInf (paths_nonempty v) (by rintro _ ⟨γ, _, rfl⟩; exact len_nonneg G γ)

theorem dG_le (G : E n → Bil n) {v : E n} {γ : ℝ → E n} (hγ : γ ∈ paths v) : dG G v ≤ len G γ :=
  csInf_le (bdd G v) ⟨γ, hγ, rfl⟩

theorem le_dG (G : E n → Bil n) {v : E n} {m : ℝ} (h : ∀ γ ∈ paths v, m ≤ len G γ) :
    m ≤ dG G v :=
  le_csInf (paths_nonempty v) (by rintro _ ⟨γ, hγ, rfl⟩; exact h γ hγ)

/-! ### Calibration along a path -/

theorem rho0_cont (B : Bil n) (T : TL n) : Continuous (rho0 B T) := by
  unfold rho0
  exact (B.continuous.clm_apply continuous_id').add
    (((T.continuous.clm_apply continuous_id').clm_apply continuous_id').div_const 2)

theorem rho0_zero (B : Bil n) (T : TL n) : rho0 B T 0 = 0 := by simp [rho0]

theorem rho0_hasDerivAt (B : Bil n) (T : TL n) (hBs : ∀ v w, B v w = B w v)
    (hTs : ∀ x v w, T x v w = T x w v) {γ : ℝ → E n} {γ' : E n} {s : ℝ}
    (h : HasDerivAt γ γ' s) : HasDerivAt (fun t => rho0 B T (γ t)) (Lw B T (γ s) γ') s := by
  have hB1 : HasDerivAt (fun t => B (γ t)) (B γ') s := B.hasFDerivAt.comp_hasDerivAt s h
  have hB2 := hB1.clm_apply h
  have hi : ∀ i, HasDerivAt (fun t => γ t i) (γ' i) s := fun i => hasDerivAt_pi.1 h i
  have h3 := HasDerivAt.sum (u := Finset.univ) fun i _ => HasDerivAt.sum (u := Finset.univ)
    fun j _ => HasDerivAt.sum (u := Finset.univ) fun k _ =>
      (((hi i).mul (hi j)).mul (hi k)).mul_const (T (ev i) (ev j) (ev k))
  have e : (fun t => T (γ t) (γ t) (γ t))
      = fun y => ∑ i, ∑ j, ∑ k, γ y i * γ y j * γ y k * T (ev i) (ev j) (ev k) :=
    funext fun t => tri_sum T _ _ _
  have hc : HasDerivAt (fun t => T (γ t) (γ t) (γ t))
      (T γ' (γ s) (γ s) + T (γ s) γ' (γ s) + T (γ s) (γ s) γ') s := by
    rw [e]
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    swap
    · simp [Finset.sum_apply, Pi.mul_apply]
    rw [tri_sum T γ' (γ s) (γ s), tri_sum T (γ s) γ' (γ s), tri_sum T (γ s) (γ s) γ']
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by simp only [Pi.mul_apply]; ring
  have e2 : (fun t => rho0 B T (γ t)) = fun t => B (γ t) (γ t) + T (γ t) (γ t) (γ t) / 2 := rfl
  rw [e2]
  refine (hB2.add (hc.div_const 2)).congr_deriv ?_
  unfold Lw
  rw [hBs γ' (γ s), hTs (γ s) γ' (γ s)]; ring

theorem sqrt_limit {a M : ℝ} (ha : 0 ≤ a) (h : ∀ δ : ℝ, 0 < δ → √(a + δ) - √δ ≤ M) : √a ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := h (ε ^ 2) (by positivity)
  rw [Real.sqrt_sq hε.le] at h1
  have h2 : √a ≤ √(a + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- **Calibration.** If the eikonal inequality holds on the closed ball of radius `R` and the path stays
in that ball on `(0, τ)`, then `√(ρ₀(γ τ) + δ) − √δ ≤ (1 + κR²) ∫₀^τ √(G(γ',γ'))`. -/
theorem calib (G : E n → Bil n) (B : Bil n) (T : TL n) (hGc : Continuous G)
    (hBs : ∀ v w, B v w = B w v) (hTs : ∀ x v w, T x v w = T x w v)
    {R κ δ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hpos : ∀ x, ‖x‖ ≤ R → 0 ≤ rho0 B T x)
    (heik : ∀ x, ‖x‖ ≤ R → ∀ w, Lw B T x w ≤ 2 * √(rho0 B T x) * (1 + κ * ‖x‖ ^ 2) * √(G x w w))
    {γ : ℝ → E n} (hγ : ContDiff ℝ 1 γ) (h0 : γ 0 = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hin : ∀ s ∈ Ioo 0 τ, ‖γ s‖ ≤ R) :
    √(rho0 B T (γ τ) + δ) - √δ
      ≤ (1 + κ * R ^ 2) * ∫ t in (0 : ℝ)..τ, √(G (γ t) (deriv γ t) (deriv γ t)) := by
  set f := fun t => √(G (γ t) (deriv γ t) (deriv γ t)) with hf
  have hfc : Continuous f := integrand_cont hGc hγ
  set F := fun t => √(rho0 B T (γ t) + δ) - (1 + κ * R ^ 2) * ∫ u in (0 : ℝ)..t, f u with hF
  have hI : ∀ t, HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, f u) (f t) t := fun t =>
    (hfc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hIc : Continuous fun t => ∫ u in (0 : ℝ)..t, f u :=
    continuous_iff_continuousAt.2 fun t => (hI t).continuousAt
  have hFc : Continuous F :=
    (((rho0_cont B T).comp hγ.continuous).add continuous_const).sqrt.sub
      (continuous_const.mul hIc)
  have hdγ : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    ((hγ.differentiable (by norm_num)) t).hasDerivAt
  have hFd : ∀ s ∈ Ioo 0 τ, HasDerivAt F (Lw B T (γ s) (deriv γ s) /
      (2 * √(rho0 B T (γ s) + δ)) - (1 + κ * R ^ 2) * f s) s := fun s hs => by
    have hρ := (rho0_hasDerivAt B T hBs hTs (hdγ s)).add_const δ
    have hne : rho0 B T (γ s) + δ ≠ 0 := by
      have := hpos _ (hin s hs); positivity
    exact (hρ.sqrt hne).sub ((hI s).const_mul _)
  have hanti : AntitoneOn F (Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ) hFc.continuousOn ?_ ?_
    · rw [interior_Icc]; exact fun s hs => (hFd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hFd s hs).deriv]
      have hx := hin s hs
      have hρ0 := hpos _ hx
      set x := γ s
      set w := deriv γ s
      have hsq : 0 < √(rho0 B T x + δ) := Real.sqrt_pos.2 (by positivity)
      have hfs : f s = √(G x w w) := rfl
      have hR : 1 + κ * ‖x‖ ^ 2 ≤ 1 + κ * R ^ 2 := by
        have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        nlinarith
      have h1 : Lw B T x w ≤ 2 * √(rho0 B T x + δ) * ((1 + κ * R ^ 2) * f s) := by
        rw [hfs]
        have hle : √(rho0 B T x) ≤ √(rho0 B T x + δ) := Real.sqrt_le_sqrt (by linarith)
        have hg : 0 ≤ √(G x w w) := Real.sqrt_nonneg _
        have h1k : 0 ≤ 1 + κ * ‖x‖ ^ 2 := by positivity
        calc Lw B T x w ≤ 2 * √(rho0 B T x) * (1 + κ * ‖x‖ ^ 2) * √(G x w w) := heik x hx w
          _ ≤ 2 * √(rho0 B T x + δ) * (1 + κ * R ^ 2) * √(G x w w) := by gcongr
          _ = _ := by ring
      have h2 : Lw B T x w / (2 * √(rho0 B T x + δ)) ≤ (1 + κ * R ^ 2) * f s := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  have := hanti (left_mem_Icc.2 hτ) (right_mem_Icc.2 hτ) hτ
  simp only [hF, h0, rho0_zero, zero_add, intervalIntegral.integral_same, mul_zero, sub_zero] at this
  linarith

/-! ### First exit time -/

theorem exit_time {γ : ℝ → E n} (hc : Continuous γ) (h0 : γ 0 = 0) {R : ℝ} (hR : 0 < R)
    (hout : ∃ s ∈ Icc (0 : ℝ) 1, R < ‖γ s‖) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ‖γ τ‖ = R ∧ ∀ s ∈ Ico 0 τ, ‖γ s‖ < R := by
  set A := Icc (0 : ℝ) 1 ∩ {t | R ≤ ‖γ t‖} with hA
  have hAc : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_norm.comp hc))
  obtain ⟨s0, hs0, hs0R⟩ := hout
  have hne : A.Nonempty := ⟨s0, hs0, hs0R.le⟩
  have hτA := hAc.sInf_mem hne
  set τ := sInf A with hτ
  have hbel : ∀ s ∈ Ico 0 τ, ‖γ s‖ < R := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have hsA : s ∈ A := ⟨⟨hs.1, (hs.2.le.trans hτA.1.2)⟩, hcon⟩
    have := csInf_le hAc.bddBelow hsA
    linarith [hs.2]
  have hτpos : 0 < τ := by
    rcases (hτA.1.1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : R ≤ ‖γ τ‖ := hτA.2
      rw [← h, h0, norm_zero] at h2; linarith
  have hle : ‖γ τ‖ ≤ R := by
    have hC : IsClosed {t | ‖γ t‖ ≤ R} := isClosed_le (continuous_norm.comp hc) continuous_const
    have hsub : Ico 0 τ ⊆ {t | ‖γ t‖ ≤ R} := fun s hs => (hbel s hs).le
    have := hC.closure_subset_iff.2 hsub
    rw [closure_Ico hτpos.ne] at this
    exact this (right_mem_Icc.2 hτpos.le)
  exact ⟨τ, ⟨hτpos, hτA.1.2⟩, le_antisymm hle hτA.2, hbel⟩

/-! ### Lower bound for the length of every path -/

/-- **Lower bound.** Under the conclusions of `eikonal`, every admissible path from `0` to `v` has
length `≥ √ρ₀(v) − C‖v‖³` for small `v`. -/
theorem lower_bound (G : E n → Bil n) (B : Bil n) (T : TL n) (hGc : Continuous G)
    (hBs : ∀ v w, B v w = B w v) (hTs : ∀ x v w, T x v w = T x w v)
    {c0 R0 κ : ℝ} (hc0 : 0 < c0) (hR0 : 0 < R0) (hκ : 0 ≤ κ)
    (heik : ∀ x, ‖x‖ ≤ R0 →
      c0 / 2 * ‖x‖ ^ 2 ≤ rho0 B T x ∧ (∀ w, c0 / 2 * ‖w‖ ^ 2 ≤ G x w w) ∧
      ∀ w, Lw B T x w ≤ 2 * √(rho0 B T x) * (1 + κ * ‖x‖ ^ 2) * √(G x w w)) :
    ∃ r0 C : ℝ, 0 < r0 ∧ 0 ≤ C ∧ ∀ v : E n, ‖v‖ ≤ r0 → ∀ γ ∈ paths v,
      √(rho0 B T v) - C * ‖v‖ ^ 3 ≤ len G γ := by
  have htN0 := tN_nonneg T
  obtain ⟨CB, hCB⟩ : ∃ CB, CB = ‖B‖ + tN T / 2 := ⟨_, rfl⟩
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  have hrhoU : ∀ v : E n, ‖v‖ ≤ 1 → rho0 B T v ≤ CB * ‖v‖ ^ 2 := fun v hv => by
    have h1 := (abs_le.1 (bil_le B v v)).2
    have h2 := (abs_le.1 (tri_le T v v v)).2
    have hv0 := norm_nonneg v
    have h3 : tN T * ‖v‖ * ‖v‖ * ‖v‖ ≤ tN T * ‖v‖ ^ 2 := by
      have : tN T * ‖v‖ * ‖v‖ * ‖v‖ = tN T * ‖v‖ ^ 2 * ‖v‖ := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) hv
    unfold rho0; rw [hCB]; nlinarith
  have hsc : 0 < √(c0 / 2) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * √CB / √(c0 / 2) + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM1 : 1 ≤ M := by
    rw [hM]
    have : 0 ≤ 2 * √CB / √(c0 / 2) := by positivity
    linarith
  have hMc : 2 * √CB ≤ √(c0 / 2) * M := by
    rw [hM, mul_add, mul_div_cancel₀ _ hsc.ne']; linarith
  refine ⟨min (R0 / M) (min 1 (1 / (M * √(κ + 1)))), κ * M ^ 2 * √CB,
    lt_min (by positivity) (lt_min one_pos (by positivity)), by positivity, ?_⟩
  intro v hv γ ⟨hγ, h0, h1⟩
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hv1 : ‖v‖ ≤ 1 := hv.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hvR : M * ‖v‖ ≤ R0 := by
    have := hv.trans (min_le_left _ _)
    rw [le_div_iff₀ hM0] at this; linarith
  have hvk : κ * (M * ‖v‖) ^ 2 ≤ 1 := by
    have h := hv.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hk1 : 0 < √(κ + 1) := Real.sqrt_pos.2 (by linarith)
    rw [le_div_iff₀ (by positivity)] at h
    have h2 : (M * ‖v‖) * √(κ + 1) ≤ 1 := by linarith
    have h3 : ((M * ‖v‖) * √(κ + 1)) ^ 2 ≤ 1 := by
      have : 0 ≤ (M * ‖v‖) * √(κ + 1) := by positivity
      nlinarith
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h3
    nlinarith [sq_nonneg (M * ‖v‖)]
  have hρv := hrhoU v hv1
  have hlen0 := len_nonneg G γ
  -- the case v = 0
  rcases hv0.lt_or_eq with hvpos | hvz
  swap
  · have : v = 0 := norm_eq_zero.1 hvz.symm
    subst this; simp [rho0_zero]; exact hlen0
  set R := M * ‖v‖ with hRdef
  have hR : 0 < R := by positivity
  have hposR : ∀ x, ‖x‖ ≤ R → 0 ≤ rho0 B T x := fun x hx =>
    le_trans (by positivity) (heik x (hx.trans hvR)).1
  have heikR : ∀ x, ‖x‖ ≤ R → ∀ w, Lw B T x w ≤
      2 * √(rho0 B T x) * (1 + κ * ‖x‖ ^ 2) * √(G x w w) := fun x hx =>
    (heik x (hx.trans hvR)).2.2
  have hfc := integrand_cont hGc hγ
  have hsub : ∀ τ ∈ Icc (0 : ℝ) 1, (∫ t in (0 : ℝ)..τ, √(G (γ t) (deriv γ t) (deriv γ t)))
      ≤ len G γ := fun τ hτ => by
    unfold len
    exact intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
      (ae_of_all _ fun t => by simp only [Pi.zero_apply]; exact Real.sqrt_nonneg _)
      (hfc.intervalIntegrable _ _)
  have hsqv : √(rho0 B T v) ≤ √CB * ‖v‖ := by
    calc √(rho0 B T v) ≤ √(CB * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hρv
      _ = √CB * ‖v‖ := by rw [Real.sqrt_mul hCB0, Real.sqrt_sq hv0]
  by_cases hstay : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ ≤ R
  · -- the path stays in the ball
    have hcal : √(rho0 B T v) ≤ (1 + κ * R ^ 2) * len G γ := by
      refine sqrt_limit (hposR v (by rw [hRdef]; exact le_mul_of_one_le_left hv0 hM1)) fun δ hδ => ?_
      have := calib G B T hGc hBs hTs hδ hκ hposR heikR hγ h0 zero_le_one
        (fun s hs => hstay s ⟨hs.1.le, hs.2.le⟩)
      rw [h1] at this; exact this
    have hq0 : 0 ≤ κ * R ^ 2 := by positivity
    have hsq0 : 0 ≤ √(rho0 B T v) := Real.sqrt_nonneg _
    have hkey : √(rho0 B T v) * (1 - κ * R ^ 2) ≤ len G γ := by
      have : √(rho0 B T v) * (1 - κ * R ^ 2) * (1 + κ * R ^ 2) ≤ len G γ * (1 + κ * R ^ 2) := by
        nlinarith [mul_nonneg hsq0 (sq_nonneg (κ * R ^ 2))]
      exact le_of_mul_le_mul_right this (by positivity)
    have hterm : √(rho0 B T v) * (κ * R ^ 2) ≤ κ * M ^ 2 * √CB * ‖v‖ ^ 3 := by
      calc √(rho0 B T v) * (κ * R ^ 2) ≤ (√CB * ‖v‖) * (κ * R ^ 2) := by gcongr
        _ = κ * M ^ 2 * √CB * ‖v‖ ^ 3 := by rw [hRdef]; ring
    nlinarith
  · -- the path leaves the ball: first exit time
    push Not at hstay
    obtain ⟨τ, hτ, hτR, hτin⟩ := exit_time hγ.continuous h0 hR hstay
    have hcal : √(rho0 B T (γ τ)) ≤ (1 + κ * R ^ 2) * len G γ := by
      refine sqrt_limit (hposR _ hτR.le) fun δ hδ => ?_
      have := calib G B T hGc hBs hTs hδ hκ hposR heikR hγ h0 hτ.1.le
        (fun s hs => (hτin s ⟨hs.1.le, hs.2⟩).le)
      exact this.trans (by gcongr; exact hsub τ ⟨hτ.1.le, hτ.2⟩)
    have hlow : √(c0 / 2) * R ≤ √(rho0 B T (γ τ)) := by
      have := (heik (γ τ) (hτR.le.trans hvR)).1
      rw [hτR] at this
      calc √(c0 / 2) * R = √(c0 / 2 * R ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
        _ ≤ _ := Real.sqrt_le_sqrt this
    have h2 : √(c0 / 2) * R ≤ 2 * len G γ := by nlinarith
    have h3 : 2 * √CB * ‖v‖ ≤ √(c0 / 2) * R := by
      rw [hRdef, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hMc hv0
    have : 0 ≤ κ * M ^ 2 * √CB * ‖v‖ ^ 3 := by positivity
    nlinarith

/-! ### Upper bound by the straight segment -/

theorem sqrt_lin {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ a + y / (2 * a)) :
    √(a ^ 2 + y) ≤ a + y / (2 * a) := by
  have h : a ^ 2 + y ≤ (a + y / (2 * a)) ^ 2 := by
    have : (a + y / (2 * a)) ^ 2 = a ^ 2 + y + (y / (2 * a)) ^ 2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg (y / (2 * a))]
  exact (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hy).le

theorem line_deriv (v : E n) (t : ℝ) : deriv (fun t : ℝ => t • v) t = v := by
  have := (hasDerivAt_id t).smul_const v
  simpa using this.deriv

theorem upper_bound (G : E n → Bil n) (B : Bil n) (T : TL n) (hGc : Continuous G)
    {c0 K R1 : ℝ} (hc0 : 0 < c0) (hK : 0 ≤ K) (hR1 : 0 < R1)
    (hB : ∀ w, c0 * ‖w‖ ^ 2 ≤ B w w)
    (hTay : ∀ x, ‖x‖ ≤ R1 → ∀ v w, |G x v w - B v w - T x v w| ≤ K * ‖x‖ ^ 2 * ‖v‖ * ‖w‖) :
    ∃ r0 C : ℝ, 0 < r0 ∧ 0 ≤ C ∧ ∀ v : E n, ‖v‖ ≤ r0 →
      len G (fun t : ℝ => t • v) ^ 2 ≤ rho0 B T v + C * ‖v‖ ^ 4 := by
  have htN0 := tN_nonneg T
  refine ⟨min R1 (min 1 (c0 / (tN T + 1))), K / 3 + (tN T / 2 + K / 3) ^ 2 / (4 * c0),
    lt_min hR1 (lt_min one_pos (by positivity)), by positivity, fun v hv => ?_⟩
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hvR : ‖v‖ ≤ R1 := hv.trans (min_le_left _ _)
  have hv1 : ‖v‖ ≤ 1 := hv.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hvT : (tN T + 1) * ‖v‖ ≤ c0 := by
    have := hv.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  rcases hv0.lt_or_eq with hvpos | hvz
  swap
  · have : v = 0 := norm_eq_zero.1 hvz.symm
    subst this; simp [len, rho0_zero]
  set a := √(B v v) with ha
  have hBv : c0 * ‖v‖ ^ 2 ≤ B v v := hB v
  have hBv0 : 0 < B v v := lt_of_lt_of_le (by positivity) hBv
  have ha0 : 0 < a := Real.sqrt_pos.2 hBv0
  have ha2 : a ^ 2 = B v v := Real.sq_sqrt hBv0.le
  set τ := T v v v with hτ
  set q := ‖v‖ ^ 4 with hq
  have hτb : |τ| ≤ tN T * ‖v‖ ^ 3 := (tri_le T v v v).trans (le_of_eq (by ring))
  -- pointwise bound
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, √(G (t • v) (deriv (fun t : ℝ => t • v) t)
      (deriv (fun t : ℝ => t • v) t)) ≤ a + (t * τ + K * t ^ 2 * q) / (2 * a) := by
    intro t ht
    rw [line_deriv]
    have htv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
    have htvR : ‖t • v‖ ≤ R1 := by rw [htv]; nlinarith [ht.2]
    have hD := (abs_le.1 (hTay _ htvR v v)).2
    have hGtv : G (t • v) v v ≤ B v v + t * τ + K * t ^ 2 * q := by
      have e2 : T (t • v) v v = t * τ := by simp [hτ]
      have : K * ‖t • v‖ ^ 2 * ‖v‖ * ‖v‖ = K * t ^ 2 * q := by rw [htv, hq]; ring
      rw [e2, this] at hD
      linarith
    have hy : 0 ≤ a + (t * τ + K * t ^ 2 * q) / (2 * a) := by
      have h1 : -(tN T * ‖v‖ ^ 3) ≤ t * τ := by
        have := neg_abs_le τ
        have : |t * τ| ≤ |τ| := by
          rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        linarith [neg_abs_le (t * τ)]
      have h2 : 0 ≤ K * t ^ 2 * q := by positivity
      have h3 : tN T * ‖v‖ ^ 3 ≤ c0 * ‖v‖ ^ 2 := by
        have : tN T * ‖v‖ ^ 3 = (tN T * ‖v‖) * ‖v‖ ^ 2 := by ring
        rw [this]; gcongr; nlinarith
      have h4 : 0 ≤ 2 * a ^ 2 + (t * τ + K * t ^ 2 * q) := by rw [ha2]; nlinarith
      have : a + (t * τ + K * t ^ 2 * q) / (2 * a) = (2 * a ^ 2 + (t * τ + K * t ^ 2 * q)) / (2 * a) := by
        field_simp
        try ring
      rw [this]; positivity
    calc √(G (t • v) v v) ≤ √(a ^ 2 + (t * τ + K * t ^ 2 * q)) :=
          Real.sqrt_le_sqrt (by rw [ha2]; linarith)
      _ ≤ _ := sqrt_lin ha0 hy
  -- integrate
  have hint : len G (fun t : ℝ => t • v) ≤ a + (τ / 2 + K * q / 3) / (2 * a) := by
    have hpoly : ∫ t in (0 : ℝ)..1, (a + (t * τ + K * t ^ 2 * q) / (2 * a))
        = a + (τ / 2 + K * q / 3) / (2 * a) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
          (fun t => a * t + (τ * t ^ 2 / 2 + K * q * t ^ 3 / 3) / (2 * a))
          (a + (t * τ + K * t ^ 2 * q) / (2 * a)) t := fun t _ => by
        have h1 := (hasDerivAt_id t).const_mul a
        have h2 := ((hasDerivAt_pow 2 t).const_mul τ).div_const 2
        have h3 := ((hasDerivAt_pow 3 t).const_mul (K * q)).div_const 3
        have h4 := (h2.add h3).div_const (2 * a)
        have h5 := h1.add h4
        refine h5.congr_deriv ?_
        rw [show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl]
        push_cast
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
        apply Continuous.intervalIntegrable; fun_prop)]
      ring
    rw [← hpoly]
    unfold len
    refine intervalIntegral.integral_mono_on zero_le_one
      ((integrand_cont hGc (contDiff_id.smul contDiff_const)).intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop) hpt
  have hL0 := len_nonneg G (fun t : ℝ => t • v)
  have hsq := pow_le_pow_left₀ hL0 hint 2
  refine hsq.trans ?_
  have hw : ((τ / 2 + K * q / 3) / (2 * a)) ^ 2 ≤ (tN T / 2 + K / 3) ^ 2 / (4 * c0) * ‖v‖ ^ 4 := by
    have hn : |τ / 2 + K * q / 3| ≤ (tN T / 2 + K / 3) * ‖v‖ ^ 3 := by
      have hq3 : K * q ≤ K * ‖v‖ ^ 3 := by
        rw [hq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hv0 hv1 (by norm_num)) hK
      have hKq : 0 ≤ K * q := by positivity
      calc |τ / 2 + K * q / 3| ≤ |τ| / 2 + K * q / 3 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ K * q / 3)]; norm_num
        _ ≤ tN T * ‖v‖ ^ 3 / 2 + K * ‖v‖ ^ 3 / 3 := by linarith
        _ = _ := by ring
    have hn2 : (τ / 2 + K * q / 3) ^ 2 ≤ ((tN T / 2 + K / 3) * ‖v‖ ^ 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [div_pow, show (2 * a) ^ 2 = 4 * B v v by rw [mul_pow, ha2]; ring]
    rw [div_le_iff₀ (by positivity)]
    calc (τ / 2 + K * q / 3) ^ 2 ≤ ((tN T / 2 + K / 3) * ‖v‖ ^ 3) ^ 2 := hn2
      _ = (tN T / 2 + K / 3) ^ 2 / (4 * c0) * ‖v‖ ^ 4 * (4 * (c0 * ‖v‖ ^ 2)) := by
          field_simp
          try ring
      _ ≤ (tN T / 2 + K / 3) ^ 2 / (4 * c0) * ‖v‖ ^ 4 * (4 * B v v) := by gcongr
  have hexp : (a + (τ / 2 + K * q / 3) / (2 * a)) ^ 2
      = B v v + τ / 2 + K * q / 3 + ((τ / 2 + K * q / 3) / (2 * a)) ^ 2 := by
    rw [add_sq, ← ha2]; field_simp; ring
  rw [hexp]; unfold rho0; rw [← hτ, hq] at *
  nlinarith

/-! ### Assembly -/

theorem rho0_le (B : Bil n) (T : TL n) (v : E n) (hv : ‖v‖ ≤ 1) :
    rho0 B T v ≤ (‖B‖ + tN T / 2) * ‖v‖ ^ 2 := by
  have h1 := (abs_le.1 (bil_le B v v)).2
  have h2 := (abs_le.1 (tri_le T v v v)).2
  have hv0 := norm_nonneg v
  have := tN_nonneg T
  have h3 : tN T * ‖v‖ * ‖v‖ * ‖v‖ ≤ tN T * ‖v‖ ^ 2 := by
    have : tN T * ‖v‖ * ‖v‖ * ‖v‖ = tN T * ‖v‖ ^ 2 * ‖v‖ := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hv
  unfold rho0; nlinarith

/-- **Expansion of the squared Riemannian distance** (own definition `dG` of the distance as the
infimum of lengths of `C¹` paths). HYPOTHESES: `G : E n → Bil n` of class `C²` on all of `E n`,
`G x` symmetric for every `x`, `G 0` positive definite (`c₀‖w‖² ≤ G 0 w w`).  Then near `0`
`|d(0,v)² − G(0)(v,v) − ½ DG(0)(v)(v,v)| ≤ C_R ‖v‖⁴`. -/
theorem dist_expansion (G : E n → Bil n) (hG : ContDiff ℝ 2 G)
    (hsym : ∀ x v w, G x v w = G x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ w, c0 * ‖w‖ ^ 2 ≤ G 0 w w) :
    ∃ CR r0 : ℝ, 0 < r0 ∧ 0 ≤ CR ∧ ∀ v : E n, ‖v‖ ≤ r0 →
      |dG G v ^ 2 - G 0 v v - fderiv ℝ G 0 v v v / 2| ≤ CR * ‖v‖ ^ 4 := by
  set B := G 0
  set T := fderiv ℝ G 0
  have hGc : Continuous G := hG.continuous
  have hBs : ∀ v w, B v w = B w v := hsym 0
  have hTs : ∀ x v w, T x v w = T x w v :=
    fderiv_sym G ((hG.differentiable (by norm_num)) 0) hsym
  obtain ⟨K, R1, hK, hR1, hTay⟩ := taylor_bil G hG
  obtain ⟨R0, κ, hR0, -, hκ, heik⟩ := eikonal G B T hsym hBs hTs hc0 hK hR1 hpos hTay
  obtain ⟨r1, C1, hr1, hC1, hlow⟩ := lower_bound G B T hGc hBs hTs hc0 hR0 hκ heik
  obtain ⟨r2, C2, hr2, hC2, hup⟩ := upper_bound G B T hGc hc0 hK hR1 hpos hTay
  have htN0 := tN_nonneg T
  set CB := ‖B‖ + tN T / 2
  have hCB0 : 0 ≤ CB := by positivity
  refine ⟨C2 + 2 * √CB * C1 + C1 ^ 2, min r1 (min r2 (min 1 R0)),
    lt_min hr1 (lt_min hr2 (lt_min one_pos hR0)), by positivity, fun v hv => ?_⟩
  have hv1 : ‖v‖ ≤ r1 := hv.trans (min_le_left _ _)
  have hv2 : ‖v‖ ≤ r2 := hv.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hv3 : ‖v‖ ≤ 1 := hv.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hv4 : ‖v‖ ≤ R0 :=
    hv.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hv0 := norm_nonneg v
  have hρdef : rho0 B T v = G 0 v v + fderiv ℝ G 0 v v v / 2 := rfl
  rw [sub_sub, ← hρdef]
  have hd0 := dG_nonneg G v
  -- upper
  have hU : dG G v ^ 2 ≤ rho0 B T v + C2 * ‖v‖ ^ 4 :=
    (pow_le_pow_left₀ hd0 (dG_le G (line_mem v)) 2).trans (hup v hv2)
  -- lower
  have hm : √(rho0 B T v) - C1 * ‖v‖ ^ 3 ≤ dG G v := le_dG G fun γ hγ => hlow v hv1 γ hγ
  have hρ0 : 0 ≤ rho0 B T v := le_trans (by positivity) (heik v hv4).1
  have hsq2 : √(rho0 B T v) ^ 2 = rho0 B T v := Real.sq_sqrt hρ0
  have hsqb : √(rho0 B T v) ≤ √CB * ‖v‖ := by
    calc √(rho0 B T v) ≤ √(CB * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (rho0_le B T v hv3)
      _ = √CB * ‖v‖ := by rw [Real.sqrt_mul hCB0, Real.sqrt_sq hv0]
  have hs6 : ‖v‖ ^ 6 ≤ ‖v‖ ^ 4 := pow_le_pow_of_le_one hv0 hv3 (by norm_num)
  have hL : rho0 B T v - (2 * √CB * C1 + C1 ^ 2) * ‖v‖ ^ 4 ≤ dG G v ^ 2 := by
    have hsq0 := Real.sqrt_nonneg (rho0 B T v)
    by_cases hmz : 0 ≤ √(rho0 B T v) - C1 * ‖v‖ ^ 3
    · have h1 := pow_le_pow_left₀ hmz hm 2
      have h2 : √(rho0 B T v) * (C1 * ‖v‖ ^ 3) ≤ √CB * C1 * ‖v‖ ^ 4 := by
        calc √(rho0 B T v) * (C1 * ‖v‖ ^ 3) ≤ (√CB * ‖v‖) * (C1 * ‖v‖ ^ 3) := by gcongr
          _ = √CB * C1 * ‖v‖ ^ 4 := by ring
      have h3 : 0 ≤ (C1 * ‖v‖ ^ 3) ^ 2 := sq_nonneg _
      have h4 : (√(rho0 B T v) - C1 * ‖v‖ ^ 3) ^ 2
          = rho0 B T v - 2 * (√(rho0 B T v) * (C1 * ‖v‖ ^ 3)) + (C1 * ‖v‖ ^ 3) ^ 2 := by
        rw [sub_sq, hsq2]; ring
      have h5 : 0 ≤ C1 ^ 2 * ‖v‖ ^ 4 := by positivity
      rw [h4] at h1
      linarith
    · push Not at hmz
      have h1 : rho0 B T v ≤ C1 ^ 2 * ‖v‖ ^ 4 := by
        have : √(rho0 B T v) ^ 2 ≤ (C1 * ‖v‖ ^ 3) ^ 2 := pow_le_pow_left₀ hsq0 (by linarith) 2
        rw [hsq2] at this
        calc rho0 B T v ≤ (C1 * ‖v‖ ^ 3) ^ 2 := this
          _ = C1 ^ 2 * ‖v‖ ^ 6 := by ring
          _ ≤ C1 ^ 2 * ‖v‖ ^ 4 := by gcongr
      have : 0 ≤ 2 * √CB * C1 * ‖v‖ ^ 4 := by positivity
      nlinarith [sq_nonneg (dG G v)]
  have hC2v : 0 ≤ C2 * ‖v‖ ^ 4 := by positivity
  have hrest : 0 ≤ (2 * √CB * C1 + C1 ^ 2) * ‖v‖ ^ 4 := by positivity
  rw [abs_le]; constructor
  · have : (C2 + 2 * √CB * C1 + C1 ^ 2) * ‖v‖ ^ 4
        = C2 * ‖v‖ ^ 4 + (2 * √CB * C1 + C1 ^ 2) * ‖v‖ ^ 4 := by ring
    linarith
  · have : (C2 + 2 * √CB * C1 + C1 ^ 2) * ‖v‖ ^ 4
        = C2 * ‖v‖ ^ 4 + (2 * √CB * C1 + C1 ^ 2) * ‖v‖ ^ 4 := by ring
    linarith

/-- The coefficients `t_abc = ½ DG(e_c)(e_a)(e_b)` of `CTG.CurvedLB.cubic` (copy of the definition). -/
def cubic (t : Fin n → Fin n → Fin n → ℝ) (u : E n) : ℝ :=
  ∑ a, ∑ b, ∑ c, t a b c * u a * u b * u c

theorem cubic_eq (T : TL n) (v : E n) :
    cubic (fun a b c => T (ev c) (ev a) (ev b) / 2) v = T v v v / 2 := by
  rw [tri_sum T v v v]
  unfold cubic
  simp only [Finset.sum_div]
  calc ∑ a, ∑ b, ∑ c, T (ev c) (ev a) (ev b) / 2 * v a * v b * v c
      = ∑ a, ∑ b, ∑ c, v c * v a * v b * T (ev c) (ev a) (ev b) / 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ a, ∑ c, ∑ b, v c * v a * v b * T (ev c) (ev a) (ev b) / 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, v c * v a * v b * T (ev c) (ev a) (ev b) / 2 := Finset.sum_comm

/-- **The hypothesis `hρ` of `CTG.CurvedLB.curved_LB` for the Riemannian distance** `ρ(v) = d(0,v)²`
(own definition `dG`), written with the same cubic coefficients. -/
theorem dist_expansion_cubic (G : E n → Bil n) (hG : ContDiff ℝ 2 G)
    (hsym : ∀ x v w, G x v w = G x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ w, c0 * ‖w‖ ^ 2 ≤ G 0 w w) :
    ∃ CR r0 : ℝ, 0 < r0 ∧ 0 ≤ CR ∧ ∀ v : E n, ‖v‖ ≤ r0 →
      |dG G v ^ 2 - G 0 v v
        - cubic (fun a b c => fderiv ℝ G 0 (ev c) (ev a) (ev b) / 2) v| ≤ CR * ‖v‖ ^ 4 := by
  obtain ⟨CR, r0, h1, h2, h3⟩ := dist_expansion G hG hsym hc0 hpos
  exact ⟨CR, r0, h1, h2, fun v hv => by rw [cubic_eq]; exact h3 v hv⟩

/-! ### Measurability of `v ↦ d(0,v)` -/

/-- Loops at `0`: `C¹` maps with `σ 0 = σ 1 = 0`. Paths from `0` to `v` are `σ + t v`. -/
def loops : Set (ℝ → E n) := {σ | ContDiff ℝ 1 σ ∧ σ 0 = 0 ∧ σ 1 = 0}

theorem dG_eq_iInf (G : E n → Bil n) (v : E n) :
    dG G v = ⨅ σ : (loops : Set (ℝ → E n)), len G (fun t => (σ : ℝ → E n) t + t • v) := by
  unfold dG
  rw [iInf]
  congr 1
  ext L
  constructor
  · rintro ⟨γ, ⟨hc, h0, h1⟩, rfl⟩
    refine ⟨⟨fun t => γ t - t • v, hc.sub (contDiff_id.smul contDiff_const), by simp [h0],
      by simp [h1]⟩, ?_⟩
    simp only
    congr 1; funext t; simp
  · rintro ⟨⟨σ, hc, h0, h1⟩, rfl⟩
    exact ⟨_, ⟨hc.add (contDiff_id.smul contDiff_const), by simp [h0], by simp [h1]⟩, rfl⟩

theorem len_loop_cont (G : E n → Bil n) (hGc : Continuous G) {σ : ℝ → E n}
    (hσ : ContDiff ℝ 1 σ) : Continuous fun v : E n => len G (fun t => σ t + t • v) := by
  have hd : ∀ v : E n, ∀ t, deriv (fun t => σ t + t • v) t = deriv σ t + v := fun v t => by
    have h1 := ((hσ.differentiable (by norm_num)) t).hasDerivAt
    have h2 := (hasDerivAt_id t).smul_const v
    have := (h1.add h2).deriv
    simpa using this
  have e : (fun v : E n => len G (fun t => σ t + t • v)) = fun v => ∫ t in (0 : ℝ)..1,
      √(G (σ t + t • v) (deriv σ t + v) (deriv σ t + v)) := by
    funext v; unfold len; simp only [hd]
  rw [e]
  have hdc : Continuous (deriv σ) := hσ.continuous_deriv le_rfl
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  have h1 : Continuous fun p : E n × ℝ => σ p.2 + p.2 • p.1 :=
    (hσ.continuous.comp continuous_snd).add (continuous_snd.smul continuous_fst)
  have h2 : Continuous fun p : E n × ℝ => deriv σ p.2 + p.1 :=
    (hdc.comp continuous_snd).add continuous_fst
  exact (((hGc.comp h1).clm_apply h2).clm_apply h2).sqrt

/-- `v ↦ d(0,v)` is upper semicontinuous, hence measurable. -/
theorem dG_measurable (G : E n → Bil n) (hGc : Continuous G) : Measurable (dG G) := by
  have e : dG G = fun v => ⨅ σ : (loops : Set (ℝ → E n)),
      len G (fun t => (σ : ℝ → E n) t + t • v) := funext (dG_eq_iInf G)
  rw [e]
  refine UpperSemicontinuous.measurable (upperSemicontinuous_ciInf (fun v => ?_) fun σ => ?_)
  · exact ⟨0, by rintro _ ⟨σ, rfl⟩; exact len_nonneg _ _⟩
  · exact (len_loop_cont G hGc σ.2.1).upperSemicontinuous


/-! ### Corollary: `curved_LB` for the Riemannian distance, without the distance hypothesis -/

/-- **Curved `thm:LB` at a point, in a chart, with `ρ = d(0,·)²`** (own definition `dG` of the
distance). The distance hypothesis `hρ` of `CTG.CurvedLB.curved_LB` is discharged by
`dist_expansion_cubic`, measurability of `ρ` by `dG_measurable`, symmetry of `DG` by `fderiv_sym`.
REMAINING HYPOTHESES: `G` of class `C²` on `E n`, symmetric, `G 0` positive definite; the density
hypothesis `hw` and the Taylor hypothesis `hTay` of `curved_LB` on some ball of radius `r₁`.
The truncation radius `r` is chosen (small) in the statement. -/
theorem curved_LB_dist (hn : 0 < n) (G : E n → Bil n) (hG : ContDiff ℝ 2 G)
    (hsym : ∀ x v w, G x v w = G x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G 0 u u)
    (w f : E n → ℝ) (hwm : Measurable w) (hf : Measurable f)
    (ℓm : Fin n → ℝ) {w0 r1 CS M : ℝ} (hw0 : 0 < w0) (hr1 : 0 < r1) (hCS : 0 ≤ CS) (hM : 0 ≤ M)
    (hw : ∀ v, ‖v‖ ≤ r1 → |w v / w0 - (1 + CTG.CurvedLB.p1 (fun j =>
      (∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b)) / 2 + ℓm j) v)|
        ≤ CS * ‖v‖ ^ 2)
    (hTay : ∀ v, ‖v‖ ≤ r1 → |f v - f 0 - CTG.CurvedLB.p1 (fun i => fderiv ℝ f 0 (ev i)) v
      - CTG.CurvedLB.p2 (fun i j => fderiv ℝ (fderiv ℝ f) 0 (ev i) (ev j)) v / 2|
        ≤ M * ‖v‖ ^ 3) :
    ∃ r : ℝ, 0 < r ∧ ∃ C ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      |2 / ξ ^ 2 * (f 0 - (∫ v, CTG.CurvedLB.kw (fun v => dG G v ^ 2) w r ξ v * f v)
          / ∫ v, CTG.CurvedLB.kw (fun v => dG G v ^ 2) w r ξ v)
        + (lapB G f 0 + 2 * ∑ i, ∑ j, (mat (G 0))⁻¹ i j * fderiv ℝ f 0 (ev i) * ℓm j)|
          ≤ C * ξ := by
  obtain ⟨CR, rD, hrD, hCR, hρ⟩ := dist_expansion_cubic G hG hsym hc0 hpos
  have hct0 : 0 ≤ ∑ a, ∑ b, ∑ c, |fderiv ℝ G 0 (ev c) (ev a) (ev b) / 2| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      abs_nonneg _
  set ct := ∑ a, ∑ b, ∑ c, |fderiv ℝ G 0 (ev c) (ev a) (ev b) / 2| with hct
  set r := min (min r1 rD) (min 1 (c0 / (2 * (ct + CR + 1)))) with hrdef
  have hr : 0 < r := lt_min (lt_min hr1 hrD) (lt_min one_pos (by positivity))
  have hrr : r ≤ min r1 rD := min_le_left _ _
  have hr1' : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrc : r ≤ c0 / (2 * (ct + CR + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : ct * r + CR * r ^ 2 ≤ c0 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hrc
    have h1 : CR * r ^ 2 ≤ CR * r := by
      apply mul_le_mul_of_nonneg_left _ hCR; nlinarith
    nlinarith
  refine ⟨r, hr, ?_⟩
  have hd0 : DifferentiableAt ℝ G 0 := (hG.differentiable (by norm_num)) 0
  exact CTG.CurvedLB.curved_LB hn G (hsym 0) (fderiv_sym G hd0 hsym) hc0 hpos
    (fun v => dG G v ^ 2) w f ((dG_measurable G hG.continuous).pow_const 2) hwm hf ℓm hw0 hr hrr
    hCR hCS hM (fun v hv => hρ v (hv.trans (min_le_right _ _)))
    (fun v hv => hw v (hv.trans (min_le_left _ _))) hsmall
    (fun v hv => hTay v (hv.trans (min_le_left _ _)))

end CTG.DistExpansion
