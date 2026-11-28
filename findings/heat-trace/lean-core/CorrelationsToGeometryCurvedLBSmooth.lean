import Mathlib
import CorrelationsToGeometryDistExpansion
import CorrelationsToGeometryLaplaceBeltramiDiv

/-!
Eighty-eighth Lean file. Discharges the hypotheses `hw` (density) and `hTay` (test function) of
`CTG.DistExpansion.curved_LB_dist` from smoothness. Namespace `CTG.CurvedSmooth`. Written by a subagent session
(A201), checked by the author-side session; read by no person.
Imports `CorrelationsToGeometryLaplaceBeltramiDiv` for Jacobi's formula `hasFDerivAt_det`.
* `taylor2_at`, `taylor3`, `hTay_of_C3`: Taylor bounds (C² at a point, vector-valued; C³ scalar, third order).
* `det_pos_of_pos`, `contDiff_detP`, `contDiff_det_field`, `sqrt_det_hasFDerivAt` (Jacobi for √det G).
* `hw_of_smooth`: expansion of the density w = m·√det G (density m relative to the Riemannian volume).
* `curved_LB_smooth`: pointwise in a chart, population level, Gaussian profile, kernel cut off at a small radius:
  |L_ξ f(0) + Δ_G f(0) + 2 g^{ij} ∂_i f ∂_j log m| ≤ C ξ. HYPOTHESES only: G of class C² on ALL of E n,
  symmetric, G 0 positive definite; m of class C², m 0 > 0; f of class C³.
NOT proved: the distance is the one DEFINED in `CTG.DistExpansion` (`dG`); its equality with Mathlib's Riemannian
distance is not shown; a metric defined only in a chart (cut-off and extension); error O(ξ), not O(ξ²); constants
only existential; other profiles; normalisation by q; any statement about a manifold as a whole or about samples.
No sorry, no axiom, no native_decide.
-/

open MeasureTheory Set CTG.LaplaceBeltrami Matrix

noncomputable section
namespace CTG.CurvedSmooth

variable {n : ℕ}

/-- Second-order Taylor bound at `0` for a function with values in a normed space, `C²` at `0`. -/
theorem taylor2_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E n → F)
    (hg : ContDiffAt ℝ 2 g 0) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ ∀ x : E n, ‖x‖ ≤ R →
      ‖g x - g 0 - fderiv ℝ g 0 x‖ ≤ K * ‖x‖ ^ 2 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := hg.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht, hL⟩ := h1.exists_lipschitzOnWith
  have hd : ∀ᶠ y in nhds (0 : E n), DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht hd)
  refine ⟨K, ε / 2, K.2, half_pos hε, fun x hx => ?_⟩
  have hsub : Metric.closedBall (0 : E n) ‖x‖ ⊆ t ∩ {y | DifferentiableAt ℝ g y} := fun y hy =>
    hεt (by rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith)
  have h0 : (0 : E n) ∈ t := (hsub (Metric.mem_closedBall_self (norm_nonneg x))).1
  have hx' : x ∈ Metric.closedBall (0 : E n) ‖x‖ := by simp
  have key := (convex_closedBall (0 : E n) ‖x‖).norm_image_sub_le_of_norm_fderiv_le'
    (f := g) (φ := fderiv ℝ g 0) (C := (K : ℝ) * ‖x‖) (fun y hy => (hsub hy).2) (fun y hy => by
      have := hL.dist_le_mul y (hsub hy).1 0 h0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at this
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      calc _ ≤ (K : ℝ) * ‖y‖ := this
        _ ≤ (K : ℝ) * ‖x‖ := by gcongr)
    (Metric.mem_closedBall_self (norm_nonneg x)) hx'
  rw [pow_two]
  simpa [mul_assoc] using key

/-- **Third-order Taylor bound** for a `C³` function at `0`. -/
theorem taylor3 (f : E n → ℝ) (hf : ContDiff ℝ 3 f) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ ∀ v : E n, ‖v‖ ≤ R →
      |f v - f 0 - fderiv ℝ f 0 v - fderiv ℝ (fderiv ℝ f) 0 v v / 2| ≤ M * ‖v‖ ^ 3 := by
  have hf1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
  obtain ⟨K, R, hK, hR, hT⟩ := taylor2_at (fderiv ℝ f) hf1.contDiffAt
  have hsym : IsSymmSndFDerivAt ℝ f 0 :=
    hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  set D := fderiv ℝ f 0 with hD
  set B := fderiv ℝ (fderiv ℝ f) 0 with hB
  have hdf : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y =>
    ((hf.differentiable (by norm_num)) y).hasFDerivAt
  let g : E n → ℝ := fun x => f x - f 0 - D x - B x x / 2
  let g' : E n → (E n →L[ℝ] ℝ) := fun y =>
    fderiv ℝ f y - D - (1 / 2 : ℝ) • ((B y).comp (ContinuousLinearMap.id ℝ (E n)) + B.flip y)
  have hg : ∀ y, HasFDerivAt g (g' y) y := by
    intro y
    have hq : HasFDerivAt (fun x => B x x)
        ((B y).comp (ContinuousLinearMap.id ℝ (E n)) + B.flip y) y := by
      have := (B.hasFDerivAt (x := y)).clm_apply (hasFDerivAt_id y)
      simpa using this
    have := (((hdf y).sub_const (f 0)).sub D.hasFDerivAt).sub (hq.const_mul (1 / 2 : ℝ))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_fderiv ?_
    · simp only [g, Pi.sub_apply]; ring
    · first | (simp only [g']; done) | (simp only [g']; ext h; simp)
  refine ⟨K, R, hK, hR, fun v hv => ?_⟩
  have hbound : ∀ y ∈ Metric.closedBall (0 : E n) ‖v‖, ‖g' y‖ ≤ K * ‖v‖ ^ 2 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hTy := hT y (hy.trans hv)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have e : g' y h = (fderiv ℝ f y - fderiv ℝ f 0 - fderiv ℝ (fderiv ℝ f) 0 y) h := by
      simp only [g', ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul]
      rw [hsym h y]; ring
    rw [e]
    calc ‖(fderiv ℝ f y - fderiv ℝ f 0 - fderiv ℝ (fderiv ℝ f) 0 y) h‖
        ≤ ‖fderiv ℝ f y - fderiv ℝ f 0 - fderiv ℝ (fderiv ℝ f) 0 y‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖y‖ ^ 2 * ‖h‖ := by gcongr
      _ ≤ K * ‖v‖ ^ 2 * ‖h‖ := by gcongr
  have key := (convex_closedBall (0 : E n) ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hg y).hasFDerivWithinAt) hbound (Metric.mem_closedBall_self (norm_nonneg v))
    (by simp : v ∈ Metric.closedBall (0 : E n) ‖v‖)
  have g0 : g 0 = 0 := by simp [g]
  rw [g0, sub_zero, sub_zero] at key
  rw [← Real.norm_eq_abs]
  calc ‖g v‖ ≤ K * ‖v‖ ^ 2 * ‖v‖ := key
    _ = K * ‖v‖ ^ 3 := by ring

/-- `hTay` in the form of `curved_LB_dist`. -/
theorem hTay_of_C3 (f : E n → ℝ) (hf : ContDiff ℝ 3 f) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ ∀ v : E n, ‖v‖ ≤ R →
      |f v - f 0 - CTG.CurvedLB.p1 (fun i => fderiv ℝ f 0 (ev i)) v
        - CTG.CurvedLB.p2 (fun i j => fderiv ℝ (fderiv ℝ f) 0 (ev i) (ev j)) v / 2|
        ≤ M * ‖v‖ ^ 3 := by
  obtain ⟨M, R, hM, hR, h⟩ := taylor3 f hf
  refine ⟨M, R, hM, hR, fun v hv => ?_⟩
  have e1 : CTG.CurvedLB.p1 (fun i => fderiv ℝ f 0 (ev i)) v = fderiv ℝ f 0 v := by
    unfold CTG.CurvedLB.p1; rw [lin_expand (fderiv ℝ f 0) v]
  have e2 : CTG.CurvedLB.p2 (fun i j => fderiv ℝ (fderiv ℝ f) 0 (ev i) (ev j)) v
      = fderiv ℝ (fderiv ℝ f) 0 v v := by
    unfold CTG.CurvedLB.p2; rw [CTG.DistExpansion.bil_sum (fderiv ℝ (fderiv ℝ f) 0) v v]
  rw [e1, e2]; exact h v hv


/-- A positive definite symmetric form has positive Gram determinant. -/
theorem det_pos_of_pos (B : Bil n) (hs : ∀ v w, B v w = B w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hB : ∀ w, c0 * ‖w‖ ^ 2 ≤ B w w) : 0 < (mat B).det := by
  apply Matrix.PosDef.det_pos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, mat, Matrix.of_apply, star_trivial]
    exact hs _ _
  · simp only [star_trivial]
    rw [← bil_expand]
    have h1 := hB x
    have h2 : 0 < ‖x‖ := norm_pos_iff.2 hx
    nlinarith [sq_pos_of_pos h2]

/-- The determinant on arrays is smooth. -/
theorem contDiff_detP (k : WithTop ℕ∞) :
    ContDiff ℝ k (CTG.LaplaceBeltrami.Divergence.detP : CTG.LaplaceBeltrami.Divergence.P n → ℝ) := by
  have e : (CTG.LaplaceBeltrami.Divergence.detP : CTG.LaplaceBeltrami.Divergence.P n → ℝ)
      = fun M => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i :=
    funext fun M => CTG.LaplaceBeltrami.Divergence.detP_eq M
  rw [e]
  fun_prop

/-- The Gram determinant of a `C^k` metric field is `C^k`. -/
theorem contDiff_det_field {k : WithTop ℕ∞} (G : E n → Bil n) (hG : ContDiff ℝ k G) :
    ContDiff ℝ k (fun y => (mat (G y)).det) := by
  have e : (fun y => (mat (G y)).det)
      = fun y => CTG.LaplaceBeltrami.Divergence.detP (CTG.LaplaceBeltrami.Divergence.Lam (G y)) :=
    rfl
  rw [e]
  have hL : ContDiff ℝ k (fun y => CTG.LaplaceBeltrami.Divergence.Lam (G y)) := by
    first
    | exact (ContDiff.comp (𝕜 := ℝ) (E := E n) (F := Bil n) (G := CTG.LaplaceBeltrami.Divergence.P n)
        (ContinuousLinearMap.contDiff CTG.LaplaceBeltrami.Divergence.Lam) hG)
    | exact (CTG.LaplaceBeltrami.Divergence.Lam :
        Bil n →L[ℝ] CTG.LaplaceBeltrami.Divergence.P n).contDiff.comp hG
    | fun_prop
  exact (contDiff_detP k).comp hL

/-- **Jacobi formula for `√det g`**: the derivative at `0` of `y ↦ √det G(y)` has components
`√det G(0) · ½ Σ_ab (G(0)⁻¹)_ab ∂_j G_ab(0)` (Matrix inverse). -/
theorem sqrt_det_hasFDerivAt (G : E n → Bil n) (hG : DifferentiableAt ℝ G 0)
    (hsym : ∀ x v w, G x v w = G x w v) (hdpos : 0 < (mat (G 0)).det) :
    ∃ L : E n →L[ℝ] ℝ, HasFDerivAt (fun y => Real.sqrt (mat (G y)).det) L 0 ∧
      ∀ j, L (ev j) = Real.sqrt (mat (G 0)).det *
        ((∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b)) / 2) := by
  obtain ⟨hd, hval⟩ := CTG.LaplaceBeltrami.Divergence.hasFDerivAt_det hG.hasFDerivAt hdpos.ne'
  refine ⟨_, hd.sqrt hdpos.ne', fun j => ?_⟩
  rw [ContinuousLinearMap.smul_apply, hval (ev j), smul_eq_mul]
  have e : ((mat (G 0))⁻¹ * mat (fderiv ℝ G 0 (ev j))).trace
      = ∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, mat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [CTG.DistExpansion.fderiv_sym G hG hsym]
  rw [e]
  have hs : 0 < Real.sqrt (mat (G 0)).det := Real.sqrt_pos.2 hdpos
  have hss : Real.sqrt (mat (G 0)).det * Real.sqrt (mat (G 0)).det = (mat (G 0)).det :=
    Real.mul_self_sqrt hdpos.le
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
  linear_combination (-(∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b))) * hss


/-- **Density expansion (`hw`) from smoothness.** For `w = m · √det G` with `m` of class `C²`, `m 0 > 0`,
`G` of class `C²`, symmetric, `G 0` positive definite: `w 0 > 0`, and near `0`
`|w v / w 0 − (1 + Σ_j v_j (½ Σ_ab (G(0)⁻¹)_ab ∂_j G_ab(0) + ∂_j m(0)/m(0)))| ≤ C_S ‖v‖²`. -/
theorem hw_of_smooth (G : E n → Bil n) (hG : ContDiff ℝ 2 G)
    (hsym : ∀ x v w, G x v w = G x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G 0 u u)
    (m : E n → ℝ) (hm : ContDiff ℝ 2 m) (hm0 : 0 < m 0) :
    0 < m 0 * Real.sqrt (mat (G 0)).det ∧
    ∃ CS R : ℝ, 0 ≤ CS ∧ 0 < R ∧ ∀ v : E n, ‖v‖ ≤ R →
      |m v * Real.sqrt (mat (G v)).det / (m 0 * Real.sqrt (mat (G 0)).det)
        - (1 + CTG.CurvedLB.p1 (fun j =>
          (∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b)) / 2
            + fderiv ℝ m 0 (ev j) / m 0) v)| ≤ CS * ‖v‖ ^ 2 := by
  have hdpos := det_pos_of_pos (G 0) (hsym 0) hc0 hpos
  have hs0 : 0 < Real.sqrt (mat (G 0)).det := Real.sqrt_pos.2 hdpos
  have hw0 : 0 < m 0 * Real.sqrt (mat (G 0)).det := mul_pos hm0 hs0
  refine ⟨hw0, ?_⟩
  let w : E n → ℝ := fun v => m v * Real.sqrt (mat (G v)).det
  have hwC : ContDiffAt ℝ 2 w 0 :=
    hm.contDiffAt.mul ((contDiff_det_field G hG).contDiffAt.sqrt hdpos.ne')
  obtain ⟨L, hL, hLj⟩ := sqrt_det_hasFDerivAt G ((hG.differentiable (by norm_num)) 0) hsym hdpos
  have hDm := ((hm.differentiable (by norm_num)) 0).hasFDerivAt
  have hW : HasFDerivAt w (m 0 • L + Real.sqrt (mat (G 0)).det • fderiv ℝ m 0) 0 := hDm.mul hL
  obtain ⟨K, R, hK, hR, hT⟩ := taylor2_at w hwC
  refine ⟨K / (m 0 * Real.sqrt (mat (G 0)).det), R, by positivity, hR, fun v hv => ?_⟩
  let ℓ : Fin n → ℝ := fun j =>
    (∑ a, ∑ b, (mat (G 0))⁻¹ a b * fderiv ℝ G 0 (ev j) (ev a) (ev b)) / 2
      + fderiv ℝ m 0 (ev j) / m 0
  have hlin : (m 0 • L + Real.sqrt (mat (G 0)).det • fderiv ℝ m 0) v
      = m 0 * Real.sqrt (mat (G 0)).det * CTG.CurvedLB.p1 ℓ v := by
    rw [lin_expand _ v]; unfold CTG.CurvedLB.p1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hLj j, ℓ]
    field_simp
  have hTv := hT v hv
  rw [hW.fderiv, Real.norm_eq_abs, hlin] at hTv
  show |w v / (m 0 * Real.sqrt (mat (G 0)).det) - (1 + CTG.CurvedLB.p1 ℓ v)|
    ≤ K / (m 0 * Real.sqrt (mat (G 0)).det) * ‖v‖ ^ 2
  have e : w v / (m 0 * Real.sqrt (mat (G 0)).det) - (1 + CTG.CurvedLB.p1 ℓ v)
      = (w v - w 0 - m 0 * Real.sqrt (mat (G 0)).det * CTG.CurvedLB.p1 ℓ v)
        / (m 0 * Real.sqrt (mat (G 0)).det) := by
    have h0 : w 0 = m 0 * Real.sqrt (mat (G 0)).det := rfl
    rw [h0]; field_simp; ring
  rw [e, abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
  have e2 : K / (m 0 * Real.sqrt (mat (G 0)).det) * ‖v‖ ^ 2 * (m 0 * Real.sqrt (mat (G 0)).det)
      = K * ‖v‖ ^ 2 := by field_simp
  rw [e2]; exact hTv

/-- **Curved `thm:LB` at a point, in a chart, from smoothness alone** (own distance `dG`).
HYPOTHESES: `0 < n`; `G` of class `C²` on all of `E n`, `G x` symmetric for every `x`,
`c₀‖u‖² ≤ G 0 (u,u)`; `f` of class `C³`; the sampling density is `w = m · √det G` with `m` of class
`C²`, `m 0 > 0` (density `m` relative to the Riemannian volume in the chart). Then for a truncation
radius `r > 0` and small `ξ`:
`|L_ξ f(0) + Δ_g f(0) + 2 Σ_ij (G(0)⁻¹)_ij ∂_i f(0) ∂_j m(0)/m(0)| ≤ C ξ`, with `ρ = dG(0,·)²`. -/
theorem curved_LB_smooth (hn : 0 < n) (G : E n → Bil n) (hG : ContDiff ℝ 2 G)
    (hsym : ∀ x v w, G x v w = G x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G 0 u u)
    (m f : E n → ℝ) (hm : ContDiff ℝ 2 m) (hm0 : 0 < m 0) (hf : ContDiff ℝ 3 f) :
    ∃ r : ℝ, 0 < r ∧ ∃ C ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      |2 / ξ ^ 2 * (f 0 - (∫ v, CTG.CurvedLB.kw (fun v => CTG.DistExpansion.dG G v ^ 2)
            (fun v => m v * Real.sqrt (mat (G v)).det) r ξ v * f v)
          / ∫ v, CTG.CurvedLB.kw (fun v => CTG.DistExpansion.dG G v ^ 2)
            (fun v => m v * Real.sqrt (mat (G v)).det) r ξ v)
        + (lapB G f 0 + 2 * ∑ i, ∑ j, (mat (G 0))⁻¹ i j * fderiv ℝ f 0 (ev i)
            * (fderiv ℝ m 0 (ev j) / m 0))| ≤ C * ξ := by
  obtain ⟨hw0, CS, R1, hCS, hR1, hw⟩ := hw_of_smooth G hG hsym hc0 hpos m hm hm0
  obtain ⟨M, R2, hM, hR2, hTay⟩ := hTay_of_C3 f hf
  have hwm : Measurable (fun v => m v * Real.sqrt (mat (G v)).det) :=
    (hm.continuous.mul (contDiff_det_field G hG).continuous.sqrt).measurable
  exact CTG.DistExpansion.curved_LB_dist hn G hG hsym hc0 hpos _ f hwm hf.continuous.measurable
    (fun j => fderiv ℝ m 0 (ev j) / m 0) hw0 (lt_min hR1 hR2) hCS hM
    (fun v hv => hw v (hv.trans (min_le_left _ _)))
    (fun v hv => hTay v (hv.trans (min_le_right _ _)))

end CTG.CurvedSmooth
