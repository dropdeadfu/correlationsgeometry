/-
Ninety-third Lean file. Namespace `CTG.ManifoldLB`. Written and checked by the author-side session; read by no
person. The pointwise limit of Theorem LB as a statement about a manifold (population level, Gaussian profile,
error `O(ξ)`), obtained from the chart statement `CTG.ChartToManifold.curved_LB_ball` by a change of variables.
(1) `chart_integral`: if the image under `Φ` of `ν` restricted to `S` has density `w ≥ 0` on a closed ball,
    then `∫_S H∘Φ dν = ∫ 1_{‖v‖≤r} w H dv`.
(2) `cPhi` (centred chart map at `x₀`), `cS x₀ r` (chart ball as a subset of `M`), `dM g x₀ y` (Mathlib's
    Riemannian distance for the norms `√(g_x(v,v))`, as a real number); `cS_measurable`.
(3) `LB_manifold_pt`: for `g` symmetric, positive definite at `x₀`, coordinate expression `C²` on some ball:
    there is `r₁ > 0` such that for every `0 < r ≤ r₁` there are `C`, `ξ₀ > 0` with, for `0 < ξ ≤ ξ₀`,
    `|(2/ξ²)(F x₀ − ∫_{cS r} e^{−d(x₀,y)²/2ξ²} F dμ / ∫_{cS r} e^{−d(x₀,y)²/2ξ²} dμ)
       + Δ_G f(0) + 2 g^{ij} ∂_i f ∂_j m / m| ≤ C ξ`.
(4) `LB_manifold_riem`: the same for a `ContMDiffRiemannianMetric … 2` of Mathlib, no hypothesis on coordinate
    expressions. `LB_riemannianManifold`: the same with `d = edist` for an `IsRiemannianManifold` whose bundle
    metric is of class `C²` (`dM_eq_edist`).
HYPOTHESES that are not derived: `hμ`: in the centred chart at `x₀` the image of the sampling measure restricted
to the chart ball of radius `r ≤ r_c` is `m·√det G` times Lebesgue measure on the closed ball (this is what
"density `m` relative to the Riemannian volume" means here; a Riemannian volume measure is not available in
Mathlib, so the hypothesis is stated in the chart and its independence of the chart is not shown); `hF`: `F`
agrees on the chart ball with `f ∘ Φ` for an `f` of class `C³` on all of `ℝⁿ`; `m` of class `C²` on all of `ℝⁿ`
with `m 0 > 0`; Borel σ-algebra on `M`; `0 < n`.
NOT proved: the term `Δ_G f(0)` is the coordinate operator `lapB` of the coordinate expression at the chart
centre, not identified in this file with `lapRiem` of `CTG.RiemannianLink`; the kernel is cut off to a chart
ball, not to a geodesic ball, and not integrated over all of `M`; error `O(ξ²)`; other profiles; normalisation
by `q`; uniformity in `x₀`; any sample version on a general manifold.
No sorry, no axiom, no native_decide.
-/
import Mathlib
import CorrelationsToGeometryRiemannianDistance
open MeasureTheory Set CTG.LaplaceBeltrami Bundle
open scoped Manifold ENNReal Topology

noncomputable section
namespace CTG.ManifoldLB
open CTG.ChartToManifold CTG.ChartToManifoldSmooth CTG.RiemannianDistance

variable {n : ℕ}

/-- Change of variables for a measure whose image under `Φ` (restricted to `S`) has density `w` on a closed
ball. -/
theorem chart_integral {α : Type*} [MeasurableSpace α] (ν : Measure α) (Φ : α → E n) (S : Set α)
    (hΦ : AEMeasurable Φ (ν.restrict S)) (r : ℝ) (w H : E n → ℝ) (hw : Measurable w)
    (hw0 : ∀ v : E n, ‖v‖ ≤ r → 0 ≤ w v) (hH : Measurable H)
    (hν : Measure.map Φ (ν.restrict S)
      = (volume.restrict (Metric.closedBall (0 : E n) r)).withDensity
          (fun v => ENNReal.ofReal (w v))) :
    ∫ y in S, H (Φ y) ∂ν = ∫ v : E n, (if ‖v‖ ≤ r then w v * H v else 0) := by
  rw [← integral_map hΦ hH.aestronglyMeasurable, hν,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_closedBall]
  congr 1
  funext v
  by_cases hv : ‖v‖ ≤ r
  · have hmem : v ∈ Metric.closedBall (0 : E n) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv
    simp [Set.indicator_of_mem hmem, hv, ENNReal.toReal_ofReal (hw0 v hv)]
  · have hmem : v ∉ Metric.closedBall (0 : E n) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv
    simp [Set.indicator_of_notMem hmem, hv]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- Centred chart map at `x₀`. -/
def cPhi (x₀ : M) (y : M) : E n := extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀

/-- The chart ball of radius `r` around `x₀`, as a subset of `M`. -/
def cS (x₀ : M) (r : ℝ) : Set M :=
  {y | y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source ∧ ‖cPhi (n := n) x₀ y‖ ≤ r}

/-- Riemannian distance for the tangent norms `√(g_x(v,v))`, as a real number. -/
def dM (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ) (x₀ y : M) : ℝ :=
  (letI := CTG.ManifoldDistance.quadENorm g; Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y).toReal

theorem cPhi_continuousOn (x₀ : M) :
    ContinuousOn (cPhi (n := n) x₀) (extChartAt 𝓘(ℝ, E n) x₀).source :=
  (continuousOn_extChartAt x₀).sub continuousOn_const

theorem cS_measurable [MeasurableSpace M] [OpensMeasurableSpace M] (x₀ : M) (r : ℝ) :
    MeasurableSet (cS (n := n) x₀ r) := by
  have ho : IsOpen (extChartAt 𝓘(ℝ, E n) x₀).source := isOpen_extChartAt_source x₀
  have h2 : IsOpen ((extChartAt 𝓘(ℝ, E n) x₀).source ∩ cPhi (n := n) x₀ ⁻¹' {v : E n | r < ‖v‖}) :=
    (cPhi_continuousOn x₀).isOpen_inter_preimage ho (isOpen_lt continuous_const continuous_norm)
  have h3 : cS (n := n) x₀ r = (extChartAt 𝓘(ℝ, E n) x₀).source \
      ((extChartAt 𝓘(ℝ, E n) x₀).source ∩ cPhi (n := n) x₀ ⁻¹' {v : E n | r < ‖v‖}) := by
    ext y
    simp only [cS, mem_setOf_eq, mem_diff, mem_inter_iff, mem_preimage, not_and, not_lt]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 h1⟩
  rw [h3]; exact ho.measurableSet.diff h2.measurableSet

variable [IsManifold 𝓘(ℝ, E n) 1 M]

/-- **Pointwise limit on the manifold (population level, Gaussian profile), hypotheses at a point.**
`M` a regular `C¹` manifold on `E n` with Borel σ-algebra, tangent norms `√(g_x(v,v))`, `g` symmetric, positive
definite at `x₀`, coordinate expression `C²` on some ball. The sampling measure `μ` has, in the centred chart at
`x₀`, the density `m·√det G` on small balls (`hμ`), `F = f ∘ Φ` near `x₀` with `f ∈ C³(ℝⁿ)`, `m ∈ C²`, `m 0 > 0`.
The kernel is `exp(−d_M(x₀,y)²/(2ξ²))` with the Riemannian distance of the manifold, cut off to the chart ball
of radius `r`. -/
theorem LB_manifold_pt [RegularSpace M] [MeasurableSpace M] [BorelSpace M] (hn : 0 < n)
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (hgs : ∀ x v w, g x v w = g x w v) (x₀ : M)
    (hp : ∀ v : TangentSpace 𝓘(ℝ, E n) x₀, v ≠ 0 → 0 < g x₀ v v)
    {R₁ : ℝ} (hR₁ : 0 < R₁) (hC2 : ContDiffOn ℝ 2 (coordGs g x₀) (Metric.ball 0 R₁))
    (μ : Measure M) (m f : E n → ℝ) (hm : ContDiff ℝ 2 m) (hm0 : 0 < m 0) (hf : ContDiff ℝ 3 f)
    (F : M → ℝ) {rc : ℝ} (hrc : 0 < rc)
    (hF : ∀ y ∈ cS (n := n) x₀ rc, F y = f (cPhi (n := n) x₀ y))
    (hμ : ∀ r, 0 < r → r ≤ rc → Measure.map (cPhi (n := n) x₀) (μ.restrict (cS (n := n) x₀ r))
        = (volume.restrict (Metric.closedBall (0 : E n) r)).withDensity
            (fun v => ENNReal.ofReal (m v * Real.sqrt (Matrix.det (mat (coordGs g x₀ v)))))) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ → ∃ C ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      |2 / ξ ^ 2 * (F x₀ - (∫ y in cS (n := n) x₀ r,
              Real.exp (-(dM g x₀ y) ^ 2 / (2 * ξ ^ 2)) * F y ∂μ)
          / ∫ y in cS (n := n) x₀ r, Real.exp (-(dM g x₀ y) ^ 2 / (2 * ξ ^ 2)) ∂μ)
        + (lapB (coordGs g x₀) f 0 + 2 * ∑ i, ∑ j, (mat (coordGs g x₀ 0))⁻¹ i j * fderiv ℝ f 0 (ev i)
            * (fderiv ℝ m 0 (ev j) / m 0))| ≤ C * ξ := by
  obtain ⟨Rt, hRt, htgt⟩ := exists_ball_target (n := n) x₀
  obtain ⟨c0, hc0, R₂, hR₂, hR₂₁, hpos⟩ :=
    pos_near hR₁ hC2.continuousOn (coordGs_zero_pos g x₀ hp)
  have hR : 0 < min Rt R₂ := lt_min hRt hR₂
  have htgt' := (Metric.ball_subset_ball (min_le_left Rt R₂)).trans htgt
  have hC2' : ContDiffOn ℝ 2 (coordGs g x₀) (Metric.ball 0 (min Rt R₂)) :=
    hC2.mono (Metric.ball_subset_ball ((min_le_right _ _).trans hR₂₁))
  have hpos' : ∀ v : E n, ‖v‖ < min Rt R₂ → ∀ w, c0 * ‖w‖ ^ 2 ≤ coordGs g x₀ v w w :=
    fun v hv w => hpos v (lt_of_lt_of_le hv (min_le_right _ _)) w
  obtain ⟨r0, hr0, hdist⟩ := riemannianEDist_eq_dG_extend g hgs x₀ hR htgt' hC2' hc0 hpos'
  obtain ⟨r₁, hr₁, hLB⟩ := curved_LB_ball hn (coordGs g x₀) hR hC2'
    (fun x _ v w => coordGs_symm g hgs x₀ x v w) hc0 hpos' m f hm hm0 hf
  obtain ⟨rm, hrm, hmpos⟩ : ∃ rm > 0, ∀ v : E n, ‖v‖ ≤ rm → 0 < m v := by
    have hcm : ContinuousAt m 0 := hm.continuous.continuousAt
    have hev := hcm.eventually (lt_mem_nhds hm0)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp hev
    exact ⟨ε / 2, by positivity, fun v hv => hb v (by rw [Metric.mem_ball, dist_zero_right]; linarith)⟩
  refine ⟨min (min r0 r₁) (min (min rm rc) (min Rt R₂ / 4)), by positivity, fun r hr hrle => ?_⟩
  have hr_r0 : r ≤ r0 := hrle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_r1 : r ≤ r₁ := hrle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_rm : r ≤ rm := hrle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hr_rc : r ≤ rc := hrle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hr_R4 : r ≤ min Rt R₂ / 4 := hrle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, ξ₀, hξ₀, hb⟩ := hLB r hr hr_r1
  refine ⟨C, ξ₀, hξ₀, fun ξ hξ hξle => ?_⟩
  have key := hb ξ hξ hξle
  have hGtc : Continuous (extend (coordGs g x₀) (min Rt R₂) hR) :=
    (extend_contDiff _ _ hR hC2').continuous
  have hdet : Continuous fun v : E n =>
      Matrix.det (mat (extend (coordGs g x₀) (min Rt R₂) hR v)) := by
    apply Continuous.matrix_det
    refine continuous_matrix fun i j => ?_
    exact (hGtc.clm_apply continuous_const).clm_apply continuous_const
  have hwt : Measurable fun v : E n =>
      m v * Real.sqrt (Matrix.det (mat (extend (coordGs g x₀) (min Rt R₂) hR v))) :=
    (hm.continuous.mul (Real.continuous_sqrt.comp hdet)).measurable
  have hwt0 : ∀ v : E n, ‖v‖ ≤ r →
      0 ≤ m v * Real.sqrt (Matrix.det (mat (extend (coordGs g x₀) (min Rt R₂) hR v))) :=
    fun v hv => mul_nonneg (hmpos v (hv.trans hr_rm)).le (Real.sqrt_nonneg _)
  have hagree : ∀ v : E n, ‖v‖ ≤ r →
      extend (coordGs g x₀) (min Rt R₂) hR v = coordGs g x₀ v :=
    fun v hv => extend_eq _ _ hR (hv.trans hr_R4)
  have hν : Measure.map (cPhi (n := n) x₀) (μ.restrict (cS (n := n) x₀ r))
      = (volume.restrict (Metric.closedBall (0 : E n) r)).withDensity
          (fun v => ENNReal.ofReal
            (m v * Real.sqrt (Matrix.det (mat (extend (coordGs g x₀) (min Rt R₂) hR v))))) := by
    rw [hμ r hr hr_rc]
    apply withDensity_congr_ae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_closedBall]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv' : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    rw [hagree v hv']
  have hΦ : AEMeasurable (cPhi (n := n) x₀) (μ.restrict (cS (n := n) x₀ r)) :=
    ((cPhi_continuousOn x₀).aemeasurable (isOpen_extChartAt_source x₀).measurableSet).mono_measure
      (Measure.restrict_mono (fun y hy => hy.1) le_rfl)
  have hρm : Measurable fun v : E n =>
      CTG.DistExpansion.dG (extend (coordGs g x₀) (min Rt R₂) hR) v ^ 2 :=
    (CTG.DistExpansion.dG_measurable _ hGtc).pow_const 2
  have hdM : ∀ y ∈ cS (n := n) x₀ r,
      dM g x₀ y = CTG.DistExpansion.dG (extend (coordGs g x₀) (min Rt R₂) hR) (cPhi (n := n) x₀ y) := by
    intro y hy
    have h1 := hdist y hy.1 (hy.2.trans hr_r0)
    unfold dM
    rw [h1, ENNReal.toReal_ofReal (CTG.DistExpansion.dG_nonneg _ _)]
    rfl
  have hnum : ∫ y in cS (n := n) x₀ r, Real.exp (-(dM g x₀ y) ^ 2 / (2 * ξ ^ 2)) * F y ∂μ
      = ∫ v, CTG.CurvedLB.kw
          (fun v => CTG.DistExpansion.dG (extend (coordGs g x₀) (min Rt R₂) hR) v ^ 2)
          (fun v => m v * Real.sqrt (Matrix.det (mat (coordGs g x₀ v)))) r ξ v * f v := by
    have h1 : ∫ y in cS (n := n) x₀ r, Real.exp (-(dM g x₀ y) ^ 2 / (2 * ξ ^ 2)) * F y ∂μ
        = ∫ y in cS (n := n) x₀ r, (fun v : E n => Real.exp
            (-(CTG.DistExpansion.dG (extend (coordGs g x₀) (min Rt R₂) hR) v ^ 2) / (2 * ξ ^ 2)) * f v)
            (cPhi (n := n) x₀ y) ∂μ := by
      refine setIntegral_congr_fun (cS_measurable x₀ r) (fun y hy => ?_)
      show Real.exp (-(dM g x₀ y) ^ 2 / (2 * ξ ^ 2)) * F y = _
      rw [hdM y hy, hF y ⟨hy.1, hy.2.trans hr_rc⟩]
    rw [h1, chart_integral μ (cPhi (n := n) x₀) (cS (n := n) x₀ r) hΦ r _ _ hwt hwt0
      (((hρm.neg.div_const _).exp).mul hf.continuous.measurable) hν]
    congr 1
    funext v
    unfold CTG.CurvedLB.kw
    by_cases hv : ‖v‖ ≤ r
    · simp only [hv, if_true, hagree v hv]; ring
    · simp [hv]
  have hden : ∫ y in cS (n := n) x₀ r, Real.exp (-(dM g x₀ y) ^ 2 / (2 * ξ ^ 2)) ∂μ
      = ∫ v, CTG.CurvedLB.kw
          (fun v => CTG.DistExpansion.dG (extend (coordGs g x₀) (min Rt R₂) hR) v ^ 2)
          (fun v => m v * Real.sqrt (Matrix.det (mat (coordGs g x₀ v)))) r ξ v := by
    have h1 : ∫ y in cS (n := n) x₀ r, Real.exp (-(dM g x₀ y) ^ 2 / (2 * ξ ^ 2)) ∂μ
        = ∫ y in cS (n := n) x₀ r, (fun v : E n => Real.exp
            (-(CTG.DistExpansion.dG (extend (coordGs g x₀) (min Rt R₂) hR) v ^ 2) / (2 * ξ ^ 2)))
            (cPhi (n := n) x₀ y) ∂μ := by
      refine setIntegral_congr_fun (cS_measurable x₀ r) (fun y hy => ?_)
      show Real.exp (-(dM g x₀ y) ^ 2 / (2 * ξ ^ 2)) = _
      rw [hdM y hy]
    rw [h1, chart_integral μ (cPhi (n := n) x₀) (cS (n := n) x₀ r) hΦ r _ _ hwt hwt0
      ((hρm.neg.div_const _).exp) hν]
    congr 1
    funext v
    unfold CTG.CurvedLB.kw
    by_cases hv : ‖v‖ ≤ r
    · simp only [hv, if_true, hagree v hv]; ring
    · simp [hv]
  have hFx : F x₀ = f 0 := by
    have h := hF x₀ ⟨mem_extChartAt_source x₀, by simp [cPhi, hrc.le]⟩
    simpa [cPhi] using h
  rw [hnum, hden, hFx]
  exact key


/-- **Pointwise limit on the manifold for a `C²` Riemannian metric in Mathlib's sense** (no hypothesis on
coordinate expressions). -/
theorem LB_manifold_riem [IsManifold 𝓘(ℝ, E n) 2 M] [RegularSpace M] [MeasurableSpace M] [BorelSpace M]
    (hn : 0 < n)
    (gR : ContMDiffRiemannianMetric 𝓘(ℝ, E n) 2 (E n) (fun x : M => TangentSpace 𝓘(ℝ, E n) x)) (x₀ : M)
    (μ : Measure M) (m f : E n → ℝ) (hm : ContDiff ℝ 2 m) (hm0 : 0 < m 0) (hf : ContDiff ℝ 3 f)
    (F : M → ℝ) {rc : ℝ} (hrc : 0 < rc)
    (hF : ∀ y ∈ cS (n := n) x₀ rc, F y = f (cPhi (n := n) x₀ y))
    (hμ : ∀ r, 0 < r → r ≤ rc → Measure.map (cPhi (n := n) x₀) (μ.restrict (cS (n := n) x₀ r))
        = (volume.restrict (Metric.closedBall (0 : E n) r)).withDensity
            (fun v => ENNReal.ofReal (m v * Real.sqrt (Matrix.det (mat (coordGs gR.inner x₀ v)))))) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ → ∃ C ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      |2 / ξ ^ 2 * (F x₀ - (∫ y in cS (n := n) x₀ r,
              Real.exp (-(dM gR.inner x₀ y) ^ 2 / (2 * ξ ^ 2)) * F y ∂μ)
          / ∫ y in cS (n := n) x₀ r, Real.exp (-(dM gR.inner x₀ y) ^ 2 / (2 * ξ ^ 2)) ∂μ)
        + (lapB (coordGs gR.inner x₀) f 0 + 2 * ∑ i, ∑ j, (mat (coordGs gR.inner x₀ 0))⁻¹ i j * fderiv ℝ f 0 (ev i)
            * (fderiv ℝ m 0 (ev j) / m 0))| ≤ C * ξ := by
  obtain ⟨R₁, hR₁, hC2⟩ := coordGs_contDiffOn gR x₀
  exact LB_manifold_pt hn gR.inner (fun x v w => gR.symm x v w) x₀ (fun v hv => gR.pos x₀ v hv)
    hR₁ hC2 μ m f hm hm0 hf F hrc hF hμ

end CTG.ManifoldLB

namespace CTG.ManifoldLB
open CTG.ChartToManifold CTG.ChartToManifoldSmooth CTG.RiemannianDistance

section RM
variable {n : ℕ} {M : Type*} [PseudoEMetricSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) 1 M] [IsManifold 𝓘(ℝ, E n) 2 M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 2 (E n) (fun x : M => TangentSpace 𝓘(ℝ, E n) x)]
  [IsRiemannianManifold 𝓘(ℝ, E n) M]

/-- The distance of a Riemannian manifold in Mathlib's sense is `dM` of its bundle metric. -/
theorem dM_eq_edist (x₀ y : M) : dM (ofBundle2 (n := n) M).inner x₀ y = (edist x₀ y).toReal := by
  unfold dM
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E n)) x₀ y, riemannianEDist_eq_quad x₀ y]
  rfl

/-- **Theorem LB pointwise on a Riemannian manifold in Mathlib's sense** (population level, Gaussian profile,
error `O(ξ)`): `M` with `IsRiemannianManifold`, metric of class `C²`, Borel σ-algebra. The kernel is
`exp(−d(x₀,y)²/(2ξ²))` with the distance `d = edist` of `M`, cut off to the chart ball `cS x₀ r`; `G` is the
coordinate expression of the inner products of the tangent spaces in the chart at `x₀`. The sampling measure has
in that chart the density `m·√det G` on small balls (`hμ`: this is the meaning of "density `m` relative to the
Riemannian volume" here; a Riemannian volume measure is not available in Mathlib), and `F = f ∘ Φ` near `x₀`. -/
theorem LB_riemannianManifold [MeasurableSpace M] [BorelSpace M] (hn : 0 < n) (x₀ : M)
    (μ : Measure M) (m f : E n → ℝ) (hm : ContDiff ℝ 2 m) (hm0 : 0 < m 0) (hf : ContDiff ℝ 3 f)
    (F : M → ℝ) {rc : ℝ} (hrc : 0 < rc)
    (hF : ∀ y ∈ cS (n := n) x₀ rc, F y = f (cPhi (n := n) x₀ y))
    (hμ : ∀ r, 0 < r → r ≤ rc → Measure.map (cPhi (n := n) x₀) (μ.restrict (cS (n := n) x₀ r))
        = (volume.restrict (Metric.closedBall (0 : E n) r)).withDensity
            (fun v => ENNReal.ofReal (m v * Real.sqrt (Matrix.det (mat (coordGs (ofBundle2 (n := n) M).inner x₀ v)))))) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ → ∃ C ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      |2 / ξ ^ 2 * (F x₀ - (∫ y in cS (n := n) x₀ r,
              Real.exp (-((edist x₀ y).toReal) ^ 2 / (2 * ξ ^ 2)) * F y ∂μ)
          / ∫ y in cS (n := n) x₀ r, Real.exp (-((edist x₀ y).toReal) ^ 2 / (2 * ξ ^ 2)) ∂μ)
        + (lapB (coordGs (ofBundle2 (n := n) M).inner x₀) f 0 + 2 * ∑ i, ∑ j, (mat (coordGs (ofBundle2 (n := n) M).inner x₀ 0))⁻¹ i j * fderiv ℝ f 0 (ev i)
            * (fderiv ℝ m 0 (ev j) / m 0))| ≤ C * ξ := by
  have h := LB_manifold_riem hn (ofBundle2 (n := n) M) x₀ μ m f hm hm0 hf F hrc hF hμ
  simp only [dM_eq_edist] at h
  exact h

end RM

end CTG.ManifoldLB
