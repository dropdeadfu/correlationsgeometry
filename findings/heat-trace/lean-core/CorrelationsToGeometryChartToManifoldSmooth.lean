/-
Ninety-first Lean file. Namespace `CTG.ChartToManifoldSmooth`. Written and checked by the author-side session;
read by no person. It removes the hypotheses of `CTG.ChartToManifold.dist_expansion_manifold` and
`riemannianEDist_eq_dG_extend` on the coordinate expression of the metric.
(1) `exists_ball_target`: a ball around the image of the base point lies in the target of the extended chart.
(2) `pos_near`, `chartD_injective`, `coordGs_zero_pos`: positivity of `g` AT `x₀` and continuity of the
    coordinate expression give uniform positivity on a small ball.
(3) `dist_expansion_manifold_pt`, `riemannianEDist_eq_dG_pt`: the two statements with hypotheses: `g`
    symmetric, positive definite at `x₀`, centred coordinate expression of class `C²` on SOME ball.
(4) `coordOf_contDiffAt`, `coordGs_contDiffOn`: for a `ContMDiffRiemannianMetric 𝓘(ℝ, E n) 2` on the tangent
    bundle (Mathlib) the coordinate expression in the chart at `x₀` is `C²` on a ball (same argument as
    `CTG.RiemannianLink.diffAtCenters_of_contMDiff`, one order higher).
(5) `dist_expansion_manifold_riem`, `riemannianEDist_eq_dG_riem`: the two statements for such a metric, with no
    hypothesis on coordinate expressions.
Instance hypotheses: `IsManifold 𝓘(ℝ, E n) 1 M` and `IsManifold 𝓘(ℝ, E n) 2 M` (both hold on a `C³` manifold, on
which a `C²` metric is the natural notion; `C³` itself is not used), `RegularSpace M`.
NOT proved: the tangent norms are `quadENorm gR.inner`, not the norm of Mathlib's `RiemannianBundle` type class,
and the distance is `Manifold.riemannianEDist` for these norms, not `edist` of an `IsRiemannianManifold`; the
integral limit on M; the base point is fixed (constants not uniform in `x₀`).
No sorry, no axiom, no native_decide.
-/
import Mathlib
import CorrelationsToGeometryChartToManifold
import CorrelationsToGeometryRiemannianLink
open MeasureTheory Set CTG.LaplaceBeltrami
open scoped Manifold ENNReal Topology

noncomputable section
namespace CTG.ChartToManifoldSmooth
open CTG.ChartToManifold

variable {n : ℕ}

/-- A continuous field of bilinear forms that is positive definite at the centre is uniformly positive on a
small ball. -/
theorem pos_near {G : E n → Bil n} {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hc : ContinuousOn G (Metric.ball 0 R₁)) (hpos0 : ∀ w, w ≠ 0 → 0 < G 0 w w) :
    ∃ c0 > 0, ∃ R₂ > 0, R₂ ≤ R₁ ∧ ∀ v : E n, ‖v‖ < R₂ → ∀ w, c0 * ‖w‖ ^ 2 ≤ G v w w := by
  obtain ⟨μ, hμ, hlow⟩ := CTG.ManifoldDistance.quad_lower (G 0) hpos0
  have h0 : (0 : E n) ∈ Metric.ball (0 : E n) R₁ := Metric.mem_ball_self hR₁
  have hca : ContinuousAt G 0 := hc.continuousAt (Metric.isOpen_ball.mem_nhds h0)
  have hpre : G ⁻¹' Metric.ball (G 0) (μ / 2) ∈ 𝓝 (0 : E n) :=
    hca (Metric.ball_mem_nhds (G 0) (by positivity))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hpre
  have hδ' : ∀ {v : E n}, dist v 0 < δ → dist (G v) (G 0) < μ / 2 := fun {v} hv => hsub hv
  refine ⟨μ / 2, by positivity, min δ R₁, lt_min hδ hR₁, min_le_right _ _, ?_⟩
  intro v hv w
  have hvδ : dist v 0 < δ := by
    rw [dist_zero_right]; exact lt_of_lt_of_le hv (min_le_left _ _)
  have hd : dist (G v) (G 0) < μ / 2 := hδ' hvδ
  have h1 : ‖(G v - G 0) w w‖ ≤ ‖G v - G 0‖ * ‖w‖ * ‖w‖ := (G v - G 0).le_opNorm₂ w w
  have h2 : ‖G v - G 0‖ ≤ μ / 2 := (dist_eq_norm (G v) (G 0)) ▸ hd.le
  have h3 : (G v - G 0) w w = G v w w - G 0 w w := by simp
  have h4 := hlow w
  have hw : 0 ≤ ‖w‖ ^ 2 := by positivity
  have h5 : ‖G v - G 0‖ * ‖w‖ * ‖w‖ ≤ μ / 2 * ‖w‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2 hw
    nlinarith [this]
  rw [h3, Real.norm_eq_abs] at h1
  have h6 := (abs_le.mp h1).1
  nlinarith [h6, h5, h4]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- A ball around the image of the base point lies in the target of the extended chart. -/
theorem exists_ball_target (x₀ : M) :
    ∃ R > 0, Metric.ball (extChartAt 𝓘(ℝ, E n) x₀ x₀) R ⊆ (extChartAt 𝓘(ℝ, E n) x₀).target :=
  Metric.isOpen_iff.mp (isOpen_extChartAt_target x₀) _ (mem_extChartAt_target x₀)

variable [IsManifold 𝓘(ℝ, E n) 1 M]

/-- The derivative of the inverse chart at the image of the base point is injective. -/
theorem chartD_injective (x₀ : M) :
    Function.Injective (chartD (n := n) x₀ (extChartAt 𝓘(ℝ, E n) x₀ x₀)) := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E n)) (x := x₀)
    (mem_extChartAt_target x₀)
  have h' : (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (extChartAt 𝓘(ℝ, E n) x₀).symm
      (extChartAt 𝓘(ℝ, E n) x₀ x₀)).IsInvertible := by
    simpa [mfderivWithin_univ] using h
  obtain ⟨e, he⟩ := h'
  unfold chartD
  rw [← he]
  exact e.injective

/-- Positivity of the coordinate expression at the centre from positivity of `g` at `x₀`. -/
theorem coordGs_zero_pos
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ) (x₀ : M)
    (hp : ∀ v : TangentSpace 𝓘(ℝ, E n) x₀, v ≠ 0 → 0 < g x₀ v v) :
    ∀ w : E n, w ≠ 0 → 0 < coordGs g x₀ 0 w w := by
  intro w hw
  have hne : chartD (n := n) x₀ (extChartAt 𝓘(ℝ, E n) x₀ x₀) w ≠ 0 := by
    intro h0
    exact hw (chartD_injective x₀ (h0.trans (map_zero _).symm))
  have hx : (extChartAt 𝓘(ℝ, E n) x₀).symm (extChartAt 𝓘(ℝ, E n) x₀ x₀) = x₀ :=
    (extChartAt 𝓘(ℝ, E n) x₀).left_inv (mem_extChartAt_source x₀)
  unfold coordGs
  rw [add_zero, coordG_apply]
  have key : ∀ (y : M) (hy : y = x₀) (a : TangentSpace 𝓘(ℝ, E n) y),
      (a : E n) ≠ 0 → 0 < g y a a := by
    intro y hy a ha; subst hy; exact hp a ha
  exact key _ hx _ hne

/-- **Expansion of the squared distance on the manifold, hypotheses at a point.** `M` regular `C¹` manifold on
`E n`, tangent norms `quadENorm g`, `g` symmetric and positive definite AT `x₀`, the centred coordinate
expression of class `C²` on SOME ball. The radius of the chart ball and the lower bound are chosen inside. -/
theorem dist_expansion_manifold_pt [RegularSpace M]
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (hgs : ∀ x v w, g x v w = g x w v) (x₀ : M)
    (hp : ∀ v : TangentSpace 𝓘(ℝ, E n) x₀, v ≠ 0 → 0 < g x₀ v v)
    {R₁ : ℝ} (hR₁ : 0 < R₁) (hC2 : ContDiffOn ℝ 2 (coordGs g x₀) (Metric.ball 0 R₁)) :
    ∃ C r0 : ℝ, 0 < r0 ∧ 0 ≤ C ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      |(letI := CTG.ManifoldDistance.quadENorm g;
          Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y).toReal ^ 2
        - coordGs g x₀ 0 (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
        - fderiv ℝ (coordGs g x₀) 0 (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀) / 2|
        ≤ C * ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ^ 4 := by
  obtain ⟨Rt, hRt, htgt⟩ := exists_ball_target (n := n) x₀
  obtain ⟨c0, hc0, R₂, hR₂, hR₂₁, hpos⟩ :=
    pos_near hR₁ hC2.continuousOn (coordGs_zero_pos g x₀ hp)
  have hR : 0 < min Rt R₂ := lt_min hRt hR₂
  exact dist_expansion_manifold g hgs x₀ hR
    ((Metric.ball_subset_ball (min_le_left _ _)).trans htgt)
    (hC2.mono (Metric.ball_subset_ball ((min_le_right _ _).trans hR₂₁))) hc0
    (fun v hv w => hpos v (lt_of_lt_of_le hv (min_le_right _ _)) w)

/-- **Mathlib's distance near `x₀` equals a chart distance, hypotheses at a point.** -/
theorem riemannianEDist_eq_dG_pt [RegularSpace M]
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (hgs : ∀ x v w, g x v w = g x w v) (x₀ : M)
    (hp : ∀ v : TangentSpace 𝓘(ℝ, E n) x₀, v ≠ 0 → 0 < g x₀ v v)
    {R₁ : ℝ} (hR₁ : 0 < R₁) (hC2 : ContDiffOn ℝ 2 (coordGs g x₀) (Metric.ball 0 R₁)) :
    ∃ (R : ℝ) (hR : 0 < R) (r0 : ℝ), 0 < r0 ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      (letI := CTG.ManifoldDistance.quadENorm g; Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y)
        = ENNReal.ofReal (CTG.DistExpansion.dG (extend (coordGs g x₀) R hR)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)) := by
  obtain ⟨Rt, hRt, htgt⟩ := exists_ball_target (n := n) x₀
  obtain ⟨c0, hc0, R₂, hR₂, hR₂₁, hpos⟩ :=
    pos_near hR₁ hC2.continuousOn (coordGs_zero_pos g x₀ hp)
  have hR : 0 < min Rt R₂ := lt_min hRt hR₂
  obtain ⟨r0, hr0, h⟩ := riemannianEDist_eq_dG_extend g hgs x₀ hR
    ((Metric.ball_subset_ball (min_le_left _ _)).trans htgt)
    (hC2.mono (Metric.ball_subset_ball ((min_le_right _ _).trans hR₂₁))) hc0
    (fun v hv w => hpos v (lt_of_lt_of_le hv (min_le_right _ _)) w)
  exact ⟨_, hR, r0, hr0, h⟩


/-! ### The coordinate expression of a `C²` Riemannian metric in Mathlib's sense -/

section Smooth
open Bundle CTG.RiemannianLink
variable [IsManifold 𝓘(ℝ, E n) 2 M]

/-- The coordinate expression of this file is the one of `CTG.RiemannianLink`, in the chart at `x₀`. -/
theorem coordG_eq_coordOf
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ) (x₀ : M) (u : E n) :
    coordG g x₀ u = coordOf g (chartAt (E n) x₀) u := by
  rfl

/-- A `C²` Riemannian metric on the tangent bundle in Mathlib's sense has a coordinate expression of class `C²`
at the chart centre. -/
theorem coordOf_contDiffAt (gR : ContMDiffRiemannianMetric 𝓘(ℝ, E n) 2 (E n)
      (fun x : M => TangentSpace 𝓘(ℝ, E n) x)) (x₀ : M) :
    ContDiffAt ℝ 2 (coordOf gR.inner (chartAt (E n) x₀)) (chartAt (E n) x₀ x₀) := by
  set c := chartAt (E n) x₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) 2 M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ c.source := mem_chart_source (E n) x₀
  have hct : c x₀ ∈ c.target := c.map_source hx₀
  have h0 := (contMDiffAt_section x₀).1 (gR.contMDiff x₀)
  have h1 := ContMDiffAt.comp (c x₀) (by rw [c.left_inv hx₀]; exact h0)
    (contMDiffAt_symm_of_mem_maximalAtlas hc hct)
  have h2 := contMDiffAt_iff_contDiffAt.1 h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hct] with y hy
  ext v w
  have hz : c.symm y ∈ c.source := c.map_target hy
  refine Eq.trans ?_ (triv_apply gR.inner x₀ _ hz v w).symm
  rw [tcc_eq, c.right_inv hy]
  simp only [coordOf, ContinuousLinearMap.bilinearComp_apply, mfderiv_symm_eq hc hy]
  try rfl

/-- The centred coordinate expression is of class `C²` on a ball. -/
theorem coordGs_contDiffOn (gR : ContMDiffRiemannianMetric 𝓘(ℝ, E n) 2 (E n)
      (fun x : M => TangentSpace 𝓘(ℝ, E n) x)) (x₀ : M) :
    ∃ R₁ > 0, ContDiffOn ℝ 2 (coordGs gR.inner x₀) (Metric.ball 0 R₁) := by
  have h := (coordOf_contDiffAt gR x₀).eventually (by simp)
  obtain ⟨R₁, hR₁, hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨R₁, hR₁, fun v hv => ?_⟩
  have hv' : chartAt (E n) x₀ x₀ + v ∈ Metric.ball (chartAt (E n) x₀ x₀) R₁ := by
    have : ‖v‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    simpa [Metric.mem_ball, dist_eq_norm] using this
  have h1 : ContDiffAt ℝ 2 (coordOf gR.inner (chartAt (E n) x₀)) (chartAt (E n) x₀ x₀ + v) := hb _ hv'
  have h2 : ContDiffAt ℝ 2
      (fun v : E n => coordOf gR.inner (chartAt (E n) x₀) (chartAt (E n) x₀ x₀ + v)) v :=
    h1.comp v (contDiffAt_const.add contDiffAt_id)
  have h3 : coordGs gR.inner x₀
      = fun v : E n => coordOf gR.inner (chartAt (E n) x₀) (chartAt (E n) x₀ x₀ + v) := by
    funext v
    unfold coordGs
    rw [coordG_eq_coordOf]
    simp
  rw [h3]
  exact h2.contDiffWithinAt

/-- **Expansion of the squared Riemannian distance for a `C²` metric in Mathlib's sense.** No hypothesis on
coordinate expressions: `M` a regular manifold modelled on `E n`, `gR` a `ContMDiffRiemannianMetric` of class
`C²` on the tangent bundle, tangent norms `quadENorm gR.inner`. -/
theorem dist_expansion_manifold_riem [RegularSpace M]
    (gR : ContMDiffRiemannianMetric 𝓘(ℝ, E n) 2 (E n) (fun x : M => TangentSpace 𝓘(ℝ, E n) x)) (x₀ : M) :
    ∃ C r0 : ℝ, 0 < r0 ∧ 0 ≤ C ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      |(letI := CTG.ManifoldDistance.quadENorm gR.inner;
          Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y).toReal ^ 2
        - coordGs gR.inner x₀ 0 (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
        - fderiv ℝ (coordGs gR.inner x₀) 0 (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀) / 2|
        ≤ C * ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ^ 4 := by
  obtain ⟨R₁, hR₁, hC2⟩ := coordGs_contDiffOn gR x₀
  exact dist_expansion_manifold_pt gR.inner (fun x v w => gR.symm x v w) x₀
    (fun v hv => gR.pos x₀ v hv) hR₁ hC2

/-- **Mathlib's distance near `x₀` equals a chart distance, for a `C²` metric in Mathlib's sense.** -/
theorem riemannianEDist_eq_dG_riem [RegularSpace M]
    (gR : ContMDiffRiemannianMetric 𝓘(ℝ, E n) 2 (E n) (fun x : M => TangentSpace 𝓘(ℝ, E n) x)) (x₀ : M) :
    ∃ (R : ℝ) (hR : 0 < R) (r0 : ℝ), 0 < r0 ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      (letI := CTG.ManifoldDistance.quadENorm gR.inner; Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y)
        = ENNReal.ofReal (CTG.DistExpansion.dG (extend (coordGs gR.inner x₀) R hR)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)) := by
  obtain ⟨R₁, hR₁, hC2⟩ := coordGs_contDiffOn gR x₀
  exact riemannianEDist_eq_dG_pt gR.inner (fun x v w => gR.symm x v w) x₀
    (fun v hv => gR.pos x₀ v hv) hR₁ hC2

end Smooth

end CTG.ChartToManifoldSmooth
