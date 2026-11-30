/-
Ninety-second Lean file. Namespace `CTG.RiemannianDistance`. Written and checked by the author-side session;
read by no person. Link of the distance expansion to Mathlib's type classes of Riemannian geometry.
(1) `enorm_eq_quad`, `riemannianEDist_eq_quad`: for a `RiemannianBundle` structure on the tangent bundle, the
    fibre norm is `√(g_x(v,v))` and Mathlib's `Manifold.riemannianEDist` equals the one computed with the norm
    family `quadENorm` of the bundle metric (the family used in the ninetieth and ninety-first files).
(2) `ofBundle2`: with `IsContMDiffRiemannianBundle … 2` the bundle metric is a `ContMDiffRiemannianMetric` of
    class `C²` (as `CTG.RiemannianBundleLink.ofBundle`, one order higher; not imported from there).
(3) `dist_expansion_bundle`, `riemannianEDist_eq_dG_bundle`: expansion of the squared `riemannianEDist` and
    its equality with a chart distance near a point, for the fibre norms of the type class.
(4) `dist_expansion_riemannianManifold`, `edist_eq_dG_riemannianManifold`: the same for `edist` of an
    `IsRiemannianManifold`. `G` is the coordinate expression of the inner products of the fibres in the chart
    at `x₀`, centred at the image of `x₀`; `v` the difference of the chart images:
    `|edist(x₀,y)² − G(0)(v,v) − ½ DG(0)(v)(v,v)| ≤ C‖v‖⁴` for `y` in the chart source with `‖v‖ ≤ r₀`.
Instance hypotheses: model `Fin n → ℝ` without boundary, `IsManifold … 1 M` and `IsManifold … 2 M` side by side,
`RiemannianBundle`, `IsContMDiffRiemannianBundle … 2`, and in (3) `RegularSpace M`, in (4) `IsRiemannianManifold`.
NOT proved: the integral limit on M (Theorem LB as a statement about the manifold); uniformity of `C`, `r₀` in
the base point; explicit constants.
No sorry, no axiom, no native_decide.
-/
import Mathlib
import CorrelationsToGeometryChartToManifoldSmooth
open MeasureTheory Set CTG.LaplaceBeltrami Bundle
open scoped Manifold ENNReal Topology

noncomputable section
namespace CTG.RiemannianDistance
open CTG.ChartToManifold CTG.ChartToManifoldSmooth

section TC
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [hR : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E n) x)]

/-- The fibre norm of a Riemannian tangent bundle is the square root of the form of the bundle metric. -/
theorem enorm_eq_quad (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
    ‖v‖ₑ = @enorm _ (CTG.ManifoldDistance.quadENorm (fun x => hR.g.inner x) x) v := by
  show ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (hR.g.inner x v v))
  have h : hR.g.inner x v v = ‖v‖ ^ 2 := (real_inner_self_eq_norm_sq v)
  rw [h, Real.sqrt_sq (norm_nonneg v), ofReal_norm_eq_enorm]

/-- Mathlib's Riemannian distance of a Riemannian tangent bundle is the one computed with the norms
`√(g_x(v,v))` of the bundle metric. -/
theorem riemannianEDist_eq_quad (x y : M) :
    Manifold.riemannianEDist 𝓘(ℝ, E n) x y
      = (letI := CTG.ManifoldDistance.quadENorm (fun x : M => hR.g.inner x);
          Manifold.riemannianEDist 𝓘(ℝ, E n) x y) := by
  apply le_antisymm
  · have := CTG.ManifoldDistance.riemannianEDist_le_mul (I := 𝓘(ℝ, E n)) (M := M)
      (CTG.ManifoldDistance.quadENorm (fun x : M => hR.g.inner x)) (fun x => inferInstance) 1
      one_ne_zero ENNReal.one_ne_top (fun x v => by rw [one_mul]; exact (enorm_eq_quad x v).le) x y
    simpa using this
  · have := CTG.ManifoldDistance.riemannianEDist_le_mul (I := 𝓘(ℝ, E n)) (M := M)
      (fun x => inferInstance) (CTG.ManifoldDistance.quadENorm (fun x : M => hR.g.inner x)) 1
      one_ne_zero ENNReal.one_ne_top (fun x v => by rw [one_mul]; exact (enorm_eq_quad x v).ge) x y
    simpa using this

end TC


section TC2
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) 1 M] [IsManifold 𝓘(ℝ, E n) 2 M]
  [hR : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E n) x)]
  [hC : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 2 (E n) (fun x : M => TangentSpace 𝓘(ℝ, E n) x)]

variable (M) in
/-- The `C²` Riemannian metric of a `C²` Riemannian tangent bundle (type-class form) as a
`ContMDiffRiemannianMetric`; its form is the inner product of the fibres. -/
def ofBundle2 : ContMDiffRiemannianMetric 𝓘(ℝ, E n) 2 (E n) (fun x : M => TangentSpace 𝓘(ℝ, E n) x) where
  inner := hR.g.inner
  symm := hR.g.symm
  pos := hR.g.pos
  isVonNBounded := hR.g.isVonNBounded
  contMDiff := by
    obtain ⟨g, hg, hgi⟩ := hC.exists_contMDiff
    have hgeq : g = hR.g.inner := by
      funext x; ext v w; exact (hgi x v w).symm
    rw [← hgeq]; exact hg

theorem ofBundle2_inner (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
    (ofBundle2 (n := n) M).inner x v w = inner ℝ v w := rfl

/-- **Expansion of the squared Riemannian distance of a `C²` Riemannian tangent bundle** (Mathlib's type
classes `RiemannianBundle`, `IsContMDiffRiemannianBundle … 2`), with Mathlib's `riemannianEDist` for the fibre
norms. `G = coordGs (ofBundle2 (n := n) M).inner x₀` is the coordinate expression of the inner products of the fibres in
the chart at `x₀`, centred at the image of `x₀`. -/
theorem dist_expansion_bundle [RegularSpace M] (x₀ : M) :
    ∃ C r0 : ℝ, 0 < r0 ∧ 0 ≤ C ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      |(Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y).toReal ^ 2
        - coordGs (ofBundle2 (n := n) M).inner x₀ 0 (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
        - fderiv ℝ (coordGs (ofBundle2 (n := n) M).inner x₀) 0
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀) / 2|
        ≤ C * ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ^ 4 := by
  obtain ⟨C, r0, hr0, hC0, h⟩ := dist_expansion_manifold_riem (ofBundle2 (n := n) M) x₀
  refine ⟨C, r0, hr0, hC0, fun y hy hyr => ?_⟩
  have key := h y hy hyr
  rw [riemannianEDist_eq_quad x₀ y]
  exact key

/-- Mathlib's Riemannian distance of a `C²` Riemannian tangent bundle near `x₀` is a chart distance. -/
theorem riemannianEDist_eq_dG_bundle [RegularSpace M] (x₀ : M) :
    ∃ (R : ℝ) (hR' : 0 < R) (r0 : ℝ), 0 < r0 ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y
        = ENNReal.ofReal (CTG.DistExpansion.dG (extend (coordGs (ofBundle2 (n := n) M).inner x₀) R hR')
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)) := by
  obtain ⟨R, hR', r0, hr0, h⟩ := riemannianEDist_eq_dG_riem (ofBundle2 (n := n) M) x₀
  refine ⟨R, hR', r0, hr0, fun y hy hyr => ?_⟩
  rw [riemannianEDist_eq_quad x₀ y]
  exact h y hy hyr

end TC2

section RM
variable {n : ℕ} {M : Type*} [PseudoEMetricSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) 1 M] [IsManifold 𝓘(ℝ, E n) 2 M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 2 (E n) (fun x : M => TangentSpace 𝓘(ℝ, E n) x)]
  [IsRiemannianManifold 𝓘(ℝ, E n) M]

/-- **Expansion of the squared distance of a Riemannian manifold in Mathlib's sense** (`IsRiemannianManifold`,
metric of class `C²`): for `y` in the chart source near `x₀`, with `v = φ y − φ x₀` and `G` the coordinate
expression of the inner products of the fibres, `|edist(x₀,y)² − G(0)(v,v) − ½ DG(0)(v)(v,v)| ≤ C‖v‖⁴`. -/
theorem dist_expansion_riemannianManifold (x₀ : M) :
    ∃ C r0 : ℝ, 0 < r0 ∧ 0 ≤ C ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      |(edist x₀ y).toReal ^ 2
        - coordGs (ofBundle2 (n := n) M).inner x₀ 0 (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
        - fderiv ℝ (coordGs (ofBundle2 (n := n) M).inner x₀) 0
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀) / 2|
        ≤ C * ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ^ 4 := by
  obtain ⟨C, r0, hr0, hC0, h⟩ := dist_expansion_bundle (n := n) (M := M) x₀
  refine ⟨C, r0, hr0, hC0, fun y hy hyr => ?_⟩
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E n)) x₀ y]
  exact h y hy hyr

/-- The distance of a Riemannian manifold in Mathlib's sense near `x₀` is a chart distance. -/
theorem edist_eq_dG_riemannianManifold (x₀ : M) :
    ∃ (R : ℝ) (hR' : 0 < R) (r0 : ℝ), 0 < r0 ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      edist x₀ y
        = ENNReal.ofReal (CTG.DistExpansion.dG (extend (coordGs (ofBundle2 (n := n) M).inner x₀) R hR')
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)) := by
  obtain ⟨R, hR', r0, hr0, h⟩ := riemannianEDist_eq_dG_bundle (n := n) (M := M) x₀
  refine ⟨R, hR', r0, hr0, fun y hy hyr => ?_⟩
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E n)) x₀ y]
  exact h y hy hyr

end RM

end CTG.RiemannianDistance
