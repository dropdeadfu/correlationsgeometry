/-
Ninetieth Lean file. Namespace `CTG.ChartToManifold`. From the chart to the manifold, in stages. Written by a
subagent session (A203), checked by the author-side session; read by no person.
(a) `exists_extension` / `extend`: G̃ = G ∘ ψ with ψ x = χ(x)•x (χ a `ContDiffBump`, = 1 on
    closedBall 0 (R/4), support ball 0 (R/2)); C² on all of E n, symmetric, ≥ c₀‖·‖², = G on closedBall R/4.
    (No scalar multiplication of bilinear forms: `IsBoundedSMul ℝ (Bil n)` is not found by instance search.)
(b) `dist_expansion_ext`, `dist_expansion_ball`, `curved_LB_ext` (every truncation radius r ≤ r₁),
    `curved_LB_ball`, `kw_ext_indep` (independence of the extension for small r).
(c) Framework: M a C¹ manifold modelled on E n (𝓘(ℝ, E n), no boundary), RegularSpace; tangent norms
    `quadENorm g` for an ARBITRARY family g of bilinear forms. `coordGs g x₀` = centred coordinate
    expression in `extChartAt` at x₀. `riemannianEDist_le_dG`, `dG_le_riemannianEDist`,
    `riemannianEDist_eq_dG_chart`, `riemannianEDist_eq_dG_extend`.
(d) `dist_expansion_manifold`.
HYPOTHESES that are NOT derived: the centred coordinate expression of g is of class C² and uniformly positive
on a ball, and that ball lies in the chart target (not derived from smoothness of g and of M).
NOT proved: a version with Mathlib's `RiemannianBundle` / `IsRiemannianManifold` (the distance `edist` of M);
the integral limit on M (measure on M, change of charts in the integral, identification of `lapB` of this
coordinate expression with `lapRiem`); m and f in (b) are still global on E n.
No sorry, no axiom, no native_decide.
-/
import Mathlib
import CorrelationsToGeometryDistLink
open MeasureTheory Set CTG.LaplaceBeltrami
open scoped Manifold ENNReal Topology

noncomputable section
namespace CTG.ChartToManifold

variable {n : ℕ}

/-! ### (a) Extension of a metric given on a ball -/

/-- The cut-off: a smooth bump on `E n`, `= 1` on `closedBall 0 (R/4)`, support `ball 0 (R/2)`. -/
def bump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : E n) :=
  ⟨R / 4, R / 2, by positivity, by linarith⟩

/-- The cut-off as a function. -/
def chi (R : ℝ) (hR : 0 < R) : E n → ℝ := ⇑(bump (n := n) R hR)

theorem chi_contDiff (R : ℝ) (hR : 0 < R) : ContDiff ℝ 2 (chi (n := n) R hR) :=
  (bump (n := n) R hR).contDiff

theorem chi_nonneg (R : ℝ) (hR : 0 < R) (x : E n) : 0 ≤ chi R hR x := (bump R hR).nonneg

theorem chi_le_one (R : ℝ) (hR : 0 < R) (x : E n) : chi R hR x ≤ 1 := (bump R hR).le_one

/-- The retraction `ψ x = χ(x) • x`: identity on `closedBall 0 (R/4)`, values in `ball 0 (R/2)`. -/
def retr (R : ℝ) (hR : 0 < R) (x : E n) : E n := chi R hR x • x

/-- The extension `G̃ = G ∘ ψ` (no scalar multiplication on bilinear forms is needed). -/
def extend (G : E n → Bil n) (R : ℝ) (hR : 0 < R) : E n → Bil n := fun x => G (retr R hR x)

theorem bump_zero_of (R : ℝ) (hR : 0 < R) {x : E n} (hx : R / 2 ≤ ‖x‖) :
    chi R hR x = 0 :=
  (bump (n := n) R hR).zero_of_le_dist (by simpa [bump, dist_zero_right] using hx)

theorem bump_one_of (R : ℝ) (hR : 0 < R) {x : E n} (hx : ‖x‖ ≤ R / 4) :
    chi R hR x = 1 :=
  (bump (n := n) R hR).one_of_mem_closedBall
    (by simpa [bump, Metric.mem_closedBall, dist_zero_right] using hx)

theorem retr_norm_lt (R : ℝ) (hR : 0 < R) (x : E n) : ‖retr R hR x‖ < R := by
  unfold retr
  rw [norm_smul, Real.norm_of_nonneg (chi_nonneg R hR x)]
  by_cases hx : ‖x‖ < R / 2
  · calc chi R hR x * ‖x‖ ≤ 1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right (chi_le_one R hR x) (norm_nonneg x)
      _ < R := by linarith
  · rw [bump_zero_of R hR (not_lt.1 hx), zero_mul]; exact hR

theorem retr_mem (R : ℝ) (hR : 0 < R) (x : E n) : retr R hR x ∈ Metric.ball (0 : E n) R := by
  simpa [dist_zero_right] using retr_norm_lt R hR x

theorem retr_eq (R : ℝ) (hR : 0 < R) {x : E n} (hx : ‖x‖ ≤ R / 4) : retr R hR x = x := by
  simp [retr, bump_one_of R hR hx]

theorem extend_contDiff (G : E n → Bil n) (R : ℝ) (hR : 0 < R)
    (hG : ContDiffOn ℝ 2 G (Metric.ball 0 R)) : ContDiff ℝ 2 (extend G R hR) :=
  hG.comp_contDiff ((chi_contDiff R hR).smul contDiff_id) (retr_mem R hR)

theorem extend_symm (G : E n → Bil n) (R : ℝ) (hR : 0 < R)
    (hsym : ∀ x : E n, ‖x‖ < R → ∀ v w, G x v w = G x w v) :
    ∀ x v w, extend G R hR x v w = extend G R hR x w v := fun x v w =>
  hsym _ (retr_norm_lt R hR x) v w

theorem extend_pos (G : E n → Bil n) (R : ℝ) (hR : 0 < R) {c0 : ℝ}
    (hpos : ∀ x : E n, ‖x‖ < R → ∀ w, c0 * ‖w‖ ^ 2 ≤ G x w w) :
    ∀ x w, c0 * ‖w‖ ^ 2 ≤ extend G R hR x w w := fun x w =>
  hpos _ (retr_norm_lt R hR x) w

theorem extend_eq (G : E n → Bil n) (R : ℝ) (hR : 0 < R) {x : E n} (hx : ‖x‖ ≤ R / 4) :
    extend G R hR x = G x := by
  simp only [extend, retr_eq R hR hx]

/-- **(a) Extension.** A field `G` on `E n` that is `C²` on the open ball `B(0,R)`, symmetric
there and bounded below by `c₀‖w‖²` there has an extension `G̃` (namely `extend G R hR`) of class
`C²` on all of `E n`, symmetric everywhere, with `c₀‖w‖² ≤ G̃ x w w` everywhere, and `G̃ = G` on
the closed ball of radius `R/4`. -/
theorem exists_extension (G : E n → Bil n) {R : ℝ} (hR : 0 < R)
    (hG : ContDiffOn ℝ 2 G (Metric.ball 0 R))
    (hsym : ∀ x : E n, ‖x‖ < R → ∀ v w, G x v w = G x w v) {c0 : ℝ}
    (hpos : ∀ x : E n, ‖x‖ < R → ∀ w, c0 * ‖w‖ ^ 2 ≤ G x w w) :
    ∃ Gt : E n → Bil n, ContDiff ℝ 2 Gt ∧ (∀ x v w, Gt x v w = Gt x w v) ∧
      (∀ x w, c0 * ‖w‖ ^ 2 ≤ Gt x w w) ∧ ∀ x, ‖x‖ ≤ R / 4 → Gt x = G x :=
  ⟨extend G R hR, extend_contDiff G R hR hG, extend_symm G R hR hsym, extend_pos G R hR hpos,
    fun _ hx => extend_eq G R hR hx⟩


/-! ### (b) Consequences in the chart for a metric given on a ball -/

theorem kw_congr (ρ1 ρ2 w1 w2 : E n → ℝ) (r ξ : ℝ)
    (h : ∀ v : E n, ‖v‖ ≤ r → ρ1 v = ρ2 v ∧ w1 v = w2 v) :
    CTG.CurvedLB.kw ρ1 w1 r ξ = CTG.CurvedLB.kw ρ2 w2 r ξ := by
  funext v
  unfold CTG.CurvedLB.kw
  split_ifs with hv
  · rw [(h v hv).1, (h v hv).2]
  · rfl

/-- `dist_expansion` for ANY `C²` symmetric extension `Gt` of a field `G` given near `0`
(agreement on `B(0,ρ)`); the coefficients are those of `G`. -/
theorem dist_expansion_ext (G Gt : E n → Bil n) (hGt : ContDiff ℝ 2 Gt)
    (hsymt : ∀ x v w, Gt x v w = Gt x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos0 : ∀ w, c0 * ‖w‖ ^ 2 ≤ G 0 w w) {ρ : ℝ} (hρ : 0 < ρ)
    (hagree : ∀ x : E n, ‖x‖ < ρ → Gt x = G x) :
    ∃ CR r0 : ℝ, 0 < r0 ∧ 0 ≤ CR ∧ ∀ v : E n, ‖v‖ ≤ r0 →
      |CTG.DistExpansion.dG Gt v ^ 2 - G 0 v v - fderiv ℝ G 0 v v v / 2| ≤ CR * ‖v‖ ^ 4 := by
  have hGt0 : Gt 0 = G 0 := hagree 0 (by simpa using hρ)
  have hev : Gt =ᶠ[𝓝 0] G := by
    filter_upwards [Metric.ball_mem_nhds (0 : E n) hρ] with x hx
    exact hagree x (by simpa [dist_zero_right] using hx)
  have hD : fderiv ℝ Gt 0 = fderiv ℝ G 0 := hev.fderiv_eq
  have hpos : ∀ w, c0 * ‖w‖ ^ 2 ≤ Gt 0 w w := by rw [hGt0]; exact hpos0
  obtain ⟨CR, r0, h1, h2, h3⟩ := CTG.DistExpansion.dist_expansion Gt hGt hsymt hc0 hpos
  refine ⟨CR, r0, h1, h2, fun v hv => ?_⟩
  have := h3 v hv
  rwa [hGt0, hD] at this

/-- **(b1)** `dist_expansion` for a metric given only on `B(0,R)`, with the canonical extension. -/
theorem dist_expansion_ball (G : E n → Bil n) {R : ℝ} (hR : 0 < R)
    (hG : ContDiffOn ℝ 2 G (Metric.ball 0 R))
    (hsym : ∀ x : E n, ‖x‖ < R → ∀ v w, G x v w = G x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ x : E n, ‖x‖ < R → ∀ w, c0 * ‖w‖ ^ 2 ≤ G x w w) :
    ∃ CR r0 : ℝ, 0 < r0 ∧ 0 ≤ CR ∧ ∀ v : E n, ‖v‖ ≤ r0 →
      |CTG.DistExpansion.dG (extend G R hR) v ^ 2 - G 0 v v - fderiv ℝ G 0 v v v / 2|
        ≤ CR * ‖v‖ ^ 4 :=
  dist_expansion_ext G (extend G R hR) (extend_contDiff G R hR hG) (extend_symm G R hR hsym) hc0
    (hpos 0 (by simpa using hR)) (by positivity : 0 < R / 4)
    (fun x hx => extend_eq G R hR hx.le)

theorem small_arith {ct CR c0 r : ℝ} (hct : 0 ≤ ct) (hCR : 0 ≤ CR) (hc0 : 0 < c0) (hr : 0 < r)
    (hr1 : r ≤ 1) (hrc : r ≤ c0 / (2 * (ct + CR + 1))) : ct * r + CR * r ^ 2 ≤ c0 / 2 := by
  rw [le_div_iff₀ (by positivity)] at hrc
  have h1 : CR * r ^ 2 ≤ CR * r := by
    apply mul_le_mul_of_nonneg_left _ hCR; nlinarith
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **(b2)** The Laplace–Beltrami limit for ANY `C²` symmetric extension `Gt` of a field `G` given
near `0`, for EVERY truncation radius `r ≤ r₁`. Only `G` on the ball enters the density, the
operator and the drift; `Gt` enters only through the distance `dG Gt`. -/
theorem curved_LB_ext (hn : 0 < n) (G Gt : E n → Bil n) (hGt : ContDiff ℝ 2 Gt)
    (hsymt : ∀ x v w, Gt x v w = Gt x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos0 : ∀ u, c0 * ‖u‖ ^ 2 ≤ G 0 u u) {ρ : ℝ} (hρ : 0 < ρ)
    (hagree : ∀ x : E n, ‖x‖ < ρ → Gt x = G x)
    (m f : E n → ℝ) (hm : ContDiff ℝ 2 m) (hm0 : 0 < m 0) (hf : ContDiff ℝ 3 f) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ → ∃ C ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      |2 / ξ ^ 2 * (f 0 - (∫ v, CTG.CurvedLB.kw (fun v => CTG.DistExpansion.dG Gt v ^ 2)
            (fun v => m v * Real.sqrt (Matrix.det (mat (G v)))) r ξ v * f v)
          / ∫ v, CTG.CurvedLB.kw (fun v => CTG.DistExpansion.dG Gt v ^ 2)
            (fun v => m v * Real.sqrt (Matrix.det (mat (G v)))) r ξ v)
        + (lapB G f 0 + 2 * ∑ i, ∑ j, (mat (G 0))⁻¹ i j * fderiv ℝ f 0 (ev i)
            * (fderiv ℝ m 0 (ev j) / m 0))| ≤ C * ξ := by
  have hGt0 : Gt 0 = G 0 := hagree 0 (by simpa using hρ)
  have hev : Gt =ᶠ[𝓝 0] G := by
    filter_upwards [Metric.ball_mem_nhds (0 : E n) hρ] with x hx
    exact hagree x (by simpa [dist_zero_right] using hx)
  have hD : fderiv ℝ Gt 0 = fderiv ℝ G 0 := hev.fderiv_eq
  have hlap : lapB Gt f 0 = lapB G f 0 := by unfold lapB; rw [hGt0, hD]
  have hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ Gt 0 u u := by rw [hGt0]; exact hpos0
  obtain ⟨hw0, CS, R1, hCS, hR1, hw⟩ := CTG.CurvedSmooth.hw_of_smooth Gt hGt hsymt hc0 hpos m hm hm0
  obtain ⟨M, R2, hM, hR2, hTay⟩ := CTG.CurvedSmooth.hTay_of_C3 f hf
  obtain ⟨CR, rD, hrD, hCR, hρD⟩ := CTG.DistExpansion.dist_expansion_cubic Gt hGt hsymt hc0 hpos
  have hct0 : 0 ≤ ∑ a, ∑ b, ∑ c, |fderiv ℝ Gt 0 (ev c) (ev a) (ev b) / 2| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      abs_nonneg _
  generalize hct : ∑ a, ∑ b, ∑ c, |fderiv ℝ Gt 0 (ev c) (ev a) (ev b) / 2| = ct at hct0
  set r0 := min (min R1 R2) rD with hr0
  have hr0p : 0 < r0 := lt_min (lt_min hR1 hR2) hrD
  refine ⟨min r0 (min (ρ / 2) (min 1 (c0 / (2 * (ct + CR + 1))))),
    lt_min hr0p (lt_min (by positivity) (lt_min one_pos (by positivity))), fun r hr hr1 => ?_⟩
  have hrr : r ≤ r0 := hr1.trans (min_le_left _ _)
  have hrρ : r ≤ ρ / 2 := hr1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr1' : r ≤ 1 := hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrc : r ≤ c0 / (2 * (ct + CR + 1)) :=
    hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : ct * r + CR * r ^ 2 ≤ c0 / 2 := small_arith hct0 hCR hc0 hr hr1' hrc
  have hd0 : DifferentiableAt ℝ Gt 0 := (hGt.differentiable (by norm_num)) 0
  have hwm : Measurable (fun v => m v * Real.sqrt (mat (Gt v)).det) :=
    (hm.continuous.mul (CTG.CurvedSmooth.contDiff_det_field Gt hGt).continuous.sqrt).measurable
  obtain ⟨C, ξ₀, hξ₀, hb⟩ := CTG.CurvedLB.curved_LB hn Gt (hsymt 0)
    (CTG.DistExpansion.fderiv_sym Gt hd0 hsymt) hc0 hpos
    (fun v => CTG.DistExpansion.dG Gt v ^ 2) (fun v => m v * Real.sqrt (mat (Gt v)).det) f
    ((CTG.DistExpansion.dG_measurable Gt hGt.continuous).pow_const 2) hwm hf.continuous.measurable
    (fun j => fderiv ℝ m 0 (ev j) / m 0) hw0 hr hrr hCR hCS hM
    (fun v hv => hρD v (hv.trans (min_le_right _ _)))
    (fun v hv => hw v (hv.trans ((min_le_left _ _).trans (min_le_left _ _)))) (by rw [← hct] at hsmall; exact hsmall)
    (fun v hv => hTay v (hv.trans ((min_le_left _ _).trans (min_le_right _ _))))
  refine ⟨C, ξ₀, hξ₀, fun ξ hξ hξ' => ?_⟩
  have h := hb ξ hξ hξ'
  have hk : CTG.CurvedLB.kw (fun v => CTG.DistExpansion.dG Gt v ^ 2)
      (fun v => m v * Real.sqrt (mat (Gt v)).det) r ξ
      = CTG.CurvedLB.kw (fun v => CTG.DistExpansion.dG Gt v ^ 2)
      (fun v => m v * Real.sqrt (Matrix.det (mat (G v)))) r ξ :=
    kw_congr _ _ _ _ r ξ fun v hv => ⟨rfl, by
      rw [hagree v (by linarith)]⟩
  rw [hk, hlap, hGt0] at h
  exact h

/-- **(b3) Independence of the extension.** Two continuous, uniformly positive extensions that
agree with each other on `B(0,ρ)` give the same truncated kernel for every `r ≤ r₀`. -/
theorem kw_ext_indep (G1 G2 : E n → Bil n) (hG1c : Continuous G1) (hG2c : Continuous G2)
    {ρ : ℝ} (hρ : 0 < ρ) (hagree : ∀ x : E n, ‖x‖ < ρ → G1 x = G2 x) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos1 : ∀ x w, c0 * ‖w‖ ^ 2 ≤ G1 x w w) (hpos2 : ∀ x w, c0 * ‖w‖ ^ 2 ≤ G2 x w w) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ r, r ≤ r0 → ∀ (w : E n → ℝ) (ξ : ℝ),
      CTG.CurvedLB.kw (fun v => CTG.DistExpansion.dG G1 v ^ 2) w r ξ
        = CTG.CurvedLB.kw (fun v => CTG.DistExpansion.dG G2 v ^ 2) w r ξ := by
  obtain ⟨r0, hr0, h⟩ := CTG.DistLink.dG_local G1 G2 hG1c hG2c hρ hagree hc0 hpos1 hpos2
  exact ⟨r0, hr0, fun r hr w ξ => kw_congr _ _ _ _ r ξ fun v hv =>
    ⟨by rw [h v (hv.trans hr)], rfl⟩⟩

/-- **(b4)** The Laplace–Beltrami limit for a metric given only on `B(0,R)` (canonical extension
`extend G R hR` in the distance). -/
theorem curved_LB_ball (hn : 0 < n) (G : E n → Bil n) {R : ℝ} (hR : 0 < R)
    (hG : ContDiffOn ℝ 2 G (Metric.ball 0 R))
    (hsym : ∀ x : E n, ‖x‖ < R → ∀ v w, G x v w = G x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ x : E n, ‖x‖ < R → ∀ w, c0 * ‖w‖ ^ 2 ≤ G x w w)
    (m f : E n → ℝ) (hm : ContDiff ℝ 2 m) (hm0 : 0 < m 0) (hf : ContDiff ℝ 3 f) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ → ∃ C ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      |2 / ξ ^ 2 * (f 0 - (∫ v, CTG.CurvedLB.kw
            (fun v => CTG.DistExpansion.dG (extend G R hR) v ^ 2)
            (fun v => m v * Real.sqrt (Matrix.det (mat (G v)))) r ξ v * f v)
          / ∫ v, CTG.CurvedLB.kw (fun v => CTG.DistExpansion.dG (extend G R hR) v ^ 2)
            (fun v => m v * Real.sqrt (Matrix.det (mat (G v)))) r ξ v)
        + (lapB G f 0 + 2 * ∑ i, ∑ j, (mat (G 0))⁻¹ i j * fderiv ℝ f 0 (ev i)
            * (fderiv ℝ m 0 (ev j) / m 0))| ≤ C * ξ :=
  curved_LB_ext hn G (extend G R hR) (extend_contDiff G R hR hG) (extend_symm G R hR hsym) hc0
    (hpos 0 (by simpa using hR)) (by positivity : 0 < R / 4)
    (fun x hx => extend_eq G R hR hx.le) m f hm hm0 hf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) 1 M]

/-- Coordinate expression of a family `g` of bilinear forms on the tangent spaces in the extended
chart at `x₀`: `G(u) = g_{φ⁻¹ u}(Dφ⁻¹(u)·, Dφ⁻¹(u)·)`. -/
def chartD (x₀ : M) (u : E n) : E n →L[ℝ] E n :=
  mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (extChartAt 𝓘(ℝ, E n) x₀).symm u

/-- `g` at a point, read as a bilinear form on `E n`. -/
def gAt (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (y : M) : Bil n := g y

def coordG (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (x₀ : M) (u : E n) : Bil n :=
  (gAt g ((extChartAt 𝓘(ℝ, E n) x₀).symm u)).bilinearComp (chartD x₀ u) (chartD x₀ u)

theorem coordG_apply
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (x₀ : M) (u a b : E n) :
    coordG g x₀ u a b = g ((extChartAt 𝓘(ℝ, E n) x₀).symm u)
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (extChartAt 𝓘(ℝ, E n) x₀).symm u a)
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (extChartAt 𝓘(ℝ, E n) x₀).symm u b) := rfl

/-- The coordinate expression centred at `x₀`: `Gs(v) = G(φ x₀ + v)`. -/
def coordGs (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (x₀ : M) (v : E n) : Bil n :=
  coordG g x₀ (extChartAt 𝓘(ℝ, E n) x₀ x₀ + v)

theorem mdiffAt_symm (x₀ : M) {u : E n} (hu : u ∈ (extChartAt 𝓘(ℝ, E n) x₀).target) :
    MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) (extChartAt 𝓘(ℝ, E n) x₀).symm u := by
  have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E n)) hu
  simpa [mdifferentiableWithinAt_univ] using h

/-- Chain rule for a path through the chart domain. -/
theorem mfderiv_path (x₀ : M) {γ : ℝ → M} {t : ℝ}
    (hsrc : γ t ∈ (extChartAt 𝓘(ℝ, E n) x₀).source) (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E n) γ t) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, E n) γ t 1
      = mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (extChartAt 𝓘(ℝ, E n) x₀).symm
          (extChartAt 𝓘(ℝ, E n) x₀ (γ t)) (deriv (extChartAt 𝓘(ℝ, E n) x₀ ∘ γ) t) := by
  set φ := extChartAt 𝓘(ℝ, E n) x₀ with hφ
  have hev : γ =ᶠ[𝓝 t] φ.symm ∘ (φ ∘ γ) := by
    have : γ ⁻¹' φ.source ∈ 𝓝 t :=
      hγ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds hsrc)
    filter_upwards [this] with s hs
    simp [φ.left_inv hs]
  have hcd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E n) (φ ∘ γ) t :=
    (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hsrc)).comp t hγ
  have hsy : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) φ.symm ((φ ∘ γ) t) :=
    mdiffAt_symm x₀ (φ.map_source hsrc)
  rw [hev.mfderiv_eq, mfderiv_comp t hsy hcd]
  simp only [mfderiv_eq_fderiv]
  rfl

theorem g_congr (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    {y y' : M} (h : y = y') (a : E n) : g y a a = g y' a a := by subst h; rfl

/-- Pointwise: the `g`-norm of the velocity of a path through the chart domain is the square root of
the coordinate expression on the velocity of the chart image. -/
theorem enorm_mfderiv_path
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (x₀ : M) {γ : ℝ → M} {c : ℝ → E n} {t : ℝ}
    (hsrc : γ t ∈ (extChartAt 𝓘(ℝ, E n) x₀).source) (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E n) γ t)
    (hev : ∀ᶠ s in 𝓝 t, extChartAt 𝓘(ℝ, E n) x₀ (γ s) = extChartAt 𝓘(ℝ, E n) x₀ x₀ + c s) :
    @enorm _ (CTG.ManifoldDistance.quadENorm g (γ t)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E n) γ t 1)
      = ENNReal.ofReal (Real.sqrt (coordGs g x₀ (c t) (deriv c t) (deriv c t))) := by
  have hd : deriv (extChartAt 𝓘(ℝ, E n) x₀ ∘ γ) t = deriv c t := by
    have h2 : (extChartAt 𝓘(ℝ, E n) x₀ ∘ γ) =ᶠ[𝓝 t]
        fun s => extChartAt 𝓘(ℝ, E n) x₀ x₀ + c s := hev
    rw [h2.deriv_eq]
    exact deriv_const_add _
  have hpt : extChartAt 𝓘(ℝ, E n) x₀ (γ t) = extChartAt 𝓘(ℝ, E n) x₀ x₀ + c t :=
    hev.self_of_nhds
  have key : coordGs g x₀ (c t) = coordG g x₀ (extChartAt 𝓘(ℝ, E n) x₀ (γ t)) := by
    unfold coordGs; rw [hpt]
  have e1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, E n) γ t 1
      = chartD x₀ (extChartAt 𝓘(ℝ, E n) x₀ (γ t)) (deriv c t) := by
    rw [mfderiv_path x₀ hsrc hγ]
    exact congrArg _ hd
  rw [e1, key, coordG_apply, g_congr g ((extChartAt 𝓘(ℝ, E n) x₀).left_inv hsrc)]
  rfl

/-- Length of a path in `M` through the chart domain equals `len` of its centred chart image, for any
continuous field `Gt` that agrees with the centred coordinate expression on a ball containing the image. -/
theorem pathELength_chart
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (x₀ : M) (Gt : E n → Bil n) (hGc : Continuous Gt) {ρ : ℝ}
    (hagree : ∀ v : E n, ‖v‖ < ρ → Gt v = coordGs g x₀ v)
    {γ : ℝ → M} {c : ℝ → E n} (hc : ContDiff ℝ 1 c)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E n) γ t)
    (hsrc : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (extChartAt 𝓘(ℝ, E n) x₀).source)
    (hev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t,
      extChartAt 𝓘(ℝ, E n) x₀ (γ s) = extChartAt 𝓘(ℝ, E n) x₀ x₀ + c s)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < ρ) :
    (letI := CTG.ManifoldDistance.quadENorm g; Manifold.pathELength 𝓘(ℝ, E n) γ 0 1)
      = ENNReal.ofReal (CTG.DistExpansion.len Gt c) := by
  letI := CTG.ManifoldDistance.quadENorm g
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E n) γ t 1‖ₑ
      = ENNReal.ofReal (Real.sqrt (Gt (c t) (deriv c t) (deriv c t))) := fun t ht => by
    rw [hagree _ (hin t ht)]
    exact enorm_mfderiv_path g x₀ (hsrc t ht) (hγ t ht) (hev t ht)
  rw [setLIntegral_congr_fun measurableSet_Icc hpt]
  have hint := CTG.DistExpansion.integrand_cont hGc hc
  unfold CTG.DistExpansion.len
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact hint.integrableOn_Icc
  · exact Filter.Eventually.of_forall fun t => Real.sqrt_nonneg _

/-- **(c), first inequality.** Paths in the chart give an upper bound for the distance of `M`. -/
theorem riemannianEDist_le_dG
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (x₀ : M) (Gt : E n → Bil n) (hGc : Continuous Gt) {c0 : ℝ} (hc0 : 0 < c0)
    (hposG : ∀ x w, c0 * ‖w‖ ^ 2 ≤ Gt x w w) {ρ : ℝ} (hρ : 0 < ρ)
    (htgt : Metric.ball (extChartAt 𝓘(ℝ, E n) x₀ x₀) ρ ⊆ (extChartAt 𝓘(ℝ, E n) x₀).target)
    (hagree : ∀ v : E n, ‖v‖ < ρ → Gt v = coordGs g x₀ v) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ v : E n, ‖v‖ ≤ r0 →
      (letI := CTG.ManifoldDistance.quadENorm g;
        Manifold.riemannianEDist 𝓘(ℝ, E n) x₀
          ((extChartAt 𝓘(ℝ, E n) x₀).symm (extChartAt 𝓘(ℝ, E n) x₀ x₀ + v)))
        ≤ ENNReal.ofReal (CTG.DistExpansion.dG Gt v) := by
  letI := CTG.ManifoldDistance.quadENorm g
  haveI : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E n) x) :=
    CTG.ManifoldDistance.quadENorm_smulClass g
  set φ := extChartAt 𝓘(ℝ, E n) x₀ with hφ
  obtain ⟨K, hK, hb⟩ := CTG.DistLink.field_bound Gt hGc ρ
  have hs := Real.sqrt_pos.2 hc0
  set S := √K + 1 with hS
  have hS0 : 0 < S := by positivity
  refine ⟨min ρ (√c0 * ρ / (2 * S)), lt_min hρ (by positivity), fun v hv => ?_⟩
  have hvρ : ‖v‖ ≤ ρ := hv.trans (min_le_left _ _)
  have hdsmall : CTG.DistExpansion.dG Gt v < √c0 * ρ := by
    have h1 := CTG.DistLink.dG_le_line Gt hGc hK hb hvρ
    have h2 : √K * ‖v‖ ≤ S * (√c0 * ρ / (2 * S)) :=
      mul_le_mul (by rw [hS]; linarith) (hv.trans (min_le_right _ _)) (norm_nonneg _) hS0.le
    have h3 : S * (√c0 * ρ / (2 * S)) = √c0 * ρ / 2 := by field_simp
    have : 0 < √c0 * ρ := by positivity
    linarith
  have key : ∀ m : ℝ, CTG.DistExpansion.dG Gt v < m → m ≤ √c0 * ρ →
      Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ (φ.symm (φ x₀ + v)) < ENNReal.ofReal m := by
    intro m hm hmρ
    obtain ⟨_, ⟨c, hc, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (CTG.DistExpansion.paths_nonempty (G := Gt) v) hm
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < ρ := fun t ht => by
      have h1 := CTG.DistLink.norm_le_len Gt hGc hc0 hposG hc.1 hc.2.1 ht
      have : √c0 * ‖c t‖ < √c0 * ρ := by linarith
      exact lt_of_mul_lt_mul_left this hs.le
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, φ x₀ + c t ∈ φ.target := fun t ht =>
      htgt (by simpa [Metric.mem_ball, dist_eq_norm] using hin t ht)
    have hcs : ContDiff ℝ 1 (fun t => φ x₀ + c t) := contDiff_const.add hc.1
    set γ : ℝ → M := fun t => φ.symm (φ x₀ + c t) with hγdef
    have hγat : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E n) 1 γ t := fun t ht =>
      ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hmem t ht))).comp t hcs.contMDiff.contMDiffAt
    have h0 : γ 0 = x₀ := by
      simp only [γ, hc.2.1, add_zero]
      exact extChartAt_to_inv x₀
    have h1 : γ 1 = φ.symm (φ x₀ + v) := by simp only [γ, hc.2.2]
    have hle := Manifold.riemannianEDist_le_pathELength (I := 𝓘(ℝ, E n))
      (fun t ht => (hγat t ht).contMDiffWithinAt) h0 h1 zero_le_one
    have hev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, φ (γ s) = φ x₀ + c s := fun t ht => by
      have : (fun s => φ x₀ + c s) ⁻¹' φ.target ∈ 𝓝 t :=
        hcs.continuous.continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_target x₀).mem_nhds (hmem t ht))
      filter_upwards [this] with s hs
      exact φ.right_inv hs
    have hlen := pathELength_chart g x₀ Gt hGc hagree hc.1
      (fun t ht => (hγat t ht).mdifferentiableAt one_ne_zero)
      (fun t ht => φ.map_target (hmem t ht)) hev hin
    calc Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ (φ.symm (φ x₀ + v))
        ≤ Manifold.pathELength 𝓘(ℝ, E n) γ 0 1 := hle
      _ = ENNReal.ofReal (CTG.DistExpansion.len Gt c) := hlen
      _ < ENNReal.ofReal m :=
          (ENNReal.ofReal_lt_ofReal_iff ((CTG.DistExpansion.len_nonneg Gt c).trans_lt hlt)).2 hlt
  refine le_of_forall_gt fun r hr => ?_
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact (key _ hdsmall le_rfl).trans ENNReal.ofReal_lt_top
  · have hd : CTG.DistExpansion.dG Gt v < r.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (CTG.DistExpansion.dG_nonneg Gt v) hrt).1 hr
    calc _ < ENNReal.ofReal (min r.toReal (√c0 * ρ)) := key _ (lt_min hd hdsmall) (min_le_right _ _)
      _ ≤ ENNReal.ofReal r.toReal := ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = r := ENNReal.ofReal_toReal hrt

/-- Clamp to `[0,1]`. -/
def clamp (s : ℝ) : ℝ := max 0 (min 1 s)

theorem clamp_continuous : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clamp_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp s = s := by
  simp [clamp, hs.1, hs.2]

/-- A path that is locally constant near `0` and `1` coincides with its clamped version near every
point of `[0,1]`. -/
theorem clamp_eventually {X : Type*} {γ : ℝ → X} {x y : X} (h0 : γ =ᶠ[𝓝 0] fun _ => x)
    (h1 : γ =ᶠ[𝓝 1] fun _ => y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝 t, γ (clamp s) = γ s := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hc : Filter.Tendsto clamp (𝓝 0) (𝓝 0) := by
      have := clamp_continuous.tendsto 0
      simpa [clamp] using this
    filter_upwards [hc.eventually h0, h0] with s hs1 hs2
    rw [hs1, hs2]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · have hc : Filter.Tendsto clamp (𝓝 1) (𝓝 1) := by
      have := clamp_continuous.tendsto 1
      simpa [clamp] using this
    filter_upwards [hc.eventually h1, h1] with s hs1 hs2
    rw [hs1, hs2]
  · filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    rw [clamp_of_mem (Ioo_subset_Icc_self hs)]

/-- **(c), second inequality.** HYPOTHESIS (topological): `M` regular. A path of `M` from `x₀` to a
point `y` near `x₀` that is short stays in the chart ball; its chart image is an admissible path for
`dG`. -/
theorem dG_le_riemannianEDist [RegularSpace M]
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (x₀ : M) (Gt : E n → Bil n) (hGc : Continuous Gt) {c0 : ℝ} (hc0 : 0 < c0)
    (hposG : ∀ x w, c0 * ‖w‖ ^ 2 ≤ Gt x w w) {ρ : ℝ} (hρ : 0 < ρ)
    (htgt : Metric.ball (extChartAt 𝓘(ℝ, E n) x₀ x₀) ρ ⊆ (extChartAt 𝓘(ℝ, E n) x₀).target)
    (hagree : ∀ v : E n, ‖v‖ < ρ → Gt v = coordGs g x₀ v) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      ENNReal.ofReal (CTG.DistExpansion.dG Gt
          (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀))
        ≤ (letI := CTG.ManifoldDistance.quadENorm g; Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y) := by
  letI := CTG.ManifoldDistance.quadENorm g
  haveI : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E n) x) :=
    CTG.ManifoldDistance.quadENorm_smulClass g
  set φ := extChartAt 𝓘(ℝ, E n) x₀ with hφ
  -- neighbourhoods
  have hS : φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) ρ ∈ 𝓝 x₀ :=
    Filter.inter_mem (extChartAt_source_mem_nhds x₀)
      (continuousAt_extChartAt x₀ (Metric.ball_mem_nhds _ hρ))
  obtain ⟨u, u_mem, u_closed, hu⟩ := exists_mem_nhds_isClosed_subset hS
  obtain ⟨v, ⟨v_mem, v_open⟩, hv⟩ : ∃ v, (v ∈ 𝓝 x₀ ∧ IsOpen v) ∧ v ⊆ u :=
    (nhds_basis_opens' x₀).mem_iff.1 u_mem
  obtain ⟨r1, r1_pos, hr1⟩ : ∃ r > 0, Metric.ball (φ x₀) r ⊆ φ.symm ⁻¹' v :=
    Metric.mem_nhds_iff.1 (extChartAt_preimage_mem_nhds v_mem)
  have hs := Real.sqrt_pos.2 hc0
  set L := √c0 * r1 with hL
  have hL0 : 0 < L := by positivity
  -- upper bound from the first inequality
  obtain ⟨r0', hr0', hup⟩ := riemannianEDist_le_dG g x₀ Gt hGc hc0 hposG hρ htgt hagree
  obtain ⟨K, hK, hb⟩ := CTG.DistLink.field_bound Gt hGc ρ
  set S := √K + 1 with hSdef
  have hS0 : 0 < S := by positivity
  refine ⟨min r0' (min ρ (L / (2 * S))), lt_min hr0' (lt_min hρ (by positivity)), fun y hy hw => ?_⟩
  set w := φ y - φ x₀ with hwdef
  have hyw : φ.symm (φ x₀ + w) = y := by
    rw [hwdef, add_sub_cancel]; exact φ.left_inv hy
  have hdsmall : CTG.DistExpansion.dG Gt w < L := by
    have h1 := CTG.DistLink.dG_le_line Gt hGc hK hb (hw.trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    have h2 : √K * ‖w‖ ≤ S * (L / (2 * S)) :=
      mul_le_mul (by rw [hSdef]; linarith) (hw.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (norm_nonneg _) hS0.le
    have h3 : S * (L / (2 * S)) = L / 2 := by field_simp
    linarith
  have hdM : Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y < ENNReal.ofReal L := by
    have := hup w (hw.trans (min_le_left _ _))
    rw [hyw] at this
    exact this.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL0).2 hdsmall)
  refine le_of_forall_gt fun r hr => ?_
  have hr' : Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y < min r (ENNReal.ofReal L) := lt_min hr hdM
  obtain ⟨γ, hγx, hγy, γ_smooth, hγ, hγ0, hγ1⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr' zero_lt_one
  -- the path stays in `u` on `[0,1]`
  let A := γ ⁻¹' u
  have zero_mem : (0 : ℝ) ∈ A := by simpa [hγx, A] using mem_of_mem_nhds u_mem
  have A_closed : IsClosed (A ∩ Icc 0 1) :=
    (u_closed.preimage γ_smooth.continuous).inter isClosed_Icc
  have hin : Icc (0 : ℝ) 1 ⊆ A := by
    apply A_closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset zero_mem
    rintro t₁ ⟨ht₁0, ht₁1⟩ t₁_mem
    suffices γ t₁ ∈ v from
      γ_smooth.continuous.continuousWithinAt <| Filter.mem_of_superset (v_open.mem_nhds this) hv
    let γ' := φ ∘ γ
    have huS : ∀ t' ∈ Icc 0 t₁, γ t' ∈ φ.source ∧ φ (γ t') ∈ Metric.ball (φ x₀) ρ :=
      fun t' ht' => hu (t₁_mem ht')
    have hC : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E n) 1 γ' (Icc 0 t₁) :=
      contMDiffOn_extChartAt.comp (I' := 𝓘(ℝ, E n)) (t := (chartAt (E n) x₀).source)
        γ_smooth.contMDiffOn (fun t' ht' => by
          have := (huS t' ht').1; rwa [extChartAt_source] at this)
    have hmain : ‖γ' t₁ - γ' 0‖ₑ < ENNReal.ofReal r1 := by
      rcases ht₁0.eq_or_lt with rfl | h't'
      · simp [r1_pos]
      have hpt : ∀ t' ∈ Icc 0 t₁,
          ENNReal.ofReal √c0 * ‖derivWithin γ' (Icc 0 t₁) t'‖ₑ
            ≤ ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E n) γ t' 1‖ₑ := fun t' ht' => by
        have hsrc := (huS t' ht').1
        have hball := (huS t' ht').2
        have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E n) γ t' :=
          (γ_smooth.mdifferentiable one_ne_zero) t'
        have hdiff : DifferentiableAt ℝ γ' t' := by
          have := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E n))
            (by rwa [extChartAt_source] at hsrc)).comp t' hmd
          exact mdifferentiableAt_iff_differentiableAt.1 this
        rw [hdiff.derivWithin (uniqueDiffOn_Icc h't' t' ht')]
        have hE := enorm_mfderiv_path g x₀ (c := fun s => φ (γ s) - φ x₀) hsrc hmd
          (Filter.Eventually.of_forall fun s => by
            show φ (γ s) = φ x₀ + (φ (γ s) - φ x₀); abel)
        rw [hE]
        have hd : deriv (fun s => φ (γ s) - φ x₀) t' = deriv γ' t' := deriv_sub_const _
        rw [hd]
        have hcin : ‖φ (γ t') - φ x₀‖ < ρ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hball
        rw [← hagree _ hcin]
        set a := deriv γ' t'
        rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hs.le]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.sqrt_sq (norm_nonneg a), ← Real.sqrt_mul hc0.le]
        exact Real.sqrt_le_sqrt (hposG _ a)
      have hc0ne : ENNReal.ofReal √c0 ≠ 0 := by simpa using hs
      have hc0top : ENNReal.ofReal √c0 ≠ ⊤ := ENNReal.ofReal_ne_top
      have hchain : ENNReal.ofReal √c0 * ‖γ' t₁ - γ' 0‖ₑ
          < ENNReal.ofReal √c0 * ENNReal.ofReal r1 := by
        calc ENNReal.ofReal √c0 * ‖γ' t₁ - γ' 0‖ₑ
            ≤ ENNReal.ofReal √c0 * ∫⁻ t' in Icc 0 t₁, ‖derivWithin γ' (Icc 0 t₁) t'‖ₑ := by
              gcongr
              apply enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ ht₁0
              rwa [← contMDiffOn_iff_contDiffOn]
          _ = ∫⁻ t' in Icc 0 t₁, ENNReal.ofReal √c0 * ‖derivWithin γ' (Icc 0 t₁) t'‖ₑ :=
              (lintegral_const_mul' _ _ hc0top).symm
          _ ≤ ∫⁻ t' in Icc 0 t₁, ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, E n) γ t' 1‖ₑ :=
              setLIntegral_mono' measurableSet_Icc hpt
          _ = Manifold.pathELength 𝓘(ℝ, E n) γ 0 t₁ :=
              (Manifold.pathELength_eq_lintegral_mfderiv_Icc).symm
          _ ≤ Manifold.pathELength 𝓘(ℝ, E n) γ 0 1 := Manifold.pathELength_mono le_rfl ht₁1.le
          _ < min r (ENNReal.ofReal L) := hγ
          _ ≤ ENNReal.ofReal L := min_le_right _ _
          _ = ENNReal.ofReal √c0 * ENNReal.ofReal r1 := by
              rw [hL, ENNReal.ofReal_mul hs.le]
      exact (ENNReal.mul_lt_mul_iff_right hc0ne hc0top).1 hchain
    have : γ' t₁ ∈ φ.symm ⁻¹' v := by
      apply hr1
      rw [Metric.mem_ball, dist_eq_norm]
      have h0 : γ' 0 = φ x₀ := by simp [γ', hγx]
      rw [← h0]
      have h' : ENNReal.ofReal ‖γ' t₁ - γ' 0‖ < ENNReal.ofReal r1 := by
        rw [ofReal_norm_eq_enorm]; exact hmain
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 h'
    convert mem_preimage.1 this
    simp only [Function.comp_apply, γ', φ.left_inv (huS t₁ (right_mem_Icc.2 ht₁0)).1]
  -- the clamped chart image is an admissible path for `dG`
  have hγsrc : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ φ.source ∧ φ (γ t) ∈ Metric.ball (φ x₀) ρ :=
    fun t ht => hu (hin ht)
  set c2 : ℝ → E n := fun s => φ (γ (clamp s)) - φ x₀ with hc2
  have hce : ∀ t ∈ Icc (0 : ℝ) 1, c2 =ᶠ[𝓝 t] fun s => φ (γ s) - φ x₀ := fun t ht => by
    filter_upwards [clamp_eventually hγ0 hγ1 ht] with s hs
    simp only [c2, hs]
  have hcd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fun s => φ (γ s) - φ x₀) t := fun t ht => by
    have hsrc := (hγsrc t ht).1
    have h1 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) 1 φ (γ t) :=
      contMDiffOn_extChartAt.contMDiffAt
        ((chartAt (E n) x₀).open_source.mem_nhds (by rwa [extChartAt_source] at hsrc))
    have h2 := h1.comp t (γ_smooth.contMDiffAt)
    exact (contMDiffAt_iff_contDiffAt.1 h2).sub contDiffAt_const
  have hc2C : ContDiff ℝ 1 c2 := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs0 : s < 0
    · have : c2 =ᶠ[𝓝 s] fun _ => φ (γ 0) - φ x₀ := by
        filter_upwards [Iio_mem_nhds hs0] with s' hs'
        have : clamp s' = 0 := by simp [clamp, le_of_lt (show s' < 1 by linarith [mem_Iio.1 hs']),
          le_of_lt (mem_Iio.1 hs')]
        simp only [c2, this]
      exact contDiffAt_const.congr_of_eventuallyEq this
    by_cases hs1 : 1 < s
    · have : c2 =ᶠ[𝓝 s] fun _ => φ (γ 1) - φ x₀ := by
        filter_upwards [Ioi_mem_nhds hs1] with s' hs'
        have : clamp s' = 1 := by
          have h' : 1 < s' := hs'
          simp [clamp, le_of_lt h']
        simp only [c2, this]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have hs : s ∈ Icc (0 : ℝ) 1 := ⟨not_lt.1 hs0, not_lt.1 hs1⟩
      exact (hcd s hs).congr_of_eventuallyEq (hce s hs)
  have hc20 : c2 0 = 0 := by simp [c2, clamp, hγx]
  have hc21 : c2 1 = w := by simp [c2, clamp, hγy, hwdef]
  have hlen := pathELength_chart g x₀ Gt hGc hagree hc2C
    (fun t _ => (γ_smooth.mdifferentiable one_ne_zero) t)
    (fun t ht => (hγsrc t ht).1)
    (fun t ht => by
      filter_upwards [hce t ht] with s hs
      rw [hs]; abel)
    (fun t ht => by
      rw [show c2 t = φ (γ t) - φ x₀ from (hce t ht).self_of_nhds]
      simpa [Metric.mem_ball, dist_eq_norm] using (hγsrc t ht).2)
  calc ENNReal.ofReal (CTG.DistExpansion.dG Gt w)
      ≤ ENNReal.ofReal (CTG.DistExpansion.len Gt c2) :=
        ENNReal.ofReal_le_ofReal (CTG.DistExpansion.dG_le Gt ⟨hc2C, hc20, hc21⟩)
    _ = Manifold.pathELength 𝓘(ℝ, E n) γ 0 1 := hlen.symm
    _ < min r (ENNReal.ofReal L) := hγ
    _ ≤ r := min_le_left _ _


/-- **(c) Distance of the manifold = distance in the chart.** Framework: `M` a `C¹` manifold modelled
on `E n` (no boundary), regular; the norms on the tangent spaces are `quadENorm g` for an ARBITRARY
family `g` of bilinear forms (`‖w‖_x = √(g_x(w,w))`). `Gt` is any continuous field on `E n`, uniformly
positive, that agrees on `B(0,ρ)` with the centred coordinate expression of `g` in the extended chart
at `x₀`; `B(φ x₀, ρ)` lies in the chart target. Then for `y` in the chart source near `x₀`
`riemannianEDist x₀ y = ofReal (dG Gt (φ y − φ x₀))`. -/
theorem riemannianEDist_eq_dG_chart [RegularSpace M]
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (x₀ : M) (Gt : E n → Bil n) (hGc : Continuous Gt) {c0 : ℝ} (hc0 : 0 < c0)
    (hposG : ∀ x w, c0 * ‖w‖ ^ 2 ≤ Gt x w w) {ρ : ℝ} (hρ : 0 < ρ)
    (htgt : Metric.ball (extChartAt 𝓘(ℝ, E n) x₀ x₀) ρ ⊆ (extChartAt 𝓘(ℝ, E n) x₀).target)
    (hagree : ∀ v : E n, ‖v‖ < ρ → Gt v = coordGs g x₀ v) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      (letI := CTG.ManifoldDistance.quadENorm g; Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y)
        = ENNReal.ofReal (CTG.DistExpansion.dG Gt
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)) := by
  obtain ⟨r1, hr1, h1⟩ := riemannianEDist_le_dG g x₀ Gt hGc hc0 hposG hρ htgt hagree
  obtain ⟨r2, hr2, h2⟩ := dG_le_riemannianEDist g x₀ Gt hGc hc0 hposG hρ htgt hagree
  refine ⟨min r1 r2, lt_min hr1 hr2, fun y hy hw => le_antisymm ?_ (h2 y hy (hw.trans
    (min_le_right _ _)))⟩
  have := h1 _ (hw.trans (min_le_left _ _))
  rwa [add_sub_cancel, (extChartAt 𝓘(ℝ, E n) x₀).left_inv hy] at this

theorem coordGs_symm
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (hgs : ∀ x v w, g x v w = g x w v) (x₀ : M) (u v w : E n) :
    coordGs g x₀ u v w = coordGs g x₀ u w v := by
  simp only [coordGs, coordG, ContinuousLinearMap.bilinearComp_apply]
  exact hgs _ _ _

/-- **(c′)** The same with the canonical extension of the coordinate expression (given as a `C²`,
positive field on `B(0,R)`, `B(φ x₀,R)` in the target). -/
theorem riemannianEDist_eq_dG_extend [RegularSpace M]
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (hgs : ∀ x v w, g x v w = g x w v) (x₀ : M) {R : ℝ} (hR : 0 < R)
    (htgt : Metric.ball (extChartAt 𝓘(ℝ, E n) x₀ x₀) R ⊆ (extChartAt 𝓘(ℝ, E n) x₀).target)
    (hC2 : ContDiffOn ℝ 2 (coordGs g x₀) (Metric.ball 0 R)) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ v : E n, ‖v‖ < R → ∀ w, c0 * ‖w‖ ^ 2 ≤ coordGs g x₀ v w w) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ y ∈ (extChartAt 𝓘(ℝ, E n) x₀).source,
      ‖extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀‖ ≤ r0 →
      (letI := CTG.ManifoldDistance.quadENorm g; Manifold.riemannianEDist 𝓘(ℝ, E n) x₀ y)
        = ENNReal.ofReal (CTG.DistExpansion.dG (extend (coordGs g x₀) R hR)
            (extChartAt 𝓘(ℝ, E n) x₀ y - extChartAt 𝓘(ℝ, E n) x₀ x₀)) :=
  riemannianEDist_eq_dG_chart g x₀ _ (extend_contDiff _ R hR hC2).continuous hc0
    (extend_pos _ R hR hpos) (by positivity : 0 < R / 4)
    ((Metric.ball_subset_ball (by linarith)).trans htgt)
    (fun v hv => extend_eq _ R hR hv.le)

/-- **(d) Expansion of the squared distance on the manifold.** Hypotheses as in (c′): `M` regular
`C¹` manifold on `E n`, norms `quadENorm g` with `g` symmetric, the centred coordinate expression
`coordGs g x₀` of class `C²` and `≥ c₀‖·‖²` on `B(0,R)`, `B(φ x₀,R)` in the chart target. Then for
`y` in the chart source near `x₀`, with `v = φ y − φ x₀`,
`|d_M(x₀,y)² − G(0)(v,v) − ½ DG(0)(v)(v,v)| ≤ C‖v‖⁴`, `G = coordGs g x₀`. -/
theorem dist_expansion_manifold [RegularSpace M]
    (g : ∀ x : M, TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ)
    (hgs : ∀ x v w, g x v w = g x w v) (x₀ : M) {R : ℝ} (hR : 0 < R)
    (htgt : Metric.ball (extChartAt 𝓘(ℝ, E n) x₀ x₀) R ⊆ (extChartAt 𝓘(ℝ, E n) x₀).target)
    (hC2 : ContDiffOn ℝ 2 (coordGs g x₀) (Metric.ball 0 R)) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ v : E n, ‖v‖ < R → ∀ w, c0 * ‖w‖ ^ 2 ≤ coordGs g x₀ v w w) :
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
  obtain ⟨r1, hr1, heq⟩ := riemannianEDist_eq_dG_extend g hgs x₀ hR htgt hC2 hc0 hpos
  obtain ⟨CR, r2, hr2, hCR, hexp⟩ := dist_expansion_ball (coordGs g x₀) hR hC2
    (fun x _ v w => coordGs_symm g hgs x₀ x v w) hc0 hpos
  refine ⟨CR, min r1 r2, lt_min hr1 hr2, hCR, fun y hy hw => ?_⟩
  rw [heq y hy (hw.trans (min_le_left _ _)),
    ENNReal.toReal_ofReal (CTG.DistExpansion.dG_nonneg _ _)]
  exact hexp _ (hw.trans (min_le_right _ _))

end CTG.ChartToManifold
