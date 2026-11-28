/-
Eighty-ninth Lean file. Namespace `CTG.DistLink`. Written by a subagent session (A202), checked by the
author-side session; read by no person.
(1) `riemannianEDist_eq_dG`: on the MODEL SPACE `E n` (manifold over itself, `𝓘(ℝ, E n)`) with the norm
family `gNorm G = quadENorm G` (`‖w‖_x = ofReal √(G x w w)`), Mathlib's `Manifold.riemannianEDist 0 v`
equals `ofReal (CTG.DistExpansion.dG G v)`. HYPOTHESIS: `G` continuous (no symmetry, no positivity).
(2) `dist_expansion_mathlib`, `curved_LB_smooth_mathlib`: the expansion and the Laplace–Beltrami limit
with Mathlib's distance (`rDist`), same hypotheses as the originals.
(3) `dG_local`: locality of `dG` near `0` for two fields agreeing on a ball, both uniformly positive.
NOT proved: anything on a general manifold (charts, pull-back of the metric, comparison of the distance of the
manifold with the distance in a chart); the extension of a metric given only on a ball to all of `E n`.
No sorry, no axiom, no native_decide.
-/
import Mathlib
import CorrelationsToGeometryDistExpansion
import CorrelationsToGeometryCurvedLBSmooth
import CorrelationsToGeometryManifold
open MeasureTheory Set CTG.LaplaceBeltrami
open scoped Manifold ENNReal

noncomputable section
namespace CTG.DistLink

variable {n : ℕ}

/-- The family of norms on the tangent spaces of the model space `E n` given by `G`. -/
def gNorm (G : E n → Bil n) : ∀ x : E n, ENorm (TangentSpace 𝓘(ℝ, E n) x) :=
  CTG.ManifoldDistance.quadENorm (I := 𝓘(ℝ, E n)) (M := E n) (fun x => G x)

theorem gNorm_apply (G : E n → Bil n) (x : E n) (w : E n) :
    @enorm _ (gNorm G x) w = ENNReal.ofReal (Real.sqrt (G x w w)) := rfl

theorem gNorm_smul (G : E n → Bil n) (x : E n) :
    @ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E n) x) _ (gNorm G x) _ :=
  CTG.ManifoldDistance.quadENorm_smulClass (I := 𝓘(ℝ, E n)) (M := E n) (fun x => G x) x

/-- For a `C¹` path on `ℝ`, Mathlib's length on `[0,1]` is `ofReal` of `len`. -/
theorem pathELength_eq_len (G : E n → Bil n) (hGc : Continuous G) {γ : ℝ → E n}
    (hγ : ContDiff ℝ 1 γ) :
    (letI := gNorm G; Manifold.pathELength 𝓘(ℝ, E n) γ 0 1)
      = ENNReal.ofReal (CTG.DistExpansion.len G γ) := by
  letI := gNorm G
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hint := CTG.DistExpansion.integrand_cont hGc hγ
  have e : ∀ t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E n) γ t 1‖ₑ
      = ENNReal.ofReal (Real.sqrt (G (γ t) (deriv γ t) (deriv γ t))) := by
    intro t
    rw [mfderiv_eq_fderiv]
    rfl
  simp_rw [e]
  unfold CTG.DistExpansion.len
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hint.integrableOn_Icc)
  · exact Filter.Eventually.of_forall fun t => Real.sqrt_nonneg _


/-- **Mathlib's Riemannian distance on the model space equals the own distance `dG`.**
HYPOTHESIS only: `G` continuous. No symmetry or positivity is needed: both sides use
`√(G_x(w,w))` with Mathlib's convention `√(negative) = 0`. -/
theorem riemannianEDist_eq_dG (G : E n → Bil n) (hGc : Continuous G) (v : E n) :
    (letI := gNorm G; Manifold.riemannianEDist 𝓘(ℝ, E n) (0 : E n) v)
      = ENNReal.ofReal (CTG.DistExpansion.dG G v) := by
  letI := gNorm G
  haveI : ∀ x : E n, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E n) x) := gNorm_smul G
  apply le_antisymm
  · -- upper bound: every admissible path of `dG` is a Mathlib path
    refine le_of_forall_gt fun r hr => ?_
    rcases eq_or_ne r ⊤ with rfl | hrt
    · obtain ⟨γ, hγ⟩ : (CTG.DistExpansion.paths v).Nonempty := ⟨_, CTG.DistExpansion.line_mem v⟩
      calc Manifold.riemannianEDist 𝓘(ℝ, E n) (0 : E n) v
          ≤ Manifold.pathELength 𝓘(ℝ, E n) γ 0 1 :=
            Manifold.riemannianEDist_le_pathELength hγ.1.contMDiff.contMDiffOn hγ.2.1 hγ.2.2
              zero_le_one
        _ = ENNReal.ofReal (CTG.DistExpansion.len G γ) := pathELength_eq_len G hGc hγ.1
        _ < ⊤ := ENNReal.ofReal_lt_top
    · have hd : CTG.DistExpansion.dG G v < r.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (CTG.DistExpansion.dG_nonneg G v) hrt).1 hr
      obtain ⟨_, ⟨γ, hγ, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (CTG.DistExpansion.paths_nonempty (G := G) v) hd
      calc Manifold.riemannianEDist 𝓘(ℝ, E n) (0 : E n) v
          ≤ Manifold.pathELength 𝓘(ℝ, E n) γ 0 1 :=
            Manifold.riemannianEDist_le_pathELength hγ.1.contMDiff.contMDiffOn hγ.2.1 hγ.2.2
              zero_le_one
        _ = ENNReal.ofReal (CTG.DistExpansion.len G γ) := pathELength_eq_len G hGc hγ.1
        _ < r := (ENNReal.ofReal_lt_iff_lt_toReal (CTG.DistExpansion.len_nonneg G γ) hrt).2 hlt
  · -- lower bound: Mathlib's near-optimal paths can be taken smooth on all of `ℝ`
    refine le_of_forall_gt fun r hr => ?_
    obtain ⟨γ, h0, h1, hsm, hlen, -, -⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    have hγ : ContDiff ℝ 1 γ := hsm.contDiff
    calc ENNReal.ofReal (CTG.DistExpansion.dG G v)
        ≤ ENNReal.ofReal (CTG.DistExpansion.len G γ) :=
          ENNReal.ofReal_le_ofReal (CTG.DistExpansion.dG_le G ⟨hγ, h0, h1⟩)
      _ = Manifold.pathELength 𝓘(ℝ, E n) γ 0 1 := (pathELength_eq_len G hGc hγ).symm
      _ < r := hlen

/-- Real form: `(riemannianEDist 0 v).toReal = dG G v`. HYPOTHESIS: `G` continuous. -/
theorem riemannianDist_eq_dG (G : E n → Bil n) (hGc : Continuous G) (v : E n) :
    (letI := gNorm G; Manifold.riemannianEDist 𝓘(ℝ, E n) (0 : E n) v).toReal
      = CTG.DistExpansion.dG G v := by
  rw [riemannianEDist_eq_dG G hGc v, ENNReal.toReal_ofReal (CTG.DistExpansion.dG_nonneg G v)]


/-- Mathlib's Riemannian distance from `0` on the model space `E n` for the norms `gNorm G`, as a real
number. -/
def rDist (G : E n → Bil n) (v : E n) : ℝ :=
  (letI := gNorm G; Manifold.riemannianEDist 𝓘(ℝ, E n) (0 : E n) v).toReal

theorem rDist_eq_dG (G : E n → Bil n) (hGc : Continuous G) :
    rDist G = CTG.DistExpansion.dG G :=
  funext fun v => riemannianDist_eq_dG G hGc v

/-- `CTG.DistExpansion.dist_expansion` for Mathlib's Riemannian distance (`rDist`). Same HYPOTHESES:
`G` of class `C²` on all of `E n`, symmetric, `G 0` positive definite. -/
theorem dist_expansion_mathlib (G : E n → Bil n) (hG : ContDiff ℝ 2 G)
    (hsym : ∀ x v w, G x v w = G x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ w, c0 * ‖w‖ ^ 2 ≤ G 0 w w) :
    ∃ CR r0 : ℝ, 0 < r0 ∧ 0 ≤ CR ∧ ∀ v : E n, ‖v‖ ≤ r0 →
      |rDist G v ^ 2 - G 0 v v - fderiv ℝ G 0 v v v / 2| ≤ CR * ‖v‖ ^ 4 := by
  rw [rDist_eq_dG G hG.continuous]
  exact CTG.DistExpansion.dist_expansion G hG hsym hc0 hpos

/-- `CTG.CurvedSmooth.curved_LB_smooth` with Mathlib's Riemannian distance (`rDist`) in the kernel.
Same HYPOTHESES: `G` of class `C²` on all of `E n`, symmetric, `G 0` positive definite; `m` of class
`C²`, `m 0 > 0`; `f` of class `C³`. -/
theorem curved_LB_smooth_mathlib (hn : 0 < n) (G : E n → Bil n) (hG : ContDiff ℝ 2 G)
    (hsym : ∀ x v w, G x v w = G x w v) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ u, c0 * ‖u‖ ^ 2 ≤ G 0 u u)
    (m f : E n → ℝ) (hm : ContDiff ℝ 2 m) (hm0 : 0 < m 0) (hf : ContDiff ℝ 3 f) :
    ∃ r : ℝ, 0 < r ∧ ∃ C ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      |2 / ξ ^ 2 * (f 0 - (∫ v, CTG.CurvedLB.kw (fun v => rDist G v ^ 2)
            (fun v => m v * Real.sqrt (Matrix.det (mat (G v)))) r ξ v * f v)
          / ∫ v, CTG.CurvedLB.kw (fun v => rDist G v ^ 2)
            (fun v => m v * Real.sqrt (Matrix.det (mat (G v)))) r ξ v)
        + (lapB G f 0 + 2 * ∑ i, ∑ j, (mat (G 0))⁻¹ i j * fderiv ℝ f 0 (ev i)
            * (fderiv ℝ m 0 (ev j) / m 0))| ≤ C * ξ := by
  rw [rDist_eq_dG G hG.continuous]
  exact CTG.CurvedSmooth.curved_LB_smooth hn G hG hsym hc0 hpos m f hm hm0 hf

open CTG.DistExpansion in
/-- Along a `C¹` path, if `G ≥ c₀‖·‖²` everywhere, the length controls the displacement:
`√c₀ ‖γ t‖ ≤ len G γ` for `t ∈ [0,1]` (with `γ 0 = 0`). -/
theorem norm_le_len (G : E n → Bil n) (hGc : Continuous G) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ x w, c0 * ‖w‖ ^ 2 ≤ G x w w) {γ : ℝ → E n} (hγ : ContDiff ℝ 1 γ) (h0 : γ 0 = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : √c0 * ‖γ t‖ ≤ len G γ := by
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hint := integrand_cont hGc hγ
  have hFTC : ∫ s in (0 : ℝ)..t, deriv γ s = γ t - γ 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun s _ => hdiff s)
      (hd.intervalIntegrable _ _)
  have hpt : ∀ s, √c0 * ‖deriv γ s‖ ≤ √(G (γ s) (deriv γ s) (deriv γ s)) := fun s => by
    rw [← Real.sqrt_sq (norm_nonneg (deriv γ s)), ← Real.sqrt_mul hc0.le]
    exact Real.sqrt_le_sqrt (hpos _ _)
  calc √c0 * ‖γ t‖ = √c0 * ‖∫ s in (0 : ℝ)..t, deriv γ s‖ := by rw [hFTC, h0, sub_zero]
    _ ≤ √c0 * ∫ s in (0 : ℝ)..t, ‖deriv γ s‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.1)
          (Real.sqrt_nonneg _)
    _ = ∫ s in (0 : ℝ)..t, √c0 * ‖deriv γ s‖ := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ s in (0 : ℝ)..t, √(G (γ s) (deriv γ s) (deriv γ s)) :=
        intervalIntegral.integral_mono_on ht.1 ((continuous_const.mul hd.norm).intervalIntegrable _ _)
          (hint.intervalIntegrable _ _) (fun s _ => hpt s)
    _ ≤ len G γ := by
        unfold len
        exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun s => Real.sqrt_nonneg _) (hint.intervalIntegrable _ _)

open CTG.DistExpansion in
/-- One direction of locality. -/
theorem dG_le_of_agree (G1 G2 : E n → Bil n) (hG2c : Continuous G2) {R : ℝ}
    (hagree : ∀ x, ‖x‖ < R → G1 x = G2 x) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos2 : ∀ x w, c0 * ‖w‖ ^ 2 ≤ G2 x w w) {v : E n}
    (hsmall : dG G2 v < √c0 * R) : dG G1 v ≤ dG G2 v := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (paths_nonempty (G := G2) v) (lt_min hr hsmall)
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < R := fun t ht => by
    have h1 := norm_le_len G2 hG2c hc0 hpos2 hγ.1 hγ.2.1 ht
    have h2 : √c0 * ‖γ t‖ < √c0 * R := h1.trans_lt (hlt.trans_le (min_le_right _ _))
    exact lt_of_mul_lt_mul_left h2 (Real.sqrt_nonneg _)
  have heq : len G1 γ = len G2 γ := by
    unfold len
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hagree _ (hin t ht)]
  calc dG G1 v ≤ len G1 γ := dG_le G1 hγ
    _ = len G2 γ := heq
    _ < r := hlt.trans_le (min_le_left _ _)

open CTG.DistExpansion in
/-- An upper bound for `dG` near `0` by the straight segment. -/
theorem dG_le_line (G : E n → Bil n) (hGc : Continuous G) {R K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ x, ‖x‖ ≤ R → ‖G x‖ ≤ K) {v : E n} (hv : ‖v‖ ≤ R) :
    dG G v ≤ √K * ‖v‖ := by
  refine (dG_le G (line_mem v)).trans ?_
  unfold len
  have hpt : ∀ t ∈ uIcc (0 : ℝ) 1, √(G ((fun t : ℝ => t • v) t) (deriv (fun t : ℝ => t • v) t)
      (deriv (fun t : ℝ => t • v) t)) ≤ √K * ‖v‖ := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    rw [line_deriv]
    have htv : ‖t • v‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv
    have h1 : G (t • v) v v ≤ K * ‖v‖ ^ 2 := by
      have := bil_le (G (t • v)) v v
      calc G (t • v) v v ≤ ‖G (t • v)‖ * ‖v‖ * ‖v‖ := (le_abs_self _).trans this
        _ ≤ K * ‖v‖ * ‖v‖ := by gcongr; exact hbd _ htv
        _ = K * ‖v‖ ^ 2 := by ring
    calc √(G (t • v) v v) ≤ √(K * ‖v‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = √K * ‖v‖ := by rw [Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg v)]
  calc ∫ t in (0 : ℝ)..1, √(G ((fun t : ℝ => t • v) t) (deriv (fun t : ℝ => t • v) t)
        (deriv (fun t : ℝ => t • v) t)) ≤ ∫ t in (0 : ℝ)..1, √K * ‖v‖ :=
        intervalIntegral.integral_mono_on zero_le_one
          ((integrand_cont hGc (line_mem v).1).intervalIntegrable 0 1) intervalIntegrable_const
          (fun t ht => hpt t (by rw [uIcc_of_le zero_le_one]; exact ht))
    _ = √K * ‖v‖ := by simp

/-- A bound for a continuous field on a closed ball. -/
theorem field_bound (G : E n → Bil n) (hGc : Continuous G) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ x, ‖x‖ ≤ R → ‖G x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn (f := G)
    (by exact hGc.continuousOn)
  refine ⟨max K 0, le_max_right _ _, fun x hx => (hK x ?_).trans (le_max_left _ _)⟩
  rwa [Metric.mem_closedBall, dist_zero_right]

open CTG.DistExpansion in
/-- **Locality of the distance near `0`.** Two continuous fields that agree on the open ball
`‖x‖ < R` and are both uniformly positive (`c₀‖w‖² ≤ G_i x w w` for ALL x) have the same distance
from `0` to every `v` with `‖v‖ ≤ r₀`. -/
theorem dG_local (G1 G2 : E n → Bil n) (hG1c : Continuous G1) (hG2c : Continuous G2) {R : ℝ}
    (hR : 0 < R) (hagree : ∀ x, ‖x‖ < R → G1 x = G2 x) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos1 : ∀ x w, c0 * ‖w‖ ^ 2 ≤ G1 x w w) (hpos2 : ∀ x w, c0 * ‖w‖ ^ 2 ≤ G2 x w w) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ v : E n, ‖v‖ ≤ r0 → dG G1 v = dG G2 v := by
  obtain ⟨K1, hK1, hb1⟩ := field_bound G1 hG1c R
  obtain ⟨K2, hK2, hb2⟩ := field_bound G2 hG2c R
  have hs := Real.sqrt_pos.2 hc0
  set S := √K1 + √K2 + 1 with hS
  have hS0 : 0 < S := by positivity
  refine ⟨min R (√c0 * R / (2 * S)), lt_min hR (by positivity), fun v hv => ?_⟩
  have hvR : ‖v‖ ≤ R := hv.trans (min_le_left _ _)
  have hv2 : ‖v‖ ≤ √c0 * R / (2 * S) := hv.trans (min_le_right _ _)
  have hkey : ∀ K, 0 ≤ K → √K ≤ S → √K * ‖v‖ < √c0 * R := fun K hK hKS => by
    have h1 : √K * ‖v‖ ≤ S * (√c0 * R / (2 * S)) :=
      mul_le_mul hKS hv2 (norm_nonneg v) hS0.le
    have h2 : S * (√c0 * R / (2 * S)) = √c0 * R / 2 := by field_simp
    have h3 : 0 < √c0 * R := by positivity
    linarith
  have hS1 : √K1 ≤ S := by rw [hS]; linarith [Real.sqrt_nonneg K2]
  have hS2 : √K2 ≤ S := by rw [hS]; linarith [Real.sqrt_nonneg K1]
  apply le_antisymm
  · exact dG_le_of_agree G1 G2 hG2c hagree hc0 hpos2
      ((dG_le_line G2 hG2c hK2 hb2 hvR).trans_lt (hkey K2 hK2 hS2))
  · exact dG_le_of_agree G2 G1 hG1c (fun x hx => (hagree x hx).symm) hc0 hpos1
      ((dG_le_line G1 hG1c hK1 hb1 hvR).trans_lt (hkey K1 hK1 hS1))


end CTG.DistLink
