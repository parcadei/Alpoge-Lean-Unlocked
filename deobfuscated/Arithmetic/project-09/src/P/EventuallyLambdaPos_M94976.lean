module

public import P.MatrixBoundsOfEntrywiseApprox_M56830
public import P.TendstoLogPrimeRatioZero_M38983
public import P.UniformSingleCoordinate_M91281
import P.EventuallyOneLeScale_M11041
import P.RepresentsUltralimitScalarAction_M58294

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeResidueDistribution
open MetricCone
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem square_bounds_translate {w₁ w₂ v₁ v₂ : S.local_approximation_bound} (h : S.SquareCornerBounds w₁ w₂) (h' : S.SquareCornerBounds v₁ v₂) :
    S.SquareCornerBounds (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((MetricCone.dist_translate_scaled_sum _ _ _ _).trans (le_abs_self _)))) (h.add h')

theorem square_corner_bounds_specialization {Z : Unit → prime_residue_family} {E E'} (h : R.prime_power_residue_family_condition Z E) (h' : R.prime_power_residue_family_condition Z E') (a) :
    S.SquareCornerBounds (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(PrimeLocalAnalysis.H fun ω => E p () ω - E' p () ω)) =o[R.prime_scale_filter] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (prime_error_difference_tendsto_zero h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.prime_scale_filter).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.moment_bounds_of_normalization, h.1, h'.1] with p hζ hE hle_121
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (uniform_single_coordinate hE) (uniform_single_coordinate hle_121)).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)}

theorem bilinear_sum_inner_bound (hE : ∀ᶠ p in R.prime_scale_filter, siegel_uniformization_1 fun ω α => E p α ω) (a b) :
    Tendsto (fun p => MetricCone.matrix_family_bilinear_form (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.prime_scale_filter
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * sum_100 σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * sum_100 σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * sum_100 σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, exists_nonzero_eval_factor σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.limit_value.comp R.tendsto_fst_ultrafilter).const_mul _).congr' ?_
  filter_upwards [S.moment_bounds_of_normalization, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.valuation_specialization_of_integral_generator p.1), mul_div_assoc, Function.comp_apply]

theorem eventually_lambda_pos : ∀ᶠ p in R.prime_scale_filter, (0 : ℝ) < S.lam p.1 :=
  (R.tendsto_fst_ultrafilter.eventually (RealScaleEstimates.eventually_one_le_scale_1 S)).mono fun _ h => one_pos.trans_le h

theorem eventually_norm_le_scale (hE : ∀ᶠ p in R.prime_scale_filter, siegel_uniformization_1 fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.prime_scale_filter, MetricCone.isi_100 (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * sum_100 σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(bilinear_sum_inner_bound hE a a).eventually_le_const (lt_add_one _), eventually_lambda_pos (S := S)] with p hp pos
  rw [MetricCone.pairing_self_eq_norm_sq, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

theorem exists_limit_model_of_coprime_sequences {y : ℕ → S.A.M.F} (adm : S.SmallRangeSequence y) (hE : ∀ᶠ p in R.prime_scale_filter, siegel_uniformization_1 fun ω α => E p α ω) {a}
    (mab_100 : S.SquareCornerBounds (fun p => S.A.map_105 p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.SubmoduleLimitModel y x.1 := by
  obtain ⟨c, hc⟩ := eventually_norm_le_scale (S := S) hE a
  obtain ⟨x, rep⟩ := adm.differential_cover_transform ⟨1 + c, by
    filter_upwards [exists_prime_dvd_of_abs_lt_one (hc.and (mab_100.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← DenseRationalPlaceSystem.integrality_test_map_residue P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.inertia_action_of_finite_order fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [exists_prime_dvd_of_abs_lt_one ((S.moment_bounds_of_normalization.and hE).and
    ((hc.and (mab_100.def (show 0 < ε / 3 by positivity))).and (eventually_lambda_pos (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := scaled_approximation_dist_bound hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := approximation_dist_le_triangle (S.A.map_105 P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [Mri_100.distance_to_transform_independent_of_base (DenseRationalPlaceSystem.residue_map_preserves_level P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith

end Ari_102.number_field_zeta_condition.PrimeResidueDistribution
