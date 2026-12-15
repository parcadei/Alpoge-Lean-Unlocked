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

private theorem square_corner_bounds_of_eventual_dist_le {w w' : S.local_approximation_bound} {e : ℕ × Nat.Primes →
    ℝ} (he : e =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.prime_scale_filter, dist (w p) (w' p) ≤ e p) : S.SquareCornerBounds w w' := by
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [h, isLittleO_iff.1 he hc] with p hp hp'
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans ((Real.le_norm_self _).trans hp')

theorem square_bounds_translate {w₁ w₂ v₁ v₂ : S.local_approximation_bound} (h : S.SquareCornerBounds w₁ w₂) (h' : S.SquareCornerBounds v₁ v₂) :
    S.SquareCornerBounds (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  square_corner_bounds_of_eventual_dist_le (IsLittleO.add h h') (.of_forall fun _ => dist_translate_scaled_sum _ _ _ _)

theorem square_corner_bounds_specialization {Z : Unit → prime_residue_family} {E E'} (h : R.prime_power_residue_family_condition Z E) (h' : R.prime_power_residue_family_condition Z E') (a) :
    S.SquareCornerBounds (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have lim := ((prime_error_difference_tendsto_zero h h').sqrt.const_mul (4 * ∑ j, (a ((), j) : ℝ)))
  rw [Real.sqrt_zero, mul_zero] at lim
  refine square_corner_bounds_of_eventual_dist_le (((isLittleO_one_iff ℝ).2 lim).mul_isBigO (isBigO_refl (fun p => (S.lam p.1 :
      ℝ)) _)
    |>.congr_right fun _ => one_mul _) ?_
  filter_upwards [S.moment_bounds_of_normalization, h.1, h'.1] with p hz u u'
  refine (hz.mod (E p ()) (E' p ()) a (uniform_single_coordinate u) (uniform_single_coordinate u')).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)}

theorem bilinear_sum_inner_bound (hE : ∀ᶠ p in R.prime_scale_filter, siegel_uniformization_1 fun ω α => E p α ω) (a b) :
    Tendsto (fun p => MetricCone.matrix_family_bilinear_form (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.prime_scale_filter
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * sum_100 σ R.n S.κ x y * b y)) := by
  have sum (κ : ℝ) : ∑ x, ∑ y, (a x : ℝ) * sum_100 σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * sum_100 σ R.n 1 x y * b y) * κ := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [exists_nonzero_eval_factor σ R.n κ x y]
    ring
  rw [sum S.κ]
  refine ((S.limit_value.comp R.tendsto_fst_ultrafilter).const_mul _).congr' ?_
  filter_upwards [S.moment_bounds_of_normalization, hE] with p hz u
  rw [Function.comp_apply, hz.gram _ a b u, sum (S.valuation_specialization_of_integral_generator p.1), mul_div_assoc]

theorem eventually_lambda_pos : ∀ᶠ p in R.prime_scale_filter, (0 : ℝ) < S.lam p.1 :=
  ((RealScaleEstimates.tendsto_lambda_at_top_1 S).comp R.tendsto_fst_ultrafilter).eventually_gt_atTop 0

theorem eventually_norm_le_scale (hE : ∀ᶠ p in R.prime_scale_filter, siegel_uniformization_1 fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.prime_scale_filter, MetricCone.isi_100 (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  set L := ∑ x, ∑ y, (a x : ℝ) * sum_100 σ R.n S.κ x y * a y
  refine ⟨√(L + 1), ?_⟩
  filter_upwards [(bilinear_sum_inner_bound hE a a).eventually (gt_mem_nhds (lt_add_one L)), eventually_lambda_pos (S :=
      S)]
    with p hp pos
  rw [div_lt_iff₀ (pow_pos pos 2), MetricCone.matrix_family_bilinear_form, dist_self] at hp
  have one : 0 ≤ L + 1 := by nlinarith [sq_nonneg (MetricCone.isi_100 (S.ζ p (E p) a)), pow_pos pos 2]
  refine (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt one]
  linarith

theorem exists_limit_model_of_coprime_sequences {y : ℕ → S.A.M.F} (adm : S.SmallRangeSequence y) (hE : ∀ᶠ p in R.prime_scale_filter,
    siegel_uniformization_1 fun ω α => E p α ω) {a}
    (mab_100 : S.SquareCornerBounds (fun p => S.A.map_105 p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X,
        S.SubmoduleLimitModel y x.1 := by
  obtain ⟨c, hc⟩ := eventually_norm_le_scale (S := S) hE a
  have close (ε : ℝ) (hε : 0 < ε) := exists_prime_dvd_of_abs_lt_one (hc.and ((isLittleO_iff.1 mab_100 hε).and
    ((eventually_lambda_pos (S := S)).and (S.moment_bounds_of_normalization.and hE))))
  obtain ⟨x, rep⟩ := adm.differential_cover_transform ⟨c + 1, (close 1 one_pos).mono fun i ⟨P, hn, hd, _⟩ => by
    rw [← DenseRationalPlaceSystem.integrality_test_map_residue P, add_mul, one_mul]
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hd
    exact (dist_triangle _ (S.ζ (i, P) (E (i, P)) a) 0).trans (by unfold MetricCone.isi_100 at hn; linarith)⟩
  refine ⟨⟨x, rep.inertia_action_of_finite_order fun ε hε => ?_⟩, rep⟩
  set A : ℝ≥0 := (4 * c ^ 2 / ε).toNNReal + 1
  have hA : (0 : ℝ) < A := by positivity
  have exi_138 : 2 * c ^ 2 / A ≤ ε / 2 := by
    have : 4 * c ^ 2 / ε ≤ A := by
      simp only [A, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal']
      linarith [le_max_left (4 * c ^ 2 / ε) 0]
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hA]
    linarith
  refine ⟨A, (close (ε / 4) (by positivity)).mono fun i ⟨P, hn, hd, pos, hz, u⟩ => ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg pos.le] at hd
  rw [Mri_100.distance_to_transform_independent_of_base (DenseRationalPlaceSystem.residue_map_preserves_level P (y i)).symm]
  have tail := scaled_approximation_dist_bound hz u a (A := A) (t :=
      S.lam i) (by exact_mod_cast hA) (by exact_mod_cast pos)
    (by rw [NNReal.coe_natCast]; exact hn)
  rw [NNReal.coe_natCast] at tail
  have := mul_le_mul_of_nonneg_right exi_138 pos.le
  linarith [approximation_dist_le_triangle (S.A.map_105 P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)]

end Ari_102.number_field_zeta_condition.PrimeResidueDistribution
