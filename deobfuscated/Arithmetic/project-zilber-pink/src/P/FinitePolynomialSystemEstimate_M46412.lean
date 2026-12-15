module
public import P.GaloisFamilySizeEstimate_M20245
public import P.LogOneAddLeSq_M94501
public import P.RationalPointDistanceBound_M63388
public import P.OrderScaleEstimate_M43611
public import P.ConjugateIntegerTranslate_M31442
public import P.NonnegOfInvariantApproximation_M68529
public import P.EqZeroOfDerivationRelation_M87397
public import P.IntegrableCompStep_M80470

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisPrimeMeasure
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]

def eventually_plane_integral_estimate {c c₁ : ℕ} (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) (hcc : c₁ ≤ c) (hY : 0 ≤ sc.Y)
    (h_mem_2083 : 1 ≤ g.β * sc.T) (hT : 1 ≤ sc.T) : NumberFieldScaleData w sc g c₁ σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100 :=
  { integer_index_set with
    uniform_power_bounds := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 hcc) (pow_nonneg hY _))
      (integer_index_set.uniform_power_bounds γ).1, (integer_index_set.uniform_power_bounds γ).2⟩
    index_bounds := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hcc) (Nat.cast_nonneg _)) integer_index_set.index_bounds.1,
      integer_index_set.index_bounds.2⟩ }

def scale_data_of_finite_set {c c₁ : ℕ} {integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100} {hcc : c₁ ≤ c} {hY : 0 ≤ sc.Y}
    {h_mem_2083 : 1 ≤ g.β * sc.T} {hT : 1 ≤ sc.T} {F : Finset (𝓞 L)} (scalar_extension_condition_1 : PairedUltrafilterData (eventually_plane_integral_estimate integer_index_set hcc hY h_mem_2083 hT) F) :
    PairedUltrafilterData integer_index_set F :=
  { scalar_extension_condition_1 with }

end GaloisPrimeMeasure

theorem finite_polynomial_system_estimate (hH : galois_field_measure_condition L) : galois_field_bound L := by
  classical
  obtain ⟨c₁, hc₁⟩ := galois_family_size_estimate hH
  refine ⟨max c₁ 1000, ?_⟩
  intro w sc g h_loc_2028 σ₀ σ₁ _ _ _ _ h_arg_11094 h_arg_10458 _ _ _ _ N _ Alg_100 _ integer_index_set p hpT lo hi h_le_6179 hlh h_le_7013 h_loc_12721 h_mem_156 u u' hu hu'
    h_le_3400 h_arg_4719 V₀ V₀' h_ne_zero_1096 h_arg_4087 h_arg_528 h_arg_13932 x x' hx hx'
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_8613 : sc.T ^ (max c₁ 1000) ≤ g.β := h_loc_2028.1.2.2.2.1
  have h_le_3295 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_le_8613
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_le_8613
  have h_loc_8098 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_mem_1528 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := indexed_polynomial_family_parameter_condition.sum_weights_of_support_subset sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.exists_computable_growth_exponent P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  obtain ⟨h_arg_3754⟩ := hc₁ w sc g (FlatUltrafilterModel.ball_scale_condition.mono w (le_max_left _ _) h_loc_2028) σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100
    (GaloisPrimeMeasure.eventually_plane_integral_estimate integer_index_set (le_max_left _ _) h_mem_1528 h_loc_8098 pol_110) {integer_index_set.τ • u, integer_index_set.τ • u'} Finset.card_le_two
  let scalar_extension_condition_1 : PairedUltrafilterData integer_index_set {integer_index_set.τ • u, integer_index_set.τ • u'} := GaloisPrimeMeasure.scale_data_of_finite_set h_arg_3754
  clear hc₁ hH
  have h_le_498 : sc.T ^ 60 ≤ (scalar_extension_condition_1.k : ℝ) := by rw [scalar_extension_condition_1.hk]; exact Nat.le_ceil _
  have valuation_condition_of_analytic_hypotheses : 2 ≤ scalar_extension_condition_1.k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ pol_110 (by norm_num)
    have : (2 : ℝ) ≤ scalar_extension_condition_1.k := by linarith
    exact_mod_cast this
  have h_loc_5363 : ∀ v, integer_index_set.τ • u ≠ ((scalar_extension_condition_1.cN v : ℤ) : 𝓞 L) := fun v h => scalar_extension_condition_1.placewise_bound v (h ▸ by simp)
  have h_ne_31 : ∀ v, integer_index_set.τ • u' ≠ ((scalar_extension_condition_1.cN v : ℤ) : 𝓞 L) := fun v h => scalar_extension_condition_1.placewise_bound v (h ▸ by simp)
  have h_loc_3903 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have exists_normalized_moment_derivative := scalar_extension_condition_1.fixed_point_eq u h_loc_5363 (h_le_3400.trans h_loc_3903) V₀ h_ne_zero_1096 h_arg_528 x hx
  have has_deriv_at_linear_mul_difference := scalar_extension_condition_1.fixed_point_eq u' h_ne_31 (h_arg_4719.trans h_loc_3903) V₀' h_arg_4087 h_arg_13932 x' hx'
  have residue_pair_value_1 : ∀ a : 𝓞 L, (∀ v, a ≠ ((scalar_extension_condition_1.cN v : ℤ) : 𝓞 L)) → scalar_extension_condition_1.D.uniform_polynomial_criterion (algebraMap (𝓞 L) L a, 1) := by
    intro a ha
    refine ⟨by simp [Prod.ext_iff], fun v wed_100 => ha v ?_⟩
    have h_loc_19828 : scalar_extension_condition_1.D.g v 0 0 = 1 := by rw [scalar_extension_condition_1.hg]; simp [toF, weighted_incidence_operator]
    have hei_103 : scalar_extension_condition_1.D.g v 0 1 = -algebraMap (𝓞 L) L ((scalar_extension_condition_1.cN v : ℤ) : 𝓞 L) := by rw [scalar_extension_condition_1.hg]; simp [toF, weighted_incidence_operator]
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials] at wed_100
    rw [h_loc_19828, hei_103] at wed_100
    have h2 : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L ((scalar_extension_condition_1.cN v : ℤ) : 𝓞 L) := by linear_combination wed_100
    exact FaithfulSMul.algebraMap_injective (𝓞 L) L h2
  have h_ne_zero_489 : integer_index_set.τ • u - integer_index_set.τ • u' ∈ p.1.pol_102 := by
    rw [Pair.pol_102, RingHom.mem_ker, map_sub, hu, hu', sub_zero]
  obtain ⟨period_lattice_transform, h_arg_1479⟩ : ∃ period_lattice_transform : ℕ, period_lattice_transform = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have h_le_8580 : 1 ≤ g.β / sc.T ^ 10 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ pol_110 (by norm_num)) h_le_3295
  have h_le_677 : g.β / sc.T ^ 10 ≤ period_lattice_transform := h_arg_1479 ▸ Nat.le_ceil _
  have h_loc_23630 : (period_lattice_transform : ℝ) ≤ g.β / sc.T ^ 10 + 1 := h_arg_1479 ▸ (Nat.ceil_lt_add_one (by linarith only [h_le_8580])).le
  have h_loc_3709 : 1 ≤ period_lattice_transform := by
    have : (1 : ℝ) ≤ period_lattice_transform := by linarith only [h_le_677, h_le_8580]
    exact_mod_cast this
  have pairing_sub_left := PrimeIdealModel.rational_point_distance_bound (w.eval_sum_elim_eq_algebra_map_mul p) (w.res p) scalar_extension_condition_1.D valuation_condition_of_analytic_hypotheses (R₀ := integer_index_set.R₀) (fun v => (scalar_extension_condition_1.hR v).le) h_loc_3709 h_ne_zero_489
    (residue_pair_value_1 _ h_loc_5363) (residue_pair_value_1 _ h_ne_31)
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.prop.ne_zero⟩
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.prop⟩
  have h_loc_12190 : ∀ n : ℤ, integer_index_set.τ • (n : 𝓞 L) = n := fun n =>
    map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) integer_index_set.τ) n
  have h_loc_11078 : ∀ n : ℤ, p.1.ι (n : 𝓞 L) = n := fun n => map_intCast _ _
  let ul : ZMod (p.1.P : ℕ) → 𝓞 L := fun v => (((v.val : ℕ) : ℤ) : 𝓞 L)
  have hul : Function.Injective fun v => p.1.ι (integer_index_set.τ • ul v) := by
    intro v v' h
    simp only [ul] at h
    rw [h_loc_12190, h_loc_12190, h_loc_11078, h_loc_11078] at h
    push_cast at h
    have h' : algebraMap (ZMod (p.1.P : ℕ)) (prime_field_alg_closure p.1.P) v = algebraMap (ZMod (p.1.P : ℕ)) (prime_field_alg_closure p.1.P) v' := by
      rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val v', map_natCast, map_natCast]
      exact h
    exact (algebraMap (ZMod (p.1.P : ℕ)) (prime_field_alg_closure p.1.P)).injective h'
  have h_ne_174 : ∀ v v', integer_index_set.τ • ul v ≠ ((scalar_extension_condition_1.cN v' : ℤ) : 𝓞 L) := by
    intro v v' h
    rw [h_loc_12190] at h
    have h2 : (((v.val : ℕ) : ℤ) : L) = ((scalar_extension_condition_1.cN v' : ℤ) : L) := by
      have := congrArg (algebraMap (𝓞 L) L) h
      rwa [map_intCast, map_intCast] at this
    have h3 : ((v.val : ℕ) : ℤ) = scalar_extension_condition_1.cN v' := by exact_mod_cast h2
    have := (scalar_extension_condition_1.place_bounds v').2
    omega
  have h_loc_8286 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
    intro v
    have h2 : (v.val : ℝ) ≤ sc.T := le_trans (by exact_mod_cast (ZMod.val_lt v).le) hpT
    have h3 : sc.T ≤ sc.T ^ 62 := le_self_pow₀ pol_110 (by norm_num)
    show NumberField.house ((((v.val : ℕ) : ℤ) : 𝓞 L) : L) ≤ _
    generalize v.val = m at h2 ⊢
    rw [show ((((m : ℕ) : ℤ) : 𝓞 L) : L) = (((m : ℕ) : ℤ) : L) from map_intCast (algebraMap (𝓞 L) L) _,
      NumberField.house_intCast]
    calc _ = (m : ℝ) := by simp
      _ ≤ sc.T ^ 62 := h2.trans h3
  have h_loc_1740 : ∀ v, thi_100 (fun o => w.conjugate_integer_family 1 (w.galois_translate 1 integer_index_set.X (fun o => ul v * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o)) o ≠
      w.conjugate_integer_family 1 integer_index_set.X o + ul v * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ :=
    fun v => GaloisPrimeMeasure.conjugate_integer_translate integer_index_set (le_max_right _ _) hpT (ZMod.val_lt v).le
  have hC : (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) ≤ sc.T := by rw [ZMod.card]; exact hpT
  have h_mem_1936 : hi / lo ≤ (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) * (1 - 1 / sc.T) := by
    rw [ZMod.card]; exact h_loc_12721
  have h_loc_5865 := injective_residue_family_bound scalar_extension_condition_1 (le_max_right _ _) h_loc_2028 p hC ul hul h_ne_174 h_loc_8286 h_loc_1740 h_le_6179 hlh h_le_7013 h_mem_156 h_mem_1936 0 period_lattice_transform
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (p.1.ι (integer_index_set.τ • ul 0) : OnePoint (prime_field_alg_closure p.1.P)) = (p.1.ι (integer_index_set.τ • u) : OnePoint (prime_field_alg_closure p.1.P)) := by
    rw [hu]; simp [ul, h_loc_12190, h_loc_11078]
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at h_loc_5865
  have h_loc_13880 : (integer_index_set.R₀ : ℝ) ≤ 3 * g.β * sc.T ^ 6 := by
    have h_le_7560 : 0 ≤ integer_index_set.fin_100 := le_trans (by linarith) integer_index_set.beta_le_mul
    have h0 : 0 ≤ 2 * integer_index_set.fin_100 * sc.T ^ 4 := by positivity
    have h1 : (integer_index_set.R₀ : ℝ) ≤ 2 * integer_index_set.fin_100 * sc.T ^ 4 + 5 := by
      unfold NumberFieldScaleData.R₀
      push_cast
      have := Nat.ceil_lt_add_one h0
      linarith
    have h2 : 2 * integer_index_set.fin_100 * sc.T ^ 4 ≤ 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 := by
      gcongr
      exact integer_index_set.le_scaled_bound
    have h3 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ pol_110 (by norm_num)
    have h4 : sc.T ^ 6 ≤ g.β * sc.T ^ 6 := le_mul_of_one_le_left (by positivity) h_le_1699
    have h5 : 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 = 2 * (g.β * sc.T ^ 6) := by ring
    linarith
  have hnum := GaloisPrimeMeasure.order_scale_estimate hT h_le_3295 h_le_498 h_le_677 h_loc_23630 (Nat.cast_nonneg _) h_loc_13880
    ((w.res p).neighborhood_value_nonneg _ _ _) h_loc_5865
  have h_loc_13874 : dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((scalar_extension_condition_1.k : ℝ≥0)⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((integer_index_set.τ • u : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation))
      ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((scalar_extension_condition_1.k : ℝ≥0)⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((integer_index_set.τ • u' : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation)) ≤
      √(4 * (8 * period_lattice_transform * integer_index_set.R₀ + 4 * (integer_index_set.R₀ + 1) *
        (w.res p).valuation_neighborhood_condition scalar_extension_condition_1.D.exi_107 (p.1.ι (integer_index_set.τ • u) : OnePoint (prime_field_alg_closure p.1.P)) period_lattice_transform / (period_lattice_transform * scalar_extension_condition_1.k) + 20 * (integer_index_set.R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt pairing_sub_left)
  have e1 : dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (integer_index_set.fin_100.toNNReal • x))
      ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((scalar_extension_condition_1.k : ℝ≥0)⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((integer_index_set.τ • u : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation)) ≤ g.β / sc.T ^ 9 :=
    (Ari_102.Place_1.dist_fixed_tripotent_le (w.exists_alg_closed_valuation_extension p) _ _).trans ((dist_comm _ _).le.trans exists_normalized_moment_derivative)
  have e2 : dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((scalar_extension_condition_1.k : ℝ≥0)⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((integer_index_set.τ • u' : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation))
      ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (integer_index_set.fin_100.toNNReal • x')) ≤ g.β / sc.T ^ 9 :=
    (Ari_102.Place_1.dist_fixed_tripotent_le (w.exists_alg_closed_valuation_extension p) _ _).trans has_deriv_at_linear_mul_difference
  calc dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (integer_index_set.fin_100.toNNReal • x)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (integer_index_set.fin_100.toNNReal • x'))
      ≤ dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (integer_index_set.fin_100.toNNReal • x))
          ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((scalar_extension_condition_1.k : ℝ≥0)⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((integer_index_set.τ • u : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation)) +
        dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((scalar_extension_condition_1.k : ℝ≥0)⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((integer_index_set.τ • u : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation))
          ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((scalar_extension_condition_1.k : ℝ≥0)⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((integer_index_set.τ • u' : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation)) +
        dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((scalar_extension_condition_1.k : ℝ≥0)⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((integer_index_set.τ • u' : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation))
          ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (integer_index_set.fin_100.toNNReal • x')) := dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by linarith

end com_125.Field.Quantitative_1
