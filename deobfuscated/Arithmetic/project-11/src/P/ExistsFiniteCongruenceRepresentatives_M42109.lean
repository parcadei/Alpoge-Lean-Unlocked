import P.UltrascaleBounds_M74046
import P.FilteredGeneratorVanishing_M46515

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem is_unit_prime_mod_prime_pow {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) :=
  (ZMod.isUnit_iff_coprime _ _).2 <|
    ((Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)).pow_right k

theorem level_prime_configuration (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    (R : PrimeMeasureConfiguration K dep τ) (q : Nat.Primes) (m : ℕ) (g : configuration_permutation_subgroup)
    (hoff : residue_family_comparison_1 (permute_configuration_1 g R.Z) (induced_residue_map (truncated_geometric_transform K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π
        / 4)) :
    PrimeConfigurations.residue_measure_comparison K.level R.I R.valuation_comparison_of_linear_forms g⁻¹ (10 * K.π) 1 := by
  set u : ℤ := ((q : ℕ) : ℤ) ^ m
  set L : NormalizedWeightCoordinates dep → residue_measure :=
      fun β ω => induced_residue_map (truncated_geometric_transform K dep τ u) R.Z (lift_weight_coordinate K dep τ β) ω
  have hπ : 0 < K.π := h.analytic_component_size.1
  obtain ⟨B, hB, szp_100⟩ := (LevelParameters.smooth_homogeneous_pair h (g := 1) (Z' := R.Z ∘ Sum.inr)
    (finite_type_bound_1 R.Z (tagged_coordinate_weight K dep) 0 R.finite_index_condition_3 Function.Embedding.inr)
    (fun α => (tagged_coordinate_size_and_weight h (.inr α)).2) (coordinate_card_bounds h hs).2.2).1
  have h_loc_3077 : residue_family_comparison_1 L (permute_configuration_1 g R.valuation_comparison_of_linear_forms) (K.π / 4) :=
    residue_family_comparison_symm _ _ _ (residue_measure_lower_bound_holds _ _ _ hoff fun β v => v (lift_weight_coordinate K dep τ β))
  refine ⟨insert q B, ?_, fun P hP h_loc_24806 => ?_⟩
  · have : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have h_loc_3991 : P ≠ q := fun e => h_loc_24806 (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, h_loc_16118⟩ := szp_100 P hP fun h => h_loc_24806 (Finset.mem_insert_of_mem h)
  obtain ⟨E, hE, hind⟩ := (PrimeConfigurations.prime_condition_of_meromorphic_1 auxiliary_arithmetic_condition_holds residue_bound_1
      meromorphic_valuation_condition_2.valuation_norm_condition_holds).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.depends_on_right α) R.disjoint_span_image_1 h_loc_16118
  let U := (is_unit_prime_mod_prime_pow h_loc_3991 n).unit ^ m
  let f : FilteredNilpotentGenerators dep → (prime_residue_space_1 K dep → ℤ) → ℤ := fun β => (paired_generator_evaluation hs u β).choose
  let Y : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I → prime_residue_space_1 K dep → ℤ :=
    fun c x => R.Z (.inl x) (exists_countable_compatible_extension R.I c)
  let w : NormalizedWeightCoordinates dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α =>
    if α.2 then 1 else U ^ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain α.1)
  let s : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I → NormalizedWeightCoordinates dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I →
      (NormalizedWeightCoordinates dep → ZMod ((P : ℕ) ^ n)) ≃ (NormalizedWeightCoordinates dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := PrimeLocalAnalysis.Indep.finite_polynomial_system_estimate hE.1 hind e
  let E₁ : NormalizedWeightCoordinates dep → characteristic_locus → ZMod ((P : ℕ) ^ n) := fun α ω =>
    e (PrimeLocalAnalysis.fin_110 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY : Y (PrimeLocalAnalysis.fin_110 R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => PrimeLocalAnalysis.FiniteMeasureModels.apply_extension_projection (R.left_depends_on_primes x) ω
      change s (PrimeLocalAnalysis.fin_110 R.I ω) (β, false) + (w (β, false) : ZMod ((P : ℕ) ^ n)) *
        E (β, false) ω = _
      simp only [s, w, L, U, induced_residue_map, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (paired_generator_evaluation hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (PrimeLocalAnalysis.fin_110 R.I ω) (β, true) + (w (β, true) : ZMod ((P : ℕ) ^ n)) *
        E (β, true) ω = _
      simp [s, w, L, hω, induced_residue_map, lift_weight_coordinate, truncated_geometric_transform]
  have h_loc_9427 : modular_event_bound ((P : ℕ) ^ n) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_loc_13482 := finite_residue_type_property _ (permute_configuration_1 g R.valuation_comparison_of_linear_forms) E₁ _ (residue_measure_formula _ _ _ E₁ K.π (K.π /
      4) h_loc_9427 h_loc_3077)
    (fun β => (R.finite_index_condition_3.1 (lift_weight_coordinate K dep τ β)).prime_power_lift_condition_reindex g) g⁻¹
  have hlo_120 : permute_configuration_1 g⁻¹ (permute_configuration_1 g R.valuation_comparison_of_linear_forms) = R.valuation_comparison_of_linear_forms := by
    funext β
    change prime_power_lift_condition_reindex (g⁻¹ * g) (R.valuation_comparison_of_linear_forms β) = R.valuation_comparison_of_linear_forms β
    rw [inv_mul_cancel]
    rfl
  rw [hlo_120] at h_loc_13482
  refine ⟨fun α => prime_power_lift_condition_reindex g⁻¹ (E₁ α), finite_residue_measure_estimate _ _ _ _ _ h_loc_13482 (by linarith), ?_⟩
  have hfix : (fun ω α => prime_power_lift_condition_reindex g⁻¹⁻¹ (prime_power_lift_condition_reindex g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change prime_power_lift_condition_reindex (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rwa [hfix]

namespace PrimePowerLogWindow
variable {R : PrimeMeasureConfiguration K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem residue_index_log_bounds (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    (hg : PrimePowerLogWindow R q m) (l : ι) :
    τ l * K.J ≤ (m * residue_index_1 K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * residue_index_1 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, hr, hlo, hhi⟩ := residue_index_bounds hs l
  have h_le_4907 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have hr' : (residue_index_1 K τ l : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
  have hQ := h.hundred_mul_pow_le_pow (i := 0) (j := 13) (by norm_num)
  have blo_104 : (K.Q : ℝ) ^ 13 * K.prime_sum_constant_3 = K.J := h.power_mul_prime_sum_constant_eq_target
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    h.cancel_scale_powers K.J (by norm_num)
  have hb' : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.prime_sum_constant_3 :=
    h.geometric_scale_separation h.scale_j_pos.le (by norm_num)
  have hX := h.degree_cost_le_iterate.1
  have hL := h.prime_sum_constant_pos
  rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc]
  have hx0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by nlinarith [hg.lo]
  constructor
  · nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity), mul_le_mul_of_nonneg_left
      (h.q_pow_pos 13).le h_le_4907]
  · nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith : _ ≤ K.prime_sum_constant_3)) hx0 (by positivity)]

private theorem abs_generator_eval_bound (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    (hg : PrimePowerLogWindow R q m) {z : ι → ℤ}
    (hz : integer_vector_congruence K q (fun l => m * residue_index_1 K τ l) z) (β : FilteredNilpotentGenerators dep) :
    |(z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ)| * Real.exp (tagged_coordinate_weight K dep (.inr (β, true)) + K.measure_condition_3) ≤
      Real.exp (tagged_coordinate_weight K dep (lift_weight_coordinate K dep τ (β, false))) := by
  set r := residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
  have hW : tagged_coordinate_weight K dep (lift_weight_coordinate K dep τ (β, false)) = K.scale_parameter + r * K.prime_sum_constant_3 :=
    tagged_coordinate_weight_eq β (residue_index_bounds hs _).2.1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (residue_index_bounds hs _).1
  have hq : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.2 q.2.pos
  have ten_101 : ((q : ℕ) : ℝ) ^ (m * r) ≤ Real.exp (r * K.prime_sum_constant_3) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.degree_cost_le_iterate.1))
      (by positivity : (0 : ℝ) ≤ r)
    linarith
  rw [hW, show tagged_coordinate_weight K dep (.inr (β, true)) = K.measure_condition_3 from rfl]
  calc |(z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ)| * Real.exp (K.measure_condition_3 + K.measure_condition_3)
      ≤ Real.exp (r * K.prime_sum_constant_3) * Real.exp (K.J / (K.Q : ℝ) ^ 12) *
          Real.exp (K.measure_condition_3 + K.measure_condition_3) := by gcongr; exact (hz _).trans (by gcongr)
    _ ≤ Real.exp (K.scale_parameter + r * K.prime_sum_constant_3) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [h.degree_cost_le_iterate.2.2.2.1]

theorem exists_finite_congruence_representatives_1 (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (hg : PrimePowerLogWindow R q m) :
    (∀ l, τ l * K.J ≤ (m * residue_index_1 K τ l : ℕ) * Real.log (q : ℕ) ∧
        (m * residue_index_1 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧
      ∃ mv : (ι → ℤ) → configuration_permutation_subgroup, mv 0 = 1 ∧
        ∀ z, integer_vector_congruence K q (fun l => m * residue_index_1 K τ l) z →
          residue_family_comparison_1 (permute_configuration_1 (mv z) R.Z) (induced_residue_map (residue_parameter_index_perm K dep τ z) R.Z) K.π ∧
            residue_family_comparison_1 (permute_configuration_1 (mv z) R.valuation_comparison_of_linear_forms) (G.exists_fraction_of_adjoin_eq dep z R.valuation_comparison_of_linear_forms) K.π := by
  refine ⟨hg.residue_index_log_bounds h hs, ?_⟩
  have hsep : endpoint_condition (fun β : FilteredNilpotentGenerators dep => lift_weight_coordinate K dep τ (β, false))
      fun β => (.inr (β, true) : residue_data K dep) :=
    ⟨fun β β' e => (Prod.mk.inj (lift_weight_coordinate_injective hs e)).1,
      fun β β' e => Bool.false_ne_true (Prod.mk.inj (lift_weight_coordinate_injective hs e)).2⟩
  have hex : ∀ z, ∃ g : configuration_permutation_subgroup, integer_vector_congruence K q (fun l => m * residue_index_1 K τ l) z →
      residue_family_comparison_1 (permute_configuration_1 g R.Z) (induced_residue_map (residue_parameter_index_perm K dep τ z) R.Z) K.π := fun z => by
    by_cases hz : integer_vector_congruence K q (fun l => m * residue_index_1 K τ l) z
    · obtain ⟨g, hg'⟩ := h.modular_profile_interpolation (fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) hsep hs.card_filtered_generators_le
        R.finite_index_condition_3 (hg.abs_generator_eval_bound h hs hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.analytic_component_size.1])⟩
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key : residue_family_comparison_1 (permute_configuration_1 (if z = 0 then 1 else (hex z).choose) R.Z)
      (induced_residue_map (residue_parameter_index_perm K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e : induced_residue_map (residue_parameter_index_perm K dep τ 0) R.Z = R.Z := by
        funext x ω
        simp [induced_residue_map, residue_parameter_index_perm, weighted_incidence_update]
      rw [e, show permute_configuration_1 1 R.Z = R.Z from rfl]
      simp [residue_family_comparison_1, PrimeLocalAnalysis.thi_100, h.analytic_component_size.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e : G.exists_fraction_of_adjoin_eq dep z R.valuation_comparison_of_linear_forms =
      fun α ω => induced_residue_map (residue_parameter_index_perm K dep τ z) R.Z (lift_weight_coordinate K dep τ α) ω := by
    funext α ω
    have e := congrFun (lift_weight_coordinate_mem_adjoin hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.exists_fraction_of_adjoin_eq, PrimeMeasureConfiguration.valuation_comparison_of_linear_forms, induced_residue_map] using e.symm
  rw [e]
  exact residue_measure_lower_bound_holds _ _ _ key fun α v => v (lift_weight_coordinate K dep τ α)

end PrimePowerLogWindow

end ExplicitBounds_1.RationalUltrascale
