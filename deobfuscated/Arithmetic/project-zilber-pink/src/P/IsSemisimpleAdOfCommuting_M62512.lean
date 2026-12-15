module
public import P.ValuationBoundOfLogGap_M16449
import P.ValuationCoePosOfNeZero_M39996
import P.ExistsAdmissibleScaleIndex_M87873
import P.ExistsBoundedLocalIdealExpansion_M19127

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

private theorem local_divisor_parameter_nonneg (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (UltrafilterScale.finite_family_count_condition.tendsto_log_ratio_and_nonneg (τ.ok ⟨0, hm⟩).2.1).2 dist_nonneg).trans (τ.depth_mul_dist_le ⟨0, hm⟩)

private theorem divisor_bound_nonneg (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) : 0 ≤ τ.bound := by
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  · simp [EquivariantCone.LocalDivisorSpaces.bound, hm]
  · exact mul_nonneg (by positivity) (local_divisor_parameter_nonneg S τ hm)

private theorem exists_sequence_realizing_field_range (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) :
    ∃ (g : ProjectiveVarieties_1) (I : Fin τ.m → ℕ → Finset prime_measure_index) (n : Fin τ.m → S.TorusCoordinateRealization),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.torus_sequence_condition (τ.u k) (n k) ∧
        S.field_range_le_of_ratios_generate (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ ultrametric_theta_torsion_criterion (τ.u k i), ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  let Γ : Fin τ.m → ℕ → Subgroup configuration_permutation_subgroup := fun k i =>
    (trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I k i))).map (MulAut.conj (g i)).toMonoidHom
  choose n norm_sq_mul_pow_le_sum_of_squares exists_ad_nilpotent_eigenvector_of_row_pairings hn using fun k => S.torus_coordinate_fixed_by_stabilizer (τ.ok k) (Γ k) (τ.pt k) fun h hh => by
    refine fix k h ?_
    rw [hH k]
    intro i ω m hm
    obtain ⟨x, hx, e⟩ := Subgroup.mem_map.1 (hh i)
    have : (g i)⁻¹ * h i * g i = x := by
      rw [← e]
      simp [mul_assoc]
    rw [this]
    exact coefficient_order_condition.invariant_pair_approximation_iff.1 (hx ω) m hm
  exact ⟨g, I, n, hI, fun k => ⟨norm_sq_mul_pow_le_sum_of_squares k, exists_ad_nilpotent_eigenvector_of_row_pairings k,
    fun i ℓ hℓ h hh => hn k i ℓ hℓ _ (Subgroup.mem_map.2 ⟨h, hh, rfl⟩)⟩⟩

private theorem finite_family_count_mono {a c : ℕ → ℕ} (hc : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations c)) (h : ∀ i, a i ≤ c i) :
    R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations a) := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, hC.mono fun i hi => le_trans (by simpa using h i) hi⟩

private theorem eventually_scale_le_sqrt (e : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, r ≤ e * S.lam i → r ≤ R.J i ^ (1 / 2 : ℝ) := by
  filter_upwards [S.exists_level_assignment, R.eventually_mul_rpow_le_of_lt (|e| + 1) (show (1 / 20 : ℝ) < 1 / 2 by norm_num) one_pos]
    with i hs hr r h
  have blo_104 : 0 ≤ R.J i ^ (1 / 20 : ℝ) := Real.rpow_nonneg (by linarith [hs.2.1]) _
  have := mul_le_mul_of_nonneg_left hs.2.2 (abs_nonneg e)
  nlinarith [le_abs_self e, hs.1]

theorem local_divisor_weight_ratio_limit (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) : ∃ ν : ℕ → DenseRationalPlaceSystem.LocalDivisorSpaces S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.SubmoduleLimitModel y x.1 → Tendsto (fun i => S.d.local_divisor_weight (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.local_exponent_sum_sub_correction x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧
      weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ MetricCone.isi_100 (y i).exists_maximal_ideal_of_valuation ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.local_divisor_weight (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  classical
  obtain ⟨g, I, n, hI, hn⟩ := exists_sequence_realizing_field_range S τ
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstance
    have e : ∀ y, S.d.local_divisor_weight (DenseRationalPlaceSystem.LocalDivisorSpaces.triv S.A) y = S.d.D y := fun y => by
      simp [SubspaceDegree.local_divisor_weight, DenseRationalPlaceSystem.LocalDivisorSpaces.triv]
    have h_loc_23348 : ∀ x, τ.local_exponent_sum_sub_correction x = 0 := fun x => by simp [EquivariantCone.LocalDivisorSpaces.local_exponent_sum_sub_correction]
    have h_loc_22336 : τ.bound = 0 := by simp [EquivariantCone.LocalDivisorSpaces.bound, hm]
    refine ⟨fun _ => DenseRationalPlaceSystem.LocalDivisorSpaces.triv S.A, fun i ℓ hℓ => absurd hℓ (Finset.notMem_empty _),
      fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
    · simpa [e, h_loc_23348] using (SmallRangeSequence.tendsto_height_and_nonneg rep.1).1
    · filter_upwards [S.weight_pos_and_ratio_ge, h] with i hs hi
      rw [e, h_loc_22336, zero_mul, zero_add]
      nlinarith [S.d.degree_nonneg_of_rank_zero hi.1]
  choose ν valuation_det_le_of_span hsupp h_le_3956 hsum using fun i =>
    exists_supported_prime_family hm (fun k => τ.u k i) (fun k => n k i) fun k ℓ => (hn k).1.1 i ℓ
  have eventually_distance_bound_of_rationality : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
    have theta_addition_condition_of_plane_curve : ∀ k k' : Fin τ.m, ∀ᶠ i in (R.U : Filter ℕ), k ≠ k' →
        Nat.Coprime (τ.u k i) (τ.u k' i) := fun k k' => by
        by_cases e : k = k'
        · exact .of_forall fun _ h' => absurd e h'
        · exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (τ.u k' i) from τ.disjoint_span_image_1 e).mono
            fun _ hi _ => hi
    filter_upwards [Filter.eventually_all.2 fun k => Filter.eventually_all.2 (theta_addition_condition_of_plane_curve k)]
      with i hi k k' e
    exact hi k k' e
  refine ⟨ν, fun i ℓ hℓ => ⟨valuation_det_le_of_span i ℓ, Nat.dvd_of_mem_primeFactors (mem_support_of_order_ne_zero.1 (hsupp i ℓ hℓ))⟩,
    fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
  ·
    have theta_addition_condition_of_plane_curve : ∀ k, Tendsto
        (fun i => (∑ ℓ ∈ ultrametric_theta_torsion_criterion (τ.u k i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n k i ℓ)) /
          ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
        (𝓝 ((PadicComplexValuation.fin (τ.u k)).depth R * S.valuation_estimate_of_local_coordinates.modular_matrix_entry _ x (τ.pt k))) := fun k => by
      rw [← (hn k).2.1]
      exact S.normalized_torus_ratio_tendsto (τ.ok k) rep (hn k).1
    have lim := (SmallRangeSequence.tendsto_height_and_nonneg rep.1).1.sub (tendsto_finsetSum Finset.univ fun k _ => theta_addition_condition_of_plane_curve k)
    unfold EquivariantCone.LocalDivisorSpaces.local_exponent_sum_sub_correction
    refine lim.congr' (eventually_distance_bound_of_rationality.mono fun i hi => ?_)
    have split := hsum i hi (fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p)
    dsimp only
    unfold SubspaceDegree.local_divisor_weight
    rw [split, sub_div, Finset.sum_div]
  ·
    have depth_mul_dist_le := local_divisor_parameter_nonneg S τ hm
    have hK : 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| := by positivity
    obtain ⟨η, hη, h_le_6294⟩ : ∃ η : ℝ, 0 < η ∧ η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c|) ≤ ε / 2 := by
      refine ⟨ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1), by positivity, ?_⟩
      have := div_mul_cancel₀ (ε / 2) (show 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1 ≠ 0 by linarith)
      nlinarith [show 0 < ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1) by positivity]
    have sizes : ∀ᶠ i in (R.U : Filter ℕ), ∀ k,
        ∑ ℓ ∈ ultrametric_theta_torsion_criterion (τ.u k i), dist (n k i ℓ) ProjectiveKobayashiChain.o * Real.log ℓ ≤
          (τ.𝔞 + η) * (S.lam i * R.J i) :=
      Filter.eventually_all.2 fun k => S.eventually_torus_distance_sum_le (τ.ok k) (hn k).1
        (by rw [(hn k).2.1]; exact lt_of_le_of_lt (τ.depth_mul_dist_le k) (by linarith))
    filter_upwards [sizes, h, S.exists_level_assignment, S.weight_pos_and_ratio_ge,
      S.log_growth_le_quadratic (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m) (a := τ.𝔞 + η) (ε := ε / 2)
        (mul_nonneg S.hA.nonneg (by positivity)) (by positivity) (by linarith) (by linarith)]
      with i log_height_le_of_size_bound hi aev_102 hs hlo_101
    have fix : ∀ ℓ ∈ (ν i).supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (valuation_det_le_of_span i ℓ) i)),
        (g i * h * (g i)⁻¹) • (ν i).n ℓ = (ν i).n ℓ := fun ℓ hℓ h hh => by
      rw [h_le_3956 i ℓ]
      exact (hn _).2.2 i ℓ (hsupp i ℓ hℓ) h hh
    have size : ∀ k, ∑ ℓ ∈ (ν i).supp with valuation_det_le_of_span i ℓ = k, dist ((ν i).n ℓ) ProjectiveKobayashiChain.o * Real.log ℓ ≤
        (τ.𝔞 + η) * (S.lam i * R.J i) := fun k => by
      calc _ = ∑ ℓ ∈ (ν i).supp with valuation_det_le_of_span i ℓ = k, dist (n k i ℓ) ProjectiveKobayashiChain.o * Real.log ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ => by rw [h_le_3956 i ℓ, (Finset.mem_filter.1 hℓ).2]
        _ ≤ ∑ ℓ ∈ ultrametric_theta_torsion_criterion (τ.u k i), dist (n k i ℓ) ProjectiveKobayashiChain.o * Real.log ℓ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2 ▸ hsupp i ℓ (Finset.mem_filter.1 hℓ).1)
              fun ℓ _ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
        _ ≤ _ := log_height_le_of_size_bound k
    have law := S.hA.prime_set_condition_8 τ.m (fun k => I k i) (g i) (ν i) (valuation_det_le_of_span i)
      ((τ.𝔞 + η) * (S.lam i * R.J i)) (hI i) fix size (y i) (ρ i) hi.1 hi.2.1
    have err := hlo_101 (ρ i) (Nat.cast_nonneg _) hi.2.2.1
    have h_le_2706 : 0 ≤ (S.lam i : ℝ) * R.J i := mul_nonneg (Nat.cast_nonneg _) (by linarith [aev_102.2.1])
    have t1 := mul_le_mul_of_nonneg_left hi.2.2.2
      (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) by positivity)
    have t2 : η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) ≤ ε / 2 :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)) hη.le) h_le_6294
    have matrix_submodule_bound_combined := mul_le_mul_of_nonneg_right t2 hs.le
    have integral_base_of_positive_level : 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) * (c * S.lam i) =
        τ.bound * c * ((S.lam i : ℝ) ^ 2 * R.J i) +
          η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
      simp only [EquivariantCone.LocalDivisorSpaces.bound]
      ring
    nlinarith

theorem is_semisimple_ad_of_commuting (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) (x : S.X) : -S.D x + τ.local_exponent_sum_sub_correction x ≤ τ.bound * isi_100 x := by
  obtain ⟨ν, -, lim, le⟩ := S.local_divisor_weight_ratio_limit τ
  have hb := divisor_bound_nonneg S τ
  have bdd : ∀ (A : ℝ≥0) (x : S.X), x ∈ S.derivation_coordinate_valuation A → -S.D x + τ.local_exponent_sum_sub_correction x ≤ τ.bound * isi_100 x := by
    intro A x hx
    obtain ⟨y, rep, ht, scaled_pair_sum⟩ := S.filtration_bound_of_weight hx
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hδ : 0 < η / (τ.bound + 1) := by positivity
    have hc : isi_100 x < isi_100 x + η / (τ.bound + 1) := lt_add_of_pos_right _ hδ
    have ev := le y (fun i => ⌈(A : ℝ) * S.lam i⌉₊) (isi_100 x + η / (τ.bound + 1))
      (η / (τ.bound + 1)) hδ (by
      filter_upwards [S.eventually_scale_le_sqrt (A + 1), S.eventually_le_of_ratio_limit (SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit rep).2.1 hc, S.exists_level_assignment]
        with i hr hn hs
      refine ⟨rep.1.fin i, scaled_pair_sum i, hr _ ?_, hn⟩
      have := Nat.ceil_lt_add_one (show 0 ≤ (A : ℝ) * S.lam i by positivity)
      nlinarith [hs.1])
    have lim' := le_of_tendsto (lim x y rep).neg (by
      filter_upwards [ev, S.weight_pos_and_ratio_ge] with i hi hs
      rw [← neg_div, div_le_iff₀ hs]
      exact hi)
    have e : τ.bound * (η / (τ.bound + 1)) + η / (τ.bound + 1) = η := by
      field_simp
    rw [ht] at lim'
    nlinarith
  have cont : Continuous τ.local_exponent_sum_sub_correction := by
    unfold EquivariantCone.LocalDivisorSpaces.local_exponent_sum_sub_correction
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    have L := S.exists_bihomogeneous_coordinates (τ.ok a)
    refine (LipschitzWith.of_dist_le' (K := dist (τ.pt a) ((S.exists_alg_closed_valuation_extension _).ν 0))
      fun x z => ?_).continuous
    have h1 := L.abs_sub_le_mul_dist x z (τ.pt a) ((S.exists_alg_closed_valuation_extension _).ν 0)
    have h2 := L.abs_sub_le_mul_dist z x (τ.pt a) ((S.exists_alg_closed_valuation_extension _).ν 0)
    rw [L.busemann_basepoint_eq_zero, L.busemann_basepoint_eq_zero] at h1 h2
    change dist ((S.exists_alg_closed_valuation_extension (PadicComplexValuation.fin (τ.u a))).modular_matrix_entry x (τ.pt a))
      ((S.exists_alg_closed_valuation_extension (PadicComplexValuation.fin (τ.u a))).modular_matrix_entry z (τ.pt a)) ≤ _
    rw [Real.dist_eq, abs_le]
    rw [dist_comm z x] at h2
    constructor <;> linarith
  have key : ∀ a : ℝ≥0, -S.D x + τ.local_exponent_sum_sub_correction x ≤
      τ.bound * isi_100 x + (τ.local_exponent_sum_sub_correction x - τ.local_exponent_sum_sub_correction (S.prime_weight_bound_of_uniform_estimate a x)) := fun a => by
    have := bdd _ _ (show S.prime_weight_bound_of_uniform_estimate a x ∈ S.derivation_coordinate_valuation (2 * a) from S.comparison_mem_double_radius a x.1 x.2)
    nlinarith [S.distance_nonincreasing a x, mul_le_mul_of_nonneg_left (S.weight_transform_le a x) hb]
  have exists_related_test_points : Tendsto (fun a : ℝ≥0 => τ.bound * isi_100 x + (τ.local_exponent_sum_sub_correction x - τ.local_exponent_sum_sub_correction (S.prime_weight_bound_of_uniform_estimate a x))) atTop
      (𝓝 (τ.bound * isi_100 x)) := by
    have := (tendsto_const_nhds (x := τ.bound * isi_100 x)).add
      ((tendsto_const_nhds (x := τ.local_exponent_sum_sub_correction x)).sub ((cont.tendsto x).comp (S.tendsto_approx_self x)))
    rw [sub_self, add_zero] at this
    exact this
  exact ge_of_tendsto exists_related_test_points (.of_forall key)

theorem exists_eventual_simultaneous_approximation {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations c)) : ∀ (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) (A₀ A₁ : ℝ≥0) (z₀ z₁ sum_imaginary_smul_eq y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.derivation_coordinate_valuation A₀ → z₁ ∈ S.derivation_coordinate_valuation A₀ → sum_imaginary_smul_eq ∈ S.derivation_coordinate_valuation A₀ → y ∈ S.derivation_coordinate_valuation A₁ →
    -S.D y + τ.local_exponent_sum_sub_correction y + S.configuration_distance a y z₀ + S.configuration_distance b y z₁ + S.configuration_distance c y sum_imaginary_smul_eq + S.sequence_pair_value a c y z₀ ≤
      (PadicComplexValuation.fin c).depth R * (isi_100 y * (S.rel_101 z₀ z₁ sum_imaginary_smul_eq + isi_100 y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.local_exponent_sum_sub_correction z₀) + (S.D z₁ - τ.local_exponent_sum_sub_correction z₁) + (S.D sum_imaginary_smul_eq - τ.local_exponent_sum_sub_correction sum_imaginary_smul_eq)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ sum_imaginary_smul_eq y hcop h₀ h₁ hi hy
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have ha : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations a) := finite_family_count_mono hc fun i => (hac i).2
  have hb : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations b) := finite_family_count_mono hc fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  have noe_100 := divisor_bound_nonneg S τ
  obtain ⟨ν, hsupp, lim, le⟩ := S.local_divisor_weight_ratio_limit τ
  obtain ⟨w₀, r₀, e₀, l₀⟩ := S.filtration_bound_of_weight h₀
  obtain ⟨w₁, r₁, e₁, l₁⟩ := S.filtration_bound_of_weight h₁
  obtain ⟨wi, real_imag_entry_realizations, embed_doubled_index, li⟩ := S.filtration_bound_of_weight hi
  obtain ⟨v, is_analytic_over_of_involution_preserving, ev, lv⟩ := S.filtration_bound_of_weight hy
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  choose h' arithmetic_matrix_domain_of_action extend_pair_index h_loc_20346 bound using fun i =>
    finite_place_degree_estimate S.hA.natural_parameter_condition (h i) (le_max_left 1 _) (le_max_left 1 _)
      (z₀ := w₀ i) (z₁ := w₁ i) (sum_imaginary_smul_eq := wi i) (y := v i) (ρ₀ := ρ₀ i) (ρ₁ := ρ₁ i)
      (fun k => by fin_cases k; exacts [r₀.1.fin i, r₁.1.fin i, real_imag_entry_realizations.1.fin i, is_analytic_over_of_involution_preserving.1.fin i])
      (fun k => by
        fin_cases k
        exacts [weighted_atlas_transform.is_bounded_integral_filtration.mono (l₀ i) (le_max_right _ _),
          weighted_atlas_transform.is_bounded_integral_filtration.mono (l₁ i) (le_max_right _ _),
          weighted_atlas_transform.is_bounded_integral_filtration.mono (li i) (le_max_right _ _), weighted_atlas_transform.is_bounded_integral_filtration.mono (lv i) (le_max_right _ _)]) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp,
      ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [Filter.eventually_all.2 hcop] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := hsupp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hk (hi k)) hd)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (v i) (ρ₁ i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (w₀ i) (ρ₀ i) ∧
      (ρ₁ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i ∧ (ρ₀ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i := by
    filter_upwards [S.eventually_le_of_ratio_limit (S.tendsto_scaled_ceil_ratio A₁)
        (show (A₁ : ℝ) < A₀ + A₁ + 1 by linarith [A₀.coe_nonneg]),
      S.eventually_le_of_ratio_limit (S.tendsto_scaled_ceil_ratio A₀) (show (A₀ : ℝ) < A₀ + A₁ + 1 by linarith [A₁.coe_nonneg])]
      with i h1 h2
    exact ⟨weighted_atlas_transform.is_bounded_integral_filtration.mono (lv i) (le_max_right _ _), weighted_atlas_transform.is_bounded_integral_filtration.mono (l₀ i) (le_max_right _ _),
      h1, h2⟩
  have sF : Tendsto (fun i => (-S.d.local_divisor_weight (ν i) (v i) + S.A.local_exponent_sum_sub_correction (a i) (v i) (w₀ i) +
      S.A.local_exponent_sum_sub_correction (b i) (v i) (w₁ i) + S.A.local_exponent_sum_sub_correction (c i) (v i) (wi i) +
      S.d.leading_derivative_estimate (v i) (w₀ i) (ρ₁ i) (ρ₀ i) (c i / a i)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (-(S.ht v - τ.local_exponent_sum_sub_correction y) + S.configuration_distance a y z₀ + S.configuration_distance b y z₁ +
        S.configuration_distance c y sum_imaginary_smul_eq + S.sequence_pair_value a c y z₀)) :=
    (((((lim y v is_analytic_over_of_involution_preserving).neg.add (S.tendsto_normalized_pairing ha is_analytic_over_of_involution_preserving r₀)).add (S.tendsto_normalized_pairing hb is_analytic_over_of_involution_preserving r₁)).add
      (S.tendsto_normalized_pairing hc is_analytic_over_of_involution_preserving real_imag_entry_realizations)).add (S.exists_bounded_filtration_representatives hac hc is_analytic_over_of_involution_preserving r₀ hρ)).congr fun i => by ring
  have inner : Tendsto (fun i => MetricCone.isi_100 (v i).exists_maximal_ideal_of_valuation / S.lam i *
      (MetricCone.isi_100 (S.exi_200 (w₀ i) (w₁ i) (wi i)) / S.lam i + MetricCone.isi_100 (v i) / S.lam i) +
      9 * ((ρ₁ i : ℝ) / S.lam i) ^ 2) (R.U : Filter ℕ)
      (𝓝 (isi_100 y * (S.rel_101 z₀ z₁ sum_imaginary_smul_eq + isi_100 y) + 9 * (A₁ : ℝ) ^ 2)) :=
    ((SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit is_analytic_over_of_involution_preserving).2.1.mul ((S.tendsto_scaled_relation r₀ r₁ real_imag_entry_realizations).add (SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit is_analytic_over_of_involution_preserving).1)).add
      (((S.tendsto_scaled_ceil_ratio A₁).pow 2).const_mul 9)
  have product_coordinate_model_of_automorphic_norm : Tendsto (fun i => (Real.log (c i) * (MetricCone.isi_100 (v i).exists_maximal_ideal_of_valuation *
      (MetricCone.isi_100 (S.exi_200 (w₀ i) (w₁ i) (wi i)) + MetricCone.isi_100 (v i)) + 9 * (ρ₁ i : ℝ) ^ 2) +
      (S.d.local_divisor_weight (ν i) (w₀ i) + S.d.local_divisor_weight (ν i) (w₁ i) + S.d.local_divisor_weight (ν i) (wi i))) /
      ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((PadicComplexValuation.fin c).depth R * (isi_100 y * (S.rel_101 z₀ z₁ sum_imaginary_smul_eq + isi_100 y) + 9 * (A₁ : ℝ) ^ 2) +
        ((S.ht w₀ - τ.local_exponent_sum_sub_correction z₀) + (S.ht w₁ - τ.local_exponent_sum_sub_correction z₁) + (S.ht wi - τ.local_exponent_sum_sub_correction sum_imaginary_smul_eq)))) := by
    refine (((UltrafilterScale.finite_family_count_condition.tendsto_log_ratio_and_nonneg hc).1.mul inner).add
      (((lim z₀ w₀ r₀).add (lim z₁ w₁ r₁)).add (lim sum_imaginary_smul_eq wi real_imag_entry_realizations))).congr' ?_
    filter_upwards [S.exists_level_assignment] with i hs
    have : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have : R.J i ≠ 0 := by linarith [hs.2.1]
    field_simp
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K := 3 * (A₀ : ℝ) + A₁
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨δ, hδ, h_ne_zero_786⟩ : ∃ δ : ℝ, 0 < δ ∧ τ.bound * δ ≤ η / 4 := by
    refine ⟨η / 4 / (τ.bound + 1), by positivity, ?_⟩
    have := div_mul_cancel₀ (η / 4) (show τ.bound + 1 ≠ 0 by linarith)
    nlinarith [show 0 < η / 4 / (τ.bound + 1) by positivity]
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) ≤ (K + δ) * S.lam i :=
    S.eventually_le_of_ratio_limit ((((S.tendsto_scaled_ceil_ratio A₀).const_mul 3).add (S.tendsto_scaled_ceil_ratio A₁)).congr fun i => by
      simp only [ρ₀, ρ₁]
      push_cast
      ring) (by linarith)
  have h_loc_18442 := le h' (fun i => 3 * ρ₀ i + ρ₁ i) (K + δ) (η / 4) (by positivity) (by
    filter_upwards [range, S.eventually_scale_le_sqrt (K + δ)] with i hr blo_104
    exact ⟨arithmetic_matrix_domain_of_action i, extend_pair_index i, blo_104 _ hr, (h_loc_20346 i).trans hr⟩)
  have lim' := le_of_tendsto_of_tendsto sF
      ((product_coordinate_model_of_automorphic_norm.add_const (τ.bound * (K + δ) + η / 4)).add_const (η / 4)) (by
    filter_upwards [off, h_loc_18442, S.cubic_log_le_quadratic (C := S.c₀) (e := K + δ) S.hA.nonneg
        (show 0 < η / 4 by positivity), range, S.weight_pos_and_ratio_ge]
      with i ho he hE hr hs
    have key := bound i ho
    have err := hE _ (Nat.cast_nonneg _) hr
    rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
    refine le_trans key ?_
    unfold ResidueDerivationData.exi_200
    linarith)
  rw [ev, e₀, e₁, embed_doubled_index] at lim'
  nlinarith [mul_nonneg noe_100 hK0]

end ResidueDerivationData

end Ari_102.number_field_zeta_condition
