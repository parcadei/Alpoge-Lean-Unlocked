import P.PerturbedNormBound_M67705
import P.CardCompatibleLevelOperatorsLe_M96034
import P.GrowthTermNonneg_M43231
import P.PowMulProdRescale_M56978
import P.PolynomialArithmeticGrowth_M13230
import P.FinProdMemWeightFiltrationMul_M92240
import P.DualLatticeCoordinateBound_M18003
import P.ComplexTransformTwoSidedBound_M07410
import P.MulLeOfLargerFactor_M40343
import P.FiniteNonnegativeWeightBound_M65367
import P.LargeCharacteristicPolynomialBound_M81580
import P.MemWeightFiltrationOfDegreeLe_M99057
import P.ArithmeticProductNonneg_M35500
import P.BoundInf_M43649

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open w_arith w_arith.ConstantTuple_1 ArithmeticGrowth
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial PrimeSumEstimates w_arith.E
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section
variable [Pol_100] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem paired_coordinate_left (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ real_place_factor_1 k s) (x : indexed_polynomial_data ι φ s k)
    (i : Fin s)
    (P : BoundedLatticePairs (SevenIndexConstraint (PrimeFamilyCompatibility ι κ φ s) (FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k))))
    (hP : P.box_parametrization_principle (threshold_constraint a)) : ((polynomial_point_functor κ n x i P).K (.inl ())).box_parametrization_principle (threshold_constraint a) := by
  have h0 := PolynomialCoefficients.arithmetic_growth_nonneg (s := s) hk
  have two : a ≤ 2 * real_place_factor_1 k s := by linarith
  refine (BoundedLatticePairs.box_principle_fold ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold coordinate_lattice_pairs
  refine (BoundedLatticePairs.box_principle_fold ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem iterated_inf_box_condition (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ real_place_factor_1 k s)
    (x : indexed_polynomial_data ι φ s k) :
    ∀ j : ℕ, (iterated_lattice_inf_1 κ n x j).box_parametrization_principle (threshold_constraint a)
  | 0 => ha
  | j + 1 => by
    rw [PolynomialCoefficients.iterated_inf_succ]
    split_ifs with h
    · exact ⟨iterated_inf_box_condition hk ha x j, paired_coordinate_left hk ha x ⟨j, h⟩ _
          (iterated_inf_box_condition hk ha x j)⟩
    · exact iterated_inf_box_condition hk ha x j

theorem residue_condition_of_small_exponent (hk : 1 ≤ k) (he : 0 ≤ e) (field_tower_derivation_property_of_uniformity : (2 * s + 8) * e ≤ real_place_factor_1 k s)
    (x : indexed_polynomial_data ι φ s k) :
    residue_error_condition (finite_variables_of_polynomial ι κ φ n s k x) (analytic_error_weight e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ real_place_factor_1 k s := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) field_tower_derivation_property_of_uniformity
  obtain ⟨h₁, h₂⟩ := analytic_ideal_degree_bound (ι := ι) (B := ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) he i
  have one : (1 : ℝ) ≤ Pol_100.sz k := by
    exact_mod_cast (show 1 ≤ Pol_100.sz k by have := Pol_100.exi_138 k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans
      (by linarith [PolynomialCoefficients.growth_factor_le_one (s := s) hk]) one), two,
    paired_coordinate_left hk two x i _ (iterated_inf_box_condition hk two x i)⟩

theorem prime_specialization_of_polynomial_span (span : number_field_polynomial_property) (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hL : RelationCountingBound ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) →
        PrimeFamilyCompatibility ι κ φ s → ℤ}
    {len : BoundedLatticePairs (SevenIndexConstraint (PrimeFamilyCompatibility ι κ φ s) (FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k))) →
        BoundedLatticePairs (SevenIndexConstraint (PrimeFamilyCompatibility ι κ φ s) (FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k))) → ℝ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Pol_100.sz k < p) (hN : (Pol_100.sz k : ℝ) ≤ N) (size_le_theta_pow : N ^ 3 ≤ p)
    (hy : integer_array_compatible p n y' (pointed_extension_substitution (s := s) (k := k) n z ρ u))
    (he : 0 ≤ e) (field_tower_derivation_property_of_uniformity : (2 * s + 8) * e ≤ real_place_factor_1 k s)
    (extend_index_unit : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / real_place_factor_1 k s) ≤ Pol_100.sz k)
    (exists_bihomogeneous_coordinates : LocalLogBounds p (finite_ball_iteration_bound ι κ φ n s) N e (Pol_100.sz k) y' len) {x : indexed_polynomial_data ι φ s k}
    {dp : FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → PrimeFamilyCompatibility ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (factorial_smul_divided_power : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (weight_difference_bound : indexed_direction_condition x dq)
    (hR : lattice_pair_length_condition (finite_variables_of_polynomial ι κ φ n s k x) (analytic_error_weight e) len dp (2 * e) (1 / (Pol_100.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (h_loc_15316 : indexed_polynomial_growth x g τ γ) :
        weighted_polynomial_family n s k p z ρ u g τ γ := by
  intro F hF
  by_contra eva_108
  obtain ⟨i, hi, G, hG, hne_106⟩ := witt_coordinate_evaluation p _ τ γ _ _ s F hF eva_108
  have hk : 1 ≤ k := hn.trans_le hnk
  have lie_103 : 0 < N :=
      lt_of_lt_of_le (by exact_mod_cast (show 0 < Pol_100.sz k by have := Pol_100.exi_138 k; omega)) hN
  have three : 3 * e ≤ real_place_factor_1 k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) field_tower_derivation_property_of_uniformity
  let i' : Fin s := ⟨i, hi⟩
  have exists_residue_derivation_bounds := weighted_filtration_estimate polynomial_atlas_condition_holds_1 finite_prime_polynomial_condition polynomial_relation_criterion_2
      polynomial_support_criterion
      polynomial_degree_criterion_1 polynomial_height_criterion_1 ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' h_loc_15316
    (fun c => (hρ c).1) hu hp hN size_le_theta_pow hy i' (fun _ => G) (fun _ => hG)
  have exi_115 : ev (padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s) (integer_witt_lift p (padic_matrix_set_transform p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (filtration_cutoff k s (i' + 1) N), padic_atlas_map (κ := κ) (φ := φ) (s := s) p n G)
          ≠ 0 := by
    rw [map_prod]
    simp only [integer_witt_lift_degree_bound p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hne_106
  obtain ⟨-, ok, short, -⟩ := determinant_system_condition.prime_residue_principle_1 _
      ((finite_polynomial_condition_4 ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := exists_bihomogeneous_coordinates.lower (.inr (.inl i')) (level_indices κ i') _ (indexed_lattice_pair_1 κ n x i') _
      ⟨_, PolynomialCoefficients.terminal_index_mem i'⟩
    (analytic_ideal_degree_bound (ι := ι) (B := ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) he i').1 ok short exi_115 fun R
        hR => exists_residue_derivation_bounds R
      (mem_weight_filtration_of_mem p _ (level_indices (ι := ι) (φ := φ) κ i') lie_103.le
          (three.trans (place_factor_le hL.pos _)) hR).1
      (mem_weight_filtration_of_mem p _ (level_indices (ι := ι) (φ := φ) κ i') lie_103.le
          (three.trans (real_place_factor_le k s _)) hR).2
  exact low.not_gt (small_degree_prime_bound span hL hk hn hρ hu hp lie_103 hy he field_tower_derivation_property_of_uniformity extend_index_unit exists_bihomogeneous_coordinates factorial_smul_divided_power weight_difference_bound hR i')

theorem complex_transform_degree_bound (span : number_field_polynomial_property) {J₀ J₁ Q : ℕ} (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * Pol_100.sz k ≤ J₁) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : RelationCountingBound ι κ φ n s k) (he : 0 ≤ e)
    (field_tower_derivation_property_of_uniformity : (2 * s + 8) * e ≤ real_place_factor_1 k s) (extend_index_unit :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / real_place_factor_1 k s) ≤ Pol_100.sz k)
    (hF : ∀ x : indexed_polynomial_data ι φ s k, (finite_variables_of_polynomial ι κ φ n s k x).AdmissibleHeightParameters →
        (∀ l, (finite_variables_of_polynomial ι κ φ n s k x).τ l ≤ 1) →
      residue_error_condition (finite_variables_of_polynomial ι κ φ n s k x) (analytic_error_weight e) e →
          prime_scale_condition (finite_variables_of_polynomial ι κ φ n s k x) (analytic_error_weight e) e J₀ Q) :
    finite_atlas_condition ι κ φ n s k J₁ ((Q + 1) * Pol_100.sz k) := by
  intro J pl w g τ γ M hJ₁ hτ mat_106 hM h_loc_9014
  have h_loc_16021 : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 h₀).trans hJ₁
  have blo_104 : (((Q + 1) * Pol_100.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 h₁).trans hJ₁
  have hs := hL.le
  have val_151 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := finite_polynomial_condition_4 ι κ φ n s k hι hκ hφ hn hnk hL
  have h_le_7021 : 1 ≤ Pol_100.sz k := le_trans val_151 hk.le
  have h_loc_7132 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_le_7021) blo_104
  obtain ⟨x, hA, hG, -⟩ := finite_family_estimate_2 ι φ s k hι hφ val_151 hs g τ γ
      (fun j f => derivation_finset_prod (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((mat_106 j hj).1 f).1,
        div_nonneg (Real.log_nonneg (le_max_left _ _)) h_loc_7132.le, by
      rw [div_le_iff₀ h_loc_7132]; linarith [((mat_106 j hj).1 f).2.2.2]⟩, (mat_106 j hj).2.2.1,
          (mat_106 j hj).2.2.2⟩)
  have hM' : derivation_finset_prod M ≤ ((finite_variables_of_polynomial ι κ φ n s k x).k : ℝ) * J :=
    h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_loc_7132.le)
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, szp_100⟩ := hF x (hwf x) (finite_nonnegative_weight_bound ι κ φ n s k x val_151)
      (residue_condition_of_small_exponent val_151 he field_tower_derivation_property_of_uniformity x) J h_loc_16021 M hM hM'
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, ?_⟩
  intro y ex ρ h_loc_11337 hρ h_arg_4358
  obtain ⟨p, hp, N, h_arg_894, hkp, h_loc_21313, size_le_theta_pow, h_arg_13839⟩ := szp_100 _ _
    (finite_polynomial_condition_2 polynomial_support_estimate_1 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex
        ρ x blo_104 hτ
      (fun j hj => ⟨(mat_106 j hj).1, (mat_106 j hj).2.1⟩) h_loc_19743 h_loc_11337 (fun i => (hρ i).1) h_arg_4358 hA)
  refine ⟨p, hp, h_arg_894, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_arg_894 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, height_ratio_le⟩ := PolynomialSpecialization_23.prime_polynomial_congruence ι κ φ n s k pl w y ex ρ q p z
    hp.out hpq (fun i => (hρ i).2) h_arg_4358 hz
  obtain ⟨len, exists_bihomogeneous_coordinates, rules⟩ := h_arg_13839 _ hrep
  exact prime_specialization_of_polynomial_span span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, height_ratio_le c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact val_151) hkp h_loc_21313 size_le_theta_pow
        (fun _ _ => Int.ModEq.refl _) he field_tower_derivation_property_of_uniformity extend_index_unit exists_bihomogeneous_coordinates
    (dq := fun i f => derivation_finset_prod (w i f) / J) (fun _ _ => rfl) hG rules hA

end

theorem adjacent_norm_difference_le {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (residue_level_bound s k : ℝ)) ≤
    real_place_factor_1 k s := by
  have q := nonarchimedean_quartic_le k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 :=
      Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ residue_level_bound s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k +
          2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by
        rw [residue_level_bound, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [real_place_factor_eq k s hk, mul_one_div, div_le_div_iff₀
      (Nat.cast_pos.2 (by unfold residue_level_bound; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

theorem exists_discriminant_log_bound {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / real_place_factor_1 k s) ≤
        weighted_order_bound.log_card_bound a s n k := by
  have q := nonarchimedean_quartic_le k
  have hX := polynomial_growth_le_power (s := s) hk le_rfl
  rw [real_place_factor_eq k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 4 * (2 * k + 2) ^ (4 * s + 11) ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    rw [pow_succ' _ (4 * s + 11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 8 * k ^ 4 + 2 ≤ (2 * k + 2) ^ 4 := by omega
  have h₄ : 32 * k ^ 4 + 1 + w ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    generalize (2 * k + 2) ^ (4 * s + 11 + 1) = y at h₂
    generalize (2 * k + 2) ^ (4 * s + 11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤
      weighted_order_bound.log_card_bound a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega)
        (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize weighted_order_bound.log_card_bound a s n k = R at h
  exact_mod_cast h

theorem period_expansion_of_card_bounds (hS : MultivariatePolynomialCoefficients.bounded_period_expansion MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound) (ι κ φ : Type)
    [Fintype ι] [Fintype κ] [Fintype φ] {n s a k J₀ J₁ Q : ℕ} (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k) (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * weighted_order_bound.log_card_bound a s n k ≤ J₁)
    (hF : ∀ (T : FiniteVariableData) (field_tower_polynomial_criterion : T.V → ℝ), T.n = n → T.k =
        weighted_order_bound.log_card_bound a s n k → T.AdmissibleHeightParameters →
      (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ (2 * s + 3) * a → 4 ≤ residue_level_bound s k →
      residue_error_condition T field_tower_polynomial_criterion (1 / residue_level_bound s k) → prime_scale_condition T field_tower_polynomial_criterion (1 / residue_level_bound s k) J₀ Q) :
    finite_atlas_condition ι κ φ n s k J₁ ((Q + 1) * weighted_order_bound.log_card_bound a s n
        k) := by
  letI := polynomial_size_bounds_4 a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have fil_101 : RelationCountingBound ι κ φ n s k :=
    prime_family_complexity_bound hι hκ hφ ha hak hn hnk hs
        (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound (Fintype.card ι) n (monomial_count_bound k s))
          (fueter_polya_parameter_bound (Fintype.card ι) n (monomial_count_bound k s)))
  have four : 4 ≤ residue_level_bound s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine complex_transform_degree_bound (number_field_polynomial_property_of_complexity a s n hS) h₀ h₁ (hι.trans hak) (hκ.trans hak)
      (hφ.trans hak) hn hnk fil_101
    (by positivity) (adjacent_norm_difference_le hk hs) (exists_discriminant_log_bound hk a s n)
    fun x wf hτ sp => hF _ _ rfl rfl wf hτ ?_ four sp
  show Fintype.card (PrimeFamilyCompatibility ι κ φ s) ≤ _
  exact card_compatible_level_operators_le hι hκ hφ ha

theorem logarithmic_sum_bound_1 : logarithmic_sum_bound := fun hS _ hF ι κ φ _ _ _ _ _ _ _ hι hκ hφ ha hak hn hnk hs =>
  period_expansion_of_card_bounds hS ι κ φ hι hκ hφ ha hak hn hnk hs
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))) le_rfl
    fun T field_tower_polynomial_criterion h_loc_13634 h_mem_1604 wf hτ hc hE sp => by simpa only [h_loc_13634, h_mem_1604] using hF T field_tower_polynomial_criterion _ _ wf hτ hc hE sp

end ExplicitBounds_1.FinitePolynomialData
