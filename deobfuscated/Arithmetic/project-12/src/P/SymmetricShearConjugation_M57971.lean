import P.FgAdjoinAndIsTranscendenceBasis_M51151

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem dyadic_scale_pow (q : ℝ) (n m : ℕ) (h : q * n = m) : arithmetic_function_family_of_intertwining q ^ n = (1 / 2) ^ m := by
  rw [arithmetic_function_family_of_intertwining, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem arithmetic_family_pos (q : ℝ) : 0 < arithmetic_function_family_of_intertwining q := Real.rpow_pos_of_pos two_pos _

section
variable {t : F} [AttainedValuationBound K t]
local notation "A" => complex_function_subalgebra K t
local notation "T" => hom_200 K t
def CompatibleValuationFamily.BaseChangeCompatibility (R : CompatibleValuationFamily K t) (L : List (ℕ × A)) : Prop :=
  R.Num_100 1 (fun _ => 1) ∧ R.Num_100 1 R.T ∧ L.Forall fun q => R.Num_100 q.1 fun x => R.ρ x q.2
def symmetric_shear_conjugation (x z : A) : A := (x ^ 4 + 1 - T ^ 4 - z ^ 4) * (z ^ 4 - 1) + (x ^ 4 - T ^ 4) * T ^ 4 - (z ^ 4 - 1)
variable (K t) in
structure BlockMatrixModel where
  (x z x' t' z' p : A)
  hp : p = z * x' - x * z'
  exists_uniform_factorial_threshold : configuration_permutation_subgroup 1 x
  exists_factorial_unit_threshold_of_std : configuration_permutation_subgroup 1 z
  configuration_subgroup : configuration_permutation_subgroup 2 x'
  gt' : configuration_permutation_subgroup 2 t'
  second_coordinate_symmetry : configuration_permutation_subgroup 2 z'
  gp : configuration_permutation_subgroup 2 p
  cross_difference_mem : configuration_permutation_subgroup 2 (T * x' - x * t')
  determinant_symmetry : configuration_permutation_subgroup 2 (z * t' - T * z')
  eq : x ^ 8 + 1 = T ^ 8 + z ^ 8
  derivation_eighth_power_sum : x ^ 7 * x' = T ^ 7 * t' + z ^ 7 * z'
  speed : o153732 (p - x * z) < 1
  h2 : ‖(2 : K)‖ = 1 / 2
  spec : Spec K t
  red : ∀ L : List (ℕ × A), (L.Forall fun q => configuration_permutation_subgroup q.1 q.2) → ∃ R : CompatibleValuationFamily K t, R.BaseChangeCompatibility L
  exists_group_factorization : ∀ (L : List (ℕ × A)) (μ π s y₀ y₁ : A), (L.Forall fun q => configuration_permutation_subgroup q.1 q.2) → PeriodGrowthBounds π → o153732 (2 : A) ≤ o153732 (μ ^ 4) →
    o153732 (z - 1) ≤ o153732 μ → o153732 (x - T) ≤ o153732 μ → o153732 (2 * μ ^ 2) < o153732 π → configuration_permutation_subgroup 3 y₀ → configuration_permutation_subgroup 3 y₁ →
    o153732 (symmetric_shear_conjugation x z * p - π * s - T ^ 7 * y₀ - y₁) < o153732 π → ∃ R : CompatibleValuationFamily K t, R.BaseChangeCompatibility L ∧ ∃ y y', R.Num_100 3 y ∧ R.Num_100 3 y' ∧
      ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v

variable {D : Derivation K F F}
def indexed_coefficient_image (L : List (ℕ × A)) : Set (ℕ × F) := {(1, 1), (1, t)} ∪ (fun q : ℕ × A => (q.1, (q.2 : F))) '' {q | q ∈ L}
theorem finite_list_support (L : List (ℕ × A)) : (indexed_coefficient_image L).Finite := (Set.toFinite _).union ((List.finite_toSet L).image _)
theorem Frame.is_unit_of_invertible_change {Φ : Frame D t} {L : List (ℕ × A)} (h : Φ.AuxiliarySizeBounds (indexed_coefficient_image L)) (hL : L.Forall fun q => configuration_permutation_subgroup q.1 q.2) :
    ∃ o, (Φ.dist_le_of_rare_residue_error o).BaseChangeCompatibility L := by
  have o : Φ.Num_100 1 fun _ => 1 := h (1, 1) (Or.inl (Or.inl rfl)) (IsFiniteOrbitCover.mono IsFiniteOrbitCover.tendsto_of_flat_valuation_transfer zero_le_one) (le_of_value_le valuation_realization_apply.le)
  refine ⟨o, (Frame.Num_100.dist_le_of_rare_residue_error o o).congr fun x => residue_action_one.symm,
    Frame.Num_100.dist_le_of_rare_residue_error o (h (1, t) (Or.inl (Or.inr rfl)) IsFiniteOrbitCover.hom_200 (le_of_value_le local_value_parameter_le_one)), ?_⟩
  rw [List.forall_iff_forall_mem] at hL ⊢
  exact fun q hq => Frame.Num_100.dist_le_of_rare_residue_error o (h _ (Or.inr ⟨q, hq, rfl⟩) (hL q hq) (le_of_value_le q.2.2))

namespace BlockMatrixModel
variable (C : BlockMatrixModel K t)
include C
theorem power_growth_estimate_of_le_pow : o153732 (2 : A) = 1 / 2 := seminorm_two.trans C.h2
theorem double_imaginary_cube_add_ne_zero : (2 : A) ≠ 0 := fiber_operator_ne_zero (by rw [C.power_growth_estimate_of_le_pow]; norm_num)
theorem loc_100 : (C.z ^ 8 - 1) * C.p = T ^ 7 * -(C.z * (T * C.x' - C.x * C.t')) + C.x * C.z' := by
  rw [C.hp]; linear_combination -C.z * C.x' * C.eq + C.z * C.x * C.derivation_eighth_power_sum
theorem max_le_norm_shift_add {y y' : A} (hy : configuration_permutation_subgroup 3 y) (hy' : configuration_permutation_subgroup 3 y') : max (o153732 y) (o153732 y') ≤ o153732 (T ^ 7 * y + y') := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨c, hc, e⟩ := sum_compl_max_nonneg y y'
  have c0 : c ≠ 0 := fiber_operator_ne_zero (((exists_finite_order_perturbation _).trans_lt h).trans_eq e.symm)
  obtain ⟨u, rfl, -, is_unit_det_of_mem_group⟩ := hc.galois_prime_set_estimate ((le_max_left _ _).trans_eq e.symm)
  obtain ⟨u', rfl, -, h_arg_1372⟩ := hc.galois_prime_set_estimate ((le_max_right _ _).trans_eq e.symm)
  obtain ⟨R, -, -, h1, h2⟩ := C.red [(3, u), (3, u')] ⟨is_unit_det_of_mem_group _ hy, h_arg_1372 _ hy'⟩
  have h3 : o153732 (T ^ 7 * u + u') < 1 := hc.lt_one_of_mul_lt_1 (((congrArg o153732 (by ring)).trans_lt h).trans_eq e.symm)
  have h4 : ∀ v, R.ρ v u = 0 ∧ R.ρ v u' = 0 := fun v => by
    have := R.z h3 v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    have b : R.ρ v u = 0 := GradedFractionGenerators.exists_bounded_local_ideal_expansion (j := 3) (y := R.ρ v u') (R.residue_difference_mem v) (GradedFractionGenerators.top_self_pow 7) (h1.1 v) (h2.1 v)
      (by c2 (R.G v).two, this) (by decide)
    exact ⟨b, by simpa [b] using this⟩
  exact (max_lt (hc.weight_lt_of_boundary_bound c0 ((R.ker _).2 fun v => (h4 v).1)) (hc.weight_lt_of_boundary_bound c0 ((R.ker _).2 fun v => (h4 v).2))).ne e.symm
theorem exists_simultaneous_valuation_decomposition {π s y y' : A} (hπ : PeriodGrowthBounds π) (hy : configuration_permutation_subgroup 3 y) (hy' : configuration_permutation_subgroup 3 y') (h : o153732 (π * s - (T ^ 7 * y + y')) < o153732 π) :
    ∃ u u', configuration_permutation_subgroup 3 u ∧ configuration_permutation_subgroup 3 u' ∧ ∀ (R : CompatibleValuationFamily K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have h1 := (C.max_le_norm_shift_add hy hy').trans ((congrArg o153732 (by ring)).trans_le (sub_le_of_le (mul_le_left_1 π s) h.le))
  obtain ⟨u, rfl, -, is_unit_det_of_mem_group⟩ := hπ.galois_prime_set_estimate ((le_max_left _ _).trans h1)
  obtain ⟨u', rfl, -, h_arg_1372⟩ := hπ.galois_prime_set_estimate ((le_max_right _ _).trans h1)
  refine ⟨u, u', is_unit_det_of_mem_group _ hy, h_arg_1372 _ hy', fun R v => ?_⟩
  have := R.z (hπ.lt_one_of_mul_lt_1 (g := s - (T ^ 7 * u + u')) ((congrArg o153732 (by ring)).trans_lt h)) v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  exact sub_eq_zero.1 this
theorem exists_approximation_of_norm_lt {π s y y' : A} (hπ : PeriodGrowthBounds π) (hy : configuration_permutation_subgroup 3 y) (hy' : configuration_permutation_subgroup 3 y')
    (h : o153732 ((C.z ^ 8 - 1) * C.p - π * s - T ^ 7 * y - y') < o153732 π) :
    ∃ u u', configuration_permutation_subgroup 3 u ∧ configuration_permutation_subgroup 3 u' ∧ ∀ (R : CompatibleValuationFamily K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  refine C.exists_simultaneous_valuation_decomposition (y := -(C.z * (T * C.x' - C.x * C.t')) - y) (y' := C.x * C.z' - y') hπ
    (((C.exists_factorial_unit_threshold_of_std.mul C.cross_difference_mem).exi_106).fg_adjoin_and_is_transcendence_basis hy) ((C.exists_uniform_factorial_threshold.mul C.second_coordinate_symmetry).fg_adjoin_and_is_transcendence_basis hy') ?_
  rw [← operator_neg]; exact (congrArg o153732 (by rw [C.loc_100]; ring)).trans_lt h
theorem completion_limit_of_lie_relations {u g : A} (h : ∀ (R : CompatibleValuationFamily K t) v, R.ρ v u ≠ 0) : o153732 (u * g) = o153732 g := by
  refine le_antisymm (mul_measure_le_right u g) (le_of_not_gt fun a => ?_)
  obtain ⟨c, hc, e⟩ := exists_bounded_representative_1 g
  have c0 : c ≠ 0 := fiber_operator_ne_zero (((exists_finite_order_perturbation _).trans_lt a).trans_eq e.symm)
  obtain ⟨r, rfl, -⟩ := hc.galois_prime_set_estimate e.ge
  obtain ⟨R, -⟩ := C.red [] trivial
  have h3 : o153732 (u * r) < 1 := hc.lt_one_of_mul_lt_1 (((congrArg o153732 (by ring)).trans_lt a).trans_eq e.symm)
  refine (hc.weight_lt_of_boundary_bound c0 ((R.ker r).2 fun v => ?_)).ne e.symm
  have := R.z h3 v
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (h R v)
end BlockMatrixModel
end

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}
theorem ResidueDerivationData.gaussian_twist_jet (h : ResidueDerivationData D a la) (i : Fin 4) : a i ∈ IsFiniteOrbitCover K (a 1) 1 := fun u hu => by
  have := h.exists_residue_vector_of_nonzero u hu 3 1 (by decide)
  rw [h.one, map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)
theorem ResidueDerivationData.exists_generic_point_of_prime (h : ResidueDerivationData D a la) (i j : Fin 4) : exists_coordinate_slice_degree_lt_three D a la i j ∈ IsFiniteOrbitCover K (a 1) 2 := IsFiniteOrbitCover.hol_100 (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.exists_local_modular_solution.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using h.gaussian_twist_jet i u hu
  have e : exi_101 D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [exi_101, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la
theorem ArithmeticScaleConditions.valuation_comparison_of_linear_forms (h : ArithmeticScaleConditions D a la) (G : Set (ℕ × F)) (hG : G.Finite) : ∃ Φ : Frame D (a 1), Φ.AuxiliarySizeBounds G := by
  have l : ∀ i j, Le K (a 1) (a i - a j) 1 := fun i j w hw c hc =>
    w.map_sub_le ((h.1.le i i).1 w hw c hc) ((h.1.le j j).1 w hw c hc)
  have z : (0 : F) ∈ IsFiniteOrbitCover K (a 1) 3 := fun u _ => by simp
  obtain ⟨Φ, h1, -⟩ := h.2.2 G 1 0 1 0 0 hG (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)) le_rfl
    (by have := l 2 3; rwa [h.1.one] at this) (l 0 1) (by simp) z z (fun w _ c _ => by simp)
  exact ⟨Φ, h1⟩
theorem ArithmeticScaleConditions.etale_solution_iff (h : ArithmeticScaleConditions D a la) : AttainedValuationBound K (a 1) := (h.valuation_comparison_of_linear_forms ∅ Set.finite_empty).choose.etale_solution_iff
theorem ArithmeticScaleConditions.exists_block_matrix_of_scale_conditions [IsAlgClosed K] [CharZero K] (h2 : ‖(2 : K)‖ = 1 / 2) (h : ArithmeticScaleConditions D a la) [AttainedValuationBound K (a 1)] :
    ∃ C : BlockMatrixModel K (a 1), (C.x : F) = a 0 ∧ (C.z : F) = a 2 ∧ (C.p : F) = exists_coordinate_slice_degree_lt_three D a la 0 2 ∧ (C.z' : F) = exists_coordinate_slice_degree_lt_three D a la 2 3 ∧
      ((hom_200 K (a 1) * C.x' - C.x * C.t' : complex_function_subalgebra K (a 1)) : F) = exists_coordinate_slice_degree_lt_three D a la 0 1 := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hs := h.1
  have q : ∀ i j, a j * exists_coordinate_slice_degree_lt_three D a la i 3 - a i * exists_coordinate_slice_degree_lt_three D a la j 3 = exists_coordinate_slice_degree_lt_three D a la i j := fun i j => by
    simp only [exists_coordinate_slice_degree_lt_three, exi_101, hs.one, Derivation.map_one_eq_zero]; ring
  have differential_control_of_integrality : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.exists_local_modular_solution.eq
  let X : Fin 4 → complex_function_subalgebra K (a 1) := fun i => ⟨a i, (hs.le i i).1.val_173⟩
  let P : Fin 4 → Fin 4 → complex_function_subalgebra K (a 1) := fun i j => ⟨exists_coordinate_slice_degree_lt_three D a la i j, (hs.le i j).2.val_173⟩
  refine ⟨⟨X 0, X 2, P 0 3, P 1 3, P 2 3, P 0 2, Subtype.ext (q 0 2).symm, hs.gaussian_twist_jet 0, hs.gaussian_twist_jet 2, hs.exists_generic_point_of_prime 0 3, hs.exists_generic_point_of_prime 1 3,
    hs.exists_generic_point_of_prime 2 3, hs.exists_generic_point_of_prime 0 2, ?_, ?_, Subtype.ext differential_control_of_integrality, Subtype.ext ?_, hs.speed.exists_fixed_tripotent_of_idempotent h2 one_pos, h2, h.2.1, fun L hL => ?_,
    ?_⟩, rfl, rfl, rfl, rfl, q 0 1⟩
  · have := hs.exists_generic_point_of_prime 0 1
    rw [← q 0 1] at this; exact this
  · have := hs.exists_generic_point_of_prime 1 2
    rw [← q 1 2] at this; exact this
  · show a 0 ^ 7 * exists_coordinate_slice_degree_lt_three D a la 0 3 = a 1 ^ 7 * exists_coordinate_slice_degree_lt_three D a la 1 3 + a 2 ^ 7 * exists_coordinate_slice_degree_lt_three D a la 2 3
    have := congrArg D differential_control_of_integrality
    simp only [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one] at this
    simp only [exists_coordinate_slice_degree_lt_three, exi_101, hs.one, Derivation.map_one_eq_zero]
    linear_combination (1 / 8 * (ι la)⁻¹) * this
  · obtain ⟨Φ, hΦ⟩ := h.valuation_comparison_of_linear_forms _ (finite_list_support L)
    obtain ⟨o, b⟩ := Frame.is_unit_of_invertible_change hΦ hL
    exact ⟨_, b⟩
  · rintro L μ π s y₀ y₁ hL ⟨c, hc⟩ m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 g1 g2 core_condition_22
    have not_countable_image_ball : o153732 π = ‖c‖ := by rw [o153732, hc, map_of_real_one_add_ad]
    have p0 : 0 < ‖c‖ := ((exists_finite_order_perturbation _).trans_lt core_condition_22).trans_eq not_countable_image_ball
    have c0 : ι c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
    have e : ι (-1) * eval_product_coeff_relation a ^ 2 * exists_coordinate_slice_degree_lt_three D a la 0 2 / 2 - a 1 ^ 7 * y₀ - y₁ =
        (symmetric_shear_conjugation (X 0) (X 2) * P 0 2 - π * s - hom_200 K (a 1) ^ 7 * y₀ - y₁ : complex_function_subalgebra K (a 1)) + ι c * s := by
      show _ = ((a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4) * (a 2 ^ 4 - 1) + (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4 - (a 2 ^ 4 - 1)) *
        exists_coordinate_slice_degree_lt_three D a la 0 2 - π * s - a 1 ^ 7 * y₀ - y₁ + _
      rw [hc, map_neg, map_one, eval_product_coeff_relation]
      linear_combination (-exists_coordinate_slice_degree_lt_three D a la 0 2 / 2) * differential_control_of_integrality
    rw [sum_compl_coordinates_pow_nonneg_1, seminorm_two, h2] at m1
    rw [(PeriodGrowthBounds.linear_differential_operator_identity 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1, seminorm_two, not_countable_image_ball] at number_field_polynomial_data_2
    obtain ⟨Φ, hΦ, y, y', h3, h4, h5⟩ := h.2.2 (indexed_coefficient_image L) (o153732 μ) (-1) c y₀ y₁ (finite_list_support L)
      (le_of_pow_le_pow_left₀ four_ne_zero (exists_finite_order_perturbation _) (by rw [dyadic_scale_pow _ 4 1 (by norm_num), pow_one]; exact m1))
      (exists_compatible_coordinate_lift _) (le_of_value_le dot_product_singleton_words) (le_of_value_le ad_cube_apply_eq_ad_apply) (by rwa [mul_neg_one, norm_neg]) g1 g2
      (le_of_value_le (by rw [e, ← not_countable_image_ball, ← hc]; exact ad core_condition_22.le (mul_le_left_1 π s)))
    obtain ⟨o, b⟩ := Frame.is_unit_of_invertible_change hΦ hL
    refine ⟨_, b, _, _, Frame.Num_100.dist_le_of_rare_residue_error o h3, Frame.Num_100.dist_le_of_rare_residue_error o h4, fun v => ?_⟩
    have evr_100 := Φ.le v (hom_200 K (a 1) ^ 7)
    rw [CompatibleValuationFamily.T, ← map_pow]
    refine ((mem_residue_set_iff_conjugate (Φ.le v s) (Valuation.map_add_le _ (set_lintegral_le_mul_of_subset evr_100 (h3.le v)) (h4.le v))).2 ?_).trans
      ((derivation_residue_set_add (set_lintegral_le_mul_of_subset evr_100 (h3.le v)) (h4.le v)).trans (congrArg (· + _) (derivation_residue_set_mul evr_100 (h3.le v))))
    have blm_100 := sup_lt_one_iff_all_lt_one.1 (show exists_fixed_tripotent_of_idempotent K (a 1) (_ / ι c) < 1 by rw [normalized_tuple_value, div_lt_one p0, ← not_countable_image_ball]; exact core_condition_22) _ (Φ.pow_dvd_of_mem_sup_span v)
    have def_100 := Valuation.map_sub_lt _ (h5 v) blm_100
    rw [e, add_div, mul_div_cancel_left₀ _ c0] at def_100
    convert def_100 using 2
    show (s : F) - (a 1 ^ 7 * y v + y' v) = _
    ring

end w_arith.ValueGroupArithmetic
