import P.ExpDecayLeInversePower_M80823
import P.NormPhaseMulCoeff_M43923

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem finite_and_card_le (hM : M ≠ 0) (p : CharacteristicPhaseAction g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → FiniteRelationWitnesses (Fin g) M → FiniteRelationWitnesses (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.phase_pow_eq_one b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| CharacteristicPhaseAction.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (FiniteRelationWitnesses (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_phase_mul_coeff (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b c : FiniteRelationWitnesses (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖complex_relation_coefficient c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.phase_pow_eq_one b) (by positivity), norm_eq_one_of_pow_eq_one (relation_factor_pow_eq_one c) (by positivity)⟩

private theorem automorphic_norm_eq (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (h : Adj_101 Ω) (b : FiniteRelationWitnesses (Fin g) M) :
    ‖s.null Ω b‖ = ‖EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate (s.map b))‖ := by
  rw [CharacteristicPhaseAction.null, theta_value_factorization h.1, norm_mul, norm_mul, (norm_phase_mul_coeff hM s b b).1,
    (norm_phase_mul_coeff hM s b _).2, one_mul, one_mul]

private theorem exists_finite_etale_lifts (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (h : Adj_101 Ω) (f : Frame g M) :
    ‖s.gram_form_eq_quadratic_of_sum Ω f‖ = ‖period_coordinate_expression Ω fun i => field_range_le_of_ratios_generate (s.map (f i))‖ ^ 4 := by
  rw [CharacteristicPhaseAction.gram_form_eq_quadratic_of_sum, siegel_divergence_bound h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (norm_phase_mul_coeff hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (norm_phase_mul_coeff hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem torsion_phase_scale_comparison {s t : CharacteristicPhaseAction g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.PrescribedLocalFactors Ω W)
    (ht : t.PrescribedLocalFactors Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.gram_form_eq_quadratic_of_sum W = c ^ (4 * matrix_size_bound_3 g) • n • t.gram_form_eq_quadratic_of_sum Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

private theorem period_entry_formula (b : FiniteRelationWitnesses (Fin g) M) (t : Option (upper_triangular_indices g)) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (M ^ 2 + 2 + 2 * g) fun ξ =>
      M ^ 2 * period_matrix_entry_1 (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate b) t := by
  have key := lattice_fiber_weight_bound (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l q.1.1 * exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact key.congr fun ξ _ => by simp only [weighted_term_bound, mul_assoc, tsum_mul_left]
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (summable_norm_weighted_term h.2 (field_range_le_of_ratios_generate b) []).of_norm
    | some q => simpa using (summable_norm_weighted_term h.2 (field_range_le_of_ratios_generate b) [q.1.1, q.1.2]).of_norm

private theorem is_of_fin_order_relation_coeff (hM : M ≠ 0) (b : FiniteRelationWitnesses (Fin g) M) : IsOfFinOrder (complex_relation_coefficient b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, relation_factor_pow_eq_one b⟩

private theorem phase_is_of_fin_order (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b : FiniteRelationWitnesses (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.phase_pow_eq_one b⟩

private theorem card_observable_filtration_1 (g : ℕ) : Fintype.card (Option (upper_triangular_indices g)) = permuted_coordinate_matrix g := by
  rw [Fintype.card_option, card_upper_triangular_indices_3, permuted_coordinate_matrix]

private theorem card_sym_square_le (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem null_phase_condition (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b : FiniteRelationWitnesses (Fin g) M) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (archimedean_matrix_height g M) fun ξ => s.null (exists_pos_period_on M ξ) b := by
  refine ((((finite_matrix_estimate_holds g M (s.map b) none).mul_mem_add_filtration (is_of_fin_order_relation_coeff hM (s.map b))).mul_mem_add_filtration
    (phase_is_of_fin_order hM s b)).congr fun ξ hξ => ?_).mono (le_trans ?_
      (show (permuted_coordinate_matrix g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold archimedean_matrix_height; omega))
  · rw [CharacteristicPhaseAction.null, theta_value_factorization hξ.1, glued_value_none hξ.1, Option.elim_none, one_mul]
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem exists_bound_scaled_gram_form (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (f : Frame g M) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (archimedean_matrix_height g M) fun ξ =>
      (M ^ (8 * permuted_coordinate_matrix g) : ℕ) * s.gram_form_eq_quadratic_of_sum (exists_pos_period_on M ξ) f := by
  have dif_105 := has_bounded_polynomial_representation_1.det (F := fun ξ => of fun i j => M ^ 2 * period_matrix_entry_1 (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate (s.map (f i))) j)
    fun i j => period_entry_formula (s.map (f i)) j
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => phase_is_of_fin_order hM s _
  have h2 : IsOfFinOrder (∏ i, complex_relation_coefficient (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => is_of_fin_order_relation_coeff hM _
  refine ((((dif_105.mul_mem_add_filtration h2).mul_mem_add_filtration h1).pow 4).congr fun ξ hξ => ?_).mono (le_trans ?_
    (show 4 * ((permuted_coordinate_matrix g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (permuted_coordinate_matrix g).factorial) ≤ _ by
      unfold archimedean_matrix_height; omega))
  · have e : (of fun i j => (M : ℂ) ^ 2 * period_matrix_entry_1 (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate (s.map (f i))) j) =
        (M : ℂ) ^ 2 • of fun i j => period_matrix_entry_1 (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate (s.map (f i))) j := rfl
    rw [e, det_smul, CharacteristicPhaseAction.gram_form_eq_quadratic_of_sum, siegel_divergence_bound hξ, period_coordinate_expression, card_observable_filtration_1]
    simp only [Function.comp]
    push_cast
    ring
  · rw [card_observable_filtration_1]
    nlinarith [card_sym_square_le g, Nat.mul_le_mul_left (permuted_coordinate_matrix g) (card_sym_square_le g), Nat.zero_le (M ^ 2)]

private theorem characteristic_phase_gram_identity (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : matrix_tolerance_condition (1 / (4 * (g + 1).factorial : ℕ)) (exists_pos_period_on M ξ)) :
    (∀ b, ‖s.null (exists_pos_period_on M ξ) b‖ ≤ archimedean_matrix_height g M) ∧
      ∀ f, ‖(((M ^ (8 * permuted_coordinate_matrix g) : ℕ) : ℂ) • s.gram_form_eq_quadratic_of_sum (exists_pos_period_on M ξ)) f‖ ≤ archimedean_matrix_height g M := by
  have local_pair_relation : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.exists_combined_theta_data (by positivity)
  generalize exists_pos_period_on M ξ = Ω at h k ⊢
  have norm_sq_mul_pow_le_sum_of_squares : ∀ a t, ‖period_matrix_entry_1 Ω a t‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := fun a t =>
    (norm_period_matrix_entry_le local_pair_relation h a t).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])
  have le : M ^ (8 * permuted_coordinate_matrix g) * ((permuted_coordinate_matrix g).factorial *
      (12 ^ (4 * (g + 1).factorial * g)) ^ permuted_coordinate_matrix g) ^ 4 ≤ archimedean_matrix_height g M := by
    unfold archimedean_matrix_height
    omega
  have tendsto_inv_pow_at_top_zero : permuted_coordinate_matrix g ≠ 0 := Nat.succ_ne_zero _
  generalize 12 ^ (4 * (g + 1).factorial * g) = C at norm_sq_mul_pow_le_sum_of_squares le
  generalize archimedean_matrix_height g M = A at le ⊢
  refine ⟨fun b => ?_, fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
  · rw [automorphic_norm_eq hM _ k, ← period_entry_none k.1]
    exact (norm_sq_mul_pow_le_sum_of_squares _ _).trans (Nat.cast_le.2 (le_trans ((((Nat.le_self_pow tendsto_inv_pow_at_top_zero C).trans
      (Nat.le_mul_of_pos_left _ (permuted_coordinate_matrix g).factorial_pos)).trans (Nat.le_self_pow four_ne_zero _)).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hM.bot_lt _))) le))
  · rw [Pi.smul_apply, norm_smul, exists_finite_etale_lifts hM _ k, Complex.norm_natCast]
    have d : ‖period_coordinate_expression Ω fun i => field_range_le_of_ratios_generate (s.map (f i))‖ ≤ ((permuted_coordinate_matrix g).factorial * C ^ permuted_coordinate_matrix g : ℕ) :=
      (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => norm_sq_mul_pow_le_sum_of_squares _ _).trans_eq (by
        rw [card_observable_filtration_1, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow])
    rw [Nat.cast_mul, Nat.cast_pow _ 4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d 4) (Nat.cast_nonneg _)

theorem character_scale_and_height (hL : rank_bound_1 g ≤ M) (h₂ : Even M) : ∃ (S : Type) (_ : Fintype S)
    (X : ComplexFibreFamily (Sym2 (Fin g)) (FiniteRelationWitnesses (Fin g) M) Unit (Frame g M) S (4 * matrix_size_bound_3 g) 0),
      X.Sized_1 (archimedean_matrix_height g M) ∧ (∀ χ, relation_map_condition χ → X.character_scale_condition χ (Real.pi / (32 * (g + 1).factorial))) ∧
      X.CountingScaleBounds (16 * Real.pi * permuted_coordinate_matrix g * g ^ 2 / M ^ 2) ∧ ∃ (s : S) (n : ℂ), ∀ Ω, Adj_101 Ω → ∃ ξ ∈ X.domain,
        X.base s ξ = theta_value_at_level M Ω ∧ X.fibre s ξ = 1 ∧ X.form s ξ = fun f => n * derivation_divergence M Ω f ^ 4 := by
  have low := fun Ω => matrix_norm_lower_bound hL (Ω := Ω)
  replace hL : matrix_dimension_bound_1 g ≤ M := le_trans (Nat.le_add_right _ _) hL
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  obtain ⟨fin, card⟩ := finite_and_card_le (g := g) hM CharacteristicPhaseAction.torsion_phase_transformation
  let := Fintype.ofFinite {s : CharacteristicPhaseAction g M // s.torsion_phase_transformation}
  have local_pair_relation : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Med_100 Ω → matrix_tolerance_condition (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (reduced_period_matrix_domain g).reciprocal_radius_condition
  have two : (g + 1) ^ 2 ≤ archimedean_matrix_height g M :=
    le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      (show (permuted_coordinate_matrix g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold archimedean_matrix_height; omega)
  have one : (1 : ℝ) ≤ archimedean_matrix_height g M := Nat.one_le_cast.2 (le_trans (Nat.one_le_pow _ _ g.succ_pos) two)
  have unit : ∀ B, has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} B fun ξ => prod_units_zpow (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 := fun B =>
    ((has_bounded_polynomial_representation_1.const IsOfFinOrder.one).congr fun ξ _ => by simp [prod_units_zpow]).mono B.zero_le
  let X : ComplexFibreFamily (Sym2 (Fin g)) (FiniteRelationWitnesses (Fin g) M) Unit (Frame g M) {s : CharacteristicPhaseAction g M // s.torsion_phase_transformation}
      (4 * matrix_size_bound_3 g) 0 :=
    { domain := {ξ | Adj_101 (exists_pos_period_on M ξ)}
      reduced := {ξ | Med_100 (exists_pos_period_on M ξ)}
      base := fun s ξ => s.1.null (exists_pos_period_on M ξ)
      fibre := fun _ _ => 1
      form := fun s ξ => ((M ^ (8 * permuted_coordinate_matrix g) : ℕ) : ℂ) • s.1.gram_form_eq_quadratic_of_sum (exists_pos_period_on M ξ)
      denominator := 0
      size := fun ξ => period_matrix_bound (exists_pos_period_on M ξ)
      isOpen := is_open_period_locus
      isPreconnected := preconnected_period_domain
      differential_identity := fun ξ hξ => Med_100.exi_130 hξ
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => orbit_approximation_add hξ ht
      left_witness := fun s b => ⟨_, null_phase_condition hM s.1 b⟩
      right_witness := fun _ _ => ⟨0, unit 0⟩
      exists_bound_scaled_gram_form := fun s f => ⟨_, (exists_bound_scaled_gram_form hM s.1 f).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := torsion_phase_scale_comparison h₃ k₃ (M ^ (8 * permuted_coordinate_matrix g) : ℕ)
        exact ⟨coordinate_values, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := integral_scaling_avoid_primes h₁
        obtain ⟨t, k₃, k₄⟩ := exists_characteristic_phase_action hM h₂ h₁ k₂
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := torsion_phase_scale_comparison h₃ k₄ (M ^ (8 * permuted_coordinate_matrix g) : ℕ)
        exact ⟨⟨t, k₃⟩, coordinate_values, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), archimedean_matrix_height g M,
        {ξ | matrix_tolerance_condition (1 / (4 * (g + 1).factorial : ℕ)) (exists_pos_period_on M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => matrix_tolerance_condition.exists_combined_theta_data (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift local_pair_relation hB ht,
        fun s ξ hξ => ⟨(characteristic_phase_gram_identity hM s.1 hξ).1, fun _ => norm_one.trans_le one,
          (characteristic_phase_gram_identity hM s.1 hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := Med_100.exists_theta_norm_ge_half_1 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨⟨a, hb.trans_eq (automorphic_norm_eq hM _ (Med_100.exi_130 hξ) a).symm⟩, (), by norm_num⟩
      compact := fun t => ⟨_, compact_preimage_period_matrix hM (is_compact_bounded_period_matrices g t), fun ξ hξ => hξ.1.exi_130,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      abs_diff_bound := fun s ξ hξ u _ v hd _ => by
        refine eq_zero_of_period_zero hM (Med_100.period_variation_of_differentiability hξ hL (period_matrix_is_symm v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := norm_phase_mul_coeff hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * complex_relation_coefficient (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * complex_relation_coefficient (s.1.map a))⁻¹
        simp only [CharacteristicPhaseAction.null, theta_value_factorization (period_matrix_is_symm _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [period_map_affine] using k }
  have c₂ : Fintype.card (FiniteRelationWitnesses (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * permuted_coordinate_matrix g) :=
    Nat.pow_le_pow_right hM.bot_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have sized : X.Sized_1 (archimedean_matrix_height g M) :=
    { card := ⟨(card_sym_square_le g).trans two, by unfold archimedean_matrix_height; omega, Nat.one_le_cast.1 one, by
        rw [Fintype.card_fun, card_observable_filtration_1, show Fintype.card (Der_100 g M) = _ from c₂, ← pow_mul, archimedean_matrix_height]
        omega, by rw [← Nat.card_eq_fintype_card, archimedean_matrix_height]; omega⟩
      degree := by simp [X]
      base := fun s a => null_phase_condition hM s.1 a
      fibre := fun _ _ => unit _
      form := fun s f => (exists_bound_scaled_gram_form hM s.1 f).congr fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift local_pair_relation (le_trans (by unfold archimedean_matrix_height; omega) hB) ht
        exact ⟨matrix_tolerance_condition.exists_combined_theta_data (by positivity) k, fun s => ⟨(characteristic_phase_gram_identity hM s.1 k).1,
          fun _ => norm_one.trans_le one, (characteristic_phase_gram_identity hM s.1 k).2⟩⟩ }
  obtain ⟨s, s₁, s₂⟩ := CharacteristicPhaseAction.gram_form_eq_divergence_pow (g := g) (M := M)
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨(1 / 2 * (1 / M ^ 2) ^ permuted_coordinate_matrix g) ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, (M ^ (8 * permuted_coordinate_matrix g) : ℕ), fun Ω h_mem_2487 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.perturbed_intersection_bound χ hχ (torsion_card_le_degree_pow 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (automorphic_norm_eq hM _ (Med_100.exi_130 hξ) _).trans_le (Med_100.period_exponential_decay hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ * Real.exp (-(_ * period_matrix_bound (exists_pos_period_on M ξ))) ≤ ‖((M ^ (8 * permuted_coordinate_matrix g) : ℕ) : ℂ) • t.1.gram_form_eq_quadratic_of_sum (exists_pos_period_on M ξ) f‖
    rw [norm_smul, exists_finite_etale_lifts hM _ (Med_100.exi_130 hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (pow_pos hM.bot_lt _)))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow _ (Real.exp _), ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := exists_period_of_symmetric hM h_mem_2487.1
    exact ⟨ξ, h_mem_2487, (s₂ _).1, rfl, congrArg (((M ^ (8 * permuted_coordinate_matrix g) : ℕ) : ℂ) • ·) (s₂ _).2⟩

end NumberFieldEmbeddings_1
