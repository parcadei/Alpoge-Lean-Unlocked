import P.Sized_M38132
import P.ThetaFrameTransformation_M46641
import P.GramFormEqDivergencePow_M30335
import P.Value_M46320
import P.PeriodQuadraticLatticeBound_M06344
import P.ExistsThetaNormGeHalf_M76659
import P.SymmetricMinorInl_M08303

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis

def tower_constants_binary_op (g N : ℕ) : ℕ := (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 * (4 * g + 8) * period_matrix_size_bound g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * period_matrix_size_bound g)) * 4 ^ g) ^ (g + 1)) ^ 4

variable {g N : ℕ}

private theorem finite_and_card_le (hN : N ≠ 0) (p : TwoSidedPhaseData g N → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) := by
  have h : 0 < 4 * N ^ 2 := by positivity
  let f : {s // p s} → theta_coordinate_index g N → FiniteRelationWitnesses (Fin g) N × Polynomial.nthRootsFinset (4 * N ^ 2) (1 : ℂ) := fun s b =>
    (b.elim s.1.left s.1.right, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.phase_pow_eq_one b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| TwoSidedPhaseData.ext
    (funext fun b => congrArg Prod.fst (congrFun e (.inl b))) (funext fun b => congrArg Prod.fst (congrFun e (.inr b)))
    (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (FiniteRelationWitnesses (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sum, e, Nat.card_eq_finsetCard, ← two_mul]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_eq_theta_derivative_norm (hM : N ≠ 0) (s : TwoSidedPhaseData g N) (P : genus_index_1 g) (r : theta_coordinate_index g N)
    (t : genus_indexed_polynomial_family g) : ‖s.exists_complementary_rank_minor P r t‖ = ‖theta_value_derivative_vector N P (r.map s.left s.right) t‖ := by
  rw [TwoSidedPhaseData.exists_complementary_rank_minor, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.phase_pow_eq_one r) (by positivity),
    one_mul]

private theorem norm_eq_automorphic_norm (hM : N ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (b : FiniteRelationWitnesses (Fin g) N) :
    ‖theta_value_at_level N Ω b‖ = ‖EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b)‖ := by
  rw [theta_value_factorization h.1, norm_mul, norm_eq_one_of_pow_eq_one (relation_factor_pow_eq_one b) (by positivity),
    one_mul]

private theorem norm_left_coordinate (hM : N ≠ 0) (s : TwoSidedPhaseData g N) {P : genus_index_1 g} (h : Adj_101 P.1)
    (a : FiniteRelationWitnesses (Fin g) N) : ‖s.exists_complementary_rank_minor P (.inl a) (.inl (.inl false))‖ = ‖EvenAutomorphicFunctionConditions P.1 (field_range_le_of_ratios_generate (s.left a))‖ :=
  (norm_eq_theta_derivative_norm hM s P (.inl a) (.inl (.inl false))).trans (norm_eq_automorphic_norm hM h (s.left a))

private theorem has_deriv_at_of_product {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem exists_complex_fibre_family (hN : 2 * matrix_dimension_bound_1 g ≤ N) (h₂ : Even N) : ∃ (S : Type) (_ : Fintype S)
    (X : ComplexFibreFamily (Sym2 (Fin g) ⊕ Fin g) (FiniteRelationWitnesses (Fin g) N) (FiniteRelationWitnesses (Fin g) N) (Option (Fin g) → FiniteRelationWitnesses (Fin g) N) S 8
      (4 * (g + 1))) (r t : ℝ), X.Sized_1 (tower_constants_binary_op g N) ∧ 4 ^ g * r < t ∧
      (∀ χ, relation_map_condition χ → X.character_scale_condition χ t) ∧ X.CountingScaleBounds r ∧
      ∃ (s : S) (n : ℂ), ∀ P : genus_index_1 g, Adj_101 P.1 → ∃ ξ ∈ X.domain, X.base s ξ = theta_value_at_level N P.1 ∧
        X.fibre s ξ = the_102 N P.1 P.2 ∧ X.form s ξ = fun f => n * theta_frame_value N f P ^ 4 := by
  have hL : matrix_dimension_bound_1 g ≤ N := by omega
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  obtain ⟨fin, card⟩ := finite_and_card_le (g := g) hM TwoSidedPhaseData.torsion_phase_transformation
  let := Fintype.ofFinite {s : TwoSidedPhaseData g N // s.torsion_phase_transformation}
  obtain ⟨o, o₁, o₂⟩ := TwoSidedPhaseData.gram_form_eq_divergence_pow (g := g) (M := N)
  obtain ⟨local_pair_relation, hR⟩ := theta_quadratic_bound_of_reduced g
  have hC := norm_theta_derivative_vector_le g hM (mul_ne_zero two_ne_zero local_pair_relation)
  obtain ⟨n, hn⟩ : ∃ n, n = N ^ (8 * Fintype.card (Option (Fin g))) := ⟨_, rfl⟩
  let W (s : TwoSidedPhaseData g N) (P : genus_index_1 g) (f : Option (Fin g) → FiniteRelationWitnesses (Fin g) N) : ℂ :=
    (of fun i t : Option (Fin g) => s.exists_complementary_rank_minor P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (FiniteRelationWitnesses (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : N ^ (2 * g) ≤ N ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ (s : TwoSidedPhaseData g N) f, has_bounded_polynomial_representation_1 {ξ | Adj_101 (symmetric_coordinate_matrix N ξ).1} (tower_constants_binary_op g N) fun ξ =>
      prod_units_zpow (symmetric_exponent_vector g N) ξ ^ (4 * (g + 1)) * (n * W s (symmetric_coordinate_matrix N ξ) f ^ 4) := fun s f => by
    have k := s.symmetric_coordinate_card_bound hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    rw [← hn] at k
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold tower_constants_binary_op; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : TwoSidedPhaseData g N) ξ, ThetaQuadraticLowerBound N (2 * period_matrix_size_bound g) (symmetric_coordinate_matrix N ξ) →
      (∀ r t, ‖s.exists_complementary_rank_minor (symmetric_coordinate_matrix N ξ) r t‖ ≤ tower_constants_binary_op g N) ∧
        ∀ f, ‖n * W s (symmetric_coordinate_matrix N ξ) f ^ 4‖ ≤ tower_constants_binary_op g N := fun s ξ hξ => by
    have k := fun r t => (norm_eq_theta_derivative_norm hM s _ r t).trans_le (hC _ (ThetaQuadraticLowerBound.exists_combined_theta_data (mul_ne_zero two_ne_zero local_pair_relation) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * period_matrix_size_bound g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ tower_constants_binary_op g N := by
      rw [hn, Fintype.card_option, Fintype.card_fin]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * period_matrix_size_bound g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : TwoSidedPhaseData g N} {P Q Z}, s.PrescribedLocalFactors P Q → t.PrescribedLocalFactors P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.exists_complementary_rank_minor Q (.inl a) (.inl (.inl false))) = c • (fun a => t.exists_complementary_rank_minor Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.exists_complementary_rank_minor Q (.inr b) (.inl (.inl true))) = d • (fun b => t.exists_complementary_rank_minor Z (.inr b) (.inl (.inl true))) ∧
      (fun f => n * W s Q f ^ 4) = (c ^ 8 * d ^ (4 * (g + 1))) • fun f => n * W t Z f ^ 4 := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_,
      funext fun f => ?_⟩
    · have e : c * _ = c' * _ := (h₁.value_1 (.inl a) false).symm.trans (h₃.value_1 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.value_1 (.inr b) true).symm.trans (h₃.value_1 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div,
        ← h₃.exists_nearby_value_with_bounded_finset f, h₁.exists_nearby_value_with_bounded_finset f, mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : ComplexFibreFamily (Sym2 (Fin g) ⊕ Fin g) (FiniteRelationWitnesses (Fin g) N) (FiniteRelationWitnesses (Fin g) N) (Option (Fin g) → FiniteRelationWitnesses (Fin g) N)
      {s : TwoSidedPhaseData g N // s.torsion_phase_transformation} 8 (4 * (g + 1)) :=
    { domain := {ξ | Adj_101 (symmetric_coordinate_matrix N ξ).1}
      reduced := {ξ | ReducedThetaPoint N (symmetric_coordinate_matrix N ξ)}
      base := fun s ξ a => s.1.exists_complementary_rank_minor (symmetric_coordinate_matrix N ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.exists_complementary_rank_minor (symmetric_coordinate_matrix N ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ f => n * W s.1 (symmetric_coordinate_matrix N ξ) f ^ 4
      denominator := symmetric_exponent_vector g N
      size := fun ξ => period_matrix_bound (symmetric_coordinate_matrix N ξ).1
      isOpen := is_open_symmetric_matrix_domain
      isPreconnected := is_preconnected_symmetric_matrix_domain
      differential_identity := fun ξ hξ => (ReducedThetaPoint.reduced hξ).exi_130
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => symmetric_matrix_domain_add hξ ht
      left_witness := fun s a => ⟨_, by simpa using s.1.symmetric_minor_inl hM (.inl a) false⟩
      right_witness := fun s b => ⟨_, by simpa using s.1.symmetric_minor_inl hM (.inr b) true⟩
      exists_bound_scaled_gram_form := fun s f => ⟨_, ex s.1 f⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_symmetric_coordinates hM k₁.1
        exact ⟨coordinate_values, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := exists_curve_with_same_invariant hM h₂ h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_symmetric_coordinates hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, coordinate_values, k₂, both h₃ k₃⟩
      upper := ⟨N ^ 2 * (4 * g + 8) * period_matrix_size_bound g, tower_constants_binary_op g N,
        {ξ | ThetaQuadraticLowerBound N (2 * period_matrix_size_bound g) (symmetric_coordinate_matrix N ξ)}, fun ξ hξ => (hR N hM _ hξ).exists_auxiliary_constant local_pair_relation,
        fun ξ hξ => ThetaQuadraticLowerBound.exists_combined_theta_data (mul_ne_zero two_ne_zero local_pair_relation) hξ, fun ξ hξ B hB t ht => (hR N hM _ hξ).shift local_pair_relation hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (ReducedThetaPoint.reduced hξ).exists_theta_norm_ge_half_1 hL
        obtain ⟨b, hb⟩ := ReducedThetaPoint.exists_theta_norm_ge_half_1 hξ hL
        obtain ⟨a, rfl⟩ := s.1.left_surjective a
        obtain ⟨b, rfl⟩ := s.1.right_surjective b
        exact ⟨⟨a, ha.trans_eq (norm_left_coordinate hM _ (ReducedThetaPoint.reduced hξ).exi_130 a).symm⟩, b,
          hb.trans_eq (norm_eq_theta_derivative_norm hM s.1 (symmetric_coordinate_matrix N ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun t => by
        obtain ⟨K, k₁, k₂, k₃⟩ := exists_compact_reduced_theta_cover (g := g) hM t
        exact ⟨_, is_compact_preimage_symmetric_matrix hM k₁, fun ξ hξ => k₂ _ hξ, fun ξ hξ h => k₃ _ hξ h⟩
      abs_diff_bound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * N ^ 2 ≠ 0 := by positivity
        simp only [symmetric_coordinates_add_smul] at hc hd
        refine eq_zero_of_symmetric_matrix_eq_zero hM ((ReducedThetaPoint.reduced hξ).matrix_polynomial_directional_deriv hL
          (symmetric_coordinate_matrix_is_symmetric v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.left_surjective b
          exact has_deriv_at_of_product h4 (s.1.phase_pow_eq_one (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.right_surjective b
          exact has_deriv_at_of_product h4 (s.1.phase_pow_eq_one (.inr a)) (hd a) }
  obtain ⟨r, c, hc, hr, low⟩ := exists_theta_frame_lower_bound hN
  have two : (g + 2) ^ 2 + 2 * g ≤ tower_constants_binary_op g N := le_trans (by nlinarith [Nat.zero_le (N ^ 2 + N)])
    (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold tower_constants_binary_op; omega)
  have sized : X.Sized_1 (tower_constants_binary_op g N) :=
    { card := ⟨by omega, by unfold tower_constants_binary_op; omega, by unfold tower_constants_binary_op; omega, by
        rw [Fintype.card_fun, c₂, Fintype.card_option, Fintype.card_fin, ← pow_mul, tower_constants_binary_op]; omega, by
        rw [← Nat.card_eq_fintype_card, tower_constants_binary_op]; omega⟩
      degree := le_trans (b := g * N ^ 2) (by simp [X, symmetric_exponent_vector, Finsupp.degree_eq_sum])
        (by unfold tower_constants_binary_op; omega)
      base := fun s a => by simpa using (s.1.symmetric_minor_inl hM (.inl a) false).mono (B := tower_constants_binary_op g N) (by omega)
      fibre := fun s b => by simpa using (s.1.symmetric_minor_inl hM (.inr b) true).mono (B := tower_constants_binary_op g N) (by omega)
      form := fun s f => ex s.1 f
      upper := fun ξ hξ B hB t ht => by
        have k := (hR N hM _ hξ).shift local_pair_relation (le_trans (by unfold tower_constants_binary_op; omega) hB) ht
        exact ⟨ThetaQuadraticLowerBound.exists_combined_theta_data (mul_ne_zero two_ne_zero local_pair_relation) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  refine ⟨_, _, X, r, _, sized, hr, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun s ξ hξ => ?_⟩,
    ⟨c, hc, fun s ξ hξ => ?_⟩, ⟨o, o₁⟩, n, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := s.1.perturbed_intersection_bound χ hχ (torsion_card_le_degree_pow 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_left_coordinate hM _ (ReducedThetaPoint.reduced hξ).exi_130 _).trans_le ((ReducedThetaPoint.reduced hξ).period_exponential_decay ha)⟩
  · obtain ⟨f, hf⟩ := low _ (ReducedThetaPoint.reduced hξ)
    obtain ⟨f, rfl⟩ := s.1.right_surjective.comp_left f
    refine ⟨f, hf.trans ?_⟩
    have e : W s.1 (symmetric_coordinate_matrix N ξ) f =
        (∏ i, s.1.phase (.inr (f i))) * theta_frame_value N (s.1.right ∘ f) (symmetric_coordinate_matrix N ξ) := det_mul_column _ _
    change _ ≤ ‖n * W s.1 (symmetric_coordinate_matrix N ξ) f ^ 4‖
    rw [e, norm_mul, norm_pow, norm_mul, norm_prod, Complex.norm_natCast,
      Finset.prod_eq_one fun i _ => norm_eq_one_of_pow_eq_one (s.1.phase_pow_eq_one _) (by positivity), one_mul]
    exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (hn ▸ Nat.pos_of_ne_zero (pow_ne_zero _ hM)))
  · obtain ⟨ξ, rfl⟩ := exists_symmetric_coordinates hM hP.1
    refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

end NumberFieldEmbeddings_1
