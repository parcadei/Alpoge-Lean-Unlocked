import P.EmbeddingWeightHypotheses_M35156
import P.ExistsExponentialCountingParameters_M01991
import P.PointedExtensionBound_M42888
import P.ExistsIntertwiningEquiv_M00885

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.R.induced_specialization
open Matrix Filter Topology finite_scale_index finite_scale_index.H finite_scale_index.Z finite_scale_index.Z.Ari_100 finite_scale_index.Z.PolynomialExpressionBound IntermediateField NumberField
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant ht definable_coordinate_bounds DifferentialHeightData FiniteVariableFamily matrix_subspace_map_condition preserves_tagged_data RationalAndLocalMatrixData)
open Module (finrank)

section
variable {k : Equ_100} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ}
theorem abs_norm_eq_prime (k : Equ_100) [NumberField k] : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
theorem differential_height_nonneg (h : DifferentialHeightData k P t) : 0 ≤ t :=
  nonneg_of_mul_nonneg_left (Finset.sum_empty.ge.trans (h ∅ (by simp))) (one_pos.trans_le (abs_norm_eq_prime k))
theorem differential_height_data_mono (wt : FiniteVariableFamily) (h : DifferentialHeightData k P t) (e : ∀ O (p : ℕ), p.Prime → O.valuation (p : ℂ) < 1 → Q O → P O) : DifferentialHeightData k Q t := by
  simpa using (wt k).1 Unit Finset.univ (fun _ => P) (fun _ => t) Q (fun _ _ => h)
    fun O ⟨p, a, b⟩ q => ⟨(), Finset.mem_univ _, e O p a b q⟩
theorem differential_height_of_cover (wt : FiniteVariableFamily) (h : DifferentialHeightData k P s) (h' : DifferentialHeightData k Q t) : DifferentialHeightData k (fun O => P O ∨ Q O) (s + t) := by
  simpa using (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b s t) (fun O => P O ∨ Q O)
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => q.elim (fun a => ⟨true, Finset.mem_univ _, a⟩) fun a => ⟨false, Finset.mem_univ _, a⟩
end

theorem con_101 (bounded_polynomial_projection : field_height_constant_le_finrank_sq_add_sum) (wt : FiniteVariableFamily) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : Equ_100) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → DifferentialHeightData K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → preserves_tagged_data O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : Equ_100) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      field_height_constant k ≤ field_height_constant K + c * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  obtain ⟨c, hc⟩ := bounded_polynomial_projection
  refine ⟨|c|, abs_nonneg c, fun K _ κ _ ξ S n Q l hn hS hQ h => ?_⟩
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI exists_extension_matrix_data : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ RationalAndLocalMatrixData K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => differential_height_data_mono wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, exists_extension_matrix_data, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))) ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (differential_height_nonneg hQ)

theorem polynomial_expression_bound_map_of_monomials {c e w f n L L₁ L₂ t d d₁ d₂ : ℝ} (c0 : 0 ≤ c) (e0 : 0 ≤ e) (wei_121 : 0 ≤ w) (pair_eq_code_of_equality : 0 ≤ f) (n0 : 0 ≤ n) (h_loc_19327 : 0 ≤ L) (t0 : 0 ≤ t)
    (d0 : 1 ≤ d) (a0 : 0 ≤ d₁) (exi_122 : 0 ≤ d₂) (a : d₁ ≤ d * e) (b : d₂ ≤ d₁ * f) (h₁ : L₁ ≤ L + c * d₁ ^ 2 + e * w)
    (h₂ : L₂ ≤ L₁ + c * d₂ ^ 2 + f * (t + n)) :
    L₂ + d₂ ≤ (1 + c * e ^ 2 + e * w + c * (e * f) ^ 2 + f + f * n + e * f) * (L + t + d ^ 2) := by
  have b' : d₂ ≤ d * (e * f) := b.trans ((mul_le_mul_of_nonneg_right a pair_eq_code_of_equality).trans (mul_assoc _ _ _).le)
  have exists_continuous_polynomial_divided_difference : d ≤ d ^ 2 := le_self_pow₀ d0 two_ne_zero
  obtain ⟨R, hR⟩ : ∃ R, R = L + t + d ^ 2 := ⟨_, rfl⟩
  have r2 : d ^ 2 ≤ R := by linarith
  have sq : ∀ {x u : ℝ}, 0 ≤ x → x ≤ d * u → c * x ^ 2 ≤ c * (R * u ^ 2) := fun x0 h => mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ x0 h 2).trans ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))) c0
  have s1 := sq a0 a
  have s2 := sq exi_122 b'
  have mul_vec_eq_zero_of_det_ne_zero := le_mul_of_one_le_right (mul_nonneg e0 wei_121) (show 1 ≤ R by linarith)
  have determinant_product_equations_of_pos := le_mul_of_one_le_right (mul_nonneg pair_eq_code_of_equality n0) (show 1 ≤ R by linarith)
  have det_102 := mul_le_mul_of_nonneg_left (show t ≤ R by linarith) pair_eq_code_of_equality
  have dominates_ackermann_of_graded_generators := mul_le_mul_of_nonneg_right (exists_continuous_polynomial_divided_difference.trans r2) (mul_nonneg e0 pair_eq_code_of_equality)
  have inv_seven_mem_valuation_subring : L ≤ R := by linarith
  rw [← hR]
  linarith

theorem derivation_of_leibniz_1 (wt : FiniteVariableFamily) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (r2 : prime_dvd_discr_of_nontrivial_action) (ga : number_field_prime_condition_16) (fr : theta_congruence_up_to_sign) (bounded_polynomial_projection : field_height_constant_le_finrank_sq_add_sum) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {M a : ℕ}
    {𝒜 : Fin a → transform_compatible D.n ℚ} (L : Sig_100 M 𝒜) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y (k : Equ_100) [NumberField k] (t : ℝ), C.GeneratedFunctionAlgebra k y → DifferentialHeightData k (CoprimeTripleSequence C y) t →
      ∀ x ∈ D.X, SiegelGeometry.HomogeneousEliminationData (C.θ 3 y) (C.θ 3 x) → ∃ (k' : Equ_100) (_ : NumberField k'), (∀ c₀ j, weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x j ∈ k') ∧
        field_height_constant k' + finrank ℚ k' ≤ c * (field_height_constant k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have lie_word_functional_list := prime_power_modulus_comparison L
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := fr D C M L.1 lie_word_functional_list
  obtain ⟨Δ, hΔ⟩ := exists_theta_addition_numerator D L.1
  obtain ⟨c, c0, hc⟩ := con_101 bounded_polynomial_projection wt f1
  haveI := adjoin.finiteDimensional (C.base M L.1 lie_word_functional_list).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  obtain ⟨S, hS⟩ : ∃ S : Finset (Unit → ℂ), ∀ σ : ℂ ≃+* ℂ, (fun _ => σ (C.ζ M)) ∈ S := by
    obtain ⟨P, P0, hP⟩ := (C.base M L.1 lie_word_functional_list).2
    exact ⟨(P.aroots ℂ).toFinset.image fun z _ => z, fun σ => Finset.mem_image.2 ⟨σ (C.ζ M), Multiset.mem_toFinset.2
      (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom _ P).trans (by rw [hP, map_zero])⟩), rfl⟩⟩
  have eventually_zero_of_wronskian_eq_zero := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮C.ζ M⟯)
  have eta_100 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  refine ⟨1 + c * (S.card : ℝ) ^ 2 + S.card * Real.log ((discr ℚ⟮C.ζ M⟯).natAbs : ℕ) + c * ((S.card : ℝ) * Δ.card) ^ 2 + Δ.card +
    Δ.card * Real.log N + S.card * Δ.card, by have := eta_100 N; have := eta_100 (discr ℚ⟮C.ζ M⟯).natAbs; positivity,
    fun y k _ t I reduction_of_canonical_height_hypotheses x m p => ?_⟩
  obtain ⟨k₁, _, l1, map_zeta_ratio_inv_action, d1, evr_100⟩ := hc k Unit (fun _ => C.ζ M) S _ _ _ le_rfl (fun σ _ => hS σ) ((wt k).2.1 _ eventually_zero_of_wronskian_eq_zero)
    fun O q σ τ qp v successor_submodule_condition _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v successor_submodule_condition ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((def_100 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.norm_kronecker_eq_mul 3,
      SiegelGeometry.F.FilteredMatrixExpansion D.X (C.θ M) σ x (arithmeticAction_1 γ x) ∧ ∀ c₀ j, σ (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x j) = weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (arithmeticAction_1 γ x) j := fun σ s => by
    have blo_106 := s _ (map_zeta_ratio_inv_action ())
    have unit_equation_ratio_height_le := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := exists_frame_representative C L.1 lie_word_functional_list unit_equation_ratio_height_le blo_106 m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (ratio_eq_of_homogeneous_elimination_1 p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 lie_word_functional_list blo_106).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L unit_equation_ratio_height_le blo_106 a1 a2⟩
  obtain ⟨k₂, exists_extension_matrix_data, -, determinant_product_equations_of_fintype, d2, blm_100⟩ := hc k₁ _ (fun j : _ × _ => weight_pairing_of_twisted_conjugacy C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => weight_pairing_of_twisted_conjugacy C M 𝒜 j.1 (arithmeticAction_1 δ x) j.2) _ _ _ Finset.card_image_le
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← weight_pairing_invariant C L d3 (rescaled_vector_mem d2 m), ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right])
    (differential_height_of_cover wt (((wt k).2.2.2 k₁ _ t 0 l1).1 reduction_of_canonical_height_hypotheses) ((wt k₁).2.1 N is_compatible_lie_extension)) fun O q σ τ _ _ successor_submodule_condition al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := valuation_le_of_norm_identity O ((C.base M L.1 lie_word_functional_list).1.model.ne x m)
      have polynomial_size_bound_5 := hN x m γ g O s ((v1 O N).eq_or_lt.resolve_right fun z => h' (.inr z))
        (fun ⟨t, t1, t2, matrix_submodule_bound_combined⟩ => h' (.inl ⟨t, by simpa only [ratio_eq_of_homogeneous_elimination_1 p] using t1, (right_coordinate_ne_zero p t).1 t2,
          by simpa only [ratio_eq_of_homogeneous_elimination_1 p] using matrix_submodule_bound_combined⟩)) s1 ((eq_zero_of_all_conjugates_killed j s).2 s1) fun i => ⟨s2 i, by
            rw [← filtered_expansion_entries j, show τ (exists_intermediate_field_with_indep_generators (C.θ M) s x i) = σ (exists_intermediate_field_with_indep_generators (C.θ M) s x i) from e (s, .inl i)]
            exact successor_submodule_condition _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (weight_pairing_invariant C L polynomial_size_bound_5 m i.1) i.2)
  exact ⟨k₂, exists_extension_matrix_data, fun c₀ j => determinant_product_equations_of_fintype (c₀, j), polynomial_expression_bound_map_of_monomials c0 (Nat.cast_nonneg _) (eta_100 _) (Nat.cast_nonneg _) (eta_100 _) (field_height_constant_nonneg_2 k) (differential_height_nonneg reduction_of_canonical_height_hypotheses) (abs_norm_eq_prime k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 evr_100 blm_100⟩

theorem exists_exponential_counting_parameters {r m R H h u c : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (m0 : 0 ≤ m) (maximal_valuation_difference : 1 ≤ R) (c0 : 0 ≤ c) (a : r * (m + 1) * R < H) (b : H ≤ r * h)
    (e : u ≤ c * R) : 1 ≤ h ∧ u / h ≤ c * (1 / (m + 1)) := by
  have k : (m + 1) * R < h := lt_of_mul_lt_mul_left ((mul_assoc _ _ _).ge.trans_lt (a.trans_le b)) tendsto_inv_pow_at_top_zero
  have h1 : 1 ≤ h := (one_le_mul_of_one_le_of_one_le (by linarith) maximal_valuation_difference).trans k.le
  refine ⟨h1, ?_⟩
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  exact (mul_le_mul_of_nonneg_right e (by linarith)).trans
    ((by ring : c * R * (m + 1) = c * ((m + 1) * R)).trans_le (mul_le_mul_of_nonneg_left k.le c0))

theorem valuation_of_local_product (lim : is_admissible_matrix.paired_orbit_test_and_nontriviality) (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) (wt : FiniteVariableFamily) (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (r2 : prime_dvd_discr_of_nontrivial_action) : even_theta_condition_of_theta_field :=
    fun analytic_invariant_function_property plus norm_kronecker_eq_mul ga fr bounded_polynomial_projection S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : complex_coordinate_condition D.n ℝ) (k : Equ_100) (_ : NumberField k) (ξ : _) (t : ℝ), equivariant_coordinate_condition_1 C y k ξ ∧ DifferentialHeightData k (CoprimeTripleSequence C y) t ∧
      (Fintype.card (Fin (C.r 3)) : ℝ) ^ 2 * (m + 1) * (field_height_constant k + t + (finrank ℚ k : ℝ) ^ 2) < ht ξ :=
    fun m => by_contra fun n => h ⟨_, fun y k exists_extension_matrix_data ξ t a b => not_lt.1 fun c => n ⟨y, k, exists_extension_matrix_data, ξ, t, a, b, c⟩⟩
  choose y k exists_extension_matrix_data η t hi hr hh using h'
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1.1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ Alg_100 (hyperfilter ℕ) (fun m => exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m)) algebraic_numbers_countable_3).1
  obtain ⟨p, hp, p1, rfl⟩ := exists_nonvanishing_frame_point C dq (fun m => (hi m).1.1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, exists_preimage_of_mem_degree_zero, lv, p0, bas, analytic_germ_comparison_1⟩ := plus D C p hp c₁ p1
  obtain ⟨x, exists_square_decomposition_of_quartic, hx⟩ := PolynomialExpressionBound.lift C lim norm_kronecker_eq_mul n hp p1 l exists_preimage_of_mem_degree_zero lv p0
  obtain ⟨c, c0, hc⟩ := derivation_of_leibniz_1 wt f1 r2 ga fr bounded_polynomial_projection C lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : Equ_100 // NumberField k'}, (∀ j, weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @field_height_constant k'.1 k'.2 + finrank ℚ k'.1 ≤ c * (field_height_constant (k m) + t m + (finrank ℚ (k m) : ℝ) ^ 2) := hx.mono fun m b =>
    let ⟨k', h_arg_2119, u⟩ := hc (y m) (k m) (t m) (hi m).1 (hr m) (x m) b.1 b.2.2
    ⟨⟨k', h_arg_2119⟩, u.1 c₀, u.2⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m)) ∧
      (@field_height_constant (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m)) ≤ c * (1 / ((m : ℝ) + 1)) := by
    filter_upwards [hk, n] with m evr_100 blm_100
    exact exists_exponential_counting_parameters (sq_nonneg _) m.cast_nonneg
      (le_add_of_nonneg_of_le (add_nonneg (field_height_constant_nonneg_2 _) (differential_height_nonneg (hr m))) (one_le_pow₀ (abs_norm_eq_prime _))) c0 (hh m)
      ((h0.1 _ (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m))).2.2.2 (k m) (η m) (fun z => div_ne_zero blm_100 blm_100 (congrFun z c₁))
        fun i => ((hi m).2 i).trans (div_div_div_cancel_right₀ blm_100 _ _).symm).2 evr_100.2
  have pos : ∀ m, 0 < max 1 (complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : is_admissible_matrix.galois_equivariant_correspondence_growth.NumberFieldUltrafilterData := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@field_height_constant_nonneg_2 _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      ((mul_zero c ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).mono_left Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have spe_100 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m evr_100 blm_100
    exact funext fun i => (congrFun evr_100 _).symm.trans ((exists_intertwining_equiv C exists_preimage_of_mem_degree_zero c₀ (x m) i).trans (congrFun blm_100.2.1 i))
  have key := analytic_invariant_function_property T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (ultrafilter_limit_congr_1 exists_square_decomposition_of_quartic hw) bas ⟨c₁, (exists_intertwining_equiv C exists_preimage_of_mem_degree_zero c₀ p c₁).trans (div_self p1)⟩ analytic_germ_comparison_1
    (1 / 2) one_half_pos
  · obtain ⟨m, evr_100, blm_100, def_100⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (spe_100.and e2)).exists
    replace evr_100 : complex_vector_height (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (y m))) := evr_100
    rw [blm_100, max_eq_right def_100.1] at evr_100
    linarith [def_100.1]
  refine (spe_100.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact pointed_extension_bound h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

theorem valuation_condition_of_embedding_weights (a : EmbeddingWeightHypotheses) (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (r2 : prime_dvd_discr_of_nontrivial_action) : even_theta_condition_of_theta_field := valuation_of_local_product a.k.differential_data a.h0 a.wt dq f1 r2

end ArithmeticMatrix.R.induced_specialization
