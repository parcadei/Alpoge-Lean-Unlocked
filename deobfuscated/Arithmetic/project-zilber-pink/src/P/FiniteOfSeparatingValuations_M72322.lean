import P.BlockDiagonalAdjoint_M91164
import P.LocalizedIndicatorWeightSubEq_M74173
import P.ExistsExponentialCountingParameters_M24869
import P.MatrixActionMemOfMapsLe_M10249

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry MvPolynomial Finset differentiable_function_integral_estimate PolynomialMatrix_4 PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting

theorem derivative_transformed_section {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : bounded_power_series_subring θ w ω W) : theta_family_bound θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, projection_eq_of_bracket_eq_zero⟩, transpose_mul_form_eq_form_mul⟩ := h c; ⟨P, p2, ⟨⟨k, shifted_commutator_sandwich_eq_zero.trans (Nat.cast_le.1 p1), mul_106⟩, projection_eq_of_bracket_eq_zero⟩, transpose_mul_form_eq_form_mul⟩

theorem top (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (l : ComplexMatrixIdentities) (g r M : ℕ) (lm : SeparatingLevelCoordinates g M) : valuation_tuple_equivalent M (theta_coordinate_value_pow_four_transform g r) := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  obtain ⟨𝔭, -, h⟩ := (l.module_condition_1 g r).2.1
  obtain ⟨a, b, -⟩ := h _ ((l.continuous_group_condition g r).2.1 τ hτ 0 0 Matrix.isSymm_zero).1
  have s := (lm.exists_nonzero_specialization_factor r 𝔭 _ a).1
  rw [b] at s
  obtain ⟨T, -, e⟩ := s.1
  exact (Set.Subset.antisymm (fun _ m => (e.le m).1) fun p m => ⟨1, one_mem _, p, m, (ConePolynomialRelations.arithmetic_action_one_eq_id exists_square_decomposition_of_quartic p).symm⟩ :
    mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (theta_coordinate_value_pow_four_transform g r) = theta_coordinate_value_pow_four_transform g r) ▸ s

theorem trace_sum_mul_of_commute (fx : ThetaLevelHypotheses) (l1 : coefficientNorm_1) (l : ComplexMatrixIdentities) (dyadic_quadratic_valuation_bound : is_admissible_matrix.uniform_valuative_condition) : arithmetic_family_polynomial_lifting := by
  rintro g r M b f lv hb hn hd f1 pair_eq_code_of_equality exists_integral_regular_representation δ V ⟨𝒢, g1, hV⟩
  obtain ⟨⟨𝒯, hM⟩, -⟩ := dyadic_quadratic_valuation_bound g r M _ _ lv.good
  have hE := A.block_normal_form_of_power_bound fx hM (top l1 fx.matrix_nondegenerate l g r M lv) (Nat.add_le_add_right hn 2) (A.theta_family_bound.mono hd (Nat.le_add_right b 2))
  have evr_100 : (b + 2) ^ A.transfer_of_algebraic_independent_images (Fintype.card (is_admissible_complex_matrix g r M)) + 1 ≤ E 1 b := valuation_comparison_of_relations hb (Le.add (Le.pow (Le.add (.measure_singleton_eq_zero le_rfl) .exists_exponential_counting_parameters)
    (Le.mul (Le.pow .exists_exponential_counting_parameters (Le.mul (Le.add (.measure_singleton_eq_zero hn) .exists_exponential_counting_parameters) (Le.add (.measure_singleton_eq_zero hn) .exists_exponential_counting_parameters))) (Le.pow (Le.add (.measure_singleton_eq_zero hn) .exists_exponential_counting_parameters) .exists_exponential_counting_parameters))) .exists_exponential_counting_parameters)
  generalize (b + 2) ^ A.transfer_of_algebraic_independent_images (Fintype.card (is_admissible_complex_matrix g r M)) = b₀ at hE evr_100
  have e := Fintype.equivFin (is_admissible_complex_matrix g r M)
  generalize Fintype.card (is_admissible_complex_matrix g r M) = n at e hn
  have h_le_5460 : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (bound_mono_right 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (le_expansion 1 x).trans (pair_eq_code_of_equality _)
  have blm_100 := le_expansion 1 b
  have u := exists_exponential_counting_parameters hb hn h_le_5460 f2 (blm_100.trans (Nat.le_add_left _ δ))
  have exi_122 : 65536 ≤ b := hb
  have sY : ∀ W, ideal_rank_relation M V W → W ⊆ theta_coordinate_value_pow_four_transform g r := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun W (h : ideal_rank_relation M V W) => con_100 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, ideal_rank_relation M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, AnalyticFieldExtensions_2.power_series_evaluation_condition ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | ideal_rank_relation M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 le_one_sub_inv_mul =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, le_one_sub_inv_mul W h l⟩⟩
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := AnalyticFieldExtensions_2.extension_property_of_polynomial_property (AnalyticFieldExtensions_2.polynomial_condition_of_valuation_bounds AnalyticFieldExtensions_2.number_field_valuation_condition_holds_1 AnalyticFieldExtensions_2.number_field_valuation_condition_proved_1) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | ideal_rank_relation M V W}) (by omega) (by omega) h_le_5460 f2 (Set.forall_mem_image.2 bracket_quadratic_form_le) fun d p hd hp hR => by
      by_cases ex : ∃ W, ideal_rank_relation M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, tez_100, twm_100⟩ := ex
      obtain ⟨τ, hτ⟩ := tez_100.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := prime_ideal_extension_step fx hM hE (evr_100.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ tez_100 hτ) twm_100.le
        (eva_104 _ tez_100)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (definable_formula_exists_arrays W h) (eva_104 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩, ⟨σ, s1, s2⟩, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_integral_regular_representation _ V' v1 (A.theta_family_bound.mono (derivative_transformed_section v3) (le_expansion 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k mul_106).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (mul_106.totalDegree_le.trans shifted_commutator_sandwich_eq_zero)) (by omega) fun W h l => (eva_104 W h Θ k mul_106).2 ?_
        have c1 : W ⊆ V' := exists_finite_submodule_presentation v1.1 h.1.1 fun Q k a b => (eva_104 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine mul_vec_eq_zero_of_det_ne_zero W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (valuation_subring_le_of_center_le (definable_formula_exists_arrays W h) (eva_104 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, mul_106⟩, -⟩ := g1 P a
        exact (v2 P k mul_106).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (mul_106.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (eva_104 W h P k mul_106).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, valuation_tuple_equivalent M W → valuation_tuple_equivalent M W' → BaseChangeCompatibility (co M) e r W → BaseChangeCompatibility (co M) e r W' → W = W' := fun a b c d =>
    (exists_finite_submodule_presentation b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (exists_finite_submodule_presentation a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | ideal_rank_relation M V W} := fun W h W' h' z => eq h.1 h'.1 (eva_104 W h) (z ▸ eva_104 W' h')
  have mem_subfield_of_algebraic_sequence : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (le_expansion 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u mem_subfield_of_algebraic_sequence ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := prime_ideal_extension_step fx hM hE (evr_100.trans ((Nat.le_add_left _ _).trans mem_subfield_of_algebraic_sequence)) e (bracket_quadratic_form_le W h) (AnalyticFieldExtensions_2.R.ideal_degree_condition_mono
    ((Nat.le_self_pow (by positivity) _).trans u) (matrix_submodule_bound_combined _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (eva_104 W h)
  · exact absurd (a3 _ W (sY W h) (definable_formula_exists_arrays W h) (eva_104 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (eva_104 W h) v2
    exact derivative_transformed_section v3

theorem weighted_eval_image {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) (K : Set ℂ) :
    F.complex_point_set θ' K = F.complex_point_set θ K := by
  have k : ∀ {κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ), (∀ p i, θ' p i = θ p (e i)) →
      F.complex_point_set θ' K ⊆ F.complex_point_set θ K := by
    rintro κ κ' θ θ' e h _ ⟨k, P, a, b, rfl⟩
    refine ⟨k, rename e P, a.rename_isHomogeneous, fun m => ?_, _root_.funext fun p => by
      rw [eval_rename]; exact congrArg (eval · P) (_root_.funext (h p))⟩
    obtain ⟨m, rfl⟩ := Finsupp.mapDomain_surjective e.surjective m
    rw [coeff_rename_mapDomain _ e.injective]; exact b m
  exact (k e h).antisymm (k e.symm fun p i => by rw [h, e.apply_symm_apply])
theorem theta_family_bound_mono {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) {w ω : ℕ}
    {W : Set A} (d : theta_family_bound θ' w ω W) : theta_family_bound θ w ω W := fun c =>
  let ⟨P, a, b, z⟩ := d (e.symm ∘ c)
  ⟨P, a, b, fun p m => (congrArg (eval · P) (_root_.funext fun i => by simp [h])).trans (z p m)⟩
theorem exists_bounded_theta_encoding (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) {g r M R : ℕ} (lm : SeparatingLevelCoordinates g M) (h_loc_15100 : ContainsSpecialLinear_1 R) (exists_common_period_mod_ideal : rep_top_eq_smul g r M R) :
    ∃ (D : dist_le_of_observable_family_close g r M ⊥) (e : Fin D.n ≃ is_admissible_complex_matrix g r M), EncodingSizeBounds D (E 1 R) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  obtain ⟨⟨𝒯, hM⟩, -⟩ := b.finite_index_condition_24 g r M _ _ lm.good
  obtain ⟨D, e, d1, d2⟩ := differentiable_function_integral_estimate.subfield_descent.etale_matrix_lifting l.module_condition_1 (b.adm_100 g r M _ _ lm.good) hM
  refine ⟨D, e, ⟨⟨exists_common_period_mod_ideal.1.trans (le_expansion 1 R), exists_common_period_mod_ideal.2.trans (le_expansion 1 R)⟩, (differentiable_function_integral_estimate.subfield_descent.dimension_and_monomial_count_le (δ := 0) h_loc_15100 (Nat.le_of_add_right_le exists_common_period_mod_ideal.2)
    (Nat.le_of_add_left_le exists_common_period_mod_ideal.2) ((le_expansion 95 M).trans exists_common_period_mod_ideal.1) (Nat.zero_le _) ?_).1,
    fun i => (d1 i).trans_le (le_trans (by norm_num) (h_loc_15100.E 1)), bot_le⟩, d2⟩
  exact ((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).trans_le (differentiable_function_integral_estimate.subfield_descent.card_admissible_matrix_le g r M)

theorem box (σ : Type) [Fintype σ] (Z : ℕ) : ∃ s : Finset (MvPolynomial σ ℤ),
    s.card ≤ (2 ^ Z + 1 + 2 ^ Z) ^ (Z + 1) ^ Fintype.card σ ∧ ∀ f, PolarizedPeriodData Z f → f ∈ s := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (Z + 1)) → ℤ := fun f m => f.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have inj : Set.InjOn φ {f | PolarizedPeriodData Z f} := fun f hf f' hf' h => MvPolynomial.ext _ _ fun m => by
    by_cases z : ∀ i, m i < Z + 1
    · simpa [φ] using congrFun h fun i => ⟨m i, z i⟩
    · obtain ⟨i, hi⟩ := not_forall.1 z
      have : ∀ f : MvPolynomial σ ℤ, PolarizedPeriodData Z f → f.coeff m = 0 := fun f h => by_contra fun n => hi (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i (mem_support_iff.2 n)).trans ((degreeOf_le_totalDegree f i).trans h.1)))
      rw [this f hf, this f' hf']
  have mp : ∀ f ∈ {f | PolarizedPeriodData Z f}, φ f ∈ ((Fintype.piFinset fun _ => Icc (-2 ^ Z : ℤ) (2 ^ Z) :
      Finset ((σ → Fin (Z + 1)) → ℤ)) : Set ((σ → Fin (Z + 1)) → ℤ)) :=
    fun f h => mem_coe.2 <| Fintype.mem_piFinset.2 fun m => mem_Icc.2 (abs_le.1 (h.2 _))
  have fin := Set.Finite.of_injOn mp inj (finite_toSet _)
  refine ⟨fin.toFinset, ?_, fun f h => fin.mem_toFinset.2 h⟩
  rw [← Set.ncard_eq_toFinset_card _ fin]
  refine (Set.ncard_le_ncard_of_injOn φ mp inj (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin, Int.card_Icc]
  exact Nat.pow_le_pow_left (Int.toNat_le.2 (by push_cast; omega)) _

theorem iterated_power_le_growth_bound {R w : ℕ} (h_loc_15100 : ContainsSpecialLinear_1 R) (hw : w ≤ R) :
    (R + R * (w + 2)) * (2 ^ R + 1 + 2 ^ R) ^ (R + 1) ^ (w + 2) ≤ E 1 R := by
  have a : ∀ i, Le i R R := fun _ => Le.measure_singleton_eq_zero le_rfl
  have c : ∀ i, Le (i + 1) R (w + 2) := fun _ => Le.add (.measure_singleton_eq_zero hw) .exists_exponential_counting_parameters
  have d : ∀ i, Le (i + 2) R (2 ^ R) := fun i => Le.pow .exists_exponential_counting_parameters (a i)
  have h : Le 7 R _ := ((a 5).add ((a 4).mul (c 3))).mul
    ((((d 0).add (Le.exists_exponential_counting_parameters (a := 1))).add (d 1)).pow (((a 1).add (Le.exists_exponential_counting_parameters (a := 1))).pow (c 1)))
  exact valuation_comparison_of_relations h_loc_15100 h.mono

theorem finite_of_separating_valuations (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (p2 : scalar_extension_condition_1.BinaryPolynomial_1) : witt_lift_matrix_condition := by
  intro z g M lv lm r w R exists_common_period_mod_ideal hw
  classical
  have h_loc_15100 : ContainsSpecialLinear_1 R := (lv.indexed_integral_expression.E 95).mono exists_common_period_mod_ideal.1
  obtain ⟨D, e, lie_representation_subquotient, d2⟩ := exists_bounded_theta_encoding l b lm h_loc_15100 exists_common_period_mod_ideal
  obtain ⟨s₀, s1, s2⟩ := box (Fin (w + 2)) R
  obtain ⟨s, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ : ∃ s : Finset (MvPolynomial (Fin (w + 2)) ℤ), s.card ≤ s₀.card ∧
      ∀ f, f ∈ s ↔ f ≠ 0 ∧ PolarizedPeriodData R f ∧ ∃ k, f.IsHomogeneous k :=
    ⟨s₀.filter _, card_filter_le _ _, fun f => mem_filter.trans (and_iff_right_of_imp fun h => s2 f h.2.1)⟩
  choose! k hk using fun f (h : f ∈ s) => ((determinant_product_equations_of_pos f).1 h).2.2
  let 𝒢 := Set.range fun c : Fin (w + 2) → is_admissible_complex_matrix g r M =>
    (rename (Sum.inr ∘ e.symm ∘ c) (∏ f ∈ s, f) : MvPolynomial (Fin 0 ⊕ Fin D.n) ℤ)
  have pr : FiniteMatrixPresentation (E 1 R) 𝒢 := by
    rintro _ ⟨c, rfl⟩
    refine ⟨closed_projective_embedding_mono (b := (R + R * (w + 2)) * s.card) (fun t ρ r1 r2 => ?_) ((Nat.mul_le_mul_left _ (mul_vec_eq_zero_of_det_ne_zero.trans s1)).trans ?_),
      ∑ f ∈ s, k f, fun m' hm => ?_⟩
    · rw [aeval_rename, map_prod, norm_prod, pow_mul, pow_mul, ← mul_pow, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun f hf => (p2 _ f R (2 ^ R) ((determinant_product_equations_of_pos f).1 hf).2.1.1
        (fun m => by exact_mod_cast ((determinant_product_equations_of_pos f).1 hf).2.1.2 m) _ ρ r1 fun i => r2 _).trans ?_
      have : (R : ℝ) + 1 ≤ 2 ^ R := by exact_mod_cast Nat.lt_two_pow_self
      rw [Fintype.card_fin, pow_add (2 : ℝ), pow_mul, mul_comm ((2 : ℝ) ^ R)]
      have p : (0 : ℝ) ≤ 2 ^ R := pow_nonneg zero_le_two R
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg R) zero_le_one) this _) p)
        (pow_le_pow_right₀ r1 (Nat.le_add_right _ _)) (pow_nonneg (zero_le_one.trans r1) R) (mul_nonneg (pow_nonneg p _) p)
    · rw [Fintype.card_fin]
      exact iterated_power_le_growth_bound h_loc_15100 hw
    · obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
      rw [← IsHomogeneous.prod s (fun f => f) k hk h₀, Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
      rfl
  have eZ : ∀ a, EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a = matrix_coefficient_family_1 g r M w R := fun a => Set.ext fun T => and_congr_right fun _ => by
    refine Set.forall_mem_range.trans (forall_congr' fun c => ?_)
    rw [aeval_rename, map_prod, prod_eq_zero_iff, show Sum.elim a (D.θ T) ∘ Sum.inr ∘ e.symm ∘ c = co M T ∘ c from
      _root_.funext fun i => by simp [d2]]
    simp only [determinant_product_equations_of_pos, and_assoc]
  refine ⟨weighted_eval_image e d2 _ ▸ eZ _ ▸ (A.filtration_family_bound pr F.Alg_100 Fin.elim0).ofl_100 subset_rfl, ?_⟩
  obtain ⟨ω, a1, a2, a3, le_one_sub_inv_mul⟩ := z g M lv r ⊥ D _ lie_representation_subquotient 0 (Nat.zero_le _) 𝒢 pr Fin.elim0 1 0
    ⟨⊥, {}, Fin.elim0, IntermediateField.finrank_bot.le, fun i => i.elim0, by simp [galois_equivariant_correspondence_growth.ht]⟩
  rw [eZ, show F.exists_valuation_comparison_family D.θ = F.exists_valuation_comparison_family (co M) from weighted_eval_image e d2 _] at a2 a3 le_one_sub_inv_mul
  rw [exp_iterate_add] at a1
  have h : ω ≤ E (700 * ((g + r) ^ 2 + 3)) R := by
    refine le_trans ?_ ((con_101 h_loc_15100 (Le.pow (Le.exists_exponential_counting_parameters (a := 3)) (Le.measure_singleton_eq_zero (le_refl (E (600 * ((g + r) ^ 2 + 3) + 1) R))))).trans
      (exp_bound_mono (by omega) R))
    generalize E (600 * ((g + r) ^ 2 + 3) + 1) R = c at a1
    norm_num at a1
    exact_mod_cast a1
  exact ⟨a2, a3.trans h, fun W m => A.theta_family_bound.mono (theta_family_bound_mono e d2 (le_one_sub_inv_mul W m).1) h⟩

end is_admissible_matrix.period_block_projection
