import P.DisjointAverageNormDistBounds_M97399
import P.AevalPderivPolynomialAeval_M04116
set_option autoImplicit false
noncomputable section
namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem.ExtensionValuation_1
open Filter Submodule

variable {F K L σ : Type} [Field F] [Field K] [Field L] [Fintype σ] [DecidableEq σ] {W : ValuationSubring K} {a b : K} {p : ℕ} {i : σ}
def commute_or_bounded_common_multiple (W : ValuationSubring K) : W →+* RationalSymplecticTransport W := IsLocalRing.residue W
theorem linear_map_eq_on_root_span (a : W) : derivation_residue_set W a = commute_or_bounded_common_multiple W a := dif_pos a.2
theorem derivation_residue_set_mul (h : a ∈ W) (k : b ∈ W) : derivation_residue_set W (a * b) = derivation_residue_set W a * derivation_residue_set W b :=
  (linear_map_eq_on_root_span (⟨a, h⟩ * ⟨b, k⟩)).trans ((map_mul ..).trans (congrArg₂ _ (linear_map_eq_on_root_span _).symm (linear_map_eq_on_root_span _).symm))
theorem derivation_residue_set_add (h : a ∈ W) (k : b ∈ W) : derivation_residue_set W (a + b) = derivation_residue_set W a + derivation_residue_set W b :=
  (linear_map_eq_on_root_span (⟨a, h⟩ + ⟨b, k⟩)).trans ((map_add ..).trans (congrArg₂ _ (linear_map_eq_on_root_span _).symm (linear_map_eq_on_root_span _).symm))
theorem residue_pow_1 (h : a ∈ W) (n : ℕ) : derivation_residue_set W (a ^ n) = derivation_residue_set W a ^ n :=
  (linear_map_eq_on_root_span (⟨a, h⟩ ^ n)).trans ((map_pow ..).trans (congrArg (· ^ n) (linear_map_eq_on_root_span _).symm))
theorem residue_eq_zero_iff_lt_one : derivation_residue_set W 0 = 0 := (linear_map_eq_on_root_span 0).trans (map_zero _)
theorem derivative_ne_zero_of_inverse_mem (n : a ≠ 0) (h : a ∈ W) (k : a⁻¹ ∈ W) : derivation_residue_set W a ≠ 0 := left_ne_zero_of_mul_eq_one
  ((derivation_residue_set_mul h k).symm.trans ((congrArg _ (mul_inv_cancel₀ n)).trans ((linear_map_eq_on_root_span 1).trans (map_one _))))
theorem residue_det {A : Matrix σ σ K} (h : ∀ i j, A i j ∈ W) : derivation_residue_set W A.det = (Matrix.of fun i j => derivation_residue_set W (A i j)).det := by
  have e : A.det = ((Matrix.of fun i j => (⟨_, h i j⟩ : W)).det : W) := (W.subtype.map_det (Matrix.of fun i j => ⟨_, h i j⟩)).symm
  rw [e, linear_map_eq_on_root_span, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => (linear_map_eq_on_root_span ⟨_, h i j⟩).symm)
theorem scalar_of_preserves_annihilator [CharZero K] [CharZero L] [Algebra K L] (V : ValuationSubring ℚ) (W : ValuationSubring K) (W' : ValuationSubring L) [o : LocalAutomorphismCompatibility V W]
    [o' : LocalAutomorphismCompatibility V W'] [h_arg_10390 : LocalAutomorphismCompatibility W W'] (c : RationalSymplecticTransport V) : ∃ q : ℚ, (q : K) ∈ W ∧ (q : L) ∈ W' ∧ (∀ x : RationalSymplecticTransport W', c • x = derivation_residue_set W' q * x ∧ c • x = derivation_residue_set W q • x) ∧
      ∀ u : σ → RationalSymplecticTransport W, (derivation_residue_set W q, derivation_residue_set W q) ∈ IntegralMatrixHypotheses u i := by
  obtain ⟨q, rfl⟩ : ∃ q, commute_or_bounded_common_multiple V q = c := IsLocalRing.residue_surjective c
  have e : o'.β (commute_or_bounded_common_multiple V q) = derivation_residue_set W' q.1 := linear_map_eq_on_root_span q ▸ o'.bounded_rename_monomial_mul_var.2 q
  refine ⟨q, o.bounded_rename_monomial_mul_var.1.ge q.2, o'.bounded_rename_monomial_mul_var.1.ge q.2, fun x => ⟨congrArg (· * x) e, congrArg (· * x) (e.trans ?_)⟩, fun u => ?_⟩
  · rw [h_arg_10390.bounded_rename_monomial_mul_var.2, map_ratCast]
  · rw [show derivation_residue_set W q.1 = o.β (commute_or_bounded_common_multiple V q) from linear_map_eq_on_root_span q ▸ (o.bounded_rename_monomial_mul_var.2 q).symm]
    exact eval_diagonal_series (W := V.toSubring) (o.β.comp (commute_or_bounded_common_multiple V)) q
theorem cartier_operator_reindex {z : σ → L} {C C' : L →+ L} (h : CartierOperatorData p z C) (h' : CartierOperatorData p z C') (g : L) : C g = C' g := by
  obtain ⟨a, rfl⟩ := h.gen g
  simp only [map_sum, h.lin, h'.lin, h.mon, h'.mon]
theorem approximate_root_translation_comparison (valuation_extension_condition_holds_3 : cartier_operator_data_existence) (homogeneous_relations_change_basis : bounded_splitting_with_affine_relations) (exists_maximal_ideal_of_valuation : iterate_continuity_condition) [Algebra F K] [Algebra F L] [CharP F p] [CharP K p] [PerfectField F] (hp : p.Prime)
    (β : K →+* L) {v : σ → K} {D D'} (f : DifferentialGeneratingSystem (k := F) (β ∘ v) D) (f' : DifferentialGeneratingSystem (k := F) v D') {z C} (c : CartierOperatorData p z C) (n : exists_section_derivative_matrix D z ≠ 0) {h x : L} {y}
    (e : (preimage_of_embedding β (h ^ p * exists_section_derivative_matrix D z * x), y) ∈ IntegralMatrixHypotheses v i) : ∃ y, (preimage_of_embedding β (h * exists_section_derivative_matrix D z * C x), y) ∈ IntegralMatrixHypotheses v i := by
  obtain ⟨C₁, c₁⟩ := valuation_extension_condition_holds_3 p F L σ _ D hp f
  obtain ⟨C₂, c₂⟩ := valuation_extension_condition_holds_3 p F K σ _ D' hp f'
  obtain ⟨C₃, c₃, k⟩ := homogeneous_relations_change_basis p F L σ _ D hp f C₁ z c₁ n
  rw [cartier_operator_reindex c c₃, mul_assoc, mul_comm (exists_section_derivative_matrix D z), ← k, ← c₁.lin, (exists_maximal_ideal_of_valuation p K L σ β v C₂ C₁ hp c₂ c₁).2, mul_comm x, ← mul_assoc]
  exact exists_image_pair_of_cartier hp.pos c₂.lin c₂.mon e
variable {W : CompatibleLieCongruences} (R : CompatibleValuationFamily W) [BoundedProductRing K] [BoundedProductRing L] {v : σ → K}
include R
theorem residue_mem_integral_matrix (h : (a, b) ∈ IntegralMatrixHypotheses v i) : ∀ᶠ p in InseparableResidueComparison, a ∈ W K p ∧ b ∈ W K p ∧ (derivation_residue_set (W K p) a, derivation_residue_set (W K p) b) ∈ IntegralMatrixHypotheses (derivation_residue_set (W K p) ∘ v) i := by
  obtain ⟨d, k⟩ := integral_matrix_relation_descent h
  filter_upwards [R.mem K a, R.mem K b, R.mem K d, eventually_all.2 fun j => R.mem K (v j)] with p x y z w
  refine ⟨x, y, ?_⟩
  rw [show derivation_residue_set _ a = _ from linear_map_eq_on_root_span ⟨a, x⟩, show derivation_residue_set _ b = _ from linear_map_eq_on_root_span ⟨b, y⟩, show derivation_residue_set (W K p) ∘ v = commute_or_bounded_common_multiple _ ∘ fun j => ⟨v j, w j⟩ from
    funext fun j => linear_map_eq_on_root_span ⟨_, w j⟩]
  exact k _ _ (W K p).subtype _ _ _ _ ⟨d, z⟩ Subtype.val_injective rfl rfl rfl rfl
theorem residue_mem_span [Algebra K L] {A : ValuationSubring K} (e : ∀ a ∈ A, ∃ b, (a, b) ∈ IntegralMatrixHypotheses v i) {m : Set L} {x : L} (h : x ∈ span A m) :
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W L p)], derivation_residue_set (W L p) x ∈ span ((IntegralMatrixHypotheses (derivation_residue_set (W K p) ∘ v) i).map (RingHom.fst _ _)) (derivation_residue_set (W L p) '' m) := by
  induction h using span_induction with
  | mem x h => exact .of_forall fun p _ => subset_span ⟨x, h, rfl⟩
  | zero => exact .of_forall fun p _ => residue_eq_zero_iff_lt_one (W := W L p) ▸ zero_mem _
  | add x y _ _ a b =>
    filter_upwards [a, b, R.mem L x, R.mem L y] with p a b c d _
    rw [derivation_residue_set_add c d]; exact add_mem a b
  | smul c x _ a =>
    obtain ⟨y, e⟩ := e c c.2
    filter_upwards [a, residue_mem_integral_matrix R e, R.mem L x] with p a b d o
    rw [show c • x = algebraMap K L c * x from Algebra.smul_def c.1 x, derivation_residue_set_mul (W := W L p) (a := algebraMap K L c) (o.bounded_rename_monomial_mul_var.1.ge b.1) d, ← o.bounded_rename_monomial_mul_var.2]
    exact smul_mem _ (⟨_, _, b.2.2, rfl⟩ : (IntegralMatrixHypotheses (derivation_residue_set (W K p) ∘ v) i).map (RingHom.fst _ _)) a
theorem eventually_map_pow_mul (exists_map_of_projective_relations : prime_power_window_extension_condition) [BoundedProductRing ℚ] {G H : Submodule ℚ L} (g : G.FG) (h : H.FG) (n : ℕ) : ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W ℚ p) (W L p)],
    disjoint_average_norm_dist_bounds (W ℚ p) (W L p) (G ^ n * H) = disjoint_average_norm_dist_bounds _ _ G ^ n * disjoint_average_norm_dist_bounds _ _ H := by
  induction n with
  | zero => exact .of_forall fun p _ => by simp
  | succ n ih =>
    filter_upwards [ih, ((exists_map_of_projective_relations W R ℚ L).2.2.2 _ _ g ((g.pow n).mul h)).1] with p a b _
    rw [pow_succ', mul_assoc, b.1, a, pow_succ', mul_assoc]
omit R [BoundedProductRing K] in
theorem fg_adjoin_and_is_transcendence_basis {u : σ → L} {D} (f : DifferentialGeneratingSystem (k := ℚ) u D) : ∃ (K : Type) (_ : Field K) (_ : BoundedProductRing K) (_ : Algebra K L) (v : σ → K) (D' : _),
    FiniteDimensional K L ∧ algebraMap K L ∘ v = u ∧ Subfield.closure (Set.range v) = ⊤ ∧ DifferentialGeneratingSystem (k := ℚ) v D' := by
  obtain ⟨K, _, _, _, v, fin, rfl, top⟩ := exists_valuation_adapted_coordinates u f.fin
  choose D' h using fun a => aev_100 top (D a) (f.dual a)
  refine ⟨K, _, ⟨(adjoin_range_separable top).1, fun a h => ?_⟩, _, v, D', fin, rfl, top, h, .of_comp (algebraMap K L).toRatAlgHom f.ind, (adjoin_range_separable top).2.1,
    (adjoin_range_separable top).2.2⟩
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (BoundedProductRing.reg _ (h.algHom (algebraMap K L).toRatAlgHom))
  exact IntermediateField.mem_bot.2 ⟨q, (algebraMap K L).injective ((map_ratCast _ q).trans e)⟩

omit R in
theorem val (exists_map_of_projective_relations : prime_power_window_extension_condition) (valuation_lifting_condition_holds_1 : valuation_lifting_condition_15) (valuation_extension_condition_holds_3 : cartier_operator_data_existence) (homogeneous_relations_change_basis : bounded_splitting_with_affine_relations) (exists_maximal_ideal_of_valuation : iterate_continuity_condition) : prime_field_principle := by
  intro W R L σ _ _ _ _ z _ s G I H _ s0 fg exists_support_pairing M O u i D w exists_valuation_comparison_family g_of_lefschetz_and_symmetric_operators f exists_monic_division_degree_bound wei_121 hy g exists_congruent_lift_of_small_coordinates
  refine or_iff_not_imp_left.2 fun reduction_of_canonical_height_hypotheses => ?_
  have : BoundedProductRing ℚ := ⟨⟨∅, eq_top_iff.2 fun x _ => IntermediateField.algebraMap_mem _ x⟩, fun a _ => IntermediateField.algebraMap_mem _ a⟩
  obtain ⟨K, _, _, _, v, D', fin, rfl, top, f'⟩ := fg_adjoin_and_is_transcendence_basis f
  obtain ⟨A, h, n, m, κ, T, eval_sum_eq_zero_map, complex_block_matrix, h_loc_24655, hT, lt, n1, power_growth_estimate_of_le_pow⟩ := pre f'.ind top O exists_monic_division_degree_bound.1 exists_monic_division_degree_bound.2.1 exists_monic_division_degree_bound.2.2 I fg exists_support_pairing exists_valuation_comparison_family s0 wei_121 hy exists_congruent_lift_of_small_coordinates (not_lt.1 reduction_of_canonical_height_hypotheses)
  refine ⟨_, lt, ?_⟩
  obtain ⟨matrix_family_bounded_sum, rfl⟩ := id exists_valuation_comparison_family
  obtain ⟨polynomial_atlas_data, rfl⟩ := id fg
  choose t ht using fun r => (fg.pow n).mul (exists_support_pairing r)
  choose y hy using fun x : m => eval_sum_eq_zero_map _ (n1 x x.2).1
  have k := exists_map_of_projective_relations W R ℚ L
  filter_upwards [g_of_lefschetz_and_symmetric_operators, (exists_map_of_projective_relations W R K L).1, (exists_map_of_projective_relations W R ℚ K).1, k.2.2.1 _ matrix_family_bounded_sum.finite_toSet, k.2.2.1 _ polynomial_atlas_data.finite_toSet,
    (eventually_all_finset I).2 fun r u => (k.2.2.1 _ (t r).finite_toSet).and ((eventually_map_pow_mul R exists_map_of_projective_relations fg (exists_support_pairing r) n).and ((eventually_all_finset (t r)).2
      fun x a => (R.mem L x).and (residue_mem_span R eval_sum_eq_zero_map (power_growth_estimate_of_le_pow r u x (ht r ▸ subset_span a))))),
    (k.2.2.2 _ _ exists_valuation_comparison_family exists_valuation_comparison_family).2 ((algebraMap K L).toRatAlgHom.toLinearMap ∘ₗ T), (valuation_lifting_condition_holds_1 W R K L).1 fin, (valuation_lifting_condition_holds_1 W R L L).2 σ _ D f,
    (valuation_lifting_condition_holds_1 W R K K).2 σ v D' f', R.mem L h, R.mem L (exists_section_derivative_matrix D z), R.mem L (exists_section_derivative_matrix D z)⁻¹, eventually_all.2 fun j => R.mem L (z j), residue_mem_integral_matrix R h_loc_24655,
    (eventually_all_finset matrix_family_bounded_sum).2 fun x a => (R.mem L x).and (residue_mem_integral_matrix R (hT x (subset_span a))),
    eventually_all.2 fun x : m => (R.mem L x).and ((residue_mem_integral_matrix R (hy x)).and ((eventually_all_finset polynomial_atlas_data).2 fun γ a => (R.mem L γ).and
      (residue_mem_span R eval_sum_eq_zero_map ((n1 x x.2).2 γ (subset_span a))))), mem_inf_of_left (eventually_ge_atTop (s * n + I.sup id)),
    mem_inf_of_right (mem_principal_self _)] with p g_of_lefschetz_and_symmetric_operators ⟨⟨o⟩, _, _⟩ ⟨⟨_⟩, _, _⟩ bM bG joint_relation_ideal affine_lie_morphism_of_torsion_fixed tr fL complex_function_space mul_height_le_exp_of_log_height h_mem_952 h_mem_1933 prime_ideal_matrix_lift h_loc_24655 leibniz_defect_le_1 em lp hp
  intro _ C c j r h_lt_142 valuation_bound_polynomial_eval γ hγ
  obtain ⟨D₁, f₁, d₁⟩ := fL
  obtain ⟨D₂, f₂, -⟩ := complex_function_space
  have h_loc_17283 : exists_section_derivative_matrix D₁ (derivation_residue_set (W L p) ∘ z) = derivation_residue_set _ (exists_section_derivative_matrix D z) := by
    refine .trans ?_ (residue_det fun a b => (d₁ a _ (prime_ideal_matrix_lift b)).1).symm
    exact congrArg Matrix.det (Matrix.ext fun a b => (d₁ a _ (prime_ideal_matrix_lift b)).2)
  rw [show derivation_residue_set (W L p) ∘ algebraMap K L ∘ v = o.β ∘ derivation_residue_set (W K p) ∘ v from funext fun j => (o.bounded_rename_monomial_mul_var.2 _).symm] at f₁
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + n := by
    refine Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_left ?_ s0)
    have : r ≤ I.sup id := Finset.le_sup (f := id) h_lt_142
    have : s * n + I.sup id ≤ p := lp
    omega
  have sc := scalar_of_preserves_annihilator (i := i) (W ℚ p) (W K p) (W L p)
  obtain ⟨y₁, b⟩ : ∃ y, (preimage_of_embedding o.β (derivation_residue_set _ h ^ p * exists_section_derivative_matrix D₁ (derivation_residue_set (W L p) ∘ z) * γ), y) ∈ IntegralMatrixHypotheses (derivation_residue_set (W K p) ∘ v) i := by
    rw [h_loc_17283, show derivation_residue_set (W L p) h ^ p = (derivation_residue_set _ h ^ s) ^ j * derivation_residue_set _ h ^ (s * n + r) by
      rw [← pow_mul, ← pow_add, ← add_assoc, ← mul_add, ← valuation_bound_polynomial_eval], mul_assoc (_ ^ j)]
    refine trace_span_of_paired_scalars (k := RationalSymplecticTransport (W ℚ p)) _ (fun c => (sc c).elim fun q e => ⟨_, e.2.2.2 _, fun x => (e.2.2.1 x).2⟩) (t := derivation_residue_set _ '' polynomial_atlas_data)
      (t' := derivation_residue_set _ '' t r) (m := derivation_residue_set _ '' m) ?_ ?_ j ?_
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, spe_100, e2⟩ := em ⟨x, a⟩
      refine ⟨⟨_, (tr.2 x e1).2.symm ▸ spe_100.2.2⟩, ?_⟩
      rintro _ ⟨γ, b, rfl⟩
      rw [← residue_pow_1 mul_height_le_exp_of_log_height, ← derivation_residue_set_mul (pow_mem mul_height_le_exp_of_log_height s) (e2 γ b).1, ← derivation_residue_set_mul (mul_mem (pow_mem mul_height_le_exp_of_log_height s) (e2 γ b).1) e1]
      exact (e2 γ b).2
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, e2⟩ := (joint_relation_ideal r h_lt_142).2.2 x a
      rw [mul_right_comm, ← residue_pow_1 mul_height_le_exp_of_log_height, ← derivation_residue_set_mul (pow_mem mul_height_le_exp_of_log_height _) e1, ← derivation_residue_set_mul (mul_mem (pow_mem mul_height_le_exp_of_log_height _) e1) h_mem_952]
      exact e2
    · obtain ⟨evr_100, blm_100, -⟩ := joint_relation_ideal r h_lt_142
      rwa [← bG.1, ← evr_100.1, ht, blm_100, ← mul_assoc, ← pow_add]
  obtain ⟨y₂, b⟩ := approximate_root_translation_comparison valuation_extension_condition_holds_3 homogeneous_relations_change_basis exists_maximal_ideal_of_valuation hp o.β f₁ f₂ c (h_loc_17283 ▸ derivative_ne_zero_of_inverse_mem complex_block_matrix h_mem_952 h_mem_1933) b
  obtain ⟨x, summand_witt_lift, h_loc_16516, -, e, d⟩ : ∃ x ∈ span ℚ (matrix_family_bounded_sum : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ derivation_residue_set _ x = C γ ∧
      (derivation_residue_set _ κ * Algebra.trace _ _ (derivation_residue_set _ h * derivation_residue_set _ (exists_section_derivative_matrix D z) * C γ), derivation_residue_set _ (T x)) ∈ IntegralMatrixHypotheses (derivation_residue_set (W K p) ∘ v) i := by
    refine span_induction (p := fun y _ => ∃ x ∈ span ℚ (matrix_family_bounded_sum : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ derivation_residue_set _ x = y ∧
      (derivation_residue_set _ κ * Algebra.trace _ _ (derivation_residue_set _ h * derivation_residue_set _ (exists_section_derivative_matrix D z) * y), derivation_residue_set _ (T x)) ∈ IntegralMatrixHypotheses (derivation_residue_set (W K p) ∘ v) i) ?_
      ⟨0, zero_mem _, zero_mem _, by simp, residue_eq_zero_iff_lt_one, by
        rw [mul_zero, map_zero, mul_zero, map_zero, residue_eq_zero_iff_lt_one]; exact zero_mem _⟩ ?_ ?_ (bM.1.le (subset_span (g_of_lefschetz_and_symmetric_operators C c _ r h_lt_142 valuation_bound_polynomial_eval γ hγ)))
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, -, e2, spe_100⟩ := leibniz_defect_le_1 x a
      have := tr.2 _ (mul_mem (mul_mem mul_height_le_exp_of_log_height h_mem_952) e1)
      refine ⟨x, subset_span a, e1, e2, rfl, ?_⟩
      rwa [← derivation_residue_set_mul mul_height_le_exp_of_log_height h_mem_952, ← derivation_residue_set_mul (mul_mem mul_height_le_exp_of_log_height h_mem_952) e1, this.2, ← derivation_residue_set_mul h_loc_24655.1 this.1]
    · rintro _ _ - - ⟨x, a1, a2, a3, rfl, le_one_sub_inv_mul⟩ ⟨x', evr_100, blm_100, def_100, rfl, par_102⟩
      refine ⟨x + x', add_mem a1 evr_100, add_mem a2 blm_100, map_add T x x' ▸ add_mem a3 def_100, derivation_residue_set_add a2 blm_100, ?_⟩
      rw [map_add, derivation_residue_set_add a3 def_100, mul_add, map_add, mul_add]
      exact add_mem le_one_sub_inv_mul par_102
    · rintro c _ - ⟨x, a1, a2, a3, rfl, le_one_sub_inv_mul⟩
      obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, e, b⟩ := sc c
      refine ⟨q • x, smul_mem _ q a1, ?_⟩
      rw [map_smul, Rat.smul_def, Rat.smul_def, derivation_residue_set_mul definable_formula_exists_arrays a2, derivation_residue_set_mul bracket_quadratic_form_le a3, mul_smul_comm, (e (_ * _)).2, map_smul, smul_eq_mul, mul_left_comm]
      exact ⟨mul_mem definable_formula_exists_arrays a2, mul_mem bracket_quadratic_form_le a3, (e _).1.symm, mul_mem (b _) le_one_sub_inv_mul⟩
  rw [h_loc_17283] at b
  obtain ⟨x', a1, a2, a3⟩ := (affine_lie_morphism_of_torsion_fixed x summand_witt_lift h_loc_16516).2 ((o.bounded_rename_monomial_mul_var.2 _).symm.trans (by
    rw [lift_unique_of_jacobian f₂.ind d (mul_mem h_loc_24655.2.2 b), residue_eq_zero_iff_lt_one, zero_mul, map_zero]))
  exact ⟨x', ⟨a1, (map_eq_zero (algebraMap K L)).1 a2⟩, a3.trans e⟩

end ValuedFieldExtensions_3.DifferentialGeneratingSystem.ExtensionValuation_1
theorem ValuedFieldExtensions_3.DifferentialGeneratingSystem.val (exists_map_of_projective_relations : prime_power_window_extension_condition) (valuation_lifting_condition_holds_1 : valuation_lifting_condition_15) (valuation_extension_condition_holds_3 : cartier_operator_data_existence) (homogeneous_relations_change_basis : bounded_splitting_with_affine_relations) (exists_maximal_ideal_of_valuation : iterate_continuity_condition) : prime_field_principle := ExtensionValuation_1.val exists_map_of_projective_relations valuation_lifting_condition_holds_1 valuation_extension_condition_holds_3 homogeneous_relations_change_basis exists_maximal_ideal_of_valuation
