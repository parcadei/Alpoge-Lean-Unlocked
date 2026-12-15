import P.ExistsAlgClosedValuationExtension_M51503
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open Matrix Complex NumberField
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
variable {g M : ℕ}

def maximal_valuation_difference (k : Equ_100) (u : FiniteRelationWitnesses g M → k) (T : Finset (FiniteRelationWitnesses g M)) (φ : k →+* ℂ) (c₁ : FiniteRelationWitnesses g M) (p : ℕ) : Prop :=
  finite_witness_condition T ∧ (u c₁ : ℂ) ≠ φ (u c₁) ∧ p.Prime ∧ ¬ p ∣ M ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ),
    O.valuation (p : ℂ) < 1 ∧ preserves_tagged_data O σ ∧ (∀ a : k, σ a = φ a) ∧ (∀ c ∈ T, O.valuation (u c : ℂ) = 1) ∧
    (∀ c, (u c : ℂ) ∈ O) ∧ ∀ c, O.valuation ((u c : ℂ) - φ (u c)) ≤ O.valuation ((u c₁ : ℂ) - φ (u c₁))
def has_prescribed_valuation_weights_1 (k : Equ_100) (u : FiniteRelationWitnesses g M → k) (a : FiniteRelationWitnesses g M → ℕ) (c₁ : FiniteRelationWitnesses g M) (p : ℕ) : Prop :=
  u c₁ ≠ 0 ∧ 0 < a c₁ ∧ (∃ b : IntegralLieBracketBasis g, ∀ c, PolynomialListBounds b c → u c = 0 ∨ 0 < a c) ∧ p.Prime ∧ ¬ p ∣ M ∧
    ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ π ≠ 0 ∧ w.valuation π < 1 ∧
      (∀ y, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
      ∀ c, u c ≠ 0 → w.valuation (u c) = w.valuation π ^ a c

theorem exists_common_field_embeddings_1 (k : Equ_100) [NumberField k] (φ : k →+* ℂ) : ∃ (k' : Equ_100) (_ : NumberField k') (ι ι' : k →+* k'),
    Module.finrank ℚ k' ≤ Module.finrank ℚ k ^ 2 ∧ (∀ a, (ι a : ℂ) = a) ∧ ∀ a, (ι' a : ℂ) = φ a := by
  let e : k ≃ₐ[ℚ] φ.toRatAlgHom.fieldRange := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ φ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  refine ⟨k ⊔ φ.toRatAlgHom.fieldRange, NumberField.of_module_finite ℚ _,
    (IntermediateField.inclusion le_sup_left).toRingHom,
    φ.codRestrict _ fun a => (le_sup_right : _ ≤ k ⊔ φ.toRatAlgHom.fieldRange) ⟨a, rfl⟩, ?_, fun _ => rfl, fun _ => rfl⟩
  rw [sq]
  exact (IntermediateField.finrank_sup_le _ _).trans (by rw [← e.toLinearEquiv.finrank_eq])

theorem prime_ne_two_of_not_dvd (lv : Ari_100 g M) {p : ℕ} (h : ¬ p ∣ M) : p ≠ 2 := by
  rintro rfl
  exact h (Dvd.dvd.trans (by norm_num) lv.1)

theorem valuation_mul_eq_one {O : ValuationSubring ℂ} {p l : ℕ} (pp : p.Prime) (lp : l.Prime) (h : ¬ p ∣ M) (hl : l ≠ p)
    (vp : O.valuation (p : ℂ) < 1) : O.valuation (M * l : ℂ) = 1 := by
  have := valuation_nat_cast_eq_one_of_not_dvd O vp pp (n := M * l) fun h' => ((Nat.Prime.dvd_mul pp).1 h').elim h
    fun h'' => hl ((Nat.prime_dvd_prime_iff_eq pp lp).1 h'').symm
  rwa [Nat.cast_mul] at this

theorem log_height_root_of_unity_1 {k : Type} [Field k] [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem log_height_div_le_1 {k : Type} [Field k] [NumberField k] (x y : k) :
    Height.logHeight₁ (x / y) ≤ Height.logHeight₁ x + Height.logHeight₁ y := by
  rw [div_eq_mul_inv, ← Height.logHeight₁_inv y]
  exact Height.logHeight₁_mul_le _ _

theorem exists_uniform_arithmetic_bound_1 (hC : polynomial_method_condition) (hH : theta_field_condition) (h1 : etale_coordinate_intertwining) (blo_104 : polynomial_arithmetic_valuation_condition) (adj_101 : adjoint_relation_of_local_coordinates) (lv : Ari_100 g M) : ∃ c : ℕ, ∀ (τ : WittCoordinateLift g) (k : Equ_100)
    [NumberField k] (c₀ : FiniteRelationWitnesses g M) (u : FiniteRelationWitnesses g M → k) (𝔥 : Lie g) (N P : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) (T : Finset (FiniteRelationWitnesses g M))
    (φ : k →+* ℂ) (c₁ : FiniteRelationWitnesses g M) (𝒬 : Finset ℕ) (H : ℝ), GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = tangent_minor_cross_identity M c₀ τ c) → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, maximal_valuation_difference k u T φ c₁ p) →
    projective_point_field_condition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, hI⟩ := exists_common_coordinate_indexing g M
  obtain ⟨c, hw⟩ := exists_uniform_arithmetic_bound hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H combine_arithmetic_bounds n0 hu eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := arithmetic_family_pos lv
  obtain ⟨map_zeta_ratio_inv_action, four_tuple_coordinates⟩ := exponential_period_and_fourth_power M0
  have h_ne_zero_678 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, eva_108, h_arg_2039, h_arg_1687, O₁, σ₁, h_arg_13375, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have h_loc_10098 := map_root_of_unity_of_valuation_one in₁ (valuation_nat_cast_eq_one_of_not_dvd O₁ h_arg_13375 h_arg_2039 fun h => ((Nat.Prime.dvd_mul h_arg_2039).1 h).elim
    (fun h => h_arg_1687 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => h_arg_1687 (h_arg_2039.dvd_of_dvd_pow h)) map_zeta_ratio_inv_action
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (adj_101 g M M0 lv.2.2.1).1 σ₁ (by rw [← four_tuple_coordinates, map_pow, h_loc_10098]) τ combine_arithmetic_bounds.1
  have hs' : ∀ c, number_field_evaluation_estimate M τ' c = s * σ₁ (number_field_evaluation_estimate M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = tangent_minor_cross_identity M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, tangent_minor_cross_identity, tangent_minor_cross_identity, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := exists_common_field_embeddings_1 k φ
  obtain ⟨y, yz, h_arg_13198, h_arg_12210, h_arg_6610, pair_condition_1, h_arg_1321, h_arg_9879, -, szp_100⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, combine_arithmetic_bounds.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => eva_108 (by rw [← hι, ← hι', e])
  have hat : EtaleSolution I c₀ τ τ' fun i => y i :=
    ⟨combine_arithmetic_bounds.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [h_arg_13198, hι],
      fun c => ⟨by simp only [pair_condition_1, hι, hu], by simp only [h_arg_1321, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [h_arg_12210, pair_condition_1]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [h_arg_6610, h_arg_1321]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, pair_condition_1, h_arg_1321]
    · rw [yz, pair_condition_1, h_arg_1321, h_arg_9879, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (realization_map (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) eventually_det_norm_controls_sum hpr
  have bounded_bilinear_relation_complexity : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul bounded_bilinear_relation_complexity (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) exists_square_decomposition_of_quartic
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have bracket_quadratic_form_le : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have definable_formula_exists_arrays : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have eva_104 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have h_loc_16452 : ι ⟨_, combine_arithmetic_bounds.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext map_zeta_ratio_inv_action
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) eventually_det_norm_controls_sum hpr BinaryPolynomial_1
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (szp_100 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [log_height_root_of_unity_1 h_ne_zero_678 h_loc_16452]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, log_height_div_le_1 (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, successor_submodule_condition, hφ, un, mem, homogeneous_relation_matrix⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact successor_submodule_condition _ (hι _ ▸ alg (ι (u c))) (mem c)
  have mollify_support_and_fderiv : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have exists_period_isogeny_data : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have coordinate_exponent_2 : ∀ i, (y i : ℂ) ∈ O := by
    refine szp_100 (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using mollify_support_and_fderiv c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (eval_residue_eq_zero O h_ne_zero_678 map_zeta_ratio_inv_action).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one exists_period_isogeny_data]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (mollify_support_and_fderiv c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (homogeneous_relation_matrix c) zero_le
  refine ⟨pp, prime_ne_two_of_not_dvd lv pM, O.comap (algebraMap k' ℂ), (valuation_comap_lt_one_iff_map_lt_one _ O _).2 (by simpa using vp), coordinate_exponent_2,
    (valuation_comap_lt_one_iff_map_lt_one _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', h_arg_10276, hσ'⟩ := blo_104 k' O O' σ e.symm successor_submodule_condition
  have h_loc_14428 : O'.valuation (p : ℂ) < 1 := by
    have := (valuation_comap_lt_one_iff_map_lt_one (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, valuation_comap_lt_one_iff_map_lt_one] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (valuation_mul_eq_one pp lp pM hl h_loc_14428) (fun i => ?_) h_arg_10276 fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := coordinate_exponent_2 i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [pair_condition_1, h_arg_1321, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a

theorem exists_uniform_valuation_constant_1 (hC : polynomial_method_condition) (hH : theta_field_condition) (h2 : growth_ideal_transform_congruence) (lv : Ari_100 g M) : ∃ c : ℕ, ∀ (τ : WittCoordinateLift g) (k : Equ_100)
    [NumberField k] (c₀ : FiniteRelationWitnesses g M) (u : FiniteRelationWitnesses g M → k) (𝔥 : Lie g) (N P : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) (a : FiniteRelationWitnesses g M → ℕ)
    (c₁ : FiniteRelationWitnesses g M) (𝒬 : Finset ℕ) (H : ℝ), GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = tangent_minor_cross_identity M c₀ τ c) → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, finite_witness_condition T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, has_prescribed_valuation_weights_1 k u a c₁ p) → projective_point_field_condition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, hI⟩ := exists_common_coordinate_indexing g M
  obtain ⟨c, hw⟩ := exists_uniform_arithmetic_bound hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H combine_arithmetic_bounds n0 hu eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hN H0 hh ⟨T, hT, adjoint_relation_of_local_coordinates⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := arithmetic_family_pos lv
  obtain ⟨map_zeta_ratio_inv_action, -⟩ := exponential_period_and_fourth_power M0
  have h_ne_zero_678 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, h_arg_13198, -, -, pair_condition_1, h_arg_1321, h_arg_9879, h_arg_2511, szp_100⟩ := hI k (u c₁) ⟨_, combine_arithmetic_bounds.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : EtaleSolution I c₀ τ τ fun i => y i :=
    ⟨combine_arithmetic_bounds.1, combine_arithmetic_bounds.1, n0, n0, by simp only [h_arg_13198], fun c => ⟨by simp only [pair_condition_1, hu], by simp only [h_arg_1321, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, pair_condition_1], fun c => by rw [pair_condition_1, h_arg_1321], fun c hc => by simpa [pair_condition_1] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using adjoint_relation_of_local_coordinates c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [pair_condition_1, yz, h_arg_9879, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [h_arg_9879, h_arg_2511]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have scaled_corrections_mem_valuation_subring : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have bracket_quadratic_form_le : H ≤ P * H := le_mul_of_one_le_left H0 scaled_corrections_mem_valuation_subring
  have definable_formula_exists_arrays : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have eva_104 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_loc_16452 : (⟨_, combine_arithmetic_bounds.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext map_zeta_ratio_inv_action
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) eventually_det_norm_controls_sum hpr BinaryPolynomial_1
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (szp_100 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [log_height_root_of_unity_1 h_ne_zero_678 h_loc_16452]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, log_height_div_le_1 (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, log_height_div_le_1 (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, h_loc_21154, h_loc_14093, homogeneous_relation_matrix, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' h_loc_14093.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 h_loc_21154))
  refine ⟨pp, prime_ne_two_of_not_dvd lv pM, w, vp, szp_100 (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (eval_residue_eq_zero w h_ne_zero_678 h_loc_16452).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' h_loc_14093 a0.ne', fun O e l lp Pl SplittingSizeWitness hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π combine_arithmetic_bounds n0 eventually_det_norm_controls_sum hpr lp SplittingSizeWitness
    (valuation_mul_eq_one pp lp pM hl (by simpa using (valuation_comap_lt_one_iff_map_lt_one _ O _).1 vp)) π.2 (fun e => h_loc_21154 (Subtype.ext e))
    ((valuation_comap_lt_one_iff_map_lt_one _ O _).1 h_loc_14093) (fun x hx h => (residue_finrank_bound_of_degree _ O ⟨x, hx⟩ π).1 (homogeneous_relation_matrix _ ((valuation_comap_lt_one_iff_map_lt_one _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((residue_finrank_bound_of_degree _ O _ _).1 e1.le) ((residue_finrank_bound_of_degree _ O _ _).1 e1.ge)
end SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
