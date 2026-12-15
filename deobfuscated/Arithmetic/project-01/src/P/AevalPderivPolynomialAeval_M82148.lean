import P.ComplexStructureFactorIdentities_M88544

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1
open Polynomial

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

theorem valuation_eq_one_of_inv_mem_1 {V : ValuationSubring L} {w : L} (h0 : w ≠ 0) (h : w ∈ V) (h' : w⁻¹ ∈ V) : V.valuation w = 1 :=
  ((V.valuation_le_one_iff _).2 h).eq_or_lt.resolve_right fun l =>
    (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 l)).elim h0 fun e => e h'

theorem valuation_eval_le_pow_1 {σ : Type} {x : σ → L} {V : ValuationSubring L} {γ : V.ValueGroup} (hγ : 1 ≤ γ)
    (h : ∀ i, V.valuation (x i) ≤ γ) {J : MvPolynomial σ ℤ} {C : ℕ} (blo_104 : J.totalDegree ≤ C) :
    V.valuation (eval_int_mv_polynomial x J) ≤ γ ^ C := by
  conv_lhs => rw [J.as_sum, map_sum]
  refine V.valuation.map_sum_le fun μ hμ => ?_
  rw [eval_int_eq_aeval, MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  refine (mul_le_of_le_one_left' (valuation_int_cast_le_one_4 _ _)).trans ((Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (h i) _).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hγ ((MvPolynomial.le_totalDegree hμ).trans blo_104)

def automorphic_forms (T : Fin (n + 1) → L) (w a : L) : Prop :=
  ∀ V : ValuationSubring L, (∀ i, T i ∈ V) → (∀ q : ℚ, (q : L) ∈ V) → w⁻¹ ∈ V → a ∈ V

variable (δ : Derivation ℤ L L)

theorem derivation_eval_mem_submodule {V : ValuationSubring L} (h1 : ∀ i, T i ∈ V) (h2 : ∀ q : ℚ, (q : L) ∈ V) (h3 : ∀ i, δ (T i) ∈ V)
    (x : MvPolynomial (Fin (n + 1)) ℚ) : δ (rational_polynomial_eval T x) ∈ V := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [derivation_rat]
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (rational_eval_mem V h1 h2 p) (by simpa using h3 i)) (mul_mem (rational_eval_mem V h1 h2 _) hp)

variable [IsAlgClosed L] [Algebra.IsAlgebraic (matrix_submodule T) L]

theorem automorphic_forms.algebraic_adjoin_of_dimension_gap {w a : L} (hw : w ∈ matrix_submodule T) (h : automorphic_forms T w a) (g : L ≃ₐ[matrix_submodule T] L) : automorphic_forms T w (g a) := fun V h1 h2 h3 =>
  ValuationSubring.mem_comap.1 (h (V.comap (g : L →+* L)) (fun i => mem_comap_of_mem_fixed g (mem_matrix_submodule T i) (h1 i))
    (fun q => mem_comap_of_mem_fixed g (SubfieldClass.ratCast_mem _ q) (h2 q)) (mem_comap_of_mem_fixed g (inv_mem hw) h3))

theorem minpoly_derivative_eq_prod_sub_conjugates {K : Type} [Field K] [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] (b : L) :
    ∃ s : Multiset L, aeval b (derivative (minpoly K b)) = (s.map (b - ·)).prod ∧
      ∀ x, x ∈ s ↔ x ≠ b ∧ ∃ g : L ≃ₐ[K] L, g b = x := by
  classical
  have := normal_extension (K := K) (L := L)
  have hi : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  have hm := (minpoly.monic hi).map (algebraMap K L)
  have hr : ∀ x, x ∈ ((minpoly K b).map (algebraMap K L)).roots ↔ ∃ g : L ≃ₐ[K] L, g b = x := fun x => by
    rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap]
    exact ⟨minpoly.exists_algEquiv_of_root' hi.isAlgebraic, by
      rintro ⟨g, rfl⟩; rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have e := (IsAlgClosed.splits _).eval_root_derivative hm ((hr b).2 ⟨1, rfl⟩)
  rw [derivative_map, eval_map_algebraMap] at e
  exact ⟨_, e, fun x => by
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K b))).mem_erase_iff, hr]⟩

theorem automorphic_forms.aev_100 (hT : AlgebraicIndependent ℚ T) (hδ : ∀ i, δ (T i) ∈ mem_valuation_subring_of_over T) {W : MvPolynomial (Fin (n + 1)) ℚ}
    (hW : W ≠ 0) {matrices_over_subring : IntermediateField (matrix_submodule T) L} [FiniteDimensional (matrix_submodule T) matrices_over_subring] (hS : FilteredValuationUnit T matrices_over_subring (rational_polynomial_eval T W))
    (a : matrices_over_subring) (ha : automorphic_forms T (rational_polynomial_eval T W) a) : automorphic_forms T (rational_polynomial_eval T W) (δ a) := by
  classical
  intro V h1 h2 h3
  have hF := fraction_field_image_eval (y := T) hT fun _ => .inl rfl
  have hw : rational_polynomial_eval T W ∈ matrix_submodule T := rational_eval_mem _ (mem_matrix_submodule T) (SubfieldClass.ratCast_mem _) W
  have u := valuation_eq_one_of_inv_mem_1 (hF.eval_ne_zero_iff_eventually hW) (rational_eval_mem V h1 h2 W) h3
  have analytic_comparison_of_trace := derivation_eval_mem_submodule δ h1 h2 fun i => mem_valuation_intersection_iff.1 (hδ i) V h1
  have transform_generated_degree : ∀ c : matrix_submodule T, automorphic_forms T (rational_polynomial_eval T W) c → δ c ∈ V := fun c hc => by
    obtain ⟨m, hm⟩ := hF.clear is_unit_nat_cast_mv_polynomial (a := (c : L)) hW fun π hπ d => by
      obtain ⟨V', hV⟩ := absolute_value_valuation_compatibility_holds _ L _ π hF.inj hπ
      refine ⟨V', hV, fun g => hc.algebraic_adjoin_of_dimension_gap hw g V' (fun i => by simpa using (hV (MvPolynomial.X i)).1)
        (fun q => by simpa using (hV (MvPolynomial.C q)).1) ?_⟩
      rw [← V'.valuation_le_one_iff, map_inv₀, hV.exists_adjoin_coeffs_of_valuation_cover d, inv_one]
    obtain ⟨x, hx⟩ := hF.mem_of_integral_over_adjoin (b := ⟨_, mul_mem (pow_mem hw m) c.2⟩) hm
    change _ = rational_polynomial_eval T W ^ m * (c : L) at hx
    have := sub_mem (analytic_comparison_of_trace x) (mul_mem (hc V h1 h2 h3) (analytic_comparison_of_trace (W ^ m)))
    rw [hx, δ.leibniz, map_pow (rational_polynomial_eval T), smul_eq_mul, smul_eq_mul, add_sub_cancel_right] at this
    exact mem_atlas_of_linear_generators (by rw [map_pow, u, one_pow]) this
  have key : ∀ b : matrices_over_subring, automorphic_forms T (rational_polynomial_eval T W) b → (∀ ι ∈ Finset.univ.erase matrices_over_subring.val, V.valuation (b - ι b) = 1) → δ b ∈ V := by
    intro b hb hs
    obtain ⟨s, e, hs'⟩ := minpoly_derivative_eq_prod_sub_conjugates (K := matrix_submodule T) (b : L)
    have u' : V.valuation (aeval (b : L) (derivative (minpoly (matrix_submodule T) (b : L)))) = 1 := by
      rw [e, map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨ne, g, rfl⟩ := (hs' ρ).1 hρ
      exact hs (derivation_residue_set matrices_over_subring g) (Finset.mem_erase.2 ⟨fun e => ne (AlgHom.congr_fun e b), Finset.mem_univ _⟩)
    rw [← V.valuation_le_one_iff, derivation_eq_sum_pderiv_2 (K := matrix_submodule T) δ, map_div₀, u', div_one, Valuation.map_neg]
    exact polynomial_sum_abs_le_one _ (fun c => δ (algebraMap (matrix_submodule T) L c)) ((V.valuation_le_one_iff _).2 (hb V h1 h2 h3)) fun i =>
      (V.valuation_le_one_iff _).2 (transform_generated_degree _ fun V' a1 a2 a3 => etale_eval_mem_minimal_prime V'.toSubring (fun g => hb.algebraic_adjoin_of_dimension_gap hw g V' a1 a2 a3) i)
  have cl : ∀ (x y : matrices_over_subring) (m : ℕ), automorphic_forms T (rational_polynomial_eval T W) x → automorphic_forms T (rational_polynomial_eval T W) y → automorphic_forms T (rational_polynomial_eval T W) (x - m * y : matrices_over_subring) :=
    fun x y m hx hy V' a1 a2 a3 => by
      simpa using sub_mem (hx V' a1 a2 a3) (mul_mem (natCast_mem V' m) (hy V' a1 a2 a3))
  obtain ⟨y, hy, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_simultaneous_valuation_witness (v := V.valuation) (fun m hm => valuation_eq_one_of_inv_mem_1 (Nat.cast_ne_zero.2 hm) (natCast_mem V m)
      (by simpa using h2 (m : ℚ)⁻¹)) (fun x : matrices_over_subring => automorphic_forms T (rational_polynomial_eval T W) x) (fun V' _ _ _ => zero_mem V') cl
    (fun (ι : matrices_over_subring →ₐ[matrix_submodule T] L) x => x - ι x) (fun ι x y m => by simp; ring) (fun ι x hx => by
      obtain ⟨g, hg⟩ := exists_automorphism_extending_embedding matrices_over_subring ι
      exact (V.valuation_le_one_iff _).2 (sub_mem (hx V h1 h2 h3) (hg x ▸ hx.algebraic_adjoin_of_dimension_gap hw g V h1 h2 h3)))
    (Finset.univ.erase matrices_over_subring.val) fun ι hι => by
      obtain ⟨b, evr_100, blm_100⟩ := hS V h1 h2 u matrices_over_subring.val ι (Finset.ne_of_mem_erase hι).symm
      exact ⟨b, fun V' a1 a2 _ => mem_iff_forall_valuation_subrings.1 evr_100 V' a1 a2, blm_100⟩
  obtain ⟨m, hm⟩ := y2 a ha
  have := add_mem (key _ (cl a y m ha hy) hm) (mul_mem (natCast_mem V m) (key y hy mixed_anticommutator_eq_scaled_delta))
  simpa using this

theorem Over.algebraic_dependence_over_tower (hT : AlgebraicIndependent ℚ T) (hO : Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) : (∀ b : matrix_submodule T, ∃ c, δ (algebraMap (matrix_submodule T) L b) = algebraMap (matrix_submodule T) L c) ∧
      (∀ a, O.valuation (δ a) ≤ O.valuation a) ∧ ∀ a, O.valuation a ≤ 1 → O.valuation (δ a) < 1 := by
  have h := hO.residue_factors_through_zmod hT
  have hκ := fraction_field_image_of_independent (jet_coordinates_independent hT)
  have hF := h.exists_valuation_extension_adjoin hκ h.lt (mem_matrix_submodule T 0) (c := 1) (by simp)
  have hX := h.over hκ h.lt
  have analytic_comparison_of_trace := derivation_eval_eq_euler δ (fun x => derivation_vanishes_on_jet_span δ d1 (hκ.k x)) d0
  have hL := (independent_coordinate_valuation hT hO).algebraic_dependence_over_tower δ (hX.log_abs_eq_neg_weight_mul_ord hF prime_X δ (fun x => analytic_comparison_of_trace x ▸ (hX _).1) (by rw [eval_ring_hom_variable, d0]))
  exact ⟨hF.aev_100 δ fun x => ⟨_, analytic_comparison_of_trace x⟩, hL, fun a => valuation_derivation_lt_one δ (independent_coordinate_valuation hT hO).nat hL
    (hX.valuation_derivative_lt_one hF prime_X δ fun x => analytic_comparison_of_trace x ▸ (hX _).2.2 (dvd_mul_right _ _))⟩

theorem minpoly_degree_le_finrank {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this

omit [IsAlgClosed L] [Algebra.IsAlgebraic (matrix_submodule T) L] in
theorem finite_conjugates_of_integral_tuple {matrices_over_subring : IntermediateField (matrix_submodule T) L} [FiniteDimensional (matrix_submodule T) matrices_over_subring] {a : L} (ha : a ∈ matrices_over_subring) :
    finrank_adjoin_le_card_of_galois_labels T a ≤ Module.finrank (matrix_submodule T) matrices_over_subring := minpoly_degree_le_finrank ha

theorem euler_derivation_extension (ext : intermediate_field_matrix_condition_4) (refl : valuation_compatibility_5) (h4 : valuation_absolute_value_bound_2) (abv_100 : binary_polynomial_absolute_value_condition) (hT : IsTranscendenceBasis ℚ T) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {matrices_over_subring : IntermediateField (matrix_submodule T) L} [FiniteDimensional (matrix_submodule T) matrices_over_subring] {N C : ℕ}
    (hN : Module.finrank (matrix_submodule T) matrices_over_subring = N) {J : MvPolynomial (Fin (n + 1)) ℤ} (blo_104 : ¬ MvPolynomial.X 0 ∣ J)
    (hC : J.totalDegree ≤ C) (hS : FilteredValuationUnit T matrices_over_subring (T 0 * eval_int_mv_polynomial T J)) (hO : Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O)
    {B : Finset (matrices_over_subring →ₐ[matrix_submodule T] L)} (hB : IsSaturated_1 O B) (g : (matrices_over_subring →ₐ[matrix_submodule T] L) → L ≃ₐ[matrix_submodule T] L) (hg : ∀ ι (a : matrices_over_subring), g ι a = ι a)
    (Δ : MvPolynomial (Fin (n + 1)) ℤ) {f : L} (complex_function_space : f ∈ matrices_over_subring) {D D₁ e k : ℕ} {B₀ B₁ : ℝ} (exi_122 : 1 ≤ B₀) (evr_100 : 1 ≤ B₁)
    (hf : finite_place_sum T f D B₀) (hΔ : finite_place_sum T (T 0 ^ e * eval_int_mv_polynomial T Δ * block_diagonal_sum δ (CompatibleLieEmbedding N k) f) D₁ B₁) :
    ∃ (c : L) (G : MvPolynomial (Fin n) ℚ) (F : MvPolynomial (Fin n) ℤ),
      O.valuation (∑ ι ∈ B, g ι (block_diagonal_sum δ (CompatibleLieEmbedding N k) f) / T 0 ^ k - c) < 1 ∧ (∀ i, G.degreeOf i ≤ D + (C + 1) * k) ∧
      rational_polynomial_eval (analytic_jet_coordinates T) G = eval_int_mv_polynomial (analytic_jet_coordinates T) (com_109 n J) ^ k * c ∧ ClosedProjectiveEmbedding F D₁ (N * (N * (2 * B₁) ^ N)) ∧
      eval_int_mv_polynomial (analytic_jet_coordinates T) F = eval_int_mv_polynomial (analytic_jet_coordinates T) (com_109 n Δ) * c := by
  classical
  have h := hO.residue_factors_through_zmod hT.1
  have d := independent_coordinate_valuation hT.1 hO
  have hy := jet_coordinates_independent hT.1
  have hκ := fraction_field_image_of_independent hy
  obtain ⟨hK, hL, hL'⟩ := hO.algebraic_dependence_over_tower δ hT.1 d0 d1
  have st : ∀ a (e m : ℕ), a ∈ matrices_over_subring → e * δ a - m * a ∈ matrices_over_subring := fun a e m ha =>
    sub_mem (mul_mem (natCast_mem _ e) (derivation_mem_of_is_algebraic δ hK matrices_over_subring ha)) (mul_mem (natCast_mem _ m) ha)
  have h_loc_18727 : ∀ i, T i ∈ matrices_over_subring := fun i => matrices_over_subring.algebraMap_mem ⟨T i, mem_matrix_submodule T i⟩
  set x := block_diagonal_sum δ (CompatibleLieEmbedding N k) f with hx
  have intermediate_field_data_1 : x ∈ matrices_over_subring := block_diagonal_sum_closed δ _ st _ complex_function_space
  have mem_valuation_subring : ∀ g : L ≃ₐ[matrix_submodule T] L, O.valuation (g x) ≤ O.valuation (T 0) ^ k := fun g => by
    rw [hx, ← block_diagonal_sum_commutes_with_map δ g (derivation_commutes_with_aut δ hK g)]
    refine d.frobenius_descent_of_stable δ d0 hL hL' (fun a => ∃ b ∈ matrices_over_subring, a = g b) ?_ ?_ k ⟨f, complex_function_space, rfl⟩
      ((O.valuation_le_one_iff _).2 (hO.mem_valuation_subring_of_over (hf.algebraic_adjoin_of_dimension_gap g).1))
    · rintro _ e m ⟨b, hb, rfl⟩
      exact ⟨_, st b e m hb, by simp only [derivation_commutes_with_aut δ hK g, map_sub, map_mul, map_natCast]⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [minpoly.algEquiv_eq, ← hN]; exact finite_conjugates_of_integral_tuple hb
  have exists_uniform_factorial_threshold : ∀ g : L ≃ₐ[matrix_submodule T] L, g (x / T 0 ^ k) = g x / T 0 ^ k := fun g => by rw [map_div₀, map_pow, alg_equiv_fix_generator]
  have mem_valuation_subring_away_from_divisors : ∀ g : L ≃ₐ[matrix_submodule T] L, g x / T 0 ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow]; exact div_le_one_of_le₀ (mem_valuation_subring g) zero_le
  set A := ∑ ι ∈ B, g ι x / T 0 ^ k with hA
  have analytic_polynomial_data_condition_1 : A ∈ O := sum_mem fun ι _ => mem_valuation_subring_away_from_divisors _
  obtain ⟨c, hc, l⟩ : ∃ c ∈ matrix_submodule (analytic_jet_coordinates T), O.valuation (A - c) < 1 := by
    obtain ⟨b, hb⟩ := d.exists_intermediate_field_with_indep_generators hB 1 ⟨_, div_mem intermediate_field_data_1 (pow_mem (h_loc_18727 0) k)⟩ fun σ => by rw [← hg, exists_uniform_factorial_threshold]; exact mem_valuation_subring_away_from_divisors _
    simp only [← hg, exists_uniform_factorial_threshold, pow_one] at hb
    have hb' : O.valuation (A - b) < 1 := hb.trans_lt d.lt
    obtain ⟨c, hc, l⟩ := h.exists_jet_approximation hκ b (by simpa using sub_mem analytic_polynomial_data_condition_1 ((O.valuation_le_one_iff _).1 hb'.le))
    exact ⟨c, hc, by simpa using O.valuation.map_add_lt hb' l⟩
  have complex_block_matrix : J ≠ 0 := by rintro rfl; exact blo_104 (dvd_zero _)
  have jJ : eval_int_mv_polynomial T J ≠ 0 := (fraction_field_image_of_independent hT.1).eval_ne_zero_iff_eventually complex_block_matrix
  have analytic_polynomial_condition_112 : eval_int_mv_polynomial T J ∈ matrix_submodule T := aeval_mem_of_integral_coeffs _ (mem_matrix_submodule T) J
  have ope_100 : automorphic_forms T (T 0 * eval_int_mv_polynomial T J) x := by
    have e : T 0 * eval_int_mv_polynomial T J = rational_polynomial_eval T (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J)) := by
      rw [rational_eval_eq_aeval, MvPolynomial.aeval_map_algebraMap, map_mul, MvPolynomial.aeval_X, eval_int_eq_aeval]
    have eventually_zero_of_wronskian_eq_zero : MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J) ≠ 0 := fun e' =>
      mul_ne_zero h.ne jJ (by rw [e, e', map_zero])
    rw [e] at hS ⊢
    refine (block_diagonal_sum_closed δ (fun a => a ∈ matrices_over_subring ∧ automorphic_forms T _ a) (fun a e m ha => ⟨st a e m ha.1, fun V a1 a2 a3 => ?_⟩) _
      ⟨complex_function_space, fun V a1 _ _ => mem_valuation_intersection_iff.1 hf.1 V a1⟩).2
    refine sub_mem (mul_mem (natCast_mem _ e) (automorphic_forms.aev_100 δ hT.1 (fun i => ?_) eventually_zero_of_wronskian_eq_zero hS ⟨a, ha.1⟩ ha.2 V a1 a2 a3))
      (mul_mem (natCast_mem _ m) (ha.2 V a1 a2 a3))
    by_cases hi : i = 0
    · rw [hi, d0]; exact generator_mem_1 T 0
    · rw [d1 i hi]; exact zero_mem _
  have eventually_eq_of_equal_invariants := hκ.eval_ne_zero_iff_eventually (factor_ne_zero_of_variable_not_dvd blo_104)
  have valuation_extension_of_weighted_sequences : ∀ V : ValuationSubring L, (∀ x, rational_polynomial_eval (analytic_jet_coordinates T) x ∈ V) → T 0 ∈ V → ∀ i, T i ∈ V := fun V a1 a2 =>
    Fin.cases a2 fun i => by simpa using a1 (MvPolynomial.X i)
  obtain ⟨G, hG⟩ := h.coordinate_pow_mem_of_homogeneous_system δ (fraction_field_image_eval (y := analytic_jet_coordinates T) hy fun _ => .inl rfl) is_unit_nat_cast_mv_polynomial d0 d1 analytic_polynomial_condition_112 (hκ.k _) eventually_eq_of_equal_invariants (hO.submodule_bound_of_compatible_valuations J)
    (fun V a1 a2 => aeval_mem_of_integral_coeffs V (valuation_extension_of_weighted_sequences V a1 a2) J) (fun V a1 a2 => mem_valuation_intersection_iff.1 hf.1 V (valuation_extension_of_weighted_sequences V a1 a2)) (CompatibleLieEmbedding N k) k
    (fun V a1 a2 a3 => ope_100 V (valuation_extension_of_weighted_sequences V a1 a2) (fun q => by simpa using a1 (MvPolynomial.C q)) a3) mem_valuation_subring B g hc l
  obtain ⟨r1, r2⟩ := refl _ L (analytic_jet_coordinates T) hy
  set p := ∏ i, (analytic_jet_coordinates T i)⁻¹ with hp
  have exists_integral_regular_representation : p ∈ matrix_submodule (analytic_jet_coordinates T) := prod_mem fun i _ => inv_mem (mem_matrix_submodule _ i)
  have p0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hy.ne_zero i)
  have pu := h.one p exists_integral_regular_representation p0
  have gp : ∀ (g : L ≃ₐ[matrix_submodule T] L), g (block_diagonal_sum δ (CompatibleLieEmbedding N k) (p ^ D * f)) = p ^ D * g x := fun g => by
    have : g p = p := g.commutes ⟨p, jet_submodule_le T exists_integral_regular_representation⟩
    rw [block_diagonal_sum_mul_constant δ (derivation_vanishes_on_jet_span δ d1 (pow_mem exists_integral_regular_representation D)), map_mul, map_pow, this]
  have inf : ∀ V : ValuationSubring L, (∀ x, rational_polynomial_eval (fun i => (analytic_jet_coordinates T i)⁻¹) x ∈ V) → T 0 ∈ V →
      p ∈ V ∧ (∀ i, T i * p ∈ V) ∧ eval_int_mv_polynomial T J * p ^ C ∈ V ∧ p ^ D * f ∈ V := fun V a1 a2 => by
    have a3 : ∀ i, (analytic_jet_coordinates T i)⁻¹ ∈ V := fun i => by simpa using a1 (MvPolynomial.X i)
    have coordinate_condition_comp : p ∈ V := prod_mem fun i _ => a3 i
    have le_one_sub_inv_mul : ∀ i, T i * p ∈ V := Fin.cases (mul_mem a2 coordinate_condition_comp) fun i => by
      rw [hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_inv_cancel_left₀ (hy.ne_zero i)]
      exact prod_mem fun i _ => a3 i
    have vp : 0 < V.valuation p := zero_lt_iff.2 (V.valuation.ne_zero_iff.2 p0)
    have g1 : 1 ≤ (V.valuation p)⁻¹ := (one_le_inv₀ vp).2 ((V.valuation_le_one_iff _).2 coordinate_condition_comp)
    have g2 : ∀ i, V.valuation (T i) ≤ (V.valuation p)⁻¹ := fun i => by
      rw [← one_mul (V.valuation p)⁻¹, le_mul_inv_iff₀ vp, ← map_mul]; exact (V.valuation_le_one_iff _).2 (le_one_sub_inv_mul i)
    have lift_compatibility_of_intertwining : ∀ (a : L) (m : ℕ), V.valuation a ≤ (V.valuation p)⁻¹ ^ m → a * p ^ m ∈ V := fun a m ha => by
      rw [← V.valuation_le_one_iff, map_mul, map_pow]
      exact (mul_le_mul' ha le_rfl).trans_eq (by rw [← mul_pow, inv_mul_cancel₀ vp.ne', one_pow])
    exact ⟨coordinate_condition_comp, le_one_sub_inv_mul, lift_compatibility_of_intertwining _ _ (valuation_eval_le_pow_1 g1 g2 hC), mul_comm f _ ▸ lift_compatibility_of_intertwining _ _ ((abv_100 _ L T hT f D B₀ exi_122).1 hf V _ g1 g2)⟩
  obtain ⟨G', hG'⟩ := h.coordinate_pow_mem_of_homogeneous_system δ (fraction_field_image_eval (y := analytic_jet_coordinates T) r1 fun _ => .inr rfl) is_unit_nat_cast_mv_polynomial d0 d1 (f := p ^ D * f) (c := p ^ D * c)
    (mul_mem analytic_polynomial_condition_112 (pow_mem (jet_submodule_le T exists_integral_regular_representation) (C + 1))) (mul_mem (hκ.k (com_109 n J)) (pow_mem exists_integral_regular_representation (C + 1)))
    (mul_ne_zero eventually_eq_of_equal_invariants (pow_ne_zero _ p0)) (by rw [← sub_mul, map_mul, map_pow, pu, one_pow, mul_one]; exact hO.submodule_bound_of_compatible_valuations J)
    (fun V a1 a2 => by rw [pow_succ, ← mul_assoc]; exact mul_mem (inf V a1 a2).2.2.1 (inf V a1 a2).1)
    (fun V a1 a2 => (inf V a1 a2).2.2.2) (CompatibleLieEmbedding N k) k
    (fun V a1 a2 a3 => by
      obtain ⟨ist_101, ite_101, ite_102, -⟩ := inf V a1 a2
      have z0 := h.ne
      have fou_104 : p⁻¹ ∈ V := by
        convert mul_mem (mul_mem a2 ite_102) a3 using 1; field_simp; ring
      rw [block_diagonal_sum_mul_constant δ (derivation_vanishes_on_jet_span δ d1 (pow_mem exists_integral_regular_representation D))]
      refine mul_mem (pow_mem ist_101 D) (ope_100 V (fun i => ?_) (fun q => by simpa using a1 (MvPolynomial.C q)) ?_)
      · simpa [p0] using mul_mem (ite_101 i) fou_104
      · convert mul_mem (pow_mem ist_101 (C + 1)) a3 using 1; field_simp)
    (fun g => by rw [gp, map_mul, map_pow, pu, one_pow, one_mul]; exact mem_valuation_subring g) B g (mul_mem (pow_mem exists_integral_regular_representation D) hc) (by
      simp only [gp, mul_div_assoc, ← Finset.mul_sum]
      rwa [← mul_sub, map_mul, map_pow, pu, one_pow, one_mul])
  have exists_weighted_homogeneous_monic_relation := (r2 G (D + (C + 1) * k)).2 ⟨G', by
    rw [← rational_eval_eq_aeval, ← rational_eval_eq_aeval, hG, hG']; ring⟩
  have complex_linear_part_basis : T 0 ^ (e + k) * (eval_int_mv_polynomial T Δ * (x / T 0 ^ k)) = T 0 ^ e * eval_int_mv_polynomial T Δ * x := by
    have := h.ne; field_simp; ring
  have ga : ∀ g : L ≃ₐ[matrix_submodule T] L, g (eval_int_mv_polynomial T Δ * (x / T 0 ^ k)) = eval_int_mv_polynomial T Δ * (g x / T 0 ^ k) := fun g => by
    rw [map_mul, exists_uniform_factorial_threshold, (fraction_field_image_of_independent hT.1).algebraic_adjoin_of_dimension_gap]
  have level_integer_value : eval_int_mv_polynomial T Δ * (x / T 0 ^ k) ∈ mem_valuation_subring_of_over T := mem_iff_is_integral.2 ((fraction_field_image_of_independent hT.1).integral_of_prime_tests (MvPolynomial.X 0) (e + k)
    (by rw [← mem_iff_is_integral, eval_int_eq_aeval, MvPolynomial.aeval_X, complex_linear_part_basis]; exact hΔ.1) fun π hπ exists_monic_division_degree_bound =>
      ⟨O, hO.indep_pair_reassoc MvPolynomial.X_prime hπ exists_monic_division_degree_bound, fun g => ga g ▸ mul_mem (hO Δ).1 (mem_valuation_subring_away_from_divisors g)⟩)
  have dl := (finite_conjugates_of_integral_tuple (mul_mem (aeval_mem_of_integral_coeffs matrices_over_subring h_loc_18727 Δ) (div_mem intermediate_field_data_1 (pow_mem (h_loc_18727 0) k)))).trans_eq hN
  have s1 := ((h4 _ L T hT _ D₁ B₁ evr_100).2.2 0 (e + k) level_integer_value (complex_linear_part_basis ▸ hΔ)).mono le_rfl (B' := N * (2 * B₁) ^ N)
    (mul_le_mul (Nat.cast_le.2 dl) (pow_le_pow_right₀ (by linarith) dl) (by positivity) (by positivity))
  have coordinate_transform : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (matrix_submodule T) matrices_over_subring L).trans hN)
  have s2 := (finite_place_sum.pol_100 B fun ι _ => s1.algebraic_adjoin_of_dimension_gap (g ι)).mono le_rfl (B' := N * (N * (2 * B₁) ^ N))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 coordinate_transform) (by positivity))
  simp only [ga, ← Finset.mul_sum] at s2
  have exists_square_decomposition_of_quartic : O.valuation (eval_int_mv_polynomial T Δ * A - eval_int_mv_polynomial (analytic_jet_coordinates T) (com_109 n Δ) * c) < 1 := by
    rw [show eval_int_mv_polynomial T Δ * A - eval_int_mv_polynomial (analytic_jet_coordinates T) (com_109 n Δ) * c = (eval_int_mv_polynomial T Δ - eval_int_mv_polynomial (analytic_jet_coordinates T) (com_109 n Δ)) * A + eval_int_mv_polynomial (analytic_jet_coordinates T) (com_109 n Δ) * (A - c)
      by ring]
    refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 analytic_polynomial_data_condition_1)) (hO.submodule_bound_of_compatible_valuations Δ)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h.pow_mul_mem_of_span_mul_le (hκ.k _)))) l
  obtain ⟨F, hF⟩ := h.exists_preimage_of_close_integral hκ h.lt ((is_integral_adjoin_iff_monic_eval_eq_zero _).2 fun V hV => mem_valuation_intersection_iff.1 s2.1 V
    (Fin.cases (by simpa using hV X) fun i => by simpa using hV (Polynomial.C (MvPolynomial.X i))))
    (mul_mem (hκ.k _) hc) exists_square_decomposition_of_quartic
  exact ⟨c, G, F, l, exists_weighted_homogeneous_monic_relation, hG, h.scaled_span_pow_mul_mem ext hT.1 s2 (hF ▸ exists_square_decomposition_of_quartic), hF⟩

end SiegelGeometry.scalar_extension_condition_1
