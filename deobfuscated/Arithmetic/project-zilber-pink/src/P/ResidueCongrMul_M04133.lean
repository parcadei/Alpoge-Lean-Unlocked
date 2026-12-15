import P.HomogeneousCircuitBound_M22446
import P.HeightGrowthBoundsMono_M77963
import P.WeightIffEvalSmul_M71098

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.C.HomogeneousCoordinates
open MvPolynomial hiding funext
open finite_scale_index finite_scale_index.valuation_matrix_subring Fintype
open valuation_matrix_subring.P (local_inclusion_injective)
open valuation_polynomial_data_1 (CompatibleLevelOperators Alg_100)
open M (smul_mixed_monomial_inl GermExpressionBound integer_exponent_data entrywise_finite_place_sum GeneralPosition_1)
open AckermannBounds_1 (is_dependent_over_set_mono_1 closed_projective_embedding_mono zero_free_polydisc_const zero_free_polydisc_variable zero_free_polydisc_rename)
open scoped Classical
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {R R' b e j n : ℕ} {F : ℕ → ℕ} {x : T.X} {Φ u : T.R} {f : T.F}

theorem residue_congr_mul {G : Subgroup T.G} {z : ℂ} (h : Val G x f z) (q : T.φ f * T.ι u = T.ι Φ) : z * T.ev x u = T.ev x Φ := by
  obtain ⟨_, p, -, g, -, -, -, symmetric_shear_conjugation, a, c⟩ := h
  refine mul_right_cancel₀ symmetric_shear_conjugation ?_
  rw [mul_right_comm, c, ← map_mul, ← map_mul]
  exact congrArg _ (local_inclusion_injective (by rw [map_mul, map_mul, ← a, ← q, mul_right_comm]))
theorem exists_generic_point_of_prime (h : GeneralPosition_1 x) : ∃ ε, BoundedCentralizerWitness x ε := by
  obtain ⟨L, ε, a, -⟩ := exists_local_evaluation_hom T ⊥ x
  have : ∀ f, f ∈ L := fun f => by
    obtain ⟨j, p, g, p1, g1, e⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨f, rfl⟩
    obtain rfl | symmetric_shear_conjugation := eq_or_ne g 0
    · rw [(map_eq_zero T.φ).1 (e.trans (by simp))]; exact L.zero_mem
    have := (map_ne_zero_iff _ h).2 symmetric_shear_conjugation
    exact ((a f _).1 ⟨j, p, mem_fixed_space_bot p, g, mem_fixed_space_bot g, p1, g1, this, e ▸ div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_injective).2 symmetric_shear_conjugation),
      div_mul_cancel₀ _ this⟩).1
  exact ⟨ε.comp ((RingHom.id _).codRestrict L this), h, fun f => (a f _).2 ⟨this f, rfl⟩⟩
theorem integer_exponent_data_mono (h : integer_exponent_data m R) (l : R ≤ R') : integer_exponent_data m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun w a w' a' q => h.2.2.2.2.2 w a w' a' fun P Q p r => q P Q (closed_projective_embedding_mono p l) (closed_projective_embedding_mono r l)⟩
theorem germ_expression_bound_mono (h : GermExpressionBound m R Φ) (l : R ≤ R') : GermExpressionBound m R' Φ := h.imp fun _ q => ⟨closed_projective_embedding_mono q.1 l, q.2⟩
theorem bounded_filtration_of_integer_exponents (h : integer_exponent_data m b) : BoundedFiltration_1 b fun j => GermExpressionBound m (A j b) := bounded_filtration_of_card_le (c := algebraMap Alg_100 T.R) (ρ := m.z) h.1 h.2.1
theorem inclusion_ne_zero_of_eval_ne_zero (h : T.ev x u ≠ 0) : T.ι u ≠ 0 := (map_ne_zero_iff _ local_inclusion_injective).2 fun z => h (by rw [z, map_zero])
theorem polynomial_condition_of_valuation_data {a : ConvexCoordinateChart m n} (h : a.GeneratedFunctionAlgebra x) : smul_mixed_monomial_inl m x (a.I 0) ≠ 0 ∧ T.ev x (m.J a.I) ≠ 0 := mul_ne_zero_iff.1 ((map_mul _ _ _).symm.trans_ne h)
theorem dehomogenize_ne_zero_of_is_homogeneous {i : m.κ} (z : T.ι (m.z i) ≠ 0) (h : GermExpressionBound m (A j b) Φ) (d : T.ideal_tuple_condition e Φ) :
    ∃ y, T.φ y * T.ι (m.z i) ^ e = T.ι Φ ∧ MapComplexityBound b (algebraic_numbers_hom T) (differential_span_entry m i) j y := by
  obtain ⟨P, p, rfl⟩ := h
  obtain ⟨h1, h2⟩ := summands_eq_single d (fun i => ideal_tuple_of_homogeneous_aeval_1 m (homogeneousComponent_isHomogeneous i P))
    (show _ = ∑ i ∈ Finset.range (P.totalDegree + 1), _ by rw [← map_sum, sum_homogeneousComponent])
  have s : ∀ a, (homogeneousComponent e P).coeff a = 0 ∨ (homogeneousComponent e P).coeff a = P.coeff a := fun a => by
    rw [coeff_homogeneousComponent]; split_ifs <;> simp
  refine ⟨coordinate_eval_hom m i (homogeneousComponent e P), ?_, _, ⟨(Finset.sup_mono fun a v => mem_support_iff.2 fun w => mem_support_iff.1 v
    ((s a).elim id (·.trans w))).trans p.1, fun a => (s a).elim (· ▸ AckermannBounds_1.zero_is_dependent (AckermannBounds_1.projective_scaling_pos (p.2 a))) (· ▸ p.2 a)⟩, rfl⟩
  rw [map_dehomogenized_polynomial m i z (homogeneousComponent_isHomogeneous e P), div_mul_cancel₀ _ (pow_ne_zero _ z)]
  by_cases l : e ∈ Finset.range (P.totalDegree + 1)
  · rw [h1 e l, if_pos rfl]
  · rw [h2 l, homogeneousComponent_eq_zero _ _ (by simpa using l), map_zero]
theorem monomial_formula_reindex (c : m.κ →₀ ℕ) : m.compare_compatible_matrix_images c = aeval m.z (monomial c (1 : Alg_100)) := by rw [aeval_monomial, map_one, one_mul]; rfl
theorem zero_free_polydisc_monomial (h : integer_exponent_data m b) {c} (k : c ∈ m.χ) : ZeroFreePolydisc b (monomial c (1 : Alg_100)) :=
  ⟨(isHomogeneous_monomial _ (m.common_positive_degree.2 c k)).totalDegree_le.trans h.2.2.1, AckermannBounds_1.weighted_bounds_monomial_coeff ((bounded_filtration_of_linear_data h.1).nonpos_of_binary_coordinates (j := 0) (.inr (.inl rfl))) _⟩
theorem ideal_tuple_condition_of_chart (a : ConvexCoordinateChart m n) (h : a.GeneratedFunctionAlgebra x) : T.ideal_tuple_condition (T.k * (T.n + 1) + 1) (m.J a.I) := by
  obtain ⟨I, rfl, t, d, ht⟩ := a
  exact jacobian_ideal_order m I t (fun b => (ht b).1) fun z => h (by rw [z, mul_zero, map_zero])
theorem exists_bounded_germ_expression (g : GradedFractionGenerators F) (exists_injective_aeval_in_adjoin : M.subst_hom_valuation_extension F) (polynomial_bound_of_analytic_bound : bounded_degree_rational_representation F) (exists_uniform_residue_bound : M.local_field_valuation_condition_2 F) (s : entrywise_finite_place_sum m R) (a : ConvexCoordinateChart m n) (h : a.GeneratedFunctionAlgebra x) (i l) : ∃ r,
    T.ideal_tuple_condition (T.k * (T.n + 1) + 1) r ∧ GermExpressionBound m (F^[8] R) r ∧ T.φ (a.d i (differential_span_entry m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
  obtain ⟨r, r1, r2, add_le_mul_add_div⟩ : ∃ r ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition (T.k * (T.n + 1) + 1) r ∧ T.φ (a.d i (differential_span_entry m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
    obtain ⟨I, rfl, t, d, ht⟩ := a
    exact coordinate_derivation_at_point m I t d (fun b => (ht b).1) (fun i b => (ht b).2 i) x h i l
  obtain ⟨ξ, ge⟩ := (exists_injective_aeval_in_adjoin T m R s.1).2.1
  obtain ⟨ε, p⟩ := exists_generic_point_of_prime ge
  have s' := fun j : ℕ => integer_exponent_data_mono s.1 (J.iterate_le_succ_level g j.zero_le R)
  have st := fun j => (Function.iterate_succ_apply' F j R).ge
  have v : a.GeneratedFunctionAlgebra ξ := (map_ne_zero_iff _ ge).2 fun z => h (by rw [z, map_zero])
  have v0 := (polynomial_condition_of_valuation_data v).1
  have o := le_trans (by decide : 1 ≤ 65536) s.1.1
  have t : K.R.LieRepresentationData R (smul_mixed_monomial_inl m ξ) (ε (differential_span_entry m (a.I 0) l)) :=
    ⟨Polynomial.C (X (a.I 0)) * Polynomial.X + Polynomial.C (-X l), Polynomial.natDegree_linear_le.trans o,
      fun k => by
        rcases k with _ | _ | k
        · simpa using show ZeroFreePolydisc R (-X l : MvPolynomial m.κ Alg_100) from ⟨by simpa using o, fun a => by
            rw [coeff_neg, coeff_X]; exact (bounded_filtration_of_linear_data s.1.1).nonpos_of_binary_coordinates (j := 0) (by split_ifs <;> simp)⟩
        · simpa using zero_free_polydisc_variable o (a.I 0)
        · simpa [Polynomial.coeff_X] using zero_free_polydisc_const (σ := m.κ) (AckermannBounds_1.zero_is_dependent (K := Alg_100) o), by
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_neg, add_neg_eq_zero, mul_comm]
        simpa only [RingHom.coe_coe, aeval_X, smul_mixed_monomial_inl] using residue_congr_mul (p.2 _) ((congrArg (· * _) (map_differential_span_entry m (a.I 0) l)).trans
          (div_mul_cancel₀ _ (inclusion_ne_zero_of_eval_ne_zero v0))), fun z => v0 (by simpa using congrArg (·.coeff 1) z)⟩
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ : K.R.LieRepresentationData (F^[3] R) (smul_mixed_monomial_inl m ξ) (ε (a.d i (differential_span_entry m (a.I 0) l))) := K.R.lie_representation_of_projector (K.R.arithmetic_projector_mono_1
    (polynomial_bound_of_analytic_bound T m _ (s' 2) ξ ε p n a i _ v (K.R.arithmetic_projector_mono_1 (K.R.projector_data_of_lie_representation s.1.1 s.1.2.1 t) (multivariate_polynomial_condition_29.iterate_mono_3 (i := 0) g R))) (st 2)) ()
  obtain ⟨P, p1, p2⟩ := s.2 a.I
  have c := bounded_filtration_zero_free_polydisc (K := Alg_100) (s' 3).1 (s' 3).2.1
  have w : aeval (smul_mixed_monomial_inl m ξ) P = T.ev ξ (m.J a.I) := by rw [p2, ev_aeval_coordinates]; rfl
  have B := s.1.1
  refine ⟨r, r2, germ_expression_bound_mono (((exists_uniform_residue_bound T m _ (s' 7) r).2 ?_).2.2.1 _ ((NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound s.1.2.2.2.2.1) (NumberFieldPolynomials_5.ad B (j := 0) s.1.2.2.2.1 o))
    (NumberFieldPolynomials_5.polynomial_sum_range_bound o)).trans (multivariate_polynomial_condition_29.iterate_mono_3 (i := 0) g R)) r2 r1) (st 7), add_le_mul_add_div⟩
  rw [Function.iterate_succ_apply']
  refine (exists_uniform_residue_bound T m _ (s' 6) r).1 ξ ge (K.R.arithmetic_projector_mono_1 (K.R.projector_data_of_lie_representation (s' 4).1 (s' 4).2.1 ⟨q.scaleRoots P, (q.natDegree_scaleRoots P).trans_le
    (bracket_quadratic_form_le.trans (J.iterate_le_succ_level g (by decide) R)), fun k => ?_, ?_, fun z => definable_exists_finite_coefficient_data (Polynomial.ext fun k => ?_)⟩) (multivariate_polynomial_condition_29.iterate_mono_3 g R))
  · exact closed_projective_embedding_mono (q.coeff_scaleRoots P k ▸ c.mul (c.le (i := 0) (definable_formula_exists_arrays k)) (c.pow (j := 0) (closed_projective_embedding_mono p1 (J.iterate_le_succ_level g (a := 0) (by decide) R))
      ((Nat.sub_le _ _).trans bracket_quadratic_form_le))) (multivariate_polynomial_condition_29.iterate_mono_3 g R)
  · rw [← residue_congr_mul (p.2 _) add_le_mul_add_div, mul_comm, ← w]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ eva_104
  · simpa [w, (polynomial_condition_of_valuation_data v).2] using congrArg (·.coeff k) z
section
variable {B σ : Type} [CommRing B] [Fintype σ] {q : Fin 2 → Alg_100}
theorem conv (g : ContainsSpecialLinear_1 R') (n : card (Fin 2 ⊕ σ) ≤ R') (l : A j b ≤ R') (h : ∀ z, is_dependent_over_set (A j b) z → HasComplexityBound R' q z) {c : Alg_100 →+* B} {ρ : σ → B}
    {y : B} (p : MapComplexityBound b c ρ j y) : HasComplexityBound (A 4 R') (Sum.elim (c ∘ q) ρ) y := by
  obtain ⟨P, p, rfl⟩ := p
  obtain ⟨Q, u, v⟩ := (bounded_filtration_of_card_le (c := algebraMap ℤ B) (ρ := Sum.elim (c ∘ q) ρ) g n).ev (j := 0) (f := c) (g := ρ)
    ((Fintype.card_le_of_injective _ Sum.inr_injective).trans n) (p.1.trans l) (fun a =>
      let ⟨Q, u, v⟩ := h _ (p.2 a)
      (congrArg (MapComplexityBound R' · (Sum.elim (c ∘ q) ρ) 0 _) (RingHom.ext_int _ _)).mp (map_complexity_bound_comp (c := algebraMap ℤ Alg_100) (ρ := q) c Sum.inl_injective
        (fun _ => rfl) ⟨Q, (analytic_germ_over.expression_bound_iff_zero_free g).1 u, v⟩))
    fun t => generator_mem_map_filtration g (Sum.inr t)
  exact ⟨Q, (analytic_germ_over.expression_bound_iff_zero_free (NumberFieldPolynomials_5.exi_138 g)).2 u, v⟩
omit [Fintype σ] in
theorem has_complexity_bound_subring {ρ : σ → B} {y : B} {S : Subring B} (s : ∀ i, ρ i ∈ S) (h : HasComplexityBound R ρ y) : ∃ v : y ∈ S, HasComplexityBound R (fun i => (⟨ρ i, s i⟩ : S)) ⟨y, v⟩ := by
  obtain ⟨P, p, rfl⟩ := h
  have e : aeval ρ P = (aeval (fun i => (⟨ρ i, s i⟩ : S)) P).1 := (comp_aeval_apply (f := fun i => (⟨ρ i, s i⟩ : S)) S.subtype.toIntAlgHom P).symm
  exact ⟨(congrArg (· ∈ S) e).mpr (Subtype.prop _), P, p, Subtype.ext e⟩
end
theorem dependent_pair_germ_bound (pt : etale_solution_specialization_lift) (s : integer_exponent_data m b) (a : ArithmeticConvexChart m n) (a0 : T.ev x a.u ≠ 0) (exists_injective_matrix_extension : GermExpressionBound m (A 7 b) a.u) (l : A 10 b ≤ R') {q : Fin 2 → Alg_100}
    (k : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, is_dependent_over_set R' (q i)) {ρ : Fin 2 ⊕ Option m.κ → a.A}
    (r1 : ∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap Alg_100 T.R (q i))) (r2 : ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)))
    (add_le_mul_add_div : T.φ (ρ (.inr none)) * T.ι a.u = T.ι (m.z (a.I 0) ^ a.e)) : bounded_automorphy_condition R' fun ξ : _ → ℂ => ∃ y : a.A →+* ℂ, ξ = y ∘ ρ := by
  rintro w _ w' ξ h ⟨y, rfl⟩
  obtain ⟨-, ex, al⟩ := (pt T m n).1 a
  obtain ⟨P, p, exists_injective_matrix_extension⟩ := exists_injective_matrix_extension
  have v : ∀ x ε, a.EtaleSolution x ε → smul_mixed_monomial_inl m x (a.I 0) ≠ 0 ∧ (∀ i, ε (ρ (.inl i)) = q i) ∧ (∀ i, ε (ρ (.inr (some i))) * smul_mixed_monomial_inl m x (a.I 0) = smul_mixed_monomial_inl m x i) ∧
      ε (ρ (.inr none)) * T.ev x a.u = smul_mixed_monomial_inl m x (a.I 0) ^ a.e := fun x ε t =>
    have z := (polynomial_condition_of_valuation_data (valuation_matrix_subring.P.generated_algebra_of_eval_ne_zero a t.1)).1
    ⟨z, fun i => by simpa using residue_congr_mul (u := 1) (t.2 _) ((congrArg _ T.ι.map_one).trans ((mul_one _).trans (r1 i))), fun i => residue_congr_mul (t.2 _)
      (by rw [r2, div_mul_cancel₀ _ (inclusion_ne_zero_of_eval_ne_zero z)]), (residue_congr_mul (t.2 _) add_le_mul_add_div).trans (map_pow _ _ _)⟩
  have map_partial_sum : ∀ x, T.ev x a.u = aeval (smul_mixed_monomial_inl m x) P := fun x => by rw [exists_injective_matrix_extension, ev_aeval_coordinates]; rfl
  obtain ⟨g, x₀, t⟩ := al (fun z => a0 (by rw [z, map_zero])) y
  obtain ⟨z, v1, v2, v3⟩ := v _ _ t
  have e0 : smul_mixed_monomial_inl m ((Units.mk0 _ z)⁻¹ • x₀) = g ∘ (y ∘ ρ) ∘ .inr ∘ some := funext fun i => (m.map_zeta_ratio_inv_action i _ _).trans (by
    rw [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_iff_eq_mul₀ z, mul_comm]; exact (v2 i).symm)
  have ist_101 := Sum.inr_injective (α := Fin 2) |>.comp (Option.some_injective m.κ)
  obtain ⟨x₁, e1⟩ := s.2.2.2.2.2 _ _ _ _ (equiv_comp_injective h g ist_101 ((NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans l)) ⟨_, e0⟩
  have h' := equiv_comp_injective h g Function.injective_id le_rfl
  have c := bounded_filtration_zero_free_polydisc (K := Alg_100) s.1 k
  have o : 1 ≤ A 7 b := NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations s.1 (by decide)
  have u0 : smul_mixed_monomial_inl m x₁ (a.I 0) = 1 := (congrFun e1 _).trans (AckermannBounds_1.coordinate_eq_of_dependence h' (is_dependent_over_set_mono_1 ((bounded_filtration_of_linear_data s.1).nonpos_of_binary_coordinates (.inr (.inl rfl))) l)
    (mul_right_cancel₀ z ((v2 _).trans (one_mul _).symm)))
  have u1 : g (ξ (.inr none)) * T.ev x₁ a.u = 1 := by
    have := aeval_eq_zero_of_equiv h' (closed_projective_embedding_mono (c.fg_adjoin_and_is_transcendence_basis (c.mul (zero_free_polydisc_variable o (.inr none)) (zero_free_polydisc_rename ist_101 p)) (c.nonpos_of_binary_coordinates (.inr (.inl rfl)))) l) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
      refine (congrArg _ ((congrArg (aeval · P) e0.symm).trans ((map_partial_sum _).symm.trans (a.hu.1 _ _)))).trans ((mul_left_comm _ _ _).trans
        ((congrArg _ v3).trans ?_))
      rw [← mul_pow, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ z, one_pow])
    rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero] at this
    rwa [map_partial_sum, e1]
  obtain ⟨ε, t⟩ := ex x₁ (right_ne_zero_of_mul_eq_one u1)
  obtain ⟨-, tez_100, twm_100, analytic_tensor_entry⟩ := v _ _ t
  refine ⟨g.symm.toRingHom.comp ε, funext fun i => g.eq_symm_apply.2 ?_⟩
  rcases i with i | _ | i
  · exact (AckermannBounds_1.coordinate_eq_of_dependence h' (K.ValuedSubfields_1.dependent_map (algebraMap Alg_100 ℂ) (sq i)) (v1 i)).trans (tez_100 i).symm
  · exact mul_right_cancel₀ t.1 (u1.trans (analytic_tensor_entry.trans (by rw [u0, one_pow])).symm)
  · exact (congrFun e1 i).symm.trans ((twm_100 i).symm.trans (by rw [u0, mul_one]))
theorem ring (pt : etale_solution_specialization_lift) (s : entrywise_finite_place_sum m b) (a : ConvexCoordinateChart m n) (h : a.GeneratedFunctionAlgebra x) {c} (k : c ∈ m.χ) (admissible_of_bounded_matrix_tests : T.ev x (m.compare_compatible_matrix_images c) ≠ 0) (mem_of_differential_valuation : T.ev x u ≠ 0) {E : ℕ}
    (dyadic_weighted_fiber_estimate : T.ideal_tuple_condition (E * (T.k * (T.n + 1) + 2)) u) (decode_assignment : E ≤ A 1 b) (exists_injective_matrix_extension : GermExpressionBound m (A 6 b) u) (l : A 30 b ≤ R') {q : Fin 2 → Alg_100}
    (cd : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, is_dependent_over_set R' (q i)) (commuting_span_involution_bound : ∀ z, is_dependent_over_set (A 30 b) z → HasComplexityBound R' q z)
    (du : ∀ i l, ∃ r, T.ideal_tuple_condition (T.k * (T.n + 1) + 1) r ∧ GermExpressionBound m b r ∧ T.φ (a.d i (differential_span_entry m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r) :
    ∃ (a' : ArithmeticConvexChart m n) (ρ : Fin 2 ⊕ Option m.κ → a'.A) (υ : Option m.κ → T.F), a'.toConvexCoordinateChart = a ∧ T.ev x a'.u ≠ 0 ∧ GermExpressionBound m (A 7 b) a'.u ∧
      ↑a'.cs = Set.range q ∧ compatible_residue_maps (A 4 R') ρ ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap Alg_100 T.R (q i))) ∧
      (∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ∧ ∀ S, S = MapComplexityBound b (algebraic_numbers_hom T) υ →
      (∀ f, S 30 f → ∃ v : f ∈ a'.A, HasComplexityBound (A 4 R') ρ ⟨f, v⟩) ∧ (∀ i, S 0 (a.t i) ∧ (∀ t, S 12 (a.d i (ρ t))) ∧ ∀ j f, 12 ≤ j → S j f → S (j + 3) (a.d i f)) ∧
      (∀ f, LocalAutomorphismCompatibility b m a (GermExpressionBound m b) f → S 9 f) ∧ ∀ f, T.φ f * T.ι u = T.ι (m.z (a.I 0) * m.J a.I) ^ E → S 3 f := by
  have B := s.1.1
  have B' : ContainsSpecialLinear_1 R' := (NumberFieldPolynomials_5.exi_138 B).trans l
  have z0 : T.ι (m.z (a.I 0)) ≠ 0 := inclusion_ne_zero_of_eval_ne_zero (polynomial_condition_of_valuation_data h).1
  have r := bounded_filtration_of_integer_exponents s.1
  have dyadic_quadratic_valuation_bound : T.ideal_tuple_condition m.e (m.compare_compatible_matrix_images c) := monomial_formula_reindex c ▸ ideal_tuple_of_homogeneous_aeval_1 m (isHomogeneous_monomial _ (m.common_positive_degree.2 c k))
  have cont_diff_at_smul_fderiv_apply : GermExpressionBound m (A 0 b) (m.compare_compatible_matrix_images c) := ⟨_, zero_free_polydisc_monomial s.1 k, monomial_formula_reindex c⟩
  have sU : GermExpressionBound m (A 7 b) (m.z (a.I 0) * m.J a.I * m.compare_compatible_matrix_images c * u) :=
    r.mul (r.le (r.mul (r.mul (j := 0) (generator_mem_map_filtration (c := algebraMap Alg_100 T.R) B (a.I 0)) (s.2 a.I)) (r.le cont_diff_at_smul_fderiv_apply))) exists_injective_matrix_extension
  have threshold_subspace_1 : T.ev x (m.z (a.I 0) * m.J a.I * m.compare_compatible_matrix_images c * u) ≠ 0 := by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h admissible_of_bounded_matrix_tests) mem_of_differential_valuation
  obtain ⟨J, complex_sequence_estimate, mutual_dependence_and_separation_1⟩ := dehomogenize_ne_zero_of_is_homogeneous (j := 0) z0 (s.2 a.I) (ideal_tuple_condition_of_chart a h)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := dehomogenize_ne_zero_of_is_homogeneous z0 cont_diff_at_smul_fderiv_apply dyadic_quadratic_valuation_bound
  obtain ⟨w, tez_100, twm_100⟩ := dehomogenize_ne_zero_of_is_homogeneous z0 exists_injective_matrix_extension dyadic_weighted_fiber_estimate
  have dedekind_valuation_condition_1 : T.φ (J * y * w) * T.ι (m.z (a.I 0)) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2)) =
      T.ι (m.z (a.I 0) * m.J a.I * m.compare_compatible_matrix_images c * u) := by simp only [map_mul, ← complex_sequence_estimate, ← mixed_anticommutator_eq_scaled_delta, ← tez_100]; ring
  have matrix_inv_and_det_derivative_formulas : J * y * w ≠ 0 := fun z => inclusion_ne_zero_of_eval_ne_zero threshold_subspace_1 (by rw [← dedekind_valuation_condition_1, z, map_zero, zero_mul])
  obtain ⟨v, complex_submonoid⟩ : ∃ v, v * (J * y * w) = 1 := ⟨_, inv_mul_cancel₀ matrix_inv_and_det_derivative_formulas⟩
  have has_weierstrass_expansion : T.φ v * T.ι (m.z (a.I 0) * m.J a.I * m.compare_compatible_matrix_images c * u) =
      T.ι (m.z (a.I 0) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2))) := by
    rw [← dedekind_valuation_condition_1, ← mul_assoc, ← map_mul, complex_submonoid, map_one, one_mul, map_pow]
  let υ : Option m.κ → T.F := fun t => t.elim v (differential_span_entry m (a.I 0))
  have n1 := (Fintype.card_le_of_injective _ Sum.inr_injective).trans cd
  have g := bounded_filtration_of_card_le (c := algebraic_numbers_hom T) (ρ := υ) B n1
  have symmetric_shear_conjugation := bounded_filtration_of_card_le (c := algebraic_numbers_hom T) (ρ := differential_span_entry m (a.I 0)) B s.1.2.1
  have up : ∀ j f, MapComplexityBound b (algebraic_numbers_hom T) (differential_span_entry m (a.I 0)) j f → MapComplexityBound b (algebraic_numbers_hom T) υ j f := fun j f =>
    map_complexity_bound_comp (.id _) (Option.some_injective _) fun _ => rfl
  have sum_mul_map_sub_sum : MapComplexityBound b (algebraic_numbers_hom T) υ 0 v := generator_mem_map_filtration B none
  have h_loc_25182 := g.mul (g.le (g.mul sum_mul_map_sub_sum (up _ _ y2))) (up _ _ twm_100)
  have exists_invariant_of_bounded_degree : ∀ {f y' : T.F} {e}, T.φ f * T.φ J ^ e = T.φ y' → f = y' * (v * y * w) ^ e := fun {f y' e} t => by
    rw [← T.φ.injective ((map_mul _ _ _).trans ((congrArg _ (map_pow _ _ _)).trans t)), mul_assoc, ← mul_pow,
      show J * (v * y * w) = 1 by rw [← complex_submonoid]; ring, one_pow, mul_one]
  have bounded_polynomial_projection := fun i => derivation_algebraic_number_eq_zero (algebraic_numbers_hom T) (a.d i)
  have d1 : ∀ i t, MapComplexityBound b (algebraic_numbers_hom T) υ 8 (a.d i (differential_span_entry m (a.I 0) t)) := fun i t => by
    obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := du i t
    obtain ⟨y', transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := dehomogenize_ne_zero_of_is_homogeneous (j := 0) z0 p2 p1
    rw [exists_invariant_of_bounded_degree (f := a.d i (differential_span_entry m (a.I 0) t)) (y' := y') (e := 1) (mul_right_cancel₀ (pow_ne_zero _ z0) (by rw [pow_one, mul_assoc, complex_sequence_estimate, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul])), pow_one]
    exact g.mul (g.le (up _ _ closed_pair_orbit_bound)) h_loc_25182
  have d2 : ∀ i t, MapComplexityBound b (algebraic_numbers_hom T) υ 12 (a.d i (υ t)) := by
    rintro i (_ | t)
    · rw [show a.d i (υ none) = -1 * (v * v) * a.d i (J * y * w) from (a.d i).leibniz_of_mul_eq_one complex_submonoid |>.trans (by
        rw [smul_eq_mul]; ring)]
      exact g.mul (g.le (g.mul (g.nonpos_of_binary_coordinates (.inr (.inr rfl))) (g.mul sum_mul_map_sub_sum sum_mul_map_sub_sum))) (complexity_derivation_le B s.1.2.1 g up _ (bounded_polynomial_projection i) (d1 i)
        (symmetric_shear_conjugation.le (symmetric_shear_conjugation.mul (symmetric_shear_conjugation.le (symmetric_shear_conjugation.mul mutual_dependence_and_separation_1 y2)) twm_100)))
    · exact g.le (d1 i t)
  have d3 : ∀ i t, MapComplexityBound b (algebraic_numbers_hom T) υ 12 (a.d i (Sum.elim (algebraic_numbers_hom T ∘ q) υ t)) := fun i => Sum.rec (fun t => g.nonpos_of_binary_coordinates (.inl (bounded_polynomial_projection i _))) (d2 i)
  have h_loc_14641 := cd.trans ((NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans l)
  have el := fun f (p : MapComplexityBound b (algebraic_numbers_hom T) υ 30 f) => has_complexity_bound_subring (fun i => Subring.subset_closure (Set.mem_range_self i)) (conv B' h_loc_14641 l commuting_span_involution_bound p)
  have cs : ((Finset.univ.image q : Finset Alg_100) : Set Alg_100) = Set.range q := by simp
  have cl : ∀ p, GermExpressionBound m (A 30 b) p → p ∈ Subring.closure (algebraMap Alg_100 T.R '' (Finset.univ.image q : Finset Alg_100) ∪ Set.range m.z) := fun p t =>
    (has_complexity_bound_subring (Sum.rec (fun i => Subring.subset_closure (.inl ⟨_, cs.ge ⟨i, rfl⟩, rfl⟩)) fun i => Subring.subset_closure (.inr ⟨i, rfl⟩))
      (conv (c := algebraMap Alg_100 T.R) (ρ := m.z) B' (le_trans (by simp) h_loc_14641) l commuting_span_involution_bound t)).1
  let a' : ArithmeticConvexChart m n := ⟨a, _, _, Finset.univ.image q, .closure (Set.range (Sum.elim (algebraic_numbers_hom T ∘ q) υ)),
    ⟨homogeneous_mul (homogeneous_mul (homogeneous_mul (m.map_zeta_ratio_inv_action _) (ideal_tuple_condition_of_chart a h)) dyadic_quadratic_valuation_bound) dyadic_weighted_fiber_estimate, c, k, u, rfl, Set.pair_subset (cl _ (r.le exists_injective_matrix_extension))
      (cl _ (r.le (i := 0) (s.2 _)))⟩, by
      rw [RingHom.map_closure, cs, ← Set.range_comp, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range, Option.range_eq, Set.union_insert]
      exact congrArg _ (congrArg₂ _ ((eq_div_iff (inclusion_ne_zero_of_eval_ne_zero threshold_subspace_1)).2 (has_weierstrass_expansion.trans (map_pow _ _ _))) (congrArg₂ _
        (congrArg _ (funext fun i => map_algebraic_numbers_hom _)) (congrArg _ (funext (map_differential_span_entry m _))))), fun i f p => by
      induction p using Subring.closure_induction with
      | mem f p => obtain ⟨t, rfl⟩ := p; exact (el _ (g.le (d3 i t))).1
      | zero => simp
      | one => simp
      | add f f' _ _ p p' => rw [map_add]; exact add_mem p p'
      | neg f _ p => rw [map_neg]; exact neg_mem p
      | mul f f' t t' p p' => rw [Derivation.leibniz]; exact add_mem (mul_mem t p') (mul_mem t' p)⟩
  refine ⟨a', fun i => ⟨_, Subring.subset_closure ⟨i, rfl⟩⟩, υ, rfl, threshold_subspace_1, sU, cs, ⟨NumberFieldPolynomials_5.polynomial_sum_range_bound h_loc_14641, eq_top_iff.2 fun f _ =>
    (Subring.mem_map.1 (?_ : f.1 ∈ Subring.map a'.A.subtype _)).elim fun z t => (congrArg (· ∈ _) (Subtype.ext t.2)).mp t.1,
    dependent_pair_germ_bound pt s.1 a' threshold_subspace_1 sU (NumberFieldPolynomials_5.polynomial_sum_range_bound ((NumberFieldPolynomials_5.level_bound_mono (by decide)).trans l)) cd (fun i => is_dependent_over_set_mono_1 (sq i) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl))
      (fun _ => map_algebraic_numbers_hom _) (map_differential_span_entry m _) has_weierstrass_expansion⟩, fun _ => map_algebraic_numbers_hom _, map_differential_span_entry m _, ?_⟩
  · rw [RingHom.map_closure, ← Set.range_comp]; exact f.2
  rintro _ rfl
  refine ⟨el, fun i => ⟨T.φ.injective ((a.ht i).1.trans (map_differential_span_entry m _ _).symm) ▸ generator_mem_map_filtration B (some _), d3 i, fun j f t =>
    complexity_derivation_le B n1 g (fun _ _ => id) _ (bounded_polynomial_projection i) fun p => g.le (d2 i p)⟩, fun f ⟨e, e1, p, _, p2, p1, projection_eq_of_bracket_eq_zero⟩ => ?_, fun f t => ?_⟩
  · obtain ⟨y', transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := dehomogenize_ne_zero_of_is_homogeneous (j := 0) z0 p2 p1
    rw [exists_invariant_of_bounded_degree (f := f) (y' := y') (e := e) (mul_right_cancel₀ (pow_ne_zero _ z0) (Eq.trans (by rw [← projection_eq_of_bracket_eq_zero, map_mul, ← complex_sequence_estimate]; ring) transpose_mul_form_eq_form_mul.symm))]
    exact g.mul (g.le (up _ _ closed_pair_orbit_bound)) (g.pow h_loc_25182 (NumberFieldPolynomials_5.polynomial_sum_range_bound e1))
  · have : f * w = J ^ E := T.φ.injective (mul_right_cancel₀ (pow_ne_zero (E * (T.k * (T.n + 1) + 2)) z0) (by
      rw [map_mul, mul_assoc, tez_100, t, map_mul, ← complex_sequence_estimate, map_pow]; ring))
    rw [show f = J ^ E * (v * J * y) by linear_combination -f * complex_submonoid + v * J * y * this]
    exact g.mul (g.pow (g.le (up _ _ mutual_dependence_and_separation_1)) decode_assignment) (g.mul (g.mul sum_mul_map_sub_sum (up _ _ mutual_dependence_and_separation_1)) (g.le (up _ _ y2)))

end PolynomialMethods.C.HomogeneousCoordinates
