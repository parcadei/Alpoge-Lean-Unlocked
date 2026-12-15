import P.UniformDerivationValuationBound_M88647
import P.HomogeneousDescentOfRatioGeneration_M38057
import P.ExistsPrimeLeOfDerivativeDetNotMem_M32187
import P.IntermediateValuationConditionHolds_M29882
set_option autoImplicit false

namespace UniformPoints_1.ValuedCoordinateSpace.C
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set Filter UniformBounds_1 UniformBounds_1.ValuedPolynomialExtensions_2
open UniformBounds_1.ParametricPolynomialCharts (weierstrass_invariants_and_torsion_mem)
open DynamicalSetting_1 (base_field)

theorem derivation_condition_of_valuation (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) {k K σ : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : OrthogonalTripotentDecomposition z D) [Algebra base_field k]
    (coordinate_bound_of_growth : extension_valuation_condition base_field k) {μ : ValuationSubring K → ℕ} {m : ℕ} {g : K} (symmetric_shear_conjugation : g ≠ 0)
    (g_of_lefschetz_and_symmetric_operators : ConvexEquivariantParametrization D μ m (fun O => (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (g ^ (Fintype.card σ + 1))) :
    span (adjoin k (range z)) {x | ConvexEquivariantParametrization D μ (m + 1) (fun _ => 1) x} = ⊤ := by
  have complex_function_space := f.fg
  classical
  let _ : Algebra base_field K := ((algebraMap k K).comp (algebraMap base_field k)).toAlgebra
  have : IsScalarTower base_field k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, evaluate_at⟩ := transcendence_under_algebraic_extension coordinate_bound_of_growth
  obtain ⟨even_coordinate_form, relation_factorial_bound⟩ := UniformBounds_1.ValuedPolynomialExtensions_2.fg_adjoin_and_is_transcendence_basis f.tb
  have := f.fin
  have : IsScalarTower base_field (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have h_loc_19428 : extension_valuation_condition base_field (adjoin k (range z)) := extension_valuation_condition.trans coordinate_bound_of_growth even_coordinate_form
  have fK' : extension_valuation_condition base_field K := extension_valuation_condition.trans coordinate_bound_of_growth complex_function_space
  have := weierstrass_invariants_and_torsion_mem h_loc_19428
  have := weierstrass_invariants_and_torsion_mem fK'
  obtain ⟨Z, h_loc_13401, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis base_field Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, is_transcendence_basis_tower evaluate_at relation_factorial_bound, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field _ h_loc_19428 _ Z h_loc_13401).1
  obtain ⟨D₁, f₁, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨map_zeta_ratio_inv_action, congrFun determinant_product_equations_of_fintype⟩)]
    exact is_transcendence_basis_tower evaluate_at f.tb)).1
  have r := (rel base_field k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [determinant_product_equations_of_fintype]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (map_zeta_ratio_inv_action i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := norm_kronecker_eq_mul k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_integral_quotient_of_prime_tests (k := base_field)
  obtain ⟨M, weighted_polynomial_value, polynomial_size_bound_5, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) (l + 1) 1 (span base_field (range fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    (g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ l.succ_pos (fg_span (finite_range _))
      (fg_span_singleton (g ^ (Fintype.card σ + 1))) D₁ f₁
  refine top_le_iff.1 ((valuation_transfer_of_scalar_tower red f₀ f₁ (exists_polynomial_of_unit_derivative b d0) (pow_ne_zero _ symmetric_shear_conjugation) l.succ_pos weighted_polynomial_value polynomial_size_bound_5 (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x homogeneous_relation_matrix => fun O o π u => ?_))
  have o' : DualDerivationBasis base_field O := o.exists_prime_le_of_derivative_det_not_mem
  have h1 := one_le_height z O
  have p0 : ∀ e : ℕ, 0 < O.valuation π ^ e := fun e => pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 u.1)) e
  have le : m - m ⌈/⌉ μ O ≤ m + 1 - (m + 1) ⌈/⌉ μ O := by
    have := UniformBounds_1.PrimeIdealExtensions.ceil_div_add_le m 1 (μ O)
    have := UniformBounds_1.PrimeIdealExtensions.quadratic_form_sub_le 1 (μ O)
    omega
  generalize m + 1 - (m + 1) ⌈/⌉ μ O = e at le ⊢
  have w := ((r O o _ _ _).2 (g_of_lefschetz_and_symmetric_operators O o π u)).smul (g' := (π ^ (m - m ⌈/⌉ μ O))⁻¹)
    (γ' := O.valuation (π ^ e)⁻¹ * (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (mul_le_mul' (by
      rw [map_inv₀, map_inv₀, map_pow, map_pow]
      exact inv_anti₀ (p0 e) (pow_le_pow_of_le_one zero_le u.2.1.le le)) le_rfl)
  rw [mul_comm (_ : K)⁻¹, mul_inv_cancel_right₀ (pow_ne_zero _ u.1)] at w
  have h_ne_zero_720 : (π ^ e)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ u.1)
  have hG := (span_le (p := valuation_subspace D₁ ((l + 1) * m) (O.valuation (π ^ e)⁻¹ ^ (l + 1) * (ht z O)⁻¹) base_field o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show EtaleSolution D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      rw [mul_pow, mul_left_comm]
      generalize O.valuation (π ^ e)⁻¹ = B
      simp only [map_mul, map_prod, map_pow]
      refine mul_le_mul' le_rfl (prod_pow_le_of_coordinate_bounds h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (map_zeta_ratio_inv_action i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun determinant_product_equations_of_fintype i)).trans_le (log_height_le_of_comparison z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2)
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (log_height_le_of_comparison b O i))).trans (hl O o.2))
  rw [mul_comm x]
  refine (r O o _ _ _).1 ((lm O o' m _ h_ne_zero_720 ?_ x homogeneous_relation_matrix).smul (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ u.1), map_one]))
  rw [pow_one, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h_ne_zero_720)) _) (inv_lt_one_of_one_lt₀ h), fun y q => hG q⟩
  refine .inr ⟨fun y q => EtaleSolution.mono (hG q) (mul_le_of_le_one_right' (inv_le_one_of_one_le₀ h1)), fun y q =>
    (span_le (p := valuation_subspace D₁ _ _ base_field o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u' : EtaleSolution D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((log_height_le_of_comparison z O i).trans h.ge), by
    rw [show eval_complexity_bound D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u')
  rw [mul_one, mul_one, ← h, inv_one, one_pow, mul_one] at v
  exact v

theorem uniform_points_of_submodule_bound (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) : UniformPoints_1.C.valuation_filtration_ideal_criterion := by
  rintro k K _ _ _ _ complex_function_space σ _ _ z D f _ μ l coordinate_bound_of_growth _ ⟨analytic_at_of_local_condition, y, g, ty, n, hg⟩ m hm
  obtain ⟨r, -, ch⟩ := uniform_points_of_polynomial_bounds k K complex_function_space σ z D f
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial k K complex_function_space σ y ty).1
  obtain ⟨c, c0, hc⟩ := ch k σ y D' f'
  have eq : ∀ a w x, ConvexEquivariantParametrization D' μ a w (x * c ^ a) ↔ ConvexEquivariantParametrization D μ a w x := fun a w x =>
    forall₂_congr fun O o => forall₂_congr fun π _ => by rw [mul_right_comm, hc O o]
  have sp := derivation_condition_of_valuation lim rel norm_kronecker_eq_mul exists_homogeneous_of_bounded_polynomial f' coordinate_bound_of_growth (mul_ne_zero n (pow_ne_zero l c0))
    (convex_equivariant_parametrization_pow intermediate_valuation_condition_holds_4 f' ((eq _ _ _).2 (low fun a q => ((r μ l).1 _).1 (hg a q))) _)
  rw [mul_comm l] at sp
  refine UniformBounds_1.PlaneCurveCoordinates.fil_101 (UniformPoints_1.C.valuation_filtration_piece D μ) (((r μ 0).1 _).2 C.symmetric_shear_conjugation) (uniform_derivation_valuation_bound uniform_points_of_polynomial_bounds intermediate_valuation_condition_holds_4 f μ) y (c := Fintype.card σ + 1) analytic_at_of_local_condition n
    (mul_one g ▸ hg 1 (.inl rfl)) (fun i => mul_comm g _ ▸ hg _ (.inr ⟨i, rfl⟩)) (top_le_iff.1 fun x _ => ?_)
    (le_trans (by nlinarith [Nat.zero_le (Fintype.card σ * l), Nat.zero_le (l * l)]) hm)
  have q := pow_ne_zero ((Fintype.card σ + 1) * l + 1) c0
  rw [← mul_inv_cancel_right₀ q x]
  have le : span (adjoin k (range y)) {x | ConvexEquivariantParametrization D' μ ((Fintype.card σ + 1) * l + 1) (fun _ => 1) x} ≤
      (span (adjoin k (range y)) (UniformPoints_1.C.valuation_filtration_piece D μ ((Fintype.card σ + 1) * l + 1) : Set K)).comap
        (LinearMap.mulRight (adjoin k (range y)) (c ^ ((Fintype.card σ + 1) * l + 1))⁻¹) := span_le.2 fun a s =>
    Submodule.mem_comap.2 (subset_span (((r μ _).1 (a * _)).2 ((eq _ _ _).1 ((inv_mul_cancel_right₀ q a).symm ▸ s))))
  exact Submodule.mem_comap.1 (le (sp.ge (Submodule.mem_top (x := x * c ^ ((Fintype.card σ + 1) * l + 1)))))

end UniformPoints_1.ValuedCoordinateSpace.C
