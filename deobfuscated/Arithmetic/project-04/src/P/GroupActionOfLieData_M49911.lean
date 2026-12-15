import P.ScaleDominates_M61470
import P.ComapTrivialOrDiscrete_M71183
import P.DistLeOfRareResidueError_M95360
import P.EtaleSolutionProductRatio_M37117
set_option autoImplicit false

namespace UniformPoints_1.ValuedFieldMatrices.C
open Set Submodule IntermediateField UniformBounds_1 UniformPoints_1.C ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

variable {k F L K σ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K] {μ : ValuationSubring K → ℕ}
omit [Algebra F L] in
theorem pp (φ : K →+* L) (ψ : L →+* F) : pull (pull μ φ) ψ = pull μ (ψ.comp φ) := funext fun O => by
  by_cases h : ∀ a, ψ a ∈ O
  · exact (if_pos h).trans (if_pos fun a => h (φ a)).symm
  · exact if_neg h
section
variable (φ : K →+* L) (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c')
include hc
theorem dual_derivation_basis_comap {O : ValuationSubring L} (bounded_complexity_of_uniform_implication : DualDerivationBasis F O) (n : ¬ ∀ a, φ a ∈ O) : DualDerivationBasis k (O.comap φ) :=
  have := bounded_complexity_of_uniform_implication.1
  ⟨(FieldReduction.com_108 φ O).resolve_left n, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ bounded_complexity_of_uniform_implication.2 c'⟩
theorem group_action_of_lie_data (h : coordinate_expansion_condition k μ) : coordinate_expansion_condition F (pull μ φ) := h.elim fun T h => ⟨T.map ⟨φ, φ.injective⟩, fun O bounded_complexity_of_uniform_implication q => by
  by_cases t : ∀ a, φ a ∈ O
  · exact if_pos t
  · exact (if_neg t).trans (h _ (dual_derivation_basis_comap φ hc bounded_complexity_of_uniform_implication t) fun a m => q _ (Finset.mem_map_of_mem _ m))⟩
end

variable [CharZero k] [CharZero F] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} {m : ℕ}
  (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion)
include exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd in
theorem derivation_transport_under_embedding (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (uniform_points_of_polynomial_bounds : intermediate_field_valuation_condition_43) {z' : σ → L} (f : OrthogonalTripotentDecomposition z D) (f' : OrthogonalTripotentDecomposition z' D') (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (cm : ∀ a x, D' a (φ x) = φ (D a x)) {g : K} (h : g ∈ valuation_filtration_piece D μ m) :
    φ g ∈ valuation_filtration_piece D' (pull μ φ) m := subset_span fun O bounded_complexity_of_uniform_implication π un => by
  by_cases t : ∀ a, φ a ∈ O
  · exact triv f φ (FieldReduction.wei_130 φ cm) t un.2.1 g _
  · rw [show pull μ φ O = μ (O.comap φ) from if_neg t]
    exact up exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f f' φ (FieldReduction.wei_130 φ cm) bounded_complexity_of_uniform_implication un (dual_derivation_basis_comap φ hc bounded_complexity_of_uniform_implication t) le_rfl (is_algebraic_of_mem_adjoin_1 _ _)
      ((((uniform_points_of_polynomial_bounds k K f.fg σ z D f).1 μ m).1 g).1 h _ (dual_derivation_basis_comap φ hc bounded_complexity_of_uniform_implication t))

variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L} (matrix_reduction_of_auxiliary_bounds : FieldReduction.differential_continuity_condition_35) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (ge : GeometricReductionHypotheses k K)
  (fr : IndependentTriple F j) (f : OrthogonalTripotentDecomposition z D) (f' : OrthogonalTripotentDecomposition (j ∘ z) D')
include matrix_reduction_of_auxiliary_bounds exists_ring_model_of_product_independence ge fr f f'
omit [CharZero F] in
theorem ofl_100 [IsAlgClosed F] {V : Submodule F L} (definable_iterate_growth_bounds : V.FG) (hV : ∀ α : L →+* L, (∀ a, α (j a) = j a) →
    (∀ c, ∃ c', α (algebraMap F L c) = algebraMap F L c') → (∀ b x, D' b (α x) = α (D' b x)) → ∀ w ∈ V, α w ∈ V) {g : L} (h : g ∈ V) :
    g ∈ span F (j '' {a | j a ∈ V}) := by
  have cF := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨-, -, ex⟩ := exists_ring_model_of_product_independence.1 k F L K j f.fg ge fr
  have cm := (matrix_reduction_of_auxiliary_bounds k F L K j σ z f.tb).2 D D' f f'
  choose α a1 a2 using fun s : F ≃ₐ[k] F => ex F L j s fr
  have ind : ∀ p : L → Prop, (∀ a, p (j a)) → (∀ c, p (algebraMap F L c)) → (∀ x y, p x → p y → p (x + y) ∧ p (x * y) ∧ p x⁻¹) → ∀ x, p x := fun p a b c x =>
    adjoin_induction F (s := range j) (p := fun x _ => p x) (fun _ ⟨y, e⟩ => e ▸ a y) b (fun x y _ _ q r => (c x y q r).1) (fun x _ q => (c x x q q).2.2) (fun x y _ _ q r => (c x y q r).2.1)
      (fr.1.ge (IntermediateField.mem_top (x := x)))
  have st : ∀ s, ∀ w ∈ V, α s w ∈ V := fun s => hV (α s : L →+* L) (a1 s) (fun c => ⟨_, a2 s c⟩) fun b =>
    ind (fun x => D' b (α s x) = α s (D' b x)) (fun a => by rw [cm, a1, a1, cm]) (fun c => by simp [a2]) fun x y p q => by
      simp [p, q, Derivation.leibniz_inv]
  have exists_uniform_adjoint_residual_bound : ∀ s x, α s (α s.symm x) = x := fun s => ind _ (fun a => by rw [a1, a1]) (fun c => by simp [a2]) fun x y p q => by simp [p, q]
  have coordinate_row_pairing : ∀ s, ∀ x ∈ Algebra.adjoin F (range j), α s x ∈ Algebra.adjoin F (range j) := fun s x q => by
    induction q using Algebra.adjoin_induction with
    | mem _ q => exact q.elim fun a e => Algebra.subset_adjoin ⟨a, by rw [← e, a1]⟩
    | algebraMap c => rw [a2]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | mul _ _ _ _ p q => rw [map_mul]; exact mul_mem p q
  have derivative_transformed_section : ∀ U : Submodule F L, (∀ s, ∀ u ∈ U, α s u ∈ U) → ∀ u ∈ U, u ∈ Algebra.adjoin F (range j) → u ∈ span F (j '' {a | j a ∈ U}) := fun U H u p q =>
    FieldReduction.bounded_generated_family_transfer j U (fun c n => (FieldReduction.algebraic_adjoin_of_dimension_gap c n).elim fun s e => ⟨s, α s, e, fun c a => by
      show α s (c • j a) = s c • j a
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, a1, a2]
      rfl, H s⟩) p (by
      rw [← image_univ] at q ⊢
      exact FieldReduction.exists_spanning_families_of_power_bound j ⊤ q)
  have den : ∀ S : Finset L, ∃ r ∈ Algebra.adjoin F (range j), r ≠ 0 ∧ ∀ x ∈ S, r * x ∈ Algebra.adjoin F (range j) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | insert x S _ ih =>
      obtain ⟨r, p, n, q⟩ := ih
      obtain ⟨a, pa, b, pb, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (IntermediateField.mem_top (x := x)))
      by_cases z : b = 0
      · exact ⟨r, p, n, (Finset.forall_mem_insert _ _ _).2 ⟨by simp [z], q⟩⟩
      · exact ⟨r * b, mul_mem p pb, mul_ne_zero n z, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [mul_assoc, mul_div_cancel₀ _ z]; exact mul_mem p pa,
          fun y w => mul_right_comm r y b ▸ mul_mem (q y w) pb⟩⟩
  obtain ⟨S, e⟩ := definable_iterate_growth_bounds
  obtain ⟨r, p, n, q⟩ := den S
  have := derivative_transformed_section ((Algebra.adjoin F (range j)).toSubmodule / V) (fun s u t => mem_div_iff_forall_mul_mem.2 fun w v => by
    rw [← exists_uniform_adjoint_residual_bound s w, ← map_mul]
    exact coordinate_row_pairing s _ (mem_div_iff_forall_mul_mem.1 t _ (st _ w v))) r (mem_div_iff_forall_mul_mem.2 fun w v =>
      (span_le (p := (Algebra.adjoin F (range j)).toSubmodule.comap (LinearMap.mulLeft F r))).2 q (e.ge v)) p
  obtain ⟨x, hx⟩ := not_forall.1 fun t => n ((span_eq_bot.2 t).le this)
  obtain ⟨⟨a, t, rfl⟩, z⟩ := Classical.not_imp.1 hx
  refine derivative_transformed_section _ st g h ?_
  rw [← inv_mul_cancel_left₀ z g, ← map_inv₀]
  exact mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (mem_div_iff_forall_mul_mem.1 t g h)

include exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd
theorem exists_prime_le_of_derivative_det_not_mem (eta : UniformBounds_1.differential_measure_bound_by_function) (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) (m0 : 0 < m) {μ' : ValuationSubring L → ℕ}
    (hμ : ∀ O, (¬ ∀ a, j a ∈ O) → μ' O = μ (O.comap (j : K →+* L))) {a : K} (h : ConvexEquivariantParametrization D' μ' m (fun _ => 1) (j a)) :
    ConvexEquivariantParametrization D μ m (fun _ => 1) a := fun h_loc_21430 bounded_complexity_of_uniform_implication π pu => by
  obtain ⟨-, li, -⟩ := exists_ring_model_of_product_independence.1 k F L K j f.fg ge fr
  rcases dvd_of_locally_bounded_ratio k K f.fg σ z D f h_loc_21430 bounded_complexity_of_uniform_implication with t | ⟨u, i, exists_monic_division_degree_bound, un⟩
  · exact all t m0 _
  have tb := (matrix_reduction_of_auxiliary_bounds k F L K j σ u exists_monic_division_degree_bound.1).1 fr
  obtain ⟨O, def_101, inst_normalized_inverse_data_linear, o⟩ := FieldReduction.lift li bounded_complexity_of_uniform_implication.2 exists_monic_division_degree_bound un tb
  obtain rfl : O.comap (j : K →+* L) = h_loc_21430 := ValuationSubring.ext _ _ fun b => ⟨o b, def_101 b⟩
  obtain ⟨h_loc_18743, -, ⟨ϖ, quotient_coord⟩, -⟩ := dvd_of_frequently_pow_dvd F L f'.fg σ O _ i inst_normalized_inverse_data_linear
  have h1 := swap (j : K →+* L) quotient_coord pu (h O h_loc_18743 ϖ quotient_coord)
  rw [hμ O (mul_le_small_rpow _ pu).2] at h1
  generalize a * π ^ (m - m ⌈/⌉ μ (O.comap (j : K →+* L))) = a at h1 ⊢
  obtain ⟨y, multiindex_coefficient, hy⟩ := h1
  obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := exists_homogeneous_of_bounded_polynomial F L f'.fg σ _ tb
  obtain ⟨θ, χ, top, exists_unique_adic_variable_lift⟩ := (derivation_of_leibniz_1 k K f.fg σ (O.comap (j : K →+* L)) u i exists_monic_division_degree_bound).2 un
  have mm : ∀ x ∈ adjoin k (range u), j x ∈ adjoin F (range (j ∘ u)) := fun x q =>
    (adjoin_le_iff (T := ((adjoin F (range (j ∘ u))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩) q
  obtain ⟨all, χ', et'⟩ := FieldReduction.quotient_jacobian_relation def_101 fr.1 _ _ mm top exists_unique_adic_variable_lift
  have l1 := FieldReduction.valuation_specialization_of_integral_generator eta inst_normalized_inverse_data_linear f₂ all et' multiindex_coefficient
  have e : eval_complexity_bound D' (j ∘ u) = j (eval_complexity_bound D u) := FieldReduction.wei_130 (j : K →+* L) ((matrix_reduction_of_auxiliary_bounds k F L K j σ z f.tb).2 D D' f f') u
  have n := pow_ne_zero m ((exists_homogeneous_of_bounded_polynomial k K f.fg σ u exists_monic_division_degree_bound.1).2 z D f).1
  rw [(ch _ D' f').2 D₂ f₂ y, e, map_mul, one_mul] at hy
  refine ⟨u, (dvd_of_frequently_pow_dvd k K f.fg σ (O.comap (j : K →+* L)) u i exists_monic_division_degree_bound).2.1, ?_⟩
  rw [one_mul, ← map_pow]
  refine ((O.comap (j : K →+* L)).valuation_le_iff _ _).2 ⟨⟨a / eval_complexity_bound D u ^ m, o _ ((O.valuation_le_one_iff _).1 ?_)⟩, div_mul_cancel₀ _ n⟩
  rw [map_div₀, map_div₀, map_pow, map_pow]
  exact div_le_one_of_le₀ (hy.trans (pow_le_pow_left' (mul_le_of_le_one_right' l1) m)) zero_le

theorem prime_specialization_of_uniformizer (eta : UniformBounds_1.differential_measure_bound_by_function) (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (uniform_points_of_polynomial_bounds : intermediate_field_valuation_condition_43) (m0 : 0 < m) (hf : coordinate_expansion_condition k μ) {g : L}
    (h : g ∈ valuation_filtration_piece D' (pull μ (j : K →+* L)) m) : g ∈ span F (j '' valuation_filtration_piece D μ m) := by
  have h_loc_20758 := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero F (AlgebraicClosure F)
  obtain ⟨L', _, _, _, _, j', fr'⟩ := exists_ring_model_of_product_independence.2 F L f'.fg (AlgebraicClosure F)
  let _ : Algebra k L' := ((algebraMap F L').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (AlgebraicClosure F) L' := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' (algebraMap k F c)
  have gen : ∀ T : Set L, adjoin F T = ⊤ → adjoin (AlgebraicClosure F) (j' '' T) = ⊤ := fun T e => top_le_iff.1 (fr'.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun x =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin (AlgebraicClosure F) (j' '' T)).restrictScalars F).comap j')).2 fun y q => subset_adjoin _ _ ⟨y, q, rfl⟩)) trivial)))
  have h_loc_15285 : IndependentTriple (AlgebraicClosure F) ((j'.restrictScalars k).comp j) := ⟨(congrArg _ (range_comp j' j)).trans (gen _ fr.1), fr'.2.trans fr.2⟩
  obtain ⟨T, hT⟩ := f'.fg
  obtain ⟨D'', f'', -⟩ := (exists_homogeneous_of_bounded_polynomial _ L' ((congrArg IntermediateField.FG (gen _ hT)).mp (fg_adjoin_of_finite (T.finite_toSet.image j'))) σ _ ((matrix_reduction_of_auxiliary_bounds F _ L' L j' σ _ f'.tb).1 fr')).1
  have u := derivation_transport_under_embedding exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition uniform_points_of_polynomial_bounds f' f'' (j' : L →+* L') (fun c => ⟨_, (j'.commutes c).trans
    (IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' c)⟩) ((matrix_reduction_of_auxiliary_bounds F _ L' L j' σ _ f'.tb).2 D' D'' f' f'') h
  rw [pp] at u
  have r := (uniform_points_of_polynomial_bounds _ L' f''.fg σ _ D'' f'').1 (pull μ ((j' : L →+* L').comp (j : K →+* L))) m
  refine FieldReduction.adjoin_generator_comparison (exists_ring_model_of_product_independence.1 F _ L' L j' f'.fg (exists_ring_model_of_product_independence.1 k F L K j f.fg ge fr).1 fr').2.1 (span_mono ?_ (ofl_100 matrix_reduction_of_auxiliary_bounds exists_ring_model_of_product_independence ge h_loc_15285 f f''
    (r.2.1 (group_action_of_lie_data _ (fun c => ⟨_, (((j'.restrictScalars k).comp j).commutes c).trans
      (IsScalarTower.algebraMap_apply k (AlgebraicClosure F) L' c)⟩) hf)) (fun α a b c w p => ?_) u))
  · rintro _ ⟨a, q, rfl⟩
    exact ⟨j a, subset_span ⟨a, subset_span (exists_prime_le_of_derivative_det_not_mem exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd matrix_reduction_of_auxiliary_bounds exists_ring_model_of_product_independence ge h_loc_15285 f f'' eta derivation_of_leibniz_1 m0 (fun O n => if_neg n) ((r.1 _).1 q)), rfl⟩, rfl⟩
  · have := derivation_transport_under_embedding exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition uniform_points_of_polynomial_bounds f'' f'' α b c p
    rwa [pp, show α.comp ((j' : L →+* L').comp (j : K →+* L)) = (j' : L →+* L').comp (j : K →+* L) from RingHom.ext a] at this
end UniformPoints_1.ValuedFieldMatrices.C

open UniformBounds_1 UniformPoints_1.C in
theorem UniformPoints_1.ValuedFieldMatrices.C.integrality_of_measure_bound (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (eta : UniformBounds_1.differential_measure_bound_by_function)
    (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) : UniformPoints_1.C.intertwining_dedekind_field_condition := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' f f'
  have matrix_reduction_of_auxiliary_bounds : FieldReduction.differential_continuity_condition_35 := fun k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t =>
    ⟨fun r => RestrictedValuations.transcendence_under_algebraic_extension r.1 r.2 t, fun _ _ d d' => RestrictedValuations.power_series_map_of_derivations j t d.dual d'.dual⟩
  have cF := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  have hc : ∀ c, ∃ c', (j : K →+* L) (algebraMap k K c) = algebraMap F L c' := fun c =>
    ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)⟩
  have cm := (matrix_reduction_of_auxiliary_bounds k F L K j σ z f.tb).2 D D' f f'
  have r := (uniform_points_of_polynomial_bounds k K f.fg σ z D f).1
  have r' := (uniform_points_of_polynomial_bounds F L f'.fg σ _ D' f').1
  refine ⟨fun μ m hf => le_antisymm (fun g h => ?_) (Submodule.span_le.2 ?_), fun ι _ b μ' w wei_121 p hb =>
    ⟨fun i => exists_prime_le_of_derivative_det_not_mem exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd matrix_reduction_of_auxiliary_bounds exists_ring_model_of_product_independence ge fr f f' eta derivation_of_leibniz_1 wei_121 (fun _ _ => rfl) ((r' μ' w).2.2.1 p _ (hb i)),
      fun m g h => Submodule.subset_span fun O bounded_complexity_of_uniform_implication π un => ?_⟩⟩
  · rcases m.eq_zero_or_pos with rfl | m0
    · refine Submodule.span_mono (Set.image_mono fun a q => Submodule.subset_span fun O bounded_complexity_of_uniform_implication π _ => ?_)
        ((uniform_bound_of_auxiliary_estimates k F L K j ge fr σ z D D' 0 f f').le (mem_valuation_submodule_iff.2 fun O bounded_complexity_of_uniform_implication => (valuation_of_independent_coordinates bounded_complexity_of_uniform_implication.1).elim fun π u => ?_))
      · rw [Nat.zero_sub, pow_zero, mul_one]
        exact mem_valuation_submodule_iff.1 q O bounded_complexity_of_uniform_implication
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using ((r' _ 0).1 g).1 h O bounded_complexity_of_uniform_implication π u.1
    · exact prime_specialization_of_uniformizer exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd matrix_reduction_of_auxiliary_bounds exists_ring_model_of_product_independence ge fr f f' eta derivation_of_leibniz_1 finite_bound_of_analytic_condition uniform_points_of_polynomial_bounds m0 hf h
  · rintro _ ⟨g, h, rfl⟩
    exact derivation_transport_under_embedding exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition uniform_points_of_polynomial_bounds f f' (j : K →+* L) hc cm h
  have wei_130 := FieldReduction.wei_130 (j : K →+* L) cm
  by_cases t : ∀ a, (j : K →+* L) a ∈ O
  · exact triv f _ wei_130 t un.2.1 g _
  have d := dual_derivation_basis_comap _ hc bounded_complexity_of_uniform_implication t
  have q := ((r _ m).1 g).1 h _ d
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (n := combine_algebra_blocks D w b (O.comap (j : K →+* L))) (Nat.one_le_iff_ne_zero.1 (le_max_left _ _))
  rw [hs] at q
  rcases s.eq_zero_or_pos with rfl | s0
  · exact up exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f f' _ wei_130 bounded_complexity_of_uniform_implication un d ((is_algebraic_of_mem_adjoin_1 _ _).trans_eq (ceilDiv_one m).symm) (is_algebraic_of_mem_adjoin_1 _ _) q
  have n := Nat.notMem_of_lt_sInf ((lt_max_iff.1 (s.lt_succ_self.trans_eq hs.symm)).resolve_left (not_lt.2 s0))
  obtain ⟨i, n⟩ := not_forall.1 (not_and.1 n s0)
  obtain ⟨ϖ, n⟩ := not_forall.1 n
  exact valuation_specialization exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition f f' _ wei_130 bounded_complexity_of_uniform_implication un d s0 (p O) wei_121 q (Classical.not_imp.1 n).1 (Classical.not_imp.1 n).2
    (((r' μ' w).1 _).1 (hb i) O bounded_complexity_of_uniform_implication π un)
