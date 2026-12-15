import P.AffineRelationSystem_M41489
import P.FgAdjoinAndIsTranscendenceBasis_M65629
import P.DifferentialGeneratingSystem_M40840
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.P.ValuedSubfields_1
end ValuedPolynomialAlgebra.P.ValuedSubfields_1
namespace AlgebraicCoordinates.P.ValuedSubfields_1
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.P.ValuedSubfields_1
variable [lie_coordinate_transform]
open MvPolynomial ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 Set
open Matrix hiding map map_injective
open Fintype (card)
open ArithmeticPolynomials_5.B.PolynomialElimination_1 (exists_polynomial_lift_with_support)
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images ArithmeticPolynomials_5.T
variable {Ω L σ τ ι ι' : Type} [Field Ω] [Field L] {g g' n m : ℕ}

theorem polynomial_expression_bound_map_of_monomials [Algebra Ω L] [Fintype ι] {M κ d : ℕ} {I : Ideal (OrthogonalTripotentDecomposition M Ω)} (hm : Hom I) (t : Algebra.trdeg Ω (OrthogonalTripotentDecomposition M Ω ⧸ I) = (κ + 1 : ℕ))
    (K : IntermediateField Ω L) (p : (I.map (map (algebraMap Ω K))).IsPrime) {z : Fin (M + 1) → L} (h : I ≤ eval_eq_zero_of_mapped_theta_vanishing Ω z) {o} (e : z o = 1)
    {f : Fin κ → _} (a : AlgebraicIndependent K (z ∘ f)) {P : ι → OrthogonalTripotentDecomposition M Ω} (m : ∀ l, (P l).IsHomogeneous d)
    (i : LinearIndependent Ω fun l => Ideal.Quotient.mk I (P l)) : LinearIndependent K fun l => aeval z (P l) := by
  refine Fintype.linearIndependent_iff.2 fun c u l => (Module.forall_dual_apply_eq_zero_iff Ω _).1 fun φ =>
    Fintype.linearIndependent_iff.1 i (fun l => φ (c l)) ?_ l
  have := (finite_place_chordal_distance_properties.mem_map_iff_linear_tests I _).1 (pow_mul_mem_of_span_mul_le ((finite_place_chordal_distance_properties.trdeg_quotient_base_change I p).symm.trans t) (Ideal.map_le_iff_le_comap (K := RingHom.ker (aeval (R := K) _)).2
    fun Q q => ?_) e a (F := ∑ l, C (c l) * map (algebraMap Ω K) (P l)) (.sum _ _ _ fun l _ => ((m l).map _).C_mul _)
    (by simpa [aeval_map_algebraMap, Algebra.smul_def] using u)) φ
  · rw [show finite_place_chordal_distance_properties.eval_two_relation_of_algebraic_coefficients φ _ = _ from map_sum (AddMonoidHom.mk' _ (finite_place_chordal_distance_properties.local_special_dimension_add φ)) _ _] at this
    refine Eq.trans ?_ ((map_sum _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 this))
    exact Finset.sum_congr rfl fun l _ => congrArg (Ideal.Quotient.mk I) (by
      rw [AddMonoidHom.mk'_apply, finite_place_chordal_distance_properties.coeff_map_mul_mem, finite_place_chordal_distance_properties.map_coefficients_const]; exact smul_eq_C_mul _ _)
  refine (aeval_map_algebraMap K _ Q).trans ?_
  rw [← sum_homogeneousComponent Q, map_sum]
  exact Finset.sum_eq_zero fun j _ => (exi_115 (homogeneousComponent_isHomogeneous j Q) _ _).trans (mul_eq_zero_of_left
    ((comp_aeval_apply z (IsScalarTower.toAlgHom Ω L _) _).symm.trans ((congrArg _ (h (hm Q q j))).trans (map_zero _))) _)
theorem homogeneous_eval_ne_zero_and_place [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (O : ValuationSubring L) (s : ι' → L) : sup_coordinate_valuation O (s ∘ e) = sup_coordinate_valuation O s := by
  rw [sup_coordinate_valuation, sup_coordinate_valuation, ← Finset.univ_map_equiv_to_embedding e, Finset.sup_map]; rfl
theorem eval_eq_coefficient_expansion [Algebra Ω L] {M e : ℕ} {P : OrthogonalTripotentDecomposition M Ω} (h : P.IsHomogeneous e) : ∃ α : (Fin (M + 1) → Fin (e + 1)) → _, ∀ x : Fin (M + 1) → L,
    aeval x P = finite_of_separating_valuations (fun μ => algebraMap Ω L (P.coeff (α μ))) x := (exists_homogeneous_of_bounded_polynomial h).imp fun α u x => by
  rw [← base_change_evaluation]; exact congrArg (aeval x) u.symm
theorem bounded_comparison_of_total_degree [Algebra Ω L] {M e : ℕ} {v : σ ⊕ τ → L} {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ Ω} (h : ∀ μ, (c μ).totalDegree ≤ g)
    (s : Fin (M + 1) → τ) : BoundedMatrixComparison Ω v (g + e) (finite_of_separating_valuations (fun μ => aeval (v ∘ .inl) (c μ)) fun l => v (.inr (s l))) := by
  unfold finite_of_separating_valuations
  refine pos_def_sum_congruences (s := Finset.univ) fun μ => BoundedMatrixComparison.mul (a := aeval (v ∘ .inl) (c μ))
    ⟨rename Sum.inl (c μ), (totalDegree_rename_le Sum.inl (c μ)).trans (h μ), aeval_rename Sum.inl v (c μ)⟩ ?_
  split_ifs with e
  exacts [(matrix_function_bound_prod_nonzero (s := Finset.univ) fun l => bounded_matrix_comparison_pow (v := v) (.inr (s l)) (μ l)).up e.le, deriv_eval_along_curve]
variable [CharZero L] {y : τ → L} {v : σ → L} {a : L}
theorem analytic_data_of_algebraic_size (h : Alg_102 g y a) : AnalyticDomainData ℚ g y a := let ⟨H, b, c, d⟩ := h
  ⟨map (algebraMap ℤ ℚ) H, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℚ).injective_int)).2 b,
    (Finset.sup_mono (support_map_subset _ _)).trans c.1, (aeval_map_algebraMap ℚ _ H).trans d⟩
theorem hypersurface_bound_of_jacobian (i : AlgebraicIndependent ℚ y) (h : Alg_102 g y a) : IsAlgebraic (Algebra.adjoin ℚ (range y)) a := by_contra fun t =>
  let ⟨H, b, _, d⟩ := analytic_data_of_algebraic_size h; b ((AlgebraicIndependent.option_iff.2 ⟨i, t⟩).eq_zero_of_aeval_eq_zero H d)
variable [Fintype τ] [Fintype σ] [Fintype ι]
theorem coordinate_bound_of_growth (h : B.Inv_100 g y v) (l : g ≤ g') : valuation_tuple_relation ℚ g' y v :=
  ⟨h.1, h.2.1.trans l, fun j => (analytic_data_of_algebraic_size (h.2.2 j)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩
theorem pro_100 (h : B.Inv_100 g y v) (l : g ≤ g') (e : ι ≃ τ) : B.Inv_100 g' (y ∘ e) v := ⟨h.1.comp e e.injective, by rw [Fintype.card_congr e]; exact h.2.1.trans l,
  fun j => (exists_polynomial_lift_with_support (Option.map e.symm) (Option.map_injective e.symm.injective) (Option.rec rfl (by simp)) (h.2.2 j)).imp fun _ u =>
    ⟨u.1, C.PolynomialCoefficients_5.bounded_mono_3 l u.2.1, u.2.2⟩⟩
theorem exists_scalar_same_valuation (al : alg_of_size_of_invariant_siegel_quot) (h : valuation_tuple_relation ℚ g y v) (l : 1 ≤ g) (p : BoundedMatrixComparison ℚ v g a) : AnalyticDomainData ℚ (T 8 g) y a := by
  obtain ⟨q, d, rfl⟩ := p
  refine (al ℚ L τ σ g y v h).1 (Polynomial.X - Polynomial.C q) _ ((Polynomial.natDegree_X_sub_C q).trans_le l) (fun j => ?_)
    ((Polynomial.monic_X_sub_C q).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_self _)
  rcases j with _ | _ | j <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, d]
theorem val (al : alg_of_size_of_invariant_siegel_quot) (h : B.Inv_100 (T n m) y v) {s : ι → L} (c : card ι ≤ T n m) (p : ∀ i, BoundedMatrixComparison ℚ v (T n m) (s i)) : valuation_tuple_relation ℚ (T (n + 9) m) y s :=
  have l : T 8 (T n m) ≤ T (n + 9) m := box_integer_coordinates (growth_comp_le (k := n) (x := m) le_rfl)
  ⟨h.1, box_integer_coordinates (period_uniformization_trans (le_self_add.trans h.2.1) c), fun i => (exists_scalar_same_valuation al (coordinate_bound_of_growth h le_rfl) adjoint_relation_of_comparison (p i)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩

theorem _root_.AlgebraicCoordinates.P.gen (al : alg_of_size_of_invariant_siegel_quot) (weierstrass_invariants_and_torsion_mem : independent_multiples_small_span_bound) (ke : field_integral_degree_bound_condition) : product_locus_dimension_bound_1 := by
  classical
  rintro M κ δ k j G U D R hk integral_matrix_hypotheses_transfer m hm ⟨A, w, le, weight_add_degree_le, co, sl, exists_extension_matrix_data⟩
  obtain ⟨L, _, _, _, _, x, ⟨x1, deformed_anticommutator⟩, x0, tb, xa, sp⟩ := R.homogeneous_system_of_integral_extension m
  have wei_130 := (le_iterate 50 j).trans hm
  have m0 : 65536 ≤ m := (contains_special_linear_growth 50 j).trans hm
  have st' := R.le
  have qs : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have h_le_1326 : κ ≤ M := by simpa using Fintype.card_le_of_embedding R.e
  have bounded_relation_complexity_of_section_coordinate : ∀ a, A.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let ω := IsScalarTower.toAlgHom ℚ R.Ω L
  let v := Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry
  have ev : ∀ p : MvPolynomial (Fin R.s) ℚ, aeval (v ∘ .inl) p = algebraMap R.Ω L (aeval R.β p) := fun p => (comp_aeval_apply _ ω p).symm
  have specialize_coefficients : v ∘ reindex_sigma_of_admissible R m = Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) fun p => x p.1 (R.e p.2.succ) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have ty : IsTranscendenceBasis ℚ (v ∘ reindex_sigma_of_admissible R m) := by
    have := (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 ((R.pro_100.1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a =>
      IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 ((R.top.ge.trans (IntermediateField.adjoin_le_iff
        (T := (algebraicClosure (IntermediateField.adjoin ℚ (range (R.β ∘ R.S))) R.Ω).restrictScalars ℚ).2 (range_subset_iff.2 fun l =>
          mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (hypersurface_bound_of_jacobian R.pro_100.1 (R.pro_100.2.2 l))))))
            IntermediateField.mem_top))⟩).sumElim_comp tb)
    convert this using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have matrix_factor_eq_of_mul_eq : ∀ i : Fin m, Function.Injective (Sum.map id (Prod.mk i) : Fin R.q ⊕ Fin κ → _) := fun i =>
    Function.injective_id.sumMap (Prod.mk_right_injective i)
  have F : B.Inv_100 (T 3 m) (v ∘ reindex_sigma_of_admissible R m) v := ⟨ty.1, period_uniformization_trans (sum_sub_add_eq_card_mul exists_least_finite_coeff_set (card_prod_le_succ exists_least_finite_coeff_set exists_least_finite_coeff_set)) (sum_sub_add_eq_card_mul exists_least_finite_coeff_set (card_prod_le_succ exists_least_finite_coeff_set exists_least_finite_coeff_set)), fun l => Exists.imp
    (fun _ u => ⟨u.1, C.PolynomialCoefficients_5.bounded_mono_3 (exists_alg_hom_of_relations 3 wei_130) u.2.1, u.2.2⟩) (show Alg_102 j _ (v l) from l.rec (fun l => exists_polynomial_lift_with_support (Option.map .inl)
      (Option.map_injective Sum.inl_injective) (s := ω ∘ fun o : Option _ => o.elim (R.β l) (R.β ∘ R.S)) (Option.rec rfl fun _ => rfl)
        ((R.pro_100.2.2 l).imp fun H u => ⟨u.1, u.2.1, (comp_aeval_apply _ (ω.restrictScalars ℤ) H).symm.trans
          ((congrArg _ u.2.2).trans (map_zero _))⟩)) fun p => exists_polynomial_lift_with_support _ (Option.map_injective (matrix_factor_eq_of_mul_eq p.1))
            (Option.rec rfl (Sum.rec (fun _ => rfl) fun _ => rfl)) (xa p.1 p.2))⟩
  obtain ⟨n, ⟨S⟩⟩ : ∃ n, Nonempty (Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ) := ⟨_, ⟨(Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos
    (Fintype.card_pos_iff.2 ⟨.inr (⟨0, by omega⟩, ⟨0, D.pos⟩)⟩)).symm).symm⟩⟩
  have residue_parameter_endomorphism := (isTranscendenceBasis_equiv S).2 ty
  choose Isr_100 hD using fun a => finite_place_chordal_distance_properties.weighted_submodule_valuation_condition residue_parameter_endomorphism fun b => if a = b then 1 else 0
  have cr : SeparatingLiftFamily ℚ Isr_100 (v ∘ reindex_sigma_of_admissible R m ∘ S) := ⟨residue_parameter_endomorphism, hD⟩
  let P := fun a l i => aeval (x i) (A.P a l)
  have hermitian_pairing_eq_twice_norm_sq : ∀ i l, IsAlgebraic (Algebra.adjoin R.Ω (range fun p : Fin κ => x i (R.e p.succ))) (x i l) := fun i l => by
    refine algebraic_over_adjoin_2 (k := ℚ) (β := R.β ∘ R.S) (hypersurface_bound_of_jacobian ?_ (xa i l))
    convert ty.1.comp _ (matrix_factor_eq_of_mul_eq i) using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have fr : ∀ a, DifferentialGeneratingSystem R.Ω fun i l => P a l i := fun a i => (exists_bounded_conjugate_fields tb.1 i).imp fun K h => ⟨fun i' u l => polynomial_intertwine_of_linear (fun l => h.1 i' u _ (hermitian_pairing_eq_twice_norm_sq i' l)) _,
    polynomial_expression_bound_map_of_monomials R.hom R.dim K (R.exists_iterate_stable_prime_subset K) (x1 i).1 (x0 i) (f := fun p => R.e p.succ) h.2 (A.hom a) (A.ind a)⟩
  choose α hα using fun a l => eval_eq_coefficient_expansion (L := L) (A.hom a l)
  choose c c1 c2 using fun a l μ => co a l (α a l μ)
  have hP : ∀ a l i, P a l i = finite_of_separating_valuations (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l)) := fun a l i =>
    (hα a l _).trans (congrArg (finite_of_separating_valuations · _) (funext fun μ => (congrArg _ (c2 a l μ)).trans (ev _).symm))
  have coordinate_components_invariant_1 : ∀ a l i, BoundedMatrixComparison ℚ v (T 1 m) (P a l i) := fun a l i => (hP a l i).symm.subst (motive := BoundedMatrixComparison ℚ v _)
    ((bounded_comparison_of_total_degree (c1 a l) (Prod.mk i)).up (period_uniformization_trans (j := 0) adjoint_relation_of_comparison (adjoint_relation_of_comparison (by have := a.2; omega))))
  have exists_bounded_integer_kernel_generators : ∀ {ι ι' V : Type} [Fintype ι] [AddCommGroup V] [Module R.Ω V] (s : ι' → ι → L) (φ : (ι → R.Ω) →ₗ[R.Ω] V), card ι ≤ T 3 m →
      (∀ a l, BoundedMatrixComparison ℚ v (T (4 * m + 55) m) (s a l)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • s a l = 0) → ∃ p : ι → MvPolynomial (Fin R.s) ℚ,
        (∀ l, (p l).totalDegree ≤ T (9 * m + 120) m) ∧ φ (fun l => aeval R.β (p l)) ≠ 0 ∧ ∀ a, ∑ l, aeval R.β (p l) • s a l = 0 := by
    intro ι ι' V _ _ _ s φ h p e
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := ke ℚ R.Ω L _ _ _ ι ι' V (T (4 * m + 55 + 9) m) R.β R.S (fun p : Fin m × Fin κ => x p.1 (R.e p.2.succ)) s φ R.top
      (coordinate_bound_of_growth R.pro_100 (exists_alg_hom_of_relations _ wei_130)) (fun a => by rw [← specialize_coefficients]; exact val al (pro_100 F (transform_mono (by omega) le_rfl) (.refl _)) (box_integer_coordinates h) (p a)) e
    choose q bracket_quadratic_form_le definable_formula_exists_arrays using triple_sub_one_mul_eq_zero
    obtain rfl := funext definable_formula_exists_arrays
    exact ⟨q, fun l => box_integer_coordinates ((bracket_quadratic_form_le l).trans (growth_comp_le le_rfl)), u1, mem_subfield_of_algebraic_sequence⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  choose s₁ s₂ hs using sl
  have hd : ∀ u : Fin (M + 1) × Fin (A.r 0), ∃ d : Option (Fin (A.r 1)) → MvPolynomial (Fin R.s) ℚ, (∀ l, (d l).totalDegree ≤ T (9 * m + 120) m) ∧
      aeval R.β (d none) ≠ 0 ∧ aeval R.β (d none) • (x i₀ u.1 ^ 1 * P 0 u.2 i₀) = ∑ l, aeval R.β (d (some l)) • P 1 l i₀ := fun u => by
    obtain ⟨t, e⟩ := exists_linear_combination_of_mem_span (x1 i₀).1 (A.mul.ge (Submodule.subset_span ⟨u, rfl⟩))
    exact (exists_bounded_integer_kernel_generators (fun (_ : Unit) (o : Option _) => o.elim (x i₀ u.1 ^ 1 * P 0 u.2 i₀) fun l => 0 - P 1 l i₀) (LinearMap.proj none)
      (normalized_inverse_option (exists_least_finite_coeff_set ((bounded_relation_complexity_of_section_coordinate 1).trans le_self_add))) (fun _ => Option.rec (((bounded_matrix_comparison_pow (v := v) (.inr (i₀, u.1)) 1).mul (coordinate_components_invariant_1 0 u.2 i₀)).up
        (box_integer_coordinates (period_uniformization_trans (j := 1) adjoint_relation_of_comparison le_rfl))) fun l => (deriv_eval_along_curve.fg_adjoin_and_is_transcendence_basis (coordinate_components_invariant_1 1 l i₀)).up (transform_mono (by omega) le_rfl))
      ⟨fun o => o.elim 1 t, one_ne_zero, fun _ => (opt _ _).2 ((one_smul _ _).trans e)⟩).imp fun _ h => ⟨h.1, h.2.1, (opt _ _).1 (h.2.2 ())⟩
  choose d d1 d2 d3 using hd
  let t := fun a (J : Fin m → Fin (A.r a)) => ∏ i, P a (J i) i
  have pt : ∀ a J, BoundedMatrixComparison ℚ v (T 2 m) (t a J) := fun a J => (matrix_function_bound_prod_nonzero fun i => coordinate_components_invariant_1 a _ i).up (by simpa using tensor_sum_mem_of_mul_left (j := 1) (a := m) adjoint_relation_of_comparison le_rfl)
  have summand_witt_lift : ∀ i l, x i l ∈ IntermediateField.adjoin R.Ω (range x.uncurry) := fun i l => IntermediateField.subset_adjoin _ _ ⟨(i, l), rfl⟩
  have hη : ∀ a, ∃ C₀ : Matrix _ _ R.Ω, C₀.det ≠ 0 ∧ ∃ η ∈ IntermediateField.adjoin R.Ω (range x.uncurry), η ≠ 0 ∧ ∀ J,
      EquivariantDomainMap Isr_100 (η * ∑ K, C₀ J K • t a K) (δ ^ m) (sup_coordinate_valuation · (optional_place_transition R (w a) m v)) := fun a => (exists_extension_matrix_data a m m).imp fun C₀ h => ⟨h.1, by
    simp only [Algebra.smul_def]
    exact h.2 L n Isr_100 _ x cr ⟨x1, deformed_anticommutator⟩ fun i => (S i).rec (motive := fun s => v (reindex_sigma_of_admissible R m s) ∈ IntermediateField.adjoin R.Ω (range x.uncurry))
      (fun _ => IntermediateField.algebraMap_mem _ _) fun p => summand_witt_lift _ _⟩
  choose C₀ C1 η h_le_2666 h_le_4011 h_le_4886 using hη
  have cs : card (Option (Fin R.s) × (Fin m → Fin (M + 1))) ≤ T 3 m := card_prod_le_succ (normalized_inverse_option exists_least_finite_coeff_set) (card_fun_le_shifted_bound exists_least_finite_coeff_set exists_least_finite_coeff_set)
  have transport_cartan_weight : ∀ a, w a ≤ T 3 m := fun a => (weight_add_degree_le a).trans (tensor_sum_mem_of_mul_left adjoint_relation_of_comparison (period_uniformization_trans (period_uniformization_trans adjoint_relation_of_comparison adjoint_relation_of_comparison) adjoint_relation_of_comparison))
  have fs : ∀ a, valuation_tuple_relation ℚ (T (4 * m + 7 + 9) m) ((v ∘ reindex_sigma_of_admissible R m) ∘ S) (optional_place_transition R (w a) m v ∘ (Fintype.equivFin _).symm) := fun a =>
    val al (pro_100 F (transform_mono (by omega) le_rfl) S) ((Fintype.card_fin _).trans_le (box_integer_coordinates cs)) fun i =>
      ⟨map (algebraMap ℤ ℚ) (optional_place_transition R (w a) m X ((Fintype.equivFin _).symm i)), (Finset.sup_mono (support_map_subset _ _)).trans
        (separating_projections_transition R (n := m) (by omega) (by omega) le_rfl le_rfl (transport_cartan_weight a) _).1, (aeval_map_algebraMap ℚ _ _).trans (aeval_relation_at_coordinates R _ _ _ _)⟩
  have hπ : ∃ π : Option (Σ a, Fin m → Fin (A.r a)) → MvPolynomial _ ℚ, (∀ o, (π o).totalDegree ≤ T (4 * m + 54) m) ∧
      aeval v (π none) ≠ 0 ∧ ∀ a J, aeval v (π (some ⟨a, J⟩)) = aeval v (π none) * (η a * ∑ K, C₀ a J K • t a K) :=
    (exists_rescaled_parameter_bounds (γ := fun a J => η a * ∑ K, C₀ a J K • t a K) fun a => (weierstrass_invariants_and_torsion_mem ℚ L n Isr_100 _ cr _ _ _ v _ (coordinate_bound_of_growth (pro_100 F le_rfl S) (transform_mono (by omega) le_rfl)) (fs a) (range_comp_subset_range _ _)).imp
      fun q h => ⟨h.1, h.2.1, fun J => h.2.2 _ (mem_adjoin_sum_of_generators R.top (mul_mem (h_le_2666 a) (sum_mem fun K _ => IntermediateField.smul_mem _ (prod_mem fun i _ =>
        polynomial_intertwine_of_linear (summand_witt_lift i) _)))) _ (pow_pos (two_pos.trans_le D.two) m)
          (by simpa only [homogeneous_eval_ne_zero_and_place] using h_le_4886 a J)⟩).imp fun _ h => ⟨fun o => box_integer_coordinates ((h.1 o).trans (period_uniformization_trans (growth_comp_le le_rfl) (growth_comp_le le_rfl))), h.2⟩
  obtain ⟨π, h_loc_14093, h_loc_21154, h_loc_9111⟩ := hπ
  have hC : ∀ a, ∃ B : _ → _ → MvPolynomial (Fin R.s) ℚ, (∀ J J', (B J J').totalDegree ≤ T (9 * m + 120) m) ∧
      (of fun J J' => aeval R.β (B J J')).det ≠ 0 ∧ ∀ J J', aeval v (π (some ⟨a, J⟩)) * ∑ K, aeval R.β (B J' K) • t a K =
        aeval v (π (some ⟨a, J'⟩)) * ∑ K, aeval R.β (B J K) • t a K := fun a =>
    have eq_zero_of_forall_lie_eq_zero : card (Fin m → Fin (A.r a)) ≤ T 2 m := card_fun_le_shifted_bound exists_least_finite_coeff_set (exists_least_finite_coeff_set ((bounded_relation_complexity_of_section_coordinate a).trans le_self_add))
    homogeneous_dehomogenization_bound (Q := fun p : MvPolynomial (Fin R.s) ℚ => p.totalDegree ≤ T (9 * m + 120) m) (π := fun J => aeval v (π (some ⟨a, J⟩))) (t := t a)
      (aeval R.β) (fr a).exists_ring_model_of_product_independence (C1 a) (mul_ne_zero h_loc_21154 (h_le_4011 a)) (fun J => (h_loc_9111 a J).trans (mul_assoc _ _ _).symm) (exists_bounded_integer_kernel_generators _ .id (card_prod_le_succ eq_zero_of_forall_lie_eq_zero eq_zero_of_forall_lie_eq_zero)
      fun J l => (bounded_matrix_comparison_add (fun K => ⟨_, h_loc_14093 (some ⟨a, K⟩), rfl⟩) (pt a) J l).up (period_uniformization_trans le_rfl (transform_mono (by omega) le_rfl)))
  choose B evr_100 blm_100 def_100 using hC
  exact ⟨{
    L := L, v := v, n := n, Isr_100 := Isr_100, S := S, scalar_tower_polynomial_comparison := cr, pro_100 := pro_100 F (transform_mono (by omega) le_rfl) S, spec := sp, E := A.e, r := A.r, w := w, le := le
    pos := A.ne, weight_add_degree_le := weight_add_degree_le, c := c, P := P, hP := hP, i₀ := i₀, complexity_select_option := fun l => (s₁ l, s₂ l), d := d, em := fun a => Fin.castLE (bounded_relation_complexity_of_section_coordinate a)
    aeval_factorization := fun l => (congrArg (aeval (x i₀)) (hs l)).trans ((map_mul _ _ _).trans (congrArg (· * _) (aeval_X _ _)))
    hd := fun u => ⟨(ev _).trans_ne ((_root_.map_ne_zero _).2 (d2 u)), by
      have := d3 u
      rw [pow_one] at this
      simp only [ev, ← Algebra.smul_def]
      exact this⟩
    ind := fun a => ((fr a).fg_adjoin_and_is_transcendence_basis (Fin.castLE_injective (bounded_relation_complexity_of_section_coordinate a))).det
    C := B, p := π
    det := fun a => by
      simp only [ev]
      exact ((algebraMap R.Ω L).map_det _).symm.trans_ne ((_root_.map_ne_zero _).2 (blm_100 a))
    ne := Option.rec h_loc_21154 fun s => (h_loc_9111 _ _).trans_ne (mul_ne_zero h_loc_21154 (mul_ne_zero (h_le_4011 _) fun z => C1 _
      (det_eq_zero_of_row_eq_zero s.2 (Fintype.linearIndependent_iff.1 (fr s.1).exists_ring_model_of_product_independence _ z))))
    prop := fun a J J' => by simpa only [ev, Algebra.smul_def] using def_100 a J J'
    deg := ⟨fun a l μ => (c1 a l μ).trans (exists_alg_hom_of_relations _ hm), d1, evr_100, fun o => box_integer_coordinates (h_loc_14093 o)⟩
    reg := fun a J => by rw [h_loc_9111, mul_div_cancel_left₀ _ h_loc_21154]; exact h_le_4886 a J }⟩

end
end AlgebraicCoordinates.P.ValuedSubfields_1
