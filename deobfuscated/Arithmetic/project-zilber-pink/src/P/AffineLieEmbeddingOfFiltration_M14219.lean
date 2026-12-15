import P.FirstFactorRelationOfProduct_M84396
import P.RankOptionCoordinates_M55269
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.coordinate_algebra_analytic_independence
open MvPolynomial Filter is_admissible_matrix
open Matrix hiding vec
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift ex)
open SiegelGeometry.F (Alg_100)

section
variable {κ κ' ι ι' : Type} {K : Subfield ℂ} {x : κ → ℂ} {x' : κ' → ℂ} {y : ι → ℂ}
theorem ratio_field_le_product (n' : x' ≠ 0) : exists_bounded_conjugate_fields K x ≤ exists_bounded_conjugate_fields K (first_factor_relation_of_product x x') := by
  obtain ⟨o, h⟩ := Function.ne_iff.1 n'
  refine sup_le le_sup_left (Subfield.closure_le.2 ?_)
  rintro _ ⟨c₀, c, rfl⟩
  have := map_rat_mem_of_inv_nat_mem K (first_factor_relation_of_product x x') (c₀, o) (c, o)
  rwa [product_coordinate_div, div_self h, mul_one] at this
theorem ratio_mem_product_field (n : x ≠ 0) (n' : x' ≠ 0) (h : ∀ c₀ c, y c / y c₀ ∈ exists_bounded_conjugate_fields K x) (c₀ c) :
    first_factor_relation_of_product y x' c / first_factor_relation_of_product y x' c₀ ∈ exists_bounded_conjugate_fields K (first_factor_relation_of_product x x') := by
  obtain ⟨o, ho⟩ := Function.ne_iff.1 n
  have := map_rat_mem_of_inv_nat_mem K (first_factor_relation_of_product x x') (o, c₀.2) (o, c.2)
  rw [product_coordinate_div, div_self ho, one_mul] at this
  rw [product_coordinate_div]
  exact mul_mem (ratio_field_le_product n' (h _ _)) this
theorem algebraic_coordinate_comparison (R : weierstrass_rational_function_3) [Fintype κ] [Fintype ι] [IsAlgClosed K] {n : ℕ} {t : Fin n → ℂ} (shifted_commutator_sandwich_eq_zero : AlgebraicIndependent ℚ t)
    (scaled_product_le_scaled_sq : ∀ j, t j ∈ K) (connected_invariant_open_comparison : ∀ s ∈ K, IsAlgebraic (Subfield.closure (Set.range t)) s) (x0 : x ≠ 0) (frame_residual : y ≠ 0)
    (h1 : ∀ j, t j ∈ exists_bounded_conjugate_fields Alg_100 x) (h2 : ∀ E c₀ c, y c / y c₀ ∈ exists_bounded_conjugate_fields E x)
    (h3 : ∀ E, (∀ j, t j ∈ E) → ∀ c₀ c, x c / x c₀ ∈ exists_bounded_conjugate_fields E y) : exi_111 Alg_100 x = exi_111 K y + n := by
  have t0 : (fun o : Option (Fin n) => o.elim 1 t) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have multiindex_coefficient : ∀ E : Subfield ℂ, (∀ j, t j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 t / o'.elim 1 t : ℂ) ∈ E :=
    fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
  generalize hK₀ : exists_bounded_conjugate_fields Alg_100 (fun o : Option (Fin n) => o.elim 1 t) = K₀
  have h_ne_zero_319 : ∀ j, t j ∈ K₀ := fun j => by
    have := map_rat_mem_of_inv_nat_mem Alg_100 (fun o : Option (Fin n) => o.elim 1 t) none (some j)
    rw [hK₀] at this; simpa using this
  have mem_102 : K₀ ≤ K := by
    rw [← hK₀]
    exact sup_le (algebraic_closure_le_factor_field K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact multiindex_coefficient K scaled_product_le_scaled_sq _ _))
  have r1 := (R _ _ Alg_100 _ _ t0 x0).2.1
  have r2 := (R _ _ Alg_100 _ _ x0 t0).2.2.1.1 fun o o' => is_algebraic_of_mem_intermediate_field (multiindex_coefficient _ h1 _ _)
  have add_le_mul_add_div := rank_le_of_algebraic_relation R x0 frame_residual fun i i' => is_algebraic_of_mem_intermediate_field (h2 K₀ i i')
  have mul_pow_add_sq_le := rank_le_of_algebraic_relation R frame_residual x0 fun i i' => is_algebraic_of_mem_intermediate_field (h3 K₀ h_ne_zero_319 i i')
  have polynomial_comparison := ((R _ _ K₀ _ _ frame_residual frame_residual).2.2.2 K mem_102).2 fun s hs =>
    is_algebraic_of_subalgebra_inclusion (Subfield.closure_le.2 (Set.range_subset_iff.2 h_ne_zero_319)) (connected_invariant_open_comparison s hs)
  rw [rank_option_coordinates R shifted_commutator_sandwich_eq_zero, hK₀] at r1
  omega
theorem filter_limit_normalized_coordinates {α : ι → ι' →₀ ℕ} {N k : ℕ} (hN : ∀ i, (α i).degree = N) (π : ι' → κ) {t : ι' → ℂ} (ht : ∀ i, t i ∈ K)
    {𝒰 : Ultrafilter ℕ} {u : ℕ → κ → ℂ} {v : ℕ → κ' → ℂ} {c c'} (h : ultrafilter_limit_condition K 𝒰 (fun m => Sum.elim (fun i => u m i / u m c)
      fun i => v m i / v m c') (Sum.elim (fun i => x i / x c) fun i => x' i / x' c'))
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), u m c ≠ 0 ∧ v m c' ≠ 0) (h0 : x c ≠ 0) (h_loc_23187 : x' c' ≠ 0) {P : MvPolynomial (ι × κ') ℂ}
    (hP : P.IsHomogeneous k) (o : Over K P) : eval (first_factor_relation_of_product (compare_compatible_matrix_images α fun i => x (π i) * t i) x') P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (first_factor_relation_of_product (compare_compatible_matrix_images α fun i => u m (π i) * t i) (v m)) P = 0 := by
  have e : ∀ (x : κ → ℂ) (y : κ' → ℂ), x c ≠ 0 → y c' ≠ 0 → (eval (first_factor_relation_of_product (compare_compatible_matrix_images α fun i => x (π i) * t i) y) P = 0 ↔
      eval (first_factor_relation_of_product (compare_compatible_matrix_images α fun i => x (π i) / x c * t i) fun i => y i / y c') P = 0) := fun x y a b =>
    vanishes_iff_of_homogeneous_elimination (θ := id) (K := Set.univ) ⟨k, P, hP, fun _ => trivial, rfl⟩ (homogeneous_relation_product (compatible_images_preserve_relation hN ⟨x c, a, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ a]⟩) (ratio_eq_of_homogeneous_elimination_1 b))
  have := h.is_homogeneous_bind_bihomogeneous (fun i : ι × κ' => bind₁ (fun j => X (.inl (π j)) * C (t j)) (monomial (α i.1) 1) * X (.inr i.2))
    (fun i => (over_bind (spec_stalk_over_iff.2 ⟨monomial (α i.1) 1, by simp⟩) _ fun j => (variable_over_subfield K _).mul (constant_over_subfield (ht j))).mul
      (variable_over_subfield K _)) P o
  simp only [map_mul, eval_bind_2, eval_X, eval_C, ← matrix_image_eq_eval_monomial α, Sum.elim_inl, Sum.elim_inr] at this
  exact (e x x' h0 h_loc_23187).trans (this.trans (eventually_congr (ev.mono fun m y => (e _ _ y.1 y.2).symm)))
end

theorem matrix_bound_of_family_image (a : EmbeddingWeightHypotheses) {g r M n k : ℕ} {c 𝒯} (hg : Num_100 g M c 𝒯) {𝔲 : is_admissible_matrix.Sub r} {h_arg_533 : is_admissible_matrix.Sub (r + n)} (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲)
    (D' : is_admissible_matrix.dist_le_of_observable_family_close g (r + n) M h_arg_533) (hu : ∀ S', S' ∈ h_arg_533 ↔ ∃ S ∈ 𝔲, S' = (adjoin_right_coordinate_eq_one r n)ᵀ * S * adjoin_right_coordinate_eq_one r n) {κ w : Fin n → ℂ}
    (hw : ∀ j, ex (w j / 2) = κ j + k) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hX : exists_map_of_aeval_eq_zero_iff T w ∈ theta_coordinate_value_pow_four_transform g (r + n)) :
    (∀ j, κ j ∈ exists_bounded_conjugate_fields Alg_100 (D'.θ (exists_map_of_aeval_eq_zero_iff T w))) ∧ ∀ E, (∀ i i', D.θ T i' / D.θ T i ∈ exists_bounded_conjugate_fields E (D'.θ (exists_map_of_aeval_eq_zero_iff T w))) ∧
      ((∀ j, κ j ∈ E) → ∀ i i', D'.θ (exists_map_of_aeval_eq_zero_iff T w) i' / D'.θ (exists_map_of_aeval_eq_zero_iff T w) i ∈ exists_bounded_conjugate_fields E (D.θ T)) := by
  choose ρ hρ using bounded_reduction_comp (r := r) (n := n)
  choose ι h_loc_21267 ι2 using exists_reduction_factorization (r := r) n
  obtain ⟨c₀, h₀⟩ := ((a.b.adm_100 g r M c 𝒯 hg).off T hT).2 none
  refine ⟨fun j => ?_, fun E => ⟨fun i i' => ?_, fun hE i i' => ?_⟩⟩
  · let o : analytic_index_space (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
    have v1 : ∀ i, exi_110 o (Fin.castAdd n i) = exi_110 none i := fun i => by simp [o, exi_110, cast_add_ne_nat_add_1]
    have := coefficient_ratio_mem_theta_field D' Alg_100 hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
      ⟨by simp, fun S' hS' => by
        obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), quadratic_form_initial_block (right_coordinate_apply n), quadratic_form_initial_block (right_coordinate_apply n)]
        simp only [v1]; rfl⟩
    simp only [exi_136, Finsupp.prod_single_index, pow_zero, pow_one] at this
    rw [finite_relations_of_coordinate_agreement a.l a.b.hB1 hT _ v1, finite_relations_of_coordinate_agreement a.l a.b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
      Finset.prod_eq_single j (fun j' _ h => by simp [o, exi_110, h, ex]) (by simp)] at this
    have e1 : exi_110 o (Fin.natAdd r j) = 1 := by simp [o, exi_110]
    simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
    simp only [exi_110, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
      Finset.prod_const_one, div_one] at this
    simpa using sub_mem this (natCast_mem _ k)
  · have := coefficient_ratio_mem_theta_field D' E hX (reindex_monomial_relation (fun x => (ι x.1, x.2)) (fun S' hS' => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact ⟨S, hS, fun x => by rw [quadratic_form_initial_block (right_coordinate_apply n)]; simp only [h_loc_21267]⟩) (D.hom i' i))
    have e : ∀ x : is_admissible_complex_matrix g r M, co M (exists_map_of_aeval_eq_zero_iff T w) (ι x.1, x.2) = co M T x := fun x => by
      rw [finite_relations_of_coordinate_agreement a.l a.b.hB1 hT _ (h_loc_21267 x.1)]; simp [ι2, ex]
    simp only [map_matrix_coefficient, e] at this
    exact this
  · have := coefficient_ratio_mem_theta_field D E hT (reindex_monomial_relation (fun x => (ρ x.1, x.2)) (fun S hS =>
      ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [quadratic_form_initial_block (right_coordinate_apply n)]; simp only [hρ]⟩) (D'.hom i' i))
    have e : co M (exists_map_of_aeval_eq_zero_iff T w) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => finite_relations_of_coordinate_agreement a.l a.b.hB1 hT _ (hρ x.1) x.2
    have conjugate_field_at : ∀ β, exi_136 (fun x : is_admissible_complex_matrix g (r + n) M => ∏ j, ex ((exi_110 x.1 (Fin.natAdd r j) : ℂ) *
        (w j * exi_110 x.1 (Fin.natAdd r j)) / 2)) β ∈ exists_bounded_conjugate_fields E (D.θ T) := fun β =>
      prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ exists_bounded_conjugate_fields E _) (prod_mem fun j _ => by
        rcases reduction_eq_zero_or_one x.1 (Fin.natAdd r j) with h | h
        · simp [h, ex]
        · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k))) _
    simp only [map_matrix_coefficient] at this
    change exi_136 _ _ / exi_136 _ _ ∈ _
    rw [e, monomial_mul_negative_part, monomial_mul_negative_part, mul_div_mul_comm]
    exact mul_mem this (div_mem (conjugate_field_at _) (conjugate_field_at _))

theorem affine_lie_embedding_of_filtration (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) : chart_regularity_of_extension_and_degree := by
  intro l1 _ _ al S g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (ThresholdIndexedPath.eve_100 (a.b.admissible_submodule_condition_1 g) (ThresholdIndexedPath.eve_100 (a.emb g) (al g)))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, mu, em, al⟩ ad_cube_apply_eq_ad_apply f ⟨r, 𝔲, D, B⟩ n κ K shifted_commutator_sandwich_eq_zero mul_106 scaled_product_le_scaled_sq connected_invariant_open_comparison
  have bounded_aeval_int := ((S.C B.D).base M M0 ad_cube_apply_eq_ad_apply).1
  let φ : IteratedIdealBounds r ℚ →ₗ[ℚ] IteratedIdealBounds (r + n) ℚ :=
    { toFun := fun S => (adjoin_right_coordinate_eq_one r n)ᵀ * S * adjoin_right_coordinate_eq_one r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (adjoin_right_coordinate_eq_one r n)ᵀ * S * adjoin_right_coordinate_eq_one r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  have fr := (Submodule.equivMapOfInjective φ (fun S S' e => (orthogonal_conjugation_cancel (right_coordinate_apply n) S).symm.trans
    ((congrArg (adjoin_right_coordinate_eq_one r n * · * (adjoin_right_coordinate_eq_one r n)ᵀ) e).trans (orthogonal_conjugation_cancel (right_coordinate_apply n) S'))) 𝔲).finrank_eq
  generalize 𝔲.map φ = h_arg_533 at hu fr
  obtain ⟨D'⟩ := mu (r + n) h_arg_533 fun S' h => by
    obtain ⟨S, h', rfl⟩ := (hu S').1 h
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, (D.symm S h').eq, Matrix.mul_assoc]
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => shifted_commutator_sandwich_eq_zero.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * Complex.I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu shifted_commutator_sandwich_eq_zero K w mul_106 scaled_product_le_scaled_sq connected_invariant_open_comparison hw
  choose π τ h_loc_19901 h_loc_1502 using e1
  refine ⟨⟨r + n, h_arg_533, D', B⟩, fun k p => (exists_map_of_aeval_eq_zero_iff p.1 (w k), p.2), fun p hp => ?_, fun 𝒰 p hp => ?_⟩
  · have sd : ∀ r 𝔲 (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲), ∀ p ∈ B.X r, (f ⟨r, 𝔲, D, B⟩).map_aeval_eq_zero_of_ker_le.sd p + Module.finrank ℚ 𝔲 + SiegelGeometry.sd (local_component_lifting p.1) =
        dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p.1) p.1 + B.E.sd (B.image_kernel_factorizations p) := fun r 𝔲 D p hp =>
      let L := (l1 g r B).1 𝔲 D.symm p hp
      (congrArg (· + _) (al r 𝔲 D ad_cube_apply_eq_ad_apply B _ _ _ bounded_aeval_int _ p (((l1 g r B).2 _ p).1 L.1).1 le_sup_right).2).trans L.2.2.2
    have ar : ∀ {s s' u t m m' e : ℕ}, s + u + t = m + e → s' + u + t = m' + e →
        (m' ≤ m + n → s' ≤ s + n) ∧ (m + n ≤ m' → s + n ≤ s') := by omega
    have s2 := fun k => ar (sd r 𝔲 D p hp) (by
      have t : local_component_lifting (exists_map_of_aeval_eq_zero_iff p.1 (w k)) = local_component_lifting p.1 :=
        (elliptic_parameter_and_semisimple a.l (pull_preserves_transform a.l _ hp.1).1 (isSymm_diagonal _)).2.1.trans (pull_preserves_transform a.l _ hp.1).2.1
      have := sd _ _ D' (exists_map_of_aeval_eq_zero_iff p.1 (w k), p.2) ⟨(h_loc_1502 k _ hp.1).1, hp.2⟩
      rwa [← fr, PeriodDomainRepresentation.image_kernel_factorizations, t] at this)
    obtain ⟨spe_100, k, finite_prime_condition_of_max_valuation_diff⟩ := e2 _ hp.1
    refine ⟨fun k => ⟨⟨(h_loc_1502 k _ hp.1).1, hp.2⟩, ?_, (s2 k).1 (spe_100 k).2⟩, k, ((s2 k).1 (spe_100 k).2).antisymm ((s2 k).2 finite_prime_condition_of_max_valuation_diff)⟩
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := matrix_bound_of_family_image a hg D D' hu (hw k) hp.1 (h_loc_1502 k _ hp.1).1
    have n1 := D.eval_ne_zero_iff_eventually hp.1
    have power_growth_estimate_of_le_pow := D'.eval_ne_zero_iff_eventually (h_loc_1502 k _ hp.1).1
    have polynomial_bound_by_sixth_power := bounded_aeval_int.model.ne _ hp.2
    exact algebraic_coordinate_comparison a.k.hRK shifted_commutator_sandwich_eq_zero scaled_product_le_scaled_sq connected_invariant_open_comparison (product_vector_ne_zero power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power) (product_vector_ne_zero n1 polynomial_bound_by_sixth_power) (fun j => ratio_field_le_product polynomial_bound_by_sixth_power (u1 j))
      (fun E => ratio_mem_product_field power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power (mem_subfield_of_algebraic_sequence E).1) fun E h => ratio_mem_product_field n1 polynomial_bound_by_sixth_power ((mem_subfield_of_algebraic_sequence E).2 h)
  · have hc : Countable (Subfield.closure (Set.range κ)) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
    obtain ⟨⟨h_arg_14064, hm⟩, hd⟩ := a.b.finite_index_condition_24 g r M c 𝒯 hg
    have hd' := theta_ratio_density_criterion a.G.f.level_subgroup_1 (fun i => ((x.analytic_derivative_condition_holds_2 B.D).2.1 _ (bounded_aeval_int.integral_of_derivation_valuation_bounds i).1).1) bounded_aeval_int.model.ne fun z h =>
      closure_mono (fun _ m => by exact ⟨m.1.1, fun i j => level_compatibility_of_galois_comparison a x y _ _ M _ M0 ad_cube_apply_eq_ad_apply m.2 j i⟩)
        ((x.polynomial_continuity_condition_holds_1 B.D).2.2 ⊤ z ⟨h, fun _ _ _ _ => trivial, finite_scale_index.L.mem_derivation_residue_set_top⟩)
    obtain ⟨c₀, T, hT, ev⟩ := exists_eventually_nonzero_theta_product hm 𝒰 fun m => (hp m).1
    obtain ⟨h_loc_21981, T', hT', eval_sum_eq_zero_map⟩ := exists_eventually_nonzero_theta_product bounded_aeval_int.model 𝒰 fun m => (hp m).2
    obtain ⟨ξ, hξ⟩ := (a.k.differential_data _ K 𝒰 (fun m => Sum.elim (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (co M) c₀ (p m).1) (SiegelGeometry.F.exists_intermediate_field_with_indep_generators ((S.C B.D).θ M) h_loc_21981 (p m).2))
      ((Algebraic.countable (Subfield.closure (Set.range κ)) ℂ).mono connected_invariant_open_comparison).to_subtype).1
    obtain ⟨q, a1, a2, a3⟩ := theta_specialization_of_eventually_ne_zero hm hd (algebraic_closure_le_factor_field K) (fun m => (hp m).1) hT ev (hξ.comp Sum.inl)
    obtain ⟨q', evr_100, blm_100, def_100⟩ := theta_specialization_of_eventually_ne_zero bounded_aeval_int.model hd' (algebraic_closure_le_factor_field K) (fun m => (hp m).2) hT' eval_sum_eq_zero_map (hξ.comp Sum.inr)
    rw [← Sum.elim_comp_inl_inr ξ, show ξ ∘ _ = _ from a3.symm, show ξ ∘ _ = _ from def_100.symm] at hξ
    have exists_partial_specialization_lift := (ev.and eval_sum_eq_zero_map).mono fun m h => And.intro h.1.1 h.2.1
    obtain ⟨N, hN⟩ := exists_common_degree D
    obtain ⟨N', hN'⟩ := exists_common_degree D'
    refine ⟨(q, q'), ⟨⟨a1, evr_100⟩, ?_⟩, fun k => ⟨⟨(h_loc_1502 k _ a1).1, evr_100⟩, ?_⟩⟩ <;> rintro _ ⟨j, P, h1, h2, rfl⟩
    · have := filter_limit_normalized_coordinates hN id (t := fun _ => 1) (fun _ => K.one_mem) hξ exists_partial_specialization_lift a2 blm_100 h1 h2
      simp only [id, mul_one] at this
      exact this
    · have := filter_limit_normalized_coordinates hN' (π k) (h_loc_19901 k) hξ exists_partial_specialization_lift a2 blm_100 h1 fun m => algebraic_closure_le_factor_field K (h2 m)
      simp only [← (h_loc_1502 k _ a1).2, fun m => funext fun i => ((h_loc_1502 k _ (hp m).1).2 i).symm] at this
      exact this
end ArithmeticMatrix.coordinate_algebra_analytic_independence
