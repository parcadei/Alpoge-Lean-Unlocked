import P.ExistsBoundedDegreeMap_M97223

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces_1
namespace polynomial_continuity_condition_17
variable {k E : Type} [Field k] [Algebra k ℂ] [Field E] [Algebra k E] {n d r p : ℕ}

def has_normalized_inverse_data (A : Subalgebra k E) (W : (A →ₐ[k] ℂ) → ℝ) (Q : ValuationSubring E → E → ℕ → Prop) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (a : κ → A) (b : A),
    (b ≠ 0 ∧ ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ b‖ ^ 2 ≤ B * ∑ β, ‖φ (a β)‖ ^ 2) ∧
      ∀ (O : ValuationSubring E) (w : E) (m : ℕ) (β : κ), O.valuation (w * (b : E) ^ m) ≤ O.valuation (a β : E) ^ m → Q O w m

theorem map_matrix_det {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (g : Fin p → Fin p → A) :
    f (Matrix.of g).det = (Matrix.of fun i j => f (g i j)).det := f.map_det _

theorem exists_chart_for_parameter_fiber (A A' : Subalgebra k E) (W : (A →ₐ[k] ℂ) → ℝ) (b : A) (N : E) (h0 : (b : E) * N ≠ 0) {q : ℕ} (y : Fin q → A)
    (B : ℝ) (hy : ∀ i, (y i : E) ∈ A') (hB : ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ b‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2) :
    has_normalized_inverse_data A W fun O w m => (∀ a ∈ A', a ∈ O) → O.valuation (b * N) = 1 → O.valuation w ≤ O.valuation N ^ m := by
  refine ⟨Fin q, inferInstance, y, b, ⟨fun h => h0 (by simp [h]), B, hB⟩, fun O w m β h hO h1 => ?_⟩
  have h2 : O.valuation (w * (b : E) ^ m) ≤ 1 := h.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (hO _ (hy β))) m)
  calc O.valuation w = O.valuation (w * (b : E) ^ m) * O.valuation N ^ m := by
        rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← map_mul O.valuation (b : E), h1, one_pow, mul_one]
    _ ≤ O.valuation N ^ m := mul_le_of_le_one_left' h2

theorem paired_bounds_of_parity_reduction (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (ib : valuation_growth_condition_10) {c : ℝ} {θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)}
    (exists_congruent_lift_of_small_coordinates : HolomorphicMatrixEstimate d r c θ) (e : IntegralPolynomialTests n d) (l : Fin e.s) (A : Subalgebra k E) (δ : Fin p → Derivation k E E)
    (δ' : Fin p → Derivation k A A) (hδ : ∀ i (a : A), (δ' i a : E) = δ i a) (G : MvPolynomial (Fin n) A)
    (hG : G.IsHomogeneous d) (G₀ : MvPolynomial (Fin n) E) (e0 : map (A.val : A →+* E) G = G₀) (h0 : val G₀ (e.φ l) ≠ 0) :
    has_normalized_inverse_data A (exists_bounded_degree_map θ δ' G) fun O w m => (∀ α, G₀.coeff α ∈ O) → O.valuation (val G₀ (e.φ l)) = 1 → ∃ α : Fin p → finite_family_count_condition n,
      O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (G₀.coeff (α b))).det ^ m := by
  classical
  obtain ⟨a, B, hB⟩ := ib n d r p c θ e l exists_congruent_lift_of_small_coordinates
  obtain ⟨-, -, -, -, -, dominates_ackermann_of_graded_generators, -, -, -, h_loc_9688⟩ := exists_subst_hom_preserving_constant n A G
  have wed_100 : val G₀ (e.φ l) = (val G (e.φ l) : A) := e0 ▸ (dominates_ackermann_of_graded_generators E (A.val : A →+* E)).2.2.2.1 _
  have hc : ∀ α, G₀.coeff α = (G.coeff α : A) := fun α => e0 ▸ coeff_map _ _ _
  obtain ⟨u, u0, u1⟩ : ∃ u : Option (bounded_family_indices n d) → A, u none = 1 ∧ ∀ α, u (some α) = G.coeff α :=
    ⟨fun o => o.elim 1 fun α => G.coeff α, rfl, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin p → bounded_family_indices n d) → A, ∀ α, μ α = (Matrix.of fun i j => δ' i (G.coeff (α j))).det :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Option (bounded_family_indices n d) × (Fin p → bounded_family_indices n d), inferInstance, fun x => u x.1 ^ a * μ x.2, val G (e.φ l) ^ p,
    ⟨pow_ne_zero _ fun h => h0 (by rw [wed_100, h]; rfl), max B 0, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖φ (u o)‖) Finset.univ_nonempty
    have h1 := hB (map (φ : A →+* ℂ) G) (fun i => map (φ : A →+* ℂ) (derive_coefficients (δ' i) G)) ‖φ (u o)‖ (hG.map _)
      (fun i => ((h_loc_9688 k _).2.1 d hG).map _) (by simpa [u0] using ho none (Finset.mem_univ _)) (fun α => by
        rw [coeff_map]
        by_cases h : α ∈ bounded_family_indices n d
        · have := ho (some ⟨α, h⟩) (Finset.mem_univ _)
          rw [u1] at this
          exact this
        · rw [hG.coeff_eq_zero fun h' => h (by simpa [bounded_family_indices, Finsupp.degree_eq_sum] using h'), map_zero, norm_zero]
          exact norm_nonneg _)
    have h2 : ∀ α : Fin p → bounded_family_indices n d,
        (Matrix.of fun i j => (map (φ : A →+* ℂ) (derive_coefficients (δ' i) G)).coeff (α j)).det = φ (μ α) := fun α => by
      rw [hμ]
      refine Eq.trans ?_ (map_matrix_det (φ : A →+* ℂ) _).symm
      simp only [coeff_map, fun i => (h_loc_9688 k (δ' i)).1]
    simp only [h2] at h1
    rw [(dominates_ackermann_of_graded_generators ℂ (φ : A →+* ℂ)).2.2.2.1, mul_assoc] at h1
    rw [map_pow]
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun o => ∑ α, ‖φ (u o ^ a * μ α)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ o))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_pow, norm_mul, norm_pow]
    ring
  · rintro O w m ⟨o, α⟩ h hO h1
    refine ⟨fun b => α b, ?_⟩
    have e1 : (μ α : E) = (Matrix.of fun b a => δ a (G₀.coeff (α b))).det := by
      rw [hμ, ← Matrix.det_transpose (Matrix.of fun b a => δ a (G₀.coeff (α b)))]
      refine (map_matrix_det (A.val : A →+* E) _).trans (congrArg Matrix.det ?_)
      ext i j
      exact (hδ _ _).trans (congrArg (δ i) (hc _).symm)
    have e2 : O.valuation (u o : E) ≤ 1 := (O.valuation_le_one_iff _).2 (by
      cases o with
      | none => rw [u0]; exact O.one_mem
      | some β => rw [u1, ← hc]; exact hO _)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow] at h
    rw [← wed_100, h1, one_pow, one_pow, mul_one, e1] at h
    exact h.trans (pow_le_pow_left' (mul_le_of_le_one_left' (pow_le_one' e2 a)) m)

omit [Algebra k ℂ] in
theorem exists_gl_of_entries_mem (A : Subalgebra k E) (h : GL (Fin n) E) (h1 : ∀ i j, h.val i j ∈ A) (h2 : ∀ i j, (h⁻¹).val i j ∈ A) :
    ∃ g : GL (Fin n) A, g.val.map (A.val : A →+* E) = h.val := by
  have inj : Function.Injective ((A.val : A →+* E).mapMatrix : Matrix (Fin n) (Fin n) A → _) :=
    Matrix.map_injective Subtype.val_injective
  exact ⟨⟨Matrix.of fun i j => ⟨_, h1 i j⟩, Matrix.of fun i j => ⟨_, h2 i j⟩,
    inj (by rw [map_mul, map_one]; exact h.mul_inv), inj (by rw [map_mul, map_one]; exact h.inv_mul)⟩, rfl⟩

omit [Algebra k ℂ] in
theorem exists_adjoin_coeffs_of_valuation_cover {O : ValuationSubring E} (hO : Over k O) {x : k} (hx : x ≠ 0) : O.valuation (algebraMap k E x) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (hO x)).antisymm ?_
  have := mul_le_of_le_one_right' (a := O.valuation (algebraMap k E x)) ((O.valuation_le_one_iff _).2 (hO x⁻¹))
  rwa [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one] at this

end polynomial_continuity_condition_17

open polynomial_continuity_condition_17 in
theorem core_of_valuation_conditions : rational_matrix_bound → arithmetic_action_intermediate_valuation → substitution_and_coefficient_derivation_laws → valuation_restriction_condition_88 → valuation_comparison_condition_8 → UniformTestBounds → point_family_bound → bounded_degree_map_invariant_under_gl → valuation_growth_condition_10 →
    dedekind_ideal_condition_13 → finite_valuation_bound_condition → finite_log_jacobian_valuation_cover → translated_threshold_valuation_condition → Core := by
  intro hm eval_product_coeff_relation exists_subst_hom_preserving_constant gi adjoin_bound_of_polynomial_relation st chart_linear_comp_eq_transition pi ib valuation_det_le_of_span sp affine_lie_morphism_of_torsion_fixed ope_100 n d p k E J _ _ _ _ _ τ δ F h hd hp fg tb hδ hF cont_diff_at_smul_fderiv_apply inj
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, c, θ, exists_congruent_lift_of_small_coordinates⟩ := hm n d (by omega)
  obtain ⟨e⟩ := eval_product_coeff_relation n d
  have bounded_polynomial_projection : ∀ (A : Type) [CommRing A] [Algebra k A] (G : MvPolynomial (Fin n) A) (D : Derivation k A A) α,
      (derive_coefficients D G).coeff α = D (G.coeff α) := fun A _ _ G D => ((exists_subst_hom_preserving_constant n A G).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨h_arg_12246, f₇, h₇⟩ := valuation_det_le_of_span n d r p c θ k E F exists_congruent_lift_of_small_coordinates (by omega) hF cont_diff_at_smul_fderiv_apply
  obtain ⟨h_loc_25240, h_arg_591, h₈⟩ := sp n d p k E F (fun a => derive_coefficients (δ a) F) (by omega) hF cont_diff_at_smul_fderiv_apply fun v Y wed_100 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    have z := inj (∑ a, v a • δ a) Y (Eq.trans (MvPolynomial.ext _ _ fun α => by
      rw [bounded_polynomial_projection, ap, coeff_sum]
      simp only [coeff_smul, bounded_polynomial_projection, smul_eq_mul]) wed_100)
    funext b
    have := ap (τ b)
    rw [z] at this
    simpa [hδ] using this.symm
  obtain ⟨q, A', ε, D, z, lc, local_orbit_comparison⟩ := affine_lie_morphism_of_torsion_fixed k E p τ h_arg_12246 fg tb f₇
  have ex : ∀ (D : Derivation k E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((adjoin_bound_of_polynomial_relation k E).2.2 E).2 p τ δ tb hδ D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun ν => (lc ν).1.1
  obtain ⟨A, transformed_component, fr, hT, δ', prime_measure_eq_3⟩ := st k E (Fin p) ((⋃ ν, (g ν : Set E)) ∪ (Set.range fun ν => (ε ν)⁻¹) ∪
    (Set.range fun x : Fin q × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪ Set.range τ ∪ F.coeffs ∪
    (Set.range fun x : J × Fin n × Fin n => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin n × Fin n => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ h_loc_25240) δ fg
    ((((((((Set.finite_iUnion fun ν => (g ν).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union F.coeffs.finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union h_arg_591)
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, matrix_submodule_bound_combined⟩, integral_base_of_positive_level⟩, valuation_of_lie_reduction_1⟩, polynomial_criterion_of_valuation_reduction⟩, prime_condition_of_torsion_uniformization⟩, t8⟩ := hT
  obtain ⟨F', upper_half_plane_twist⟩ := (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E)) (x := F)).2 fun x hx => ⟨⟨x, valuation_of_lie_reduction_1 hx⟩, rfl⟩
  have hF' : F'.IsHomogeneous d := IsHomogeneous.of_map (f := (A.val : A →+* E)) Subtype.val_injective (upper_half_plane_twist ▸ hF)
  obtain ⟨exists_bounded_lie_data_of_finite_index, ind⟩ := h₈ A F' (fun a => derive_coefficients (δ' a) F') t8 upper_half_plane_twist fun a => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, bounded_polynomial_projection, bounded_polynomial_projection, ← upper_half_plane_twist, coeff_map]
    exact prime_measure_eq_3 _ _
  choose h' common_divisor_coordinates using fun j => exists_gl_of_entries_mem A (h j) (fun a b => polynomial_criterion_of_valuation_reduction (j, a, b)) fun a b => prime_condition_of_torsion_uniformization (j, a, b)
  have key : ∀ j : Fin q ⊕ {x : J × Fin e.s // val (subst (h x.1).val F) (e.φ x.2) ≠ 0}, has_normalized_inverse_data A (exists_bounded_degree_map θ δ' F') (j.elim
      (fun ν O w m => (∀ a ∈ A' ν, a ∈ O) → O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1 →
        O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (z ν b) / z ν b).det ^ m)
      fun x O w m => (∀ α, (subst (h x.1.1).val F).coeff α ∈ O) → O.valuation (val (subst (h x.1.1).val F) (e.φ x.1.2)) = 1 →
        ∃ α : Fin p → finite_family_count_condition n, O.valuation w ≤
          O.valuation (Matrix.of fun b a => δ a ((subst (h x.1.1).val F).coeff (α b))).det ^ m) := by
    rintro (ν | ⟨⟨j, l⟩, hx⟩)
    · obtain ⟨q', y, B, hy, hB⟩ := h₇ (A' ν) A (ε ν) (D ν) δ' (Matrix.of fun b a => ⟨_, matrix_submodule_bound_combined (ν, b, a)⟩) F' (lc ν).1
        (hg ν ▸ Algebra.adjoin_le (t1 ν)) (t2 ν) upper_half_plane_twist fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [prime_measure_eq_3]; rfl)
      have exists_valuation_witnesses : (Matrix.of fun b i => D ν b (z ν i) / z ν i).det =
          ((Matrix.of fun b a => (⟨_, matrix_submodule_bound_combined (ν, b, a)⟩ : A)).det : A) * (Matrix.of fun b a => δ a (z ν b) / z ν b).det := by
        rw [← Matrix.det_transpose (Matrix.of fun b a => δ a (z ν b) / z ν b)]
        refine Eq.trans ?_ (congrArg (· * _) (map_matrix_det (A.val : A →+* E) _).symm)
        rw [← Matrix.det_mul]
        congr 1
        ext b i
        rw [Matrix.of_apply, ex, Matrix.mul_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _
      have := exists_chart_for_parameter_fiber A (A' ν) _ _ _ (exists_valuation_witnesses ▸ (lc ν).2.2) y B hy hB
      rw [← exists_valuation_witnesses] at this
      exact this
    · have := paired_bounds_of_parity_reduction exists_subst_hom_preserving_constant ib exists_congruent_lift_of_small_coordinates e l A δ δ' prime_measure_eq_3 (subst (h' j).val F') ((exists_subst_hom_preserving_constant n A F').2.2.1 _ d hF') (subst (h j).val F)
        (by rw [((exists_subst_hom_preserving_constant n A F').2.2.2.2.2.1 E _).1, common_divisor_coordinates, upper_half_plane_twist]) hx
      rw [pi n d r p c θ k A δ' F' (h' j) exists_congruent_lift_of_small_coordinates hF' exists_bounded_lie_data_of_finite_index] at this
      exact this
  choose κ h_arg_13017 a b hb hQ using key
  have := Fintype.ofFinite (Fin q ⊕ {x : J × Fin e.s // val (subst (h x.1).val F) (e.φ x.2) ≠ 0})
  obtain ⟨m, s, m0, s0, hs⟩ := ope_100 k E _ p A (fun i => ⟨τ i, integral_base_of_positive_level i⟩) δ' (exists_bounded_degree_map θ δ' F') κ a b hp transformed_component tb
    (fun i j => Subtype.ext (by
      rw [prime_measure_eq_3, hδ]
      split_ifs <;> rfl)) (fun i => ⟨δ i, prime_measure_eq_3 i⟩) (chart_linear_comp_eq_transition n d r p c θ k A δ' F' exists_congruent_lift_of_small_coordinates.toIntertwinerKernelBounds hF' exists_bounded_lie_data_of_finite_index ind) hb
  refine ⟨m, s, m0, s0, fun O hO i => ?_⟩
  have sum_range_double_even_odd : ((tendsto_of_flat_valuation_transfer (fun i => (⟨τ i, integral_base_of_positive_level i⟩ : A)) i : A) : E) = tendsto_of_flat_valuation_transfer τ i := Fin.cases rfl (fun _ => rfl) i
  have hq := fun j => (hs O hO i j).elim fun β hβ => hQ j O _ m β hβ
  rw [sum_range_double_even_odd] at hq
  refine ⟨?_, fun j g_of_lefschetz_and_symmetric_operators => ?_⟩
  · obtain ⟨ν, u, v⟩ := local_orbit_comparison O hO
    exact ⟨z ν, hq (.inl ν) u v⟩
  · obtain ⟨u, l, v⟩ := (gi n d e E O _ ((exists_subst_hom_preserving_constant n E F).2.2.1 _ d hF) (by
      rw [← map_natCast (algebraMap k E)]
      exact exists_adjoin_coeffs_of_valuation_cover hO (Nat.cast_ne_zero.2 (by omega)))).1 g_of_lefschetz_and_symmetric_operators
    exact hq (.inr ⟨(j, l), fun w => by simp [w] at v⟩) u v

end SmoothHypersurfaces_1
