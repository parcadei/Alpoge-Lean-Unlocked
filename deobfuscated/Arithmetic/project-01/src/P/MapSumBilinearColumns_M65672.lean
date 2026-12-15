import P.RadicalModuleHypotheses_M20782
import P.ExistsChartForParameterFiber_M20595

noncomputable section

open MvPolynomial SmoothHypersurfaces_1
open SmoothHypersurfaces_1.polynomial_continuity_condition_17 (has_normalized_inverse_data map_matrix_det exists_chart_for_parameter_fiber exists_gl_of_entries_mem)

namespace ProjectiveVarieties_1
namespace polynomial_continuity_condition_17
variable {k E : Type} [Field k] [Algebra k ℂ] [Field E] [Algebra k E] {s N n d p : ℕ}

theorem map_sum_bilinear_columns (tb : arithmetic_valuation_hypothesis) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : matrix_coordinate_polynomial s N A) :
    eval_eq_zero_of_aeval_eq_zero_of_indep f (exists_ratio_generators d F) = exists_ratio_generators d (map f F) := by
  obtain ⟨⟨e, -, he⟩, -⟩ := tb s N d
  exact _root_.funext fun β => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (by rw [he, he, coeff_map])

theorem paired_bounds_of_parity_reduction (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) (ib : valuation_growth_condition_10) {a₀ b₀ : ℕ} {c : ℝ} {θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)}
    (exists_congruent_lift_of_small_coordinates : IntertwinerKernelBounds n d a₀ b₀ c θ) (e : IntegralPolynomialTests s N (N - (n + 1)) d) (l : Fin e.t) (A : Subalgebra k E) [Algebra.FiniteType k A]
    (δ : Fin p → Derivation k E E) (δ' : Fin p → Derivation k A A) (hδ : ∀ i (a : A), (δ' i a : E) = δ i a) (G : matrix_coordinate_polynomial s N A)
    (hG : matrix_polynomial_degree_bound d G) (pro_100 : polynomial_family_bounds n d a₀ b₀ (exists_ratio_generators d G)) (G₀ : matrix_coordinate_polynomial s N E) (e0 : map (A.val : A →+* E) G = G₀)
    (h0 : coefficient_eval_hom G₀ (e.φ l) ≠ 0) :
    has_normalized_inverse_data A (exists_bounded_degree_map d θ δ' G) fun O w m => (∀ α, G₀.coeff α ∈ O) → O.valuation (coefficient_eval_hom G₀ (e.φ l)) = 1 →
      ∃ α : Fin p → RelationTerm s N →₀ ℕ, O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (G₀.coeff (α b))).det ^ m := by
  classical
  obtain ⟨a, a', B, hB⟩ := ib s N n d a₀ b₀ p c θ e exists_congruent_lift_of_small_coordinates
  replace hB := fun φ R => hB k A δ' G φ l R hG pro_100
  replace hG : G.support ⊆ relation_monomials s N d := hG
  generalize relation_monomials s N d = S at hB hG
  have wed_100 : coefficient_eval_hom G₀ (e.φ l) = (coefficient_eval_hom G (e.φ l) : A) := e0 ▸ ((exists_subst_hom_preserving_constant s N A G).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _
  have hc : ∀ α, G₀.coeff α = (G.coeff α : A) := fun α => e0 ▸ coeff_map _ _ _
  obtain ⟨u, u0, u1⟩ : ∃ u : Option S → A, u none = 1 ∧ ∀ α, u (some α) = G.coeff α :=
    ⟨fun o => o.elim 1 fun α => G.coeff α, rfl, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin p → S) → A, ∀ α, μ α = (Matrix.of fun i j => δ' i (G.coeff (α j).1)).det :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Option S × (Fin p → S), inferInstance, fun x => u x.1 ^ a * μ x.2, coefficient_eval_hom G (e.φ l) ^ a',
    ⟨pow_ne_zero _ fun h => h0 (by rw [wed_100, h]; rfl), max B 0, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖φ (u o)‖) Finset.univ_nonempty
    have h1 := hB φ ‖φ (u o)‖ (by simpa [u0] using ho none (Finset.mem_univ _)) (fun α => by
      by_cases h : α ∈ S
      · have := ho (some ⟨α, h⟩) (Finset.mem_univ _)
        rw [u1] at this
        exact this
      · rw [notMem_support_iff.1 fun h' => h (hG h'), map_zero, norm_zero]
        exact norm_nonneg _)
    rw [mul_assoc] at h1
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun o => ∑ α, ‖φ (u o ^ a * μ α)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ o))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hμ, map_mul, map_pow, norm_mul, norm_pow]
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

end polynomial_continuity_condition_17

theorem core_of_valuation_conditions : RadicalModuleHypotheses → arithmetic_action_intermediate_valuation → SmoothHypersurfaces_1.valuation_comparison_condition_8 → SmoothHypersurfaces_1.UniformTestBounds → point_family_bound → bounded_degree_map_invariant_under_gl → valuation_growth_condition_10 → dedekind_ideal_condition_13 →
    SmoothHypersurfaces_1.finite_log_jacobian_valuation_cover → translated_threshold_valuation_condition → Core := by
  intro exists_map_of_projective_relations eval_product_coeff_relation adjoin_bound_of_polynomial_relation st chart_linear_comp_eq_transition pi ib valuation_det_le_of_span affine_lie_morphism_of_torsion_fixed ope_100 s N n d a₀ b₀ c θ 𝒞 exists_congruent_lift_of_small_coordinates p k E J _ _ _ _ _ τ δ F h hp fg tb hδ hP inj
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have exists_subst_hom_preserving_constant := exists_map_of_projective_relations.matrix_action_on_polynomial
  obtain ⟨e⟩ := eval_product_coeff_relation s N (N - (n + 1)) d
  obtain ⟨hF, pro_100, -⟩ := 𝒞.basic E F hP
  obtain ⟨h_arg_12246, f₇, h₇⟩ := valuation_det_le_of_span s N n d a₀ b₀ p c θ k E F exists_congruent_lift_of_small_coordinates pro_100
  obtain ⟨h_loc_25240, h_arg_591, h₈⟩ := 𝒞.inj p k E F δ hP fun v Y wed_100 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj _ Y wed_100] at this
    simpa [hδ] using this.symm
  obtain ⟨h_arg_3777, h_arg_7215, h₉⟩ := exists_map_of_projective_relations.finite_field_of_ideal_conditions N n d a₀ b₀ E _ _ pro_100
  choose T f hT' using fun j => exists_map_of_projective_relations.finite_field_of_ideal_conditions N n d a₀ b₀ E _ _ (𝒞.basic E _ (𝒞.move E F (h j) hP)).2.1
  obtain ⟨q, A', ε, D, z, lc, local_orbit_comparison⟩ := affine_lie_morphism_of_torsion_fixed k E p τ h_arg_12246 fg tb f₇
  have ex : ∀ (D : Derivation k E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((adjoin_bound_of_polynomial_relation k E).2.2 E).2 p τ δ tb hδ D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun ν => (lc ν).1.1
  obtain ⟨A, transformed_component, fr, hT, δ', prime_measure_eq_3⟩ := st k E (Fin p) ((⋃ ν, (g ν : Set E)) ∪ (Set.range fun ν => (ε ν)⁻¹) ∪
    (Set.range fun x : Fin q × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪ Set.range τ ∪ F.coeffs ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ h_loc_25240 ∪ h_arg_3777 ∪ ⋃ j, T j) δ fg
    ((((((((((Set.finite_iUnion fun ν => (g ν).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union F.coeffs.finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      h_arg_591).union h_arg_7215).union (Set.finite_iUnion f))
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, matrix_submodule_bound_combined⟩, integral_base_of_positive_level⟩, valuation_of_lie_reduction_1⟩, polynomial_criterion_of_valuation_reduction⟩, prime_condition_of_torsion_uniformization⟩, t8⟩, t9⟩, t10⟩ := hT
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 transformed_component
  obtain ⟨F', upper_half_plane_twist⟩ := (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E)) (x := F)).2 fun x hx => ⟨⟨x, valuation_of_lie_reduction_1 hx⟩, rfl⟩
  have hF' : matrix_polynomial_degree_bound d F' := fun α hα => hF (by
    rwa [← upper_half_plane_twist, support_map_of_injective F' (f := (A.val : A →+* E)) Subtype.val_injective])
  have normalized_inverse_invariant_family : polynomial_family_bounds n d a₀ b₀ (exists_ratio_generators d F') := h₉ A (A.val : A →+* E) _ Subtype.val_injective (fun x hx => ⟨⟨x, t9 hx⟩, rfl⟩)
    ((polynomial_continuity_condition_17.map_sum_bilinear_columns exists_map_of_projective_relations.exists_ratio_generators _ _).trans (congrArg _ upper_half_plane_twist))
  choose h' common_divisor_coordinates using fun j => exists_gl_of_entries_mem A (h j) (fun a b => polynomial_criterion_of_valuation_reduction (j, a, b)) fun a b => prime_condition_of_torsion_uniformization (j, a, b)
  have key : ∀ j : Fin q ⊕ {x : J × Fin e.t // coefficient_eval_hom (matrix_action_on_polynomial (h x.1).val F) (e.φ x.2) ≠ 0}, has_normalized_inverse_data A (exists_bounded_degree_map d θ δ' F') (j.elim
      (fun ν O w m => (∀ a ∈ A' ν, a ∈ O) → O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1 →
        O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (z ν b) / z ν b).det ^ m)
      fun x O w m => (∀ α, (matrix_action_on_polynomial (h x.1.1).val F).coeff α ∈ O) → O.valuation (coefficient_eval_hom (matrix_action_on_polynomial (h x.1.1).val F) (e.φ x.1.2)) = 1 →
        ∃ α : Fin p → RelationTerm s N →₀ ℕ, O.valuation w ≤
          O.valuation (Matrix.of fun b a => δ a ((matrix_action_on_polynomial (h x.1.1).val F).coeff (α b))).det ^ m) := by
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
    · have em : map (A.val : A →+* E) (matrix_action_on_polynomial (h' j).val F') = matrix_action_on_polynomial (h j).val F := by
        rw [((exists_subst_hom_preserving_constant s N A F').2.2.2.2.2.1 E _).1, common_divisor_coordinates, upper_half_plane_twist]
      have fj : polynomial_family_bounds n d a₀ b₀ (exists_ratio_generators d (matrix_action_on_polynomial (h' j).val F')) := hT' j A (A.val : A →+* E) _ Subtype.val_injective
        (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((polynomial_continuity_condition_17.map_sum_bilinear_columns exists_map_of_projective_relations.exists_ratio_generators _ _).trans (congrArg _ em))
      have := polynomial_continuity_condition_17.paired_bounds_of_parity_reduction exists_subst_hom_preserving_constant ib exists_congruent_lift_of_small_coordinates e l A δ δ' prime_measure_eq_3 (matrix_action_on_polynomial (h' j).val F') (((exists_subst_hom_preserving_constant s N A F').2.2.2.1 d hF').1 _) fj _ em hx
      rw [pi s N n d a₀ b₀ p c θ k A δ' F' (h' j) exists_congruent_lift_of_small_coordinates hF' normalized_inverse_invariant_family fj] at this
      exact this
  choose κ h_arg_13017 a b hb hQ using key
  have := Fintype.ofFinite (Fin q ⊕ {x : J × Fin e.t // coefficient_eval_hom (matrix_action_on_polynomial (h x.1).val F) (e.φ x.2) ≠ 0})
  have differentiable_on : ∀ i j, δ' i (⟨τ j, integral_base_of_positive_level j⟩ : A) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [prime_measure_eq_3, hδ]
    split_ifs <;> rfl)
  obtain ⟨m, t, m0, t0, hs⟩ := ope_100 k E _ p A (fun i => ⟨τ i, integral_base_of_positive_level i⟩) δ' (exists_bounded_degree_map d θ δ' F') κ a b hp transformed_component tb differentiable_on
    (fun i => ⟨δ i, prime_measure_eq_3 i⟩) (chart_linear_comp_eq_transition s N n d a₀ b₀ p c θ k A _ δ' F' exists_congruent_lift_of_small_coordinates normalized_inverse_invariant_family differentiable_on (h₈ A F' δ' transformed_component t8 upper_half_plane_twist prime_measure_eq_3)) hb
  refine ⟨m, t, m0, t0, fun O hO i => ?_⟩
  have sum_range_double_even_odd : ((tendsto_of_flat_valuation_transfer (fun i => (⟨τ i, integral_base_of_positive_level i⟩ : A)) i : A) : E) = tendsto_of_flat_valuation_transfer τ i := Fin.cases rfl (fun _ => rfl) i
  have hq := fun j => (hs O hO i j).elim fun β hβ => hQ j O _ m β hβ
  rw [sum_range_double_even_odd] at hq
  refine ⟨?_, fun j g_of_lefschetz_and_symmetric_operators => ?_⟩
  · obtain ⟨ν, u, v⟩ := local_orbit_comparison O hO
    exact ⟨z ν, hq (.inl ν) u v⟩
  · obtain ⟨u, l, v⟩ := (e.good E O _ (((exists_subst_hom_preserving_constant s N E F).2.2.2.1 d hF).1 _)).1 g_of_lefschetz_and_symmetric_operators
    exact hq (.inr ⟨(j, l), fun w => by simp [w] at v⟩) u v

end ProjectiveVarieties_1
