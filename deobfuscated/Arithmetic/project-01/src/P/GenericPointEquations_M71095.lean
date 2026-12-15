import P.ReductionAndAtlasHypotheses_M18148
import P.AevalPderivPolynomialAeval_M95795

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.ValuedPolynomials
variable {E R : Type} [Field E] [Field R] [Algebra E R] {N : ℕ}

theorem generic_point_equations {n d : ℕ} {J : Type} [Fintype J] (o : ReductionAndAtlasHypotheses) {G : J → is_polynomial_map N E} {l : Fin N} {S : Fin n → Fin N} {x : Fin N → R} {D} (h : ∀ j, (G j).IsHomogeneous d)
    (P : DifferentialGenericPoint G l S x D) : (∀ j, aeval x (G j) = 0) ∧ power_series_evaluation_condition (gen G) (algebraMap E R) x :=
  have z : ∀ j, aeval x (G j) = 0 := fun j => (P.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ d (h j)).1 fun _ => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨j, rfl⟩⟩
  ⟨z, ((o.gen N E J G).1 R _ x).1.2 ⟨P.tangent_finrank_eq_trdeg_of_adjoin_eq_top.1, z⟩⟩

theorem mat_110 [CharZero E] (fr : etale_solutions_and_general_type) (fb : homogeneous_representation_of_paired_bounds) {n d a b e e' : ℕ} {J : Type} [Fintype J] {G G' : J → is_polynomial_map N E} {l l' : Fin N}
    {S S' : Fin n → Fin N} {x x' : Fin N → R} {D D' γ γ'} (a0 : 0 < a) (exi_122 : 0 < b) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (G' j).IsHomogeneous d)
    (P : DifferentialGenericPoint G l S x D) (P' : DifferentialGenericPoint G' l' S' x' D') (s : polynomial_map_family_bound (N - (n + 1)) G) (c : ExponentialIntegrabilityBounds n a b e (gen G) γ)
    (c' : ExponentialIntegrabilityBounds n a b e' (gen G') γ') (j : R) (hj : ∀ O m g, UniformBounds_1.EtaleSolution D' O m g 1 → UniformBounds_1.EtaleSolution D O m (g * j ^ m) 1) : ∃ k₀, ∀ t ≥ k₀, ∀ f' : is_polynomial_map N E,
      f'.IsHomogeneous (b * t) → ∃ f : is_polynomial_map N E, f.IsHomogeneous (b * t) ∧
        aeval x f = aeval x' f' * (j ^ a * aeval x (recursive_weight_bound γ l S) / aeval x' (recursive_weight_bound γ' l' S')) ^ t := by
  obtain ⟨k₀, H⟩ := fb N n d E R J G l S x D h P a b e γ a0 exi_122 s c
  refine ⟨k₀, fun t ht f' hf => ?_⟩
  obtain ⟨f, h1, h2⟩ := H t ht _ fun O hO => hj O _ _ ((fr N n d E R J G' l' S' x' D' h' P' a b e' γ' c').1 t f' O hf hO.2)
  refine ⟨f, h1, ?_⟩
  rw [h2]
  ring

end ProjectiveVarieties_1.ValuedPolynomials

theorem ProjectiveVarieties_1.valuation_of_reduction_and_atlas : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → recursive_weight_jacobian_identity → etale_solutions_and_general_type → homogeneous_representation_of_paired_bounds → rational_exponent_condition := by
  intro o u cc fr fb s N n d a b k E R _ _ _ _ _ _ F F' l l' S S' x x' D D' δ a0 exi_122 g g' P P' z
  letI : Algebra k R := ((algebraMap E R).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E R := .of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨h, cont_diff_at_smul_fderiv_apply, e, γ, c⟩ := g.nice.1
  obtain ⟨h', exists_bounded_lie_data_of_finite_index, e', γ', c'⟩ := g'.nice.1
  obtain ⟨map_zeta_ratio_inv_action, def_101⟩ := ValuedPolynomials.generic_point_equations o h P
  obtain ⟨determinant_product_equations_of_fintype, ist_100⟩ := ValuedPolynomials.generic_point_equations o h' P'
  have n1 : aeval x (recursive_weight_bound γ l S) ≠ 0 := (cc N n a b e d E E R _ _ _ γ l S x D h c def_101 P.one (fun i => (D i).map_algebraMap) P.frame.dual).1
  have power_growth_estimate_of_le_pow : aeval x' (recursive_weight_bound γ' l' S') ≠ 0 := (cc N n a b e' d E E R _ _ _ γ' l' S' x' D' h' c' ist_100 P'.one (fun i => (D' i).map_algebraMap) P'.frame.dual).1
  obtain ⟨j, eventually_eq_of_equal_invariants, hj, hj'⟩ : ∃ j : R, j ≠ 0 ∧ (∀ O m g, UniformBounds_1.EtaleSolution D' O m g 1 → UniformBounds_1.EtaleSolution D O m (g * j ^ m) 1) ∧ ∀ O m g, UniformBounds_1.EtaleSolution D O m g 1 → UniformBounds_1.EtaleSolution D' O m (g * j⁻¹ ^ m) 1 := by
    obtain ⟨eventually_eq_of_equal_invariants, hj⟩ := (u.exists_homogeneous_of_bounded_polynomial E R P.frame.fg (Fin n) _ P'.frame.tb).2 _ D P.frame
    exact ⟨_, eventually_eq_of_equal_invariants, fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, ValuedPolynomials.valuation_aeval_le_pow O (hj D' P'.frame w) h2⟩,
      fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, ValuedPolynomials.valuation_aeval_le_pow O ((eq_inv_mul_iff_mul_eq₀ eventually_eq_of_equal_invariants).2 (hj D' P'.frame w).symm) h2⟩⟩
  obtain ⟨k₁, H₁⟩ := ValuedPolynomials.mat_110 fr fb a0 exi_122 h h' P P' cont_diff_at_smul_fderiv_apply c c' j hj
  obtain ⟨k₂, H₂⟩ := ValuedPolynomials.mat_110 fr fb a0 exi_122 h' h P' P exists_bounded_lie_data_of_finite_index c' c j⁻¹ hj'
  obtain ⟨ε, -, hε⟩ := (o.exists_ratio_generators s N d).1
  have cf : ∀ (F : matrix_coordinate_polynomial s N E) β α, (exists_ratio_generators d (derive_matrix_polynomial δ F) β).coeff α = δ ((exists_ratio_generators d F β).coeff α) := fun F β α => by
    rw [hε, hε]
    exact ValuedPolynomials.co δ F _
  obtain ⟨D₁, h_le_6526⟩ := ((o.smooth_hypersurface_condition_1 k R).2.2 E).1 δ
  obtain ⟨D₂, hD, hS⟩ := ValuedPolynomials.exists_base_coordinates_of_galois_stable_line h_le_6526 (x ∘ S) D P.frame.dual
  have hx : (fun i => D₂ (x i)) = 0 := by
    have t : (fun i => D₂ (x i)) ∈ tangent_1 (gen (exists_ratio_generators d F)) (algebraMap E R) x := ((((o.gen N E _ (exists_ratio_generators d F)).1 R _ x).2 def_101).1 _).2 fun β => by
      have := ValuedPolynomials.aev_100 hD x (exists_ratio_generators d F β) 0 fun α => by rw [← cf, z, hε]; simp
      rw [map_zeta_ratio_inv_action, map_zero, map_zero, zero_add] at this
      exact this.symm
    obtain ⟨w, c₀, -, sp, -, v⟩ := c.2 R _ x def_101.1 def_101.2
    rw [← sp] at t
    refine ValuedPolynomials.homogeneous_pullback_vanishing w (Fin.cons l S) (fun q => n1 <| (v l fun _ => Fin.cons l S).trans
      (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, a0⟩) q))) _ t fun j => Fin.cases ?_ (fun j => hS j) j
    exact (congrArg D₂ P.one).trans D₂.map_one_eq_zero
  obtain ⟨K, hK⟩ : ∃ K, b * (k₁ + k₂ + 2) = K + 2 := ⟨b * (k₁ + k₂ + 2) - 2, by
    have := Nat.le_mul_of_pos_left (k₁ + k₂ + 2) exi_122
    omega⟩
  have H₃ := H₁ (k₁ + k₂ + 2) (by omega)
  have H₄ := H₂ (k₁ + k₂ + 2) (by omega)
  rw [hK] at H₃ H₄
  rw [ValuedPolynomials.exi_104] at H₄
  obtain ⟨μ, hμ⟩ := ValuedPolynomials.exists_quartic_duplication_matrix hD x x' (congrFun hx) K _ H₃ H₄ (pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ eventually_eq_of_equal_invariants) n1) power_growth_estimate_of_le_pow))
  choose q hq eq using hμ
  refine o.tangent s N n d a b k E F' δ g' ⟨K + 2, q, hq, fun i m m' => (P'.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ _
    (((isHomogeneous_X_pow m' _).mul (hq i m)).sub ((isHomogeneous_X_pow m _).mul (hq i m')))).2 ?_, fun β m => (P'.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ (K + 2 + d)
      ((IsHomogeneous.sum _ _ _ fun i _ => ?_).sub ((isHomogeneous_X_pow m _).mul (ValuedPolynomials.hom (cf F' β) (h' β))))).2
        (ValuedPolynomials.valuation_specialization hD x' (h' β) (cf F' β) (determinant_product_equations_of_fintype β) m _ μ _ fun i => eq i m)⟩
  · simp only [map_sub, map_mul, map_pow, aeval_X, eq]
    ring
  · have := ((h' β).pderiv (i := i)).mul (hq i m)
    rwa [show d - 1 + (K + 2 + 1) = K + 2 + d by have := g'.pos; omega] at this
