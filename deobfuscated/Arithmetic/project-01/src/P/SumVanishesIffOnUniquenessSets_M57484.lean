import P.RadicalModuleHypotheses_M20782
import P.IsIntegralOfPrimeLocalTests_M74939
import P.NormSqMulPowLeSumOfSquares_M53314
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces_1
namespace ProjectiveVarieties_1
open ValuedFieldTower_4

theorem ValuedFieldTower_4.matrix_coordinate_polynomial_of_nondegenerate {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : relation_monomials s N d → A) (y : relation_monomials s N d → B) (h : ∀ i, f (x i) = y i) :
    map f (sum_relation_monomials x) = sum_relation_monomials y := by
  unfold sum_relation_monomials
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, h]

theorem ValuedFieldTower_4.sum_vanishes_iff_on_uniqueness_sets (k : arithmetic_valuation_hypothesis) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : relation_monomials s N d → A) (y : relation_monomials s N d → B)
    (h : ∀ i, f (x i) = y i) : eval_eq_zero_of_aeval_eq_zero_of_indep f (exists_ratio_generators d (sum_relation_monomials x)) = exists_ratio_generators d (sum_relation_monomials y) := by
  obtain ⟨e, -, he⟩ := (k s N d).1
  funext β
  refine MvPolynomial.ext _ _ fun α => ?_
  unfold eval_eq_zero_of_aeval_eq_zero_of_indep
  rw [coeff_map, he, he, ← matrix_coordinate_polynomial_of_nondegenerate f x y h, coeff_map]

theorem bounded_sum_of_field_conditions : RadicalModuleHypotheses → SmoothHypersurfaces_1.polynomial_size_local_condition → cone_transform_of_field_points → local_ideal_condition_of_polynomial_directions → uniform_bound_of_local_polynomial_conditions → SublatticeShiftAndTailConditions := by
  intro k rel_index_eq_map_mul_ker gg local_congruence_of_intertwining st s N n d a b r
  obtain ⟨c, hc⟩ := st (relation_monomials s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → cone_transform_condition n d a b (sum_relation_monomials y) → (∀ α, arithmetic_point_condition H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → valuative_polynomial_bound_2 n d a b O (sum_relation_monomials y))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, exists_injective_matrix_extension, p1, p2⟩ := exists_valuation_adapted_coordinates x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : relation_monomials s N d → L), (∀ P : MvPolynomial (relation_monomials s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (relation_monomials s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : cone_transform_condition n d a b (sum_relation_monomials x)
      swap
      · obtain ⟨u, u0, hu⟩ := gg s N n d a b A₀ K (sum_relation_monomials fun i : relation_monomials s N d => π (X i)) ((k.matrix_action_on_polynomial s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := exists_injective_matrix_extension u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← matrix_coordinate_polynomial_of_nondegenerate φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← matrix_coordinate_polynomial_of_nondegenerate _ _ x x0]
        exact hu L φ h2 h3
      obtain ⟨T₁, f₁, t₁⟩ := k.finite_field_of_ideal_conditions N n d a b K _ _ g.nice.1
      obtain ⟨T₂, f₂, t₂⟩ := k.finite_field_reduction N K _ _ g.nice.2.1
      obtain ⟨α₀, a0⟩ : ∃ α, x α ≠ 0 := by_contra fun h => g.ne (Finset.sum_eq_zero fun α _ => by
        rw [not_not.1 fun e => h ⟨α, e⟩, monomial_zero])
      obtain ⟨u, u0, A, _, j, e, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := exists_column_choice_for_det_product A₀ (insert (x α₀)⁻¹ (T₁ ∪ T₂)) ((f₁.union f₂).insert _)
      obtain ⟨P, rfl⟩ := exists_injective_matrix_extension u
      have x1 : ∀ i, e (j (π (X i))) = x i := fun i => (spe_100 _).trans (x0 i)
      have fa := t₁ A e _ e1 (fun t m => e2 (Or.inr (Or.inl m))) (sum_vanishes_iff_on_uniqueness_sets k.exists_ratio_generators e _ x x1)
      have sp := t₂ A e _ e1 (fun t m => e2 (Or.inr (Or.inr m))) (sum_vanishes_iff_on_uniqueness_sets k.exists_ratio_generators e _ x x1)
      obtain ⟨v, wed_100⟩ := e2 (Set.mem_insert _ _)
      have un : j (π (X α₀)) * v = 1 := e1 (by rw [map_mul, x1, wed_100, map_one, mul_inv_cancel₀ a0])
      obtain ⟨c, hc⟩ := norm_sq_mul_pow_le_sum_of_squares P
      obtain ⟨c', hc'⟩ := exists_exponential_counting_parameters c r
      refine ⟨_, c', ne P u0, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, vector_submodule_of_matrix, differential_field_condition_11, block_matrix_data⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [linear_differential_operator_identity]; exact (hc _ H hH fun i => (h4 i).2 ι).trans differential_field_condition_11
      obtain ⟨D, padic_field_derivation, ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, D1⟩ := SmoothHypersurfaces_1.AdjointGeneratingTriple.isi_100 hr (int (fun i => (h4 i).1) P) h2 vector_submodule_of_matrix hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, padic_field_derivation, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans vector_submodule_of_matrix) r))).trans block_matrix_data, fun O hO => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (rel_index_eq_map_mul_ker.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨y', hy⟩ : ∃ y' : relation_monomials s N d → O, ∀ i, O.subtype (y' i) = y i := ⟨fun i => ⟨y i, mem _ (h4 i).1⟩, fun _ => rfl⟩
      have ev : ∀ Q : MvPolynomial (relation_monomials s N d) ℤ, O.subtype (aeval y' Q) = aeval y Q := fun Q => by rw [linear_differential_operator_identity, funext hy]
      obtain ⟨φ, hφ⟩ := p2 O y' fun Q q => O.subtype_injective ((ev Q).trans ((rel L y h1 Q q).trans (map_zero _).symm))
      obtain ⟨ψ, hψ⟩ := finite_prime_condition_of_max_valuation_diff O φ (by
        rw [determinant_product_equations_of_fintype, ← ev] at hO
        rw [hφ]
        exact exists_adjoin_coeffs_of_valuation_cover O _ ⟨z, mem z map_zeta_ratio_inv_action⟩ hO)
      have mixed_anticommutator_eq_scaled_delta : ∀ i, ψ (j (π (X i))) = y' i := fun i => (hψ _).trans ((hφ _).trans (aeval_X _ _))
      obtain ⟨g1, -, -, g2⟩ := (k.gen N A _ (exists_ratio_generators d (sum_relation_monomials fun i : relation_monomials s N d => j (π (X i))))).2.2.2 O ψ
      have fa' := g2 n d a b fa
      have h_exists_141 := ((k.sat N A _).2.2.2.2.2.2 O ψ).2.2.2.1 sp
      rw [← g1] at h_exists_141
      rw [sum_vanishes_iff_on_uniqueness_sets k.exists_ratio_generators ψ _ y' mixed_anticommutator_eq_scaled_delta] at fa' h_exists_141
      have om : ∀ t : O, O.subtype t ∈ O ∧ (IsUnit t → O.valuation (O.subtype t) = 1) := fun t => ⟨t.2, (O.valuation_eq_one_iff t).1⟩
      refine ⟨⟨fun α => ?_, α₀.1, ?_⟩, gen (exists_ratio_generators d (sum_relation_monomials y')), ?_, local_congruence_of_intertwining N _ O _ _ fa'.2.1 h_exists_141, fa'.2.2⟩
      · rw [← matrix_coordinate_polynomial_of_nondegenerate O.subtype y' y hy, coeff_map]
        exact (om _).1
      · rw [((k.matrix_action_on_polynomial s N L 0).2.2.2.2.1 d y).2, ← hy]
        exact (om _).2 (IsUnit.of_mul_eq_one (ψ v) (by rw [← mixed_anticommutator_eq_scaled_delta, ← map_mul, un, map_one]))
      · unfold eval_eq_zero_of_mapped_theta_vanishing
        rw [← ((k.gen N O _ (exists_ratio_generators d (sum_relation_monomials y'))).2.2.2 L O.subtype).1, sum_vanishes_iff_on_uniqueness_sets k.exists_ratio_generators O.subtype y' y hy]
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((k.matrix_action_on_polynomial s N L F).2.2.2.1 d h3.multiadditive_extension).2.2.2
  have := hc L (fun α : relation_monomials s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end ProjectiveVarieties_1
