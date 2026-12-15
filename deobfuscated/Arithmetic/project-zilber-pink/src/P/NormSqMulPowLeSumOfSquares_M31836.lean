import P.SquareCornerBounds_M00159
import P.ExistsRealInvertibleIntertwiner_M68445
import P.ExistsAlgEquivOfFixedValues_M91524

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.CoordinateMatrix
open Matrix Finset Sym_100 Sym_100.B Sym_100.FiniteSymplecticGroups
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal HomogeneousDerivationPolynomial exists_uniform_specialization_bounds exi_130 toR exists_derivation_over_algebraic_extension SmallRangeSequence coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list lie_trace_nondegeneracy small_range_lie_subspace_laws continuous_polynomial_condition_36 lie_subspace_compatible congruent_at_prime subalgebra_compatibility cont_diff_at_complex_linear_apply Med_100)
open differential_continuity_condition (NormalizedWeightCoordinates graph_coordinates)
open differential_continuity_condition.quantitative_matrix_descent_criterion (mul_bound_of_integral_bounds representation_inv_mul congruent_one_conjugate congruent_one_inv)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le con_101 up exists_alg_hom_of_relations)
open finite_scale_index (IntegralLieBracket homogeneous_system_of_integral_extension ConjugatePeriodLattice)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}

theorem exists_common_denominator {ι : Type} {f : ι → ℚ} (h : ∀ i, HeightAxioms B (f i)) : ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = B ! * f i ∧ |k i| ≤ (B ! * B : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd B.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)

theorem den (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (determinant_bounds_of_local_subgroups : SiegelGeometry.finite_place_chordal_distance_properties.finite_matrix_condition_3) : intermediate_field_polynomial_condition_5 := fun D g m c R ⟨b, _⟩ ⟨directional_data_of_sequence, _, h1, h2⟩ => by
  obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := determinant_bounds_of_local_subgroups g 1 one_pos R b directional_data_of_sequence (by rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) b))
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := (mul_106 c.transfer_derivation_bounds c.τ₀ ((polynomial_matrix_data_5 g _).2.1 _ (valuation_bound_of_canonical_data exists_affine_fourth_power_repr (local_automorphism_compatibility c l1))).1).2 (R ! * R : ℕ) (Nat.cast_nonneg _) fun A a => by
    have s : ∀ Y ∈ c.transfer_derivation_bounds, (∀ i j, HeightAxioms R (Y i j)) → Y ∈ Submodule.span ℚ {x | x ∈ (c.transfer_derivation_bounds : Set (upper_half_plane_relation g ℚ)) ∧ ∃ z : upper_half_plane_relation g ℤ, x = MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le z ∧
        ∀ i j, (|z i j| : ℝ) ≤ (R ! * R : ℕ)} := fun Y y h => by
      obtain ⟨k, e⟩ := exists_common_denominator (f := fun p : power_series_order_ideal g × power_series_order_ideal g => Y p.1 p.2) fun p => h _ _
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 R.factorial_ne_zero : (R ! : ℚ) ≠ 0)).1 (Submodule.subset_span
        ⟨c.transfer_derivation_bounds.smul_mem _ y, of fun i j => k (i, j), Matrix.ext fun i j => (e (i, j)).1.symm, fun i j => by exact_mod_cast (e (i, j)).2⟩)
    obtain ⟨x, w, rfl⟩ := (residue_linear_combination_add c A).1 a
    rw [SetLike.mem_coe, coordinate_map_eq_sum, residue_element_eq_sum]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.ρ i) (LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩)) (h1 i)))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.z i) (LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)) (h2 i)))
  have r := PolynomialMatrix_4.le_expansion 13 R
  refine ⟨N, (show N ≤ (R ! * R + 2) ^ κ by exact_mod_cast power_growth_estimate_of_le_pow).trans (up (con_101 (k := 13) b ?_)), n1⟩
  repeat' first | exact Le.measure_singleton_eq_zero r | exact Le.measure_singleton_eq_zero shifted_commutator_sandwich_eq_zero | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le

def IsScaledOrthogonalProjection (𝔨 : Lie g) (N B : ℕ) : Prop := ∃ v : HomogeneousDerivationPolynomial g ℤ, (∀ a b, |v a b| ≤ B) ∧ ∀ A, exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A) ∈ 𝔨 ∧ (exists_derivation_over_algebraic_extension A ∈ 𝔨 → cont_diff_at_complex_linear_apply v A = (N : ℤ) • A)
theorem exists_uniform_fixed_space_bounds (s : ℤ) (A : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (s • A) = (s : ℚ) • exists_derivation_over_algebraic_extension A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem congruence_of_matrix_intertwining {𝔨 h_loc_10035 : Lie g} (is_compatible_lie_extension : 0 < N) (p : IsScaledOrthogonalProjection 𝔨 N B) (p' : IsScaledOrthogonalProjection h_loc_10035 N B) (l : (g + g) * (g + g) * (B * B) + N * B < M) {ε ε' : upper_half_plane_relation g ℤ}
    (h1 : congruent_at_prime M ε 1) (h2 : congruent_at_prime M ε' 1) (h : ∀ A ∈ h_loc_10035, exists_derivation_over_algebraic_extension ε * A * exists_derivation_over_algebraic_extension ε' ∈ 𝔨) : h_loc_10035 ≤ 𝔨 := fun X hX => by
  obtain ⟨v, b, p⟩ := p
  obtain ⟨v', b', p'⟩ := p'
  obtain ⟨C, rfl⟩ := SiegelGeometry.ArithmeticMatrixTheory.congruent_iff_eq_add_smul.1 h1
  obtain ⟨C', rfl⟩ := SiegelGeometry.ArithmeticMatrixTheory.congruent_iff_eq_add_smul.1 h2
  have n0 : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast is_compatible_lie_extension.ne'
  have k : ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension A ∈ h_loc_10035 → (∀ i j, |A i j| ≤ B) → exists_derivation_over_algebraic_extension A ∈ 𝔨 := fun A a s => by
    obtain ⟨W, e⟩ : ∃ W, (1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C') = A + (M : ℤ) • W := ⟨C * A * (1 + (M : ℤ) • C') + A * C', by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module⟩
    have u := (p ((1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C'))).2 (by rw [mul_bound_of_integral_bounds, mul_bound_of_integral_bounds]; exact h _ a)
    rw [e] at u
    refine (𝔨.toSubmodule.smul_mem_iff n0).1 (exists_uniform_fixed_space_bounds N A ▸ (?_ : cont_diff_at_complex_linear_apply v A = (N : ℤ) • A) ▸ (p A).1)
    ext i j
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := M) ⟨N * W i j - cont_diff_at_complex_linear_apply v W i j, ?_⟩ ((abs_sub _ _).trans_lt ((add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (B * B : ℤ) fun q _ => (abs_mul _ _).trans_le
        (mul_le_mul (b _ _) (s _ _) (abs_nonneg _) (Nat.cast_nonneg _)))) ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (s i j) (abs_nonneg _)))).trans_lt ?_)))
    · have := congrFun₂ u i j
      simp only [cont_diff_at_complex_linear_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_left_comm (v _ _),
        ← mul_sum] at this ⊢
      linear_combination this
    simp only [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.abs_cast]
    exact_mod_cast l
  obtain ⟨d, d0, A, e⟩ := differential_continuity_condition.quantitative_matrix_descent_criterion.exists_common_matrix_denominator X
  refine (𝔨.toSubmodule.smul_mem_iff d0).1 (e ▸ (𝔨.toSubmodule.smul_mem_iff n0).1 ?_)
  rw [← exists_uniform_fixed_space_bounds, ← (p' A).2 (e ▸ h_loc_10035.smul_mem d hX), show exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v' A) = ∑ q : power_series_order_ideal g × power_series_order_ideal g, (A q.1 q.2 : ℚ) • exists_derivation_over_algebraic_extension (of fun i j => v' (i, j) q) from
    Matrix.ext fun i j => by simp [exists_derivation_over_algebraic_extension, cont_diff_at_complex_linear_apply, Matrix.sum_apply, mul_comm]]
  refine sum_mem fun q _ => Submodule.smul_mem _ _ (k _ ?_ fun _ _ => b' _ _)
  rw [show (of fun i j => v' (i, j) q) = cont_diff_at_complex_linear_apply v' (of fun i j => if (i, j) = q then 1 else 0) from Matrix.ext fun i j => by simp [cont_diff_at_complex_linear_apply]]
  exact (p' _).1
theorem reduced_period_matrix_comparison (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) {c : ℝ} {C : ℕ} (separating_coordinates_smul : PolynomialMatrix_4.matrix_transform_bounds g c C)
    (red : ∀ σ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (SiegelGeometry.arithmeticAction_1 γ.1 σ)) {𝔥 : Lie g} {τ₀ : WittCoordinateLift g} (a₀ : SmallRangeSequence 𝔥 τ₀) (hN : subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N)
    (l : (g + g) * (g + g) * (C * N ^ 2 * (C * N ^ 2)) + N * (C * N ^ 2) < M) {δ : GermExpressionBound g} (h_le_3921 : congruent_at_prime M δ.1 1) {τ : WittCoordinateLift g} (hτ : τ ∈ exists_uniform_specialization_bounds 𝔥)
    (hτ' : SiegelGeometry.arithmeticAction_1 δ.1 τ ∈ exists_uniform_specialization_bounds 𝔥) : NormalizedWeightCoordinates 𝔥 (graph_coordinates δ) := fun A hA => by
  obtain ⟨-, -, exists_spanning_field_generators, -⟩ := (polynomial_matrix_data_5 g τ₀).2.1 𝔥 a₀
  obtain ⟨a1, a2, -, le_one_sub_inv_mul⟩ := exists_square_decomposition_of_quartic g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : GermExpressionBound g), ∀ σ ∈ exists_uniform_specialization_bounds 𝔥, Med_100 c (SiegelGeometry.arithmeticAction_1 α.1 σ) → ∃ 𝔨, IsScaledOrthogonalProjection 𝔨 N (C * N ^ 2) ∧ ∀ X,
      X ∈ 𝔥 ↔ exists_derivation_over_algebraic_extension α.1 * X * exists_derivation_over_algebraic_extension α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := lie_compatible_arithmetic_action g _ (a2 α).1
    obtain ⟨𝔨, exists_alg_equiv_of_fixed_values⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ exists_alg_equiv_of_fixed_values
    have o := (f2 σ hσ.1).1 ((exists_spanning_field_generators σ).1 hσ)
    obtain ⟨v, b, p⟩ := separating_coordinates_smul 𝔨 _ N r (a1 _ _ ▸ o) (f1 α rfl N hN)
    refine ⟨𝔨, ⟨v, fun i j => by exact_mod_cast b i j, fun Y => ⟨(p Y).1, fun y => Matrix.ext fun i j => Int.cast_injective (α := ℝ) ?_⟩⟩,
      by rw [← Matrix.inv_eq_left_inv (representation_inv_mul α)]; exact exists_alg_equiv_of_fixed_values⟩
    simpa [cont_diff_at_complex_linear_apply, exists_derivation_over_algebraic_extension, -zsmul_eq_mul] using congrFun₂ (((count_le_succ_height_mul_pi g 𝔨 _ o).2.2.2.2.2 N v ⟨hN.1, p⟩).2.1 _ (Submodule.subset_span ⟨_, y, rfl⟩)) i j
  obtain ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106⟩ := k γ _ hτ' hγ
  obtain ⟨h_loc_10035, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, mul_bound_of_integral_bounds, ((le_one_sub_inv_mul _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have map_mod_principal : ∀ α β : GermExpressionBound g, exists_derivation_over_algebraic_extension (α * β).1 = exists_derivation_over_algebraic_extension α.1 * exists_derivation_over_algebraic_extension β.1 := fun α β => mul_bound_of_integral_bounds _ _
  have le := congruence_of_matrix_intertwining hN.1 shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection l (congruent_one_conjugate γ (congruent_one_inv h_le_3921)) (congruent_one_conjugate γ h_le_3921) fun X hX => by
    have i := representation_inv_mul (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (mul_106 _).1 ((scaled_product_le_scaled_sq (exists_derivation_over_algebraic_extension (γ * δ)⁻¹.1 * X * exists_derivation_over_algebraic_extension (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, map_mod_principal, mul_assoc] using this
  refine ⟨exists_derivation_over_algebraic_extension δ.1 * A * exists_derivation_over_algebraic_extension δ⁻¹.1, (mul_106 _).2 (by
    simpa only [_root_.mul_inv_rev, map_mod_principal, mul_assoc] using le ((scaled_product_le_scaled_sq A).1 hA)), ?_⟩
  have : graph_coordinates δ = (exists_derivation_over_algebraic_extension δ.1).map (Rat.castHom ℝ) := by ext i j; simp [graph_coordinates, exists_derivation_over_algebraic_extension]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, representation_inv_mul, mul_one]

theorem period_coordinate_height_bound (exi_119 : period_coordinate_list) (lin : intermediate_field_elimination_condition_1) {L : IntegralLieBracket n} {J₀ : Fin n → ℝ} {c : SeparatingFormFamily L J₀ g m} (h₀ : J₀ ∈ homogeneous_system_of_integral_extension L) {R : ℕ} (b : ContainsSpecialLinear_1 R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, HeightAxioms R (c.ρ i a b)) (h2 : ∀ i a b, HeightAxioms R (c.z i a b)) {a : GermExpressionBound g}
    (z : a ∈ vanishes_on_lifts c.transfer_derivation_bounds) (h : congruent_at_prime (3 * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, ConjugatePeriodLattice 3 X 1 ∧ CanonicalAnticommutationRelations c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (power_series_order_ideal g × power_series_order_ideal g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have measure_estimate_of_continuous_graph : ∀ u p, (A *ᵥ u) p = (real_linear_combination ℚ c (u ∘ .inl) + residue_subspace_element ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, coordinate_map_eq_sum, residue_element_eq_sum, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (real_linear_combination ℚ c x + residue_subspace_element ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := eq_of_coordinates c h₀ (coordinate_operators_commute c _) (coordinate_operators_commute c _) (Matrix.ext fun i j => (measure_estimate_of_continuous_graph (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (measure_estimate_of_continuous_graph _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (measure_estimate_of_continuous_graph (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := exists_common_denominator (f := fun p : Fin n × power_series_order_ideal g × power_series_order_ideal g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := exists_common_denominator (f := fun p : Fin n × power_series_order_ideal g × power_series_order_ideal g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := SiegelGeometry.ArithmeticMatrixTheory.congruent_iff_eq_add_smul.1 h
  have r : ∀ j, c.ρ j = real_linear_combination ℚ c (Pi.single j 1) + residue_subspace_element ℚ c 0 := fun j => by
    rw [map_zero, add_zero, real_linear_combination, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), exists_alg_equiv_of_fixed_values ℝ a (toR (c.ρ j)) =
      real_linear_combination ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + 3 * s i : ℤ)) + residue_subspace_element ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (residue_linear_combination_add c _).1 ((((exi_119 g).2.2 c.transfer_derivation_bounds).2.1 (exists_alg_equiv_of_fixed_values ℚ a (c.ρ j))).1 (by
      rw [realification_subspace_action]
      exact nz z _ (Submodule.subset_span ⟨_, (residue_linear_combination_add c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : upper_half_plane_relation g ℤ →+* upper_half_plane_relation g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, exists_alg_equiv_of_fixed_values ℚ a (c.ρ j) = c.ρ j + (3 * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : finite_type_countable_fibre_relations ℚ a = 1 + (3 * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have spe_100 : exists_alg_equiv_of_fixed_values ℚ a (c.ρ j) = c.ρ j + (finite_type_countable_fibre_relations ℚ a * c.ρ j - c.ρ j * finite_type_countable_fibre_relations ℚ a) * finite_type_countable_fibre_relations ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), fiber_matrix_mul_inv, mul_one, add_sub_cancel, matrix_action_eq_conjugation]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [spe_100, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = finite_type_countable_fibre_relations ℚ a⁻¹ from rfl]
      generalize finite_type_countable_fibre_relations ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← realification_subspace_action, e, to_real_add, coe_linear_combination, to_real_residue_subspace]
    refine congrArg (real_linear_combination ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + 3 * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := residue_action_eq h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show real_linear_combination ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem norm_sq_mul_pow_le_sum_of_squares {T w x y : ℕ} (u1 : y ≤ T) (mem_subfield_of_algebraic_sequence : x ≤ T) (triple_sub_one_mul_eq_zero : w ≤ T) (u4 : g ≤ T) (h_loc_20248 : N ≤ T) :
    Le 99 T (((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !))) :=
  have a : Le 3 T (g + g) := (Le.measure_singleton_eq_zero u4).add (.measure_singleton_eq_zero u4)
  have b : Le 3 T (w * N ^ 2) := (Le.measure_singleton_eq_zero triple_sub_one_mul_eq_zero).mul (Le.pow (j := 0) (.measure_singleton_eq_zero h_loc_20248) .exists_exponential_counting_parameters)
  have c : Le 5 T (N * (w * N ^ 2)) := (Le.measure_singleton_eq_zero h_loc_20248).mul b.mono
  have d : Le 7 T (3 * (x ! * y !)) := Le.mul .exists_exponential_counting_parameters ((Le.norm_group_error_le (j := 3) (.measure_singleton_eq_zero mem_subfield_of_algebraic_sequence)).mul (Le.norm_group_error_le (j := 3) (.measure_singleton_eq_zero u1)))
  (((((a.mul a).mul (b.mul b)).add c).add .exists_exponential_counting_parameters).mul d).mono
theorem coefficient_property_of_finite_expansion (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exi_119 : period_coordinate_list) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (p : etale_solution_specialization_lift) (o : local_automorphism_compatibility_criterion) : analytic_differential_of_polynomial_conditions := by
  rintro lin exi_145 separating_coordinates_smul D g m c R galois_valuation_estimate sz ⟨t, t0, t1, red⟩ τ affine_lie_morphism_of_torsion_fixed
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := exi_145 D g m c R galois_valuation_estimate sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := galois_valuation_estimate
  obtain ⟨directional_data_of_sequence, mem_theta_addition_law_iff, h1, h2⟩ := sz
  have local_congruence_of_intertwining : ∀ {q}, HeightAxioms R q → HeightAxioms (E 1 R) q := fun h => ⟨exists_alg_hom_of_relations 1 h.1, exists_alg_hom_of_relations 1 h.2⟩
  have add_le_mul_add_div := fun a => period_coordinate_height_bound exi_119 lin D.mem (b.E 1) (PolynomialMatrix_4.valuation_comparison_of_relations b ((((Le.measure_singleton_eq_zero directional_data_of_sequence).add (.measure_singleton_eq_zero directional_data_of_sequence)).mul ((Le.measure_singleton_eq_zero directional_data_of_sequence).add (.measure_singleton_eq_zero directional_data_of_sequence)) :
    Le 2 R _).mono)) (PolynomialMatrix_4.valuation_comparison_of_relations b (((Le.measure_singleton_eq_zero nR).add (.measure_singleton_eq_zero mem_theta_addition_law_iff) : Le 1 R _).mono)) (fun _ _ _ => local_congruence_of_intertwining (h1 _ _ _))
    (fun _ _ _ => local_congruence_of_intertwining (h2 _ _ _)) (a := a)
  have dl := fun δ τ => reduced_period_matrix_comparison exists_square_decomposition_of_quartic count_le_succ_height_mul_pi polynomial_matrix_data_5 lie_compatible_arithmetic_action (separating_coordinates_smul g t R b directional_data_of_sequence t0 t1) red (valuation_bound_of_canonical_data exists_affine_fourth_power_repr (local_automorphism_compatibility c l1)) power_growth_estimate_of_le_pow (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have mem_subfield_of_algebraic_sequence : E 1 (E 1 R) ≤ E 16 R := up (PolynomialMatrix_4.exp_iterate_add 1 1 R).le
  have triple_sub_one_mul_eq_zero : E 12 R ≤ E 16 R := up le_rfl
  have u4 := exists_alg_hom_of_relations 16 directional_data_of_sequence
  generalize E 1 (E 1 R) = x at add_le_mul_add_div mem_subfield_of_algebraic_sequence
  generalize E 1 R = y, E 12 R = w at add_le_mul_add_div dl u1 triple_sub_one_mul_eq_zero
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (con_101 (k := 16) b (norm_sq_mul_pow_le_sum_of_squares u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4 n1)), fun δ h x hx x' hx' e => ?_⟩
  have z : δ ∈ vanishes_on_lifts c.transfer_derivation_bounds := Subgroup.subset_closure (dl δ (τ x) (fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (h i j))
    (affine_lie_morphism_of_torsion_fixed x hx).1 (e ▸ (affine_lie_morphism_of_torsion_fixed x' hx').1))
  replace h : congruent_at_prime _ δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (h i j)
  obtain ⟨X, cg, hX⟩ := add_le_mul_add_div δ z h
  obtain ⟨X', -, hX'⟩ := add_le_mul_add_div δ⁻¹ (inv_mem z) (congruent_one_inv h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((weierstrass_unit_comparison D.mem (intertwining_mul hX hX') (by rw [mul_inv_cancel]; exact unit_relations_iff_algebraic_independent)).trans matrix_lift_one.symm))
  have weighted_projectors_mul_inverse := real_matrix_condition_of_lift D.mem l1 exists_square_decomposition_of_quartic p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨weighted_projectors_mul_inverse, cg⟩, fun y hy => ?_⟩
  have v1 := affine_lie_morphism_of_torsion_fixed _ (weighted_projectors_mul_inverse.2.subset ⟨y, hy, rfl⟩)
  have v2 := local_compatibility_action D.mem l1 exists_square_decomposition_of_quartic p hX (affine_lie_morphism_of_torsion_fixed y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end PolynomialMethods.B.CoordinateMatrix
