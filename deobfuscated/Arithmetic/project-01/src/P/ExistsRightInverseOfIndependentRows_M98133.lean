import P.WeightedPhaseMem_M28003
import P.SkewPairingOfTendsto_M62452

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix is_dependent_over_set

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : V (Fin h)}

theorem scaled_product_identity (hW : Adj_101 W) (r₀ : r ≠ 0) : ∃ c : FiniteRelationWitnesses (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → V (Fin h)) B δ, ∑ j, A j = r • B → ∑ j, β j = r • δ →
      (r : ℂ) ^ h * ∏ j, trdeg_of_independent_coordinate_polynomials 1 (β j) (EvenAutomorphicFunctionConditions W) (A j) =
        ∑ b, ex (c b) * ex ((-r : ℤ) * sym (field_range_le_of_ratios_generate b) δ) * ∏ j, trdeg_of_independent_coordinate_polynomials 1 (β j - δ + field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions W) (A j - B) := by
  obtain ⟨c, hc⟩ := (automorphic_norm_of_orbit_approximation hW r₀).exists_shift_norm_prod_ge
  have dense : DenseRange (chain_of_injective_reindexing : auxiliary_index_type (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  have cont := hW.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound
  have real (a : Fin (2 * r) → V (Fin h)) : (r : ℂ) ^ h * ∏ i, EvenAutomorphicFunctionConditions W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (field_range_le_of_ratios_generate b) (∑ j, a j)) * ∏ i, EvenAutomorphicFunctionConditions W (a i + field_range_le_of_ratios_generate b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold ex sym
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (chain_of_injective_reindexing : auxiliary_index_type (Fin h) → V (Fin h)) reindex_add
    have sum : chain_of_injective_reindexing (∑ j, a j) = ∑ j, chain_of_injective_reindexing (a j) := map_sum ρ _ _
    have sub (u v) : chain_of_injective_reindexing (u - v) = chain_of_injective_reindexing u - chain_of_injective_reindexing v := map_sub ρ u v
    have form (u v : auxiliary_index_type (Fin h)) : ((auxiliary_polynomial_substitution_1 u v : ℚ) : ℂ) = sym (chain_of_injective_reindexing u) (chain_of_injective_reindexing v) := by rw [sym_reindex_eq_substitution, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, reindex_smul_1, sum, reindex_add, coordinate_slice_range_eq, Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ blo_104 A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq blo_104).symm
  have s₁ (A : J → V (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, blo_104]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => EvenAutomorphicFunctionConditions W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j => EvenAutomorphicFunctionConditions W (A j - B + (β j - δ) + field_range_le_of_ratios_generate (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [trdeg_of_independent_coordinate_polynomials, Finset.prod_mul_distrib, ← ex_sum, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add, ← determinant_product_equations_add]
  congr 2
  let σ := LinearMap.mk₂ ℝ (sym : V (Fin h) → _) sym_add_left_2 (fun t a b => sym_smul_left a b t) sym_add_right_1
    fun t a b => sym_smul_right_2 a b t
  have : ∑ j, σ (β j) (A j) + σ (field_range_le_of_ratios_generate b) ((r : ℝ) • -(B + δ)) = -r * σ (field_range_le_of_ratios_generate b) δ + ∑ j, σ (β j - δ + field_range_le_of_ratios_generate b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul, map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, blo_104]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def period_torsion_hom (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ V (Fin h) :=
  .mk' (torsion_card_le_degree_pow k) fun a b => by rw [torsion_card_le_degree_pow, weierstrass_p_add, smul_add, torsion_card_le_degree_pow, torsion_card_le_degree_pow]

theorem torsion_value_scale_cancel (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) : torsion_card_le_degree_pow (r * k) (k • l) = torsion_card_le_degree_pow r l := by
  rw [torsion_card_le_degree_pow, ← natCast_zsmul, period_pair_smul_1, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), torsion_card_le_degree_pow]

theorem period_lattice_term_neg (l) : period_lattice_term W κ k (-z) l = period_lattice_term W κ k z (-l) := by
  rw [period_lattice_term, period_lattice_term, show torsion_card_le_degree_pow k (-l) = -torsion_card_le_degree_pow k l from map_neg (period_torsion_hom h k) l, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials,
    ← automorphic_norm_neg, neg_add, neg_neg, sym_skew, sym_neg_left, sym_neg_left, neg_neg, sym_skew]

namespace period_subring_compatibility

theorem exists_right_inverse_of_independent_rows (b : period_subring_compatibility r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * period_lattice_term W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ := b.exists_commuting_lattice_unit (x := torsion_card_le_degree_pow (r * k) l) (admissible_period_inv_smul (is_rat_lattice_embedding l) (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [period_lattice_term, show torsion_card_le_degree_pow _ (l + k • p) = torsion_card_le_degree_pow _ l + torsion_card_le_degree_pow _ (k • p) from map_add (period_torsion_hom h _) _ _,
    torsion_value_scale_cancel k₀, trdeg_of_independent_coordinate_polynomials, sym_zero_1, zero_add]
  simpa [ex_zero_2] using e

theorem weighted_matrix_balance_identity (b : period_subring_compatibility r W κ R) (hW : Adj_101 W) (r₀ : r ≠ 0) (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → V (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i, m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : FiniteRelationWitnesses (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, period_lattice_term W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i, period_lattice_term W κ (r * k) (A i - B) (l i - d + k • up c) ^ m i := by
  obtain ⟨c, hc⟩ := scaled_product_identity hW r₀
  let t := period_torsion_hom h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : FiniteRelationWitnesses (Fin h) r) (i) : torsion_card_le_degree_pow (r * k) (l i - d + k • up c) = t (l i) - t d + field_range_le_of_ratios_generate c := by
    rw [integral_generator_mod_prime, ← map_sub, ← torsion_card_le_degree_pow, ← show t (k • up c) = _ from torsion_value_scale_cancel k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a => mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.exp_int_mul_sym_mem (exists_equivariant_coordinate_algebra_1 a)
    (admissible_period_inv_smul (is_rat_lattice_embedding d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [period_lattice_term, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i, κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end period_subring_compatibility

end NumberFieldEmbeddings_1
