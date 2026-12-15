import P.WeightedIrreducibilityBounds_M10298
import P.ExistsResidueSpecialization_M70614
set_option autoImplicit false

open CanonicalHeights_1.PolynomialAbsoluteValue in
theorem CanonicalHeights_1.P.coordinatewise_dependence_pair (ex : CanonicalHeights_1.irreducibility_number_field_prime_condition) : CanonicalHeights_1.prime_decomposition_property := by
  intro ι Z _ y S p v r k a t g z z' P P' ϖ I norm_bound_operator_action frame_residual hS d d' sp hP h0 h1 cl fr
  have nonarchimedean_sum_le_one_mul := norm_bound_operator_action.2.1
  obtain ⟨θ, h_exists_95, ξ, h_loc_14430, h⟩ := exists_nonarchimedean_product_approximation nonarchimedean_sum_le_one_mul (fif_100 t y) P P' hP (exists_nonzero_family_member frame_residual t) (Sum.elim z z') h0 h1
  have q := fun i => h (.inl i) _ _ rfl rfl
  have q' := fun i => h (.inr i) _ _ rfl rfl
  simp only [Sum.elim_inl, Sum.elim_inr] at q q'
  have u : ∀ i, z i ∈ S ∧ (θ ^ a) (z i) ≠ 0 := fun i => ⟨(hS i).1, pow_ne_zero a (q i).1⟩
  have u' : ∀ i, z' i ∈ S ∧ (θ ^ a) (z' i) ≠ 0 := fun i => ⟨(hS i).2, pow_ne_zero a (q' i).1⟩
  obtain ⟨M, T, inj, e⟩ := evaluation_matrix_span_condition frame_residual u d sp (exists_nonzero_theta_product h_exists_95 a) (exists_nonzero_theta_product h_loc_14430 a)
  have w : ∀ x, v ((ξ ^ a) x / (θ ^ a) x) = v (ξ x / θ x) ^ a := fun x => by
    rw [Pi.pow_apply, Pi.pow_apply, ← div_pow, map_pow]
  have p0 := v.pos h0
  have exi_122 := pow_pos p0 a
  have lo : ∀ i, v ϖ ^ a ≤ v ((ξ ^ a) (z i) / (θ ^ a) (z i)) := fun i => by
    rw [w]
    exact pow_le_pow_left₀ p0.le (q i).2.1 a
  have f := ex v r (CanonicalHeights_1.exi_111 k y S) _ _ M T _ _ ((v ϖ ^ a) ^ (r - I.card)) ((v ϖ ^ a) ^ CanonicalHeights_1.exi_111 k y S) d d' inj
    (fun i => v.pos_iff.1 (exi_122.trans_le (lo i))) (e z u) (e z' u') (pow_pos exi_122 _) fun J blo_104 =>
      ⟨prod_map_permuted_ratio exi_122.le (pow_le_one₀ p0.le h1.le) lo (fun i m => by
        have is_compatible_lie_extension := mul_pos (ana_101 (v := v) (fr i m).1) (ana_101 (v := v) (fr i m).2.1)
        rw [w]
        exact one_le_pow₀ ((q i).2.2.2 is_compatible_lie_extension (nonproportional_of_distinct_unit_residues is_compatible_lie_extension (fr i m).2.2))) J, by
        rw [← blo_104, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => by
          rw [w]
          exact pow_le_pow_left₀ (v.nonneg _) ((q' i).2.2.1 (cl i)) a⟩
  have c : I.card ≤ r := I.card_le_univ.trans_eq (Fintype.card_fin r)
  rw [CanonicalHeights_1.wt, if_pos nonarchimedean_sum_le_one_mul, Real.log_one] at f
  simp only [Real.log_pow, Nat.cast_sub c] at f
  linarith
