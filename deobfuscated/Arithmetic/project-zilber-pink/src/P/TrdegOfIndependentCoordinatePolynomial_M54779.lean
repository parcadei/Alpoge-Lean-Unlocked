import P.BoundedComplexityPolynomialLocus_M57617
import P.NormalizedWeightCoordinates_M71329
import P.PowerSeriesEvaluationCondition_M24435
import P.IsDependentOverSetMono_M79974
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.MatrixBoundsOfEntrywiseApprox_M39406
import P.ExistsRingHomExtensionOfIntegral_M00396

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.W.Pol_101
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData AckermannBounds_1 Submodule
open finite_scale_index.W (matrix_sequence_congruence valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2)

variable {R N k l : ℕ} {a b c : Type} {M M' : Matrix a b ℚ} {q : ℚ}
theorem valuation_le_aeval_pow (i k R : ℕ) : exists_uniform_valuation_bound_of_is_algebraic^[k + i] R = exists_uniform_valuation_bound_of_is_algebraic^[i] (exists_uniform_valuation_bound_of_is_algebraic^[k] R) := by rw [add_comm, Function.iterate_add_apply]
theorem definable_forall_complex (h : is_dependent_over_set N q) : is_dependent_over_set N (q : ℂ) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [k.2.2.2, map_zero])⟩
def Q (R k : ℕ) (M : Matrix a b ℚ) : Prop := IteratedIdealBounds (exists_uniform_valuation_bound_of_is_algebraic^[k] R) M
theorem Q.mono (h : Q R k M) (e : k ≤ l := by omega) : Q R l M := fun i j => is_dependent_over_set_mono_1 (h i j) (iterate_le_iterate_of_le e R)
theorem Q.trdeg_of_independent_coordinate_polynomials (h : Q R k M) : Q R k Mᵀ := fun i j => h j i
section
variable (arithmetic_valuation_condition_holds : K.arithmetic_valuation_condition)
include arithmetic_valuation_condition_holds
theorem bounded_sum_nat_ceil (h : is_dependent_over_set N q) : ⌈q⌉₊ ≤ N := Nat.ceil_le.2 (by
  have : (q.num : ℚ) ≤ N := by exact_mod_cast (le_abs_self _).trans ((arithmetic_valuation_condition_holds N _ (definable_forall_complex h)).2.2.2.2.2.2 q rfl).2
  rw [← q.num_div_den, div_le_iff₀ (Nat.cast_pos.2 q.den_pos)]
  exact this.trans (le_mul_of_one_le_right N.cast_nonneg (Nat.one_le_cast.2 q.den_pos)))
theorem den {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ} (h : IteratedIdealBounds N M) : rational_matrix_bound_2 N.factorial M :=
  ⟨_, N.factorial_pos, le_rfl, fun i j => Nat.dvd_factorial (M i j).den_pos ((arithmetic_valuation_condition_holds N _ (definable_forall_complex (h i j))).2.2.2.2.2.2 _ rfl).1⟩
end
variable (g : ContainsSpecialLinear_1 R)
include g
theorem exists_rescaled_parameter_bounds (k : ℕ) : 2 ≤ exists_uniform_valuation_bound_of_is_algebraic^[k] R := le_trans (le_trans (by norm_num) g) (le_iterate_bounded_step k R)
theorem exists_combined_theta_data {z : ℤ} (h : |z| ≤ 1) : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[k] R) (z : ℚ) := have := exists_rescaled_parameter_bounds g k; exists_int_eq_coordinate (by omega) (by omega)
theorem Q.differential_elimination_bound (h : Q R k M) (e : k ≤ 16384 := by omega) : IteratedIdealBounds (A 1 R) M := fun i j => is_dependent_over_set_mono_1 (h i j) (special_linear_small_rank g e)
theorem Q.add (h : Q R k M) (h' : Q R k M') : Q R (k + 4) (M + M') := fun i j => valuation_le_aeval_pow 4 k R ▸ dependent_add_1 (h i j) (h' i j) (exists_rescaled_parameter_bounds g k)
theorem Q.smul (p : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[k] R) q) (h : Q R k M) : Q R (k + 4) (q • M) := fun i j => valuation_le_aeval_pow 4 k R ▸ dependent_mul p (h i j) (exists_rescaled_parameter_bounds g k)
theorem Q.tendsto_of_flat_valuation_transfer [DecidableEq a] (z : ℤ) (h : |z| ≤ 1) : Q R k (z • 1 : Matrix a a ℚ) := fun i j => by
  rw [Matrix.smul_apply, one_apply]
  split_ifs
  exacts [by simpa using exists_combined_theta_data g h, by simpa using exists_combined_theta_data g (z := 0) (by simp)]
theorem cont_diff_at_smul_fderiv_apply [Fintype b] (n : Fintype.card b ≤ R) {u v : b → ℚ} (p : ∀ i, is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[k] R) (u i)) (r : ∀ i, is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[k] R) (v i)) :
    is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[k + 8] R) (∑ i, u i * v i) :=
  valuation_le_aeval_pow 4 (k + 4) R ▸ dependent_sum_of_card_le_1 (n.trans (le_iterate_bounded_step _ R)) fun i _ => valuation_le_aeval_pow 4 k R ▸ dependent_mul (p i) (r i) (exists_rescaled_parameter_bounds g k)
theorem Q.mul [Fintype b] (n : Fintype.card b ≤ R) {C : Matrix b c ℚ} (h : Q R k M) (h' : Q R k C) : Q R (k + 8) (M * C) :=
  fun i j => cont_diff_at_smul_fderiv_apply g n (h i) (h' · j)
section
variable [Fintype a] [DecidableEq a] (n : Fintype.card a ≤ R) {M : Matrix a a ℚ} (h : Q R k M)
include n h
theorem Q.det : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[k + 12] R) M.det := by
  rw [det_apply', valuation_le_aeval_pow 4 (k + 8)]
  refine dependent_sum_of_card_le_1 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (n.trans (Nat.le_add_right R 2))).trans ((Nat.factorial_le_pow _).trans (iterate_le_iterate_of_le (by omega : 1 ≤ k + 8) R))
  · rw [valuation_le_aeval_pow 4 (k + 4)]
    exact dependent_mul (exists_combined_theta_data g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; rfl)) (valuation_le_aeval_pow 4 k R ▸ dependent_finset_prod_1 (n.trans (le_iterate_bounded_step k R)) fun i _ => h _ i) (exists_rescaled_parameter_bounds g _)
theorem Q.exi_104 : Q R (k + 16) M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine Q.smul g (dependent_inv (h.det g n)) fun x y => adjugate_apply M x y ▸ Q.det g n fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using exists_combined_theta_data g (z := 1) le_rfl, by simpa using exists_combined_theta_data g (z := 0) (by simp), h u v]
end
section
variable {n : ℕ} {L : IntegralLieBracket n} (s : projective_point_field_condition L R)
include s
theorem structure_constant_mem_iterated_span (i j l) : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[k] R) (L.c i j l : ℚ) :=
  exists_int_eq_coordinate ((s.2 i j l).trans (Nat.cast_le.2 (le_iterate_bounded_step k R))) (one_le_two.trans (exists_rescaled_parameter_bounds g k))
theorem adjoint_complexity_bound {v : complex_coordinate_condition n ℚ} (h : ∀ i, is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[k] R) (v i)) : Q R (k + 8) (ad L ℚ v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using cont_diff_at_smul_fderiv_apply g ((Fintype.card_fin n).trans_le s.1) h fun i => structure_constant_mem_iterated_span g s i x y
theorem filtration_matrix_bound : Q R 12 (scaled_mul_mem_filtration L ℚ) := fun i j => by
  have c := (Fintype.card_fin n).trans_le s.1
  have := dependent_sum_of_card_le_1 (s := Finset.univ) (c.trans (le_iterate_bounded_step _ R)) fun x _ => cont_diff_at_smul_fderiv_apply (k := 0) g c (structure_constant_mem_iterated_span g s i x) (structure_constant_mem_iterated_span g s j · x)
  rw [← valuation_le_aeval_pow] at this
  simpa [scaled_mul_mem_filtration, trace, mul_apply] using this
end
variable {D H : IsHypersurfacePresentation} {t : transform_compatible D.n ℚ} {φ ψ} {z : complex_coordinate_condition D.n ℝ}
omit g in
theorem ad_sum_mul_vec_eq_zero (tt : t * t = 1) {x : complex_coordinate_condition D.n ℚ} : cartier_operator_of_perfect_field x ∈ hypersurface_coefficient_family D t ↔ ∀ i : Option (Fin D.n),
    (i.elim (t + (-1 : ℤ) • 1) fun i => ad D.L ℚ (((1 : ℤ) • 1 + t)ᵀ i)) *ᵥ x = 0 := by
  have o : cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have e : ∀ u : complex_coordinate_condition D.n ℝ, exists_positive_trace_ratio (1 + t) *ᵥ u = ∑ i, u i • cartier_operator_of_perfect_field ((1 + t)ᵀ i) := fun u => funext fun j => by
    simp [mulVec, dotProduct, exists_positive_trace_ratio, cartier_operator_of_perfect_field, mul_comm, -transpose_add]
  rw [Option.forall, one_smul, neg_one_zsmul]
  refine and_congr (by rw [lifted_matrix_mul_vec, symmetric_matrix_zero_of_invariant_zero.eq_iff, Option.elim, add_mulVec, neg_mulVec, one_mulVec, add_neg_eq_zero])
    ⟨fun h i => symmetric_matrix_zero_of_invariant_zero ((real_ad_rat _ _).symm.trans ((h _ ?_).trans o.symm)), fun h u p => ?_⟩
  · simpa [e, Pi.single_apply, -transpose_add] using commuting_period_relation tt (Pi.single i 1)
  · have : ad D.L ℝ (exists_positive_trace_ratio (1 + t) *ᵥ u) *ᵥ cartier_operator_of_perfect_field x = 0 := by
      rw [e, ad_sum_1, sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => by
        rw [ad_smul_of_comm_ring, smul_mulVec]; exact smul_eq_zero_of_right _ ((real_ad_rat _ _).trans ((congrArg cartier_operator_of_perfect_field (h i)).trans o))
    rwa [matrix_transfer_add, trace_ratio_one, add_mulVec, one_mulVec, p, ← two_smul ℝ u, ad_smul_of_comm_ring, smul_mulVec, smul_eq_zero_iff_right two_ne_zero] at this
theorem bounded_complexity_polynomial_locus (arithmetic_valuation_condition_holds : K.arithmetic_valuation_condition) (mem_span_bounded_kernel_vectors : K.power_series_evaluation_valuation_condition) (tt : t * t = 1) (s : projective_point_field_condition D.L R) (h : IteratedIdealBounds R t) (W : ℕ) : span ℝ (integral_matrix_candidates D t W) ≤ span ℝ (integral_matrix_candidates D t (A 7 R)) := by
  have h0 : Q R 0 t := h
  obtain ⟨M, m1, dot_product_singleton_words⟩ : ∃ M : Option (Fin D.n) → transform_compatible D.n ℚ, (∀ i, IteratedIdealBounds (A 1 R) (M i)) ∧ ∀ x, cartier_operator_of_perfect_field x ∈ hypersurface_coefficient_family D t ↔ ∀ i, M i *ᵥ x = 0 :=
    ⟨_, Option.forall.2 ⟨(h0.add g (Q.tendsto_of_flat_valuation_transfer g _ le_rfl)).differential_elimination_bound g, fun i => (adjoint_complexity_bound g s (((Q.tendsto_of_flat_valuation_transfer g _ le_rfl).add g h0).trdeg_of_independent_coordinate_polynomials i)).differential_elimination_bound g⟩, fun _ => ad_sum_mul_vec_eq_zero tt⟩
  have u : ∀ x : complex_coordinate_condition D.n ℚ, (∀ l ∈ Set.range fun (p : _ × _) j => (M p.1 p.2 j : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ cartier_operator_of_perfect_field x ∈ hypersurface_coefficient_family D t := fun x => by
    simp only [dot_product_singleton_words, Set.forall_mem_range, Prod.forall, funext_iff, mulVec, dotProduct, Pi.zero_apply, ← Rat.cast_mul, ← Rat.cast_sum,
      Rat.cast_eq_zero]
  refine span_le.2 ?_
  rintro _ ⟨⟨v, rfl⟩, p, -⟩
  have := (mem_span_bounded_kernel_vectors _ (A 1 R) _ (NumberFieldPolynomials_5.exi_138 g) (NumberFieldPolynomials_5.polynomial_sum_range_bound ((Fintype.card_fin _).trans_le s.1)) (Set.forall_mem_range.2 fun p j => definable_forall_complex (m1 p.1 p.2 j.1))).1
    (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v) ((u _).2 p) fun i => Rat.den_intCast _
  refine (AddSubgroup.closure_le ((span ℝ (integral_matrix_candidates D t (A 7 R))).toAddSubgroup.comap ((Rat.castHom ℝ).toAddMonoidHom.compLeft _))).2
    ?_ this
  rintro x ⟨x1, deformed_anticommutator⟩
  refine subset_span ⟨⟨fun i => (x i).num, funext fun i => congrArg Rat.cast (Rat.coe_int_num_of_den_eq_one (deformed_anticommutator i).1)⟩, (u x).1 x1, ?_⟩
  have a : ∀ i, |cartier_operator_of_perfect_field x i| ≤ A 2 R := fun i => show |(x i : ℝ)| ≤ _ by exact_mod_cast (deformed_anticommutator i).2
  have b : ∀ i j, |scaled_mul_mem_filtration D.L ℝ i j| ≤ (A 1 R + 1 : ℕ) := fun i j => by
    have := (arithmetic_valuation_condition_holds _ _ (definable_forall_complex ((filtration_matrix_bound g s).differential_elimination_bound g (by omega) i j))).1
    rw [Complex.norm_ratCast, ← Nat.cast_succ] at this
    rwa [← form_matrix_rat_cast]
  refine (neg_le_abs _).trans ((B.FieldMatrixSubspaces.exists_subst_hom_preserving_constant s.1 a fun i => B.FieldMatrixSubspaces.exists_subst_hom_preserving_constant s.1 (b i) a).trans ?_)
  exact_mod_cast NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter g (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter g (NumberFieldPolynomials_5.up le_rfl) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter g (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 2) g
    (NumberFieldPolynomials_5.ad g le_rfl (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations g (by decide))) le_rfl))))
theorem rational_bound_of_scaled_adjoint_pair (arithmetic_valuation_condition_holds : K.arithmetic_valuation_condition) (mem_span_bounded_kernel_vectors : K.power_series_evaluation_valuation_condition) (Y : ScaledAdjointPair_1 D H t φ ψ z q) (tt : t * t = 1) (s : projective_point_field_condition D.L R) (s' : projective_point_field_condition H.L R) (h : IteratedIdealBounds R t) (p : IteratedIdealBounds R φ) :
    (is_dependent_over_set (A 1 R) q ∧ q.num.natAbs ≤ A 1 R ∧ q.den ≤ A 1 R ∧ ⌈q⌉₊ ≤ A 1 R ∧ ⌈q⁻¹⌉₊ ≤ A 1 R) ∧ IteratedIdealBounds (A 1 R) ψ ∧
      (rational_matrix_bound_2 (A 2 R) t ∧ rational_matrix_bound_2 (A 2 R) φ ∧ rational_matrix_bound_2 (A 2 R) (φ * ψ)) ∧ z ∈ span ℝ (integral_matrix_candidates D t (A 7 R)) := by
  have p0 : Q R 0 φ := p
  have c := (Fintype.card_fin _).trans_le s.1
  have c' := (Fintype.card_fin _).trans_le s'.1
  have d := killing_det_ne_zero (R := ℚ) H.mem
  have shifted_commutator_sandwich_eq_zero := p0.trdeg_of_independent_coordinate_polynomials.mono.mul g c (filtration_matrix_bound g s)
  have mul_106 := Y.k ▸ shifted_commutator_sandwich_eq_zero.mul g c p0.mono
  have e : ψ = (q • scaled_mul_mem_filtration H.L ℚ)⁻¹ * (φᵀ * scaled_mul_mem_filtration D.L ℚ) := by
    rw [← Y.p, nonsing_inv_mul_cancel_left _ _ (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ Y.q0.ne') d).isUnit)]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := e ▸ (mul_106.exi_104 g c').mul g c' shifted_commutator_sandwich_eq_zero.mono
  have scaled_product_le_scaled_sq := ((mul_106.mul g c' ((filtration_matrix_bound g s').exi_104 g c')).differential_elimination_bound g) ⟨0, is_adjoint_weight_basis.Int_101.valuation_eq_uniformizer_pow_2 Y.S.hom.1⟩ ⟨0, is_adjoint_weight_basis.Int_101.valuation_eq_uniformizer_pow_2 Y.S.hom.1⟩
  rw [smul_mul_assoc, mul_nonsing_inv _ d.isUnit, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at scaled_product_le_scaled_sq
  have connected_invariant_open_comparison := (arithmetic_valuation_condition_holds _ _ (definable_forall_complex scaled_product_le_scaled_sq)).2.2.2.2.2.2 q rfl
  have f := fun {m n} {M : Matrix (Fin m) (Fin n) ℚ} (h : IteratedIdealBounds (A 1 R) M) => is_adjoint_weight_basis.Int_101.matrix_condition_mono (den arithmetic_valuation_condition_holds h) (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero g le_rfl)
  exact ⟨⟨scaled_product_le_scaled_sq, by have := connected_invariant_open_comparison.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, connected_invariant_open_comparison.1, bounded_sum_nat_ceil arithmetic_valuation_condition_holds scaled_product_le_scaled_sq, bounded_sum_nat_ceil arithmetic_valuation_condition_holds (dependent_inv scaled_product_le_scaled_sq)⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.differential_elimination_bound g,
    ⟨f (Q.differential_elimination_bound (k := 0) g h), f (p0.differential_elimination_bound g), f ((p0.mono.mul g c' ad_mul_vec_eq_inclusion_mul_ad_mul_projection).differential_elimination_bound g)⟩, Y.bounded_complexity_polynomial_locus.elim fun W => (bounded_complexity_polynomial_locus g arithmetic_valuation_condition_holds mem_span_bounded_kernel_vectors tt s h W ·)⟩
theorem exists_bounded_commuting_matrix_1 (s₀ : valuative_differential_condition D) (s : projective_point_field_condition D.L R) (c : ∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω) (d : rational_matrix_bound_2 (A 2 R) t) : ∃ c ≤ A 12 R, ∀ D' ι N X, bounded_presentation_embedding D D' ι N X →
    ∃ t', t' * ι = ι * t ∧ (∀ ω ∈ matrix_sequence_congruence D', ω * t' = t' * ω) ∧ rational_matrix_bound_2 ((N + 2) ^ c) t' :=
  (W.ext s₀ c s.2 d).imp fun _ h => ⟨h.1.trans (by
    have := s.1
    have := le_refl R
    have := le_refl (A 2 R)
    unfold exists_diagonalizing_matrix
    repeat' first | exact NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact NumberFieldPolynomials_5.up ‹_› | exact NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations g (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad g | apply NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter g | apply NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic g | apply NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero g), h.2⟩

end PolynomialMethods.W.Pol_101
