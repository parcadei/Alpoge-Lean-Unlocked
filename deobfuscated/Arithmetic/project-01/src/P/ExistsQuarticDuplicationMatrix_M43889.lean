import P.FiniteRelationWitnesses_M99403
import P.IsIntegralOfPrimeLocalTests_M74939

set_option autoImplicit false

open MvPolynomial Module SmoothHypersurfaces_1.AdjointGeneratingTriple

namespace SmoothHypersurfaces_1.EffectiveForm_1
namespace complex_submonoid

theorem elliptic_relation_descent (n d : ℕ) : (bounded_family_indices n d).card ≤ (d + 1) ^ n := by
  have h := Finset.card_le_card_of_injOn (s := bounded_family_indices n d) (t := Fintype.piFinset fun _ : Fin n => Finset.range (d + 1))
    (fun α => (α : Fin n → ℕ)) (fun α hα => by
      have h1 := (Finset.mem_finsuppAntidiag.1 (Finset.mem_coe.1 hα)).1
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
      rw [← h1]
      exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    fun α _ β _ h => DFunLike.coe_injective h
  rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin] at h

theorem absolute_value_comparison_of_extension_tests {n m : ℕ} {P : GeneratedDegreeBound n} (hP : P.IsHomogeneous m) {B : ℝ} (constantZero_1 : 0 ≤ B) (hB : ∀ α, ‖P.coeff α‖ ≤ B)
    {x : Fin n → ℂ} (hx : ∀ a, ‖x a‖ ≤ 1) : ‖eval x P‖ ≤ ((m + 1) ^ n : ℕ) * B := by
  rw [eval_eq']
  have h1 : ‖∑ α ∈ P.support, P.coeff α * ∏ i, x i ^ α i‖ ≤ ∑ _α ∈ P.support, B := by
    refine norm_sum_le_of_le _ fun α _ => ?_
    rw [norm_mul, norm_prod]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB α)
    refine (Finset.prod_induction _ (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) ⟨zero_le_one, le_rfl⟩
      fun i _ => ⟨norm_nonneg _, ?_⟩).2
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx i)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (Finset.card_le_card fun α hα => ?_) (elliptic_relation_descent n m))) constantZero_1)
  have : ∑ i, α i = m := by
    rw [← hP (mem_support_iff.1 hα), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  exact Finset.mem_finsuppAntidiag.2 ⟨this, Finset.subset_univ _⟩

theorem low (rel_index_eq_map_mul_ker : polynomial_size_local_condition) {n d D : ℕ} (e : IntegralPolynomialTests n d) {L : Type} [Field L] [CharZero L] {F : MvPolynomial (Fin n) L}
    (hom : F.IsHomogeneous d) (poly_prime_of_valuation_test : ∀ ψ, IsIntegral ℤ (val F ψ)) (padic_field_derivation : 0 < D) {l : Fin e.s} {z : L} (sum_imaginary_smul_eq : IsIntegral ℤ z)
    (hz : (D : L) = val F (e.φ l) * z) (O : ValuationSubring L) : valuation_coefficient_bound O D F := by
  rintro x mem_valuation_subring ⟨i, hi⟩
  have io : ∀ y : L, IsIntegral ℤ y → y ∈ O := fun y h =>
    (rel_index_eq_map_mul_ker.1 L 1 y one_pos).2 ⟨0, by rwa [pow_zero, one_mul]⟩ O (by rw [Nat.cast_one, map_one])
  have q := congrArg (fun P => O.valuation (eval x P)) (e.cert L F hom l i)
  simp only [map_mul, map_pow, eval_C, eval_X, hi, one_pow, mul_one, map_sum] at q
  by_contra g
  have s := O.valuation.map_sum_lt (s := Finset.univ)
    (f := fun j => eval x (map (val F) (e.G l i j)) * eval x (pderiv j F))
    ((_root_.map_ne_zero O.valuation).2 (Nat.cast_ne_zero.2 padic_field_derivation.ne' : (D : L) ≠ 0)) fun j _ => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
        (eval_mem (fun a _ => by rw [coeff_map]; exact io _ (poly_prime_of_valuation_test _)) mem_valuation_subring))).trans_lt (not_le.1 fun a => g ⟨j, a⟩)
  rw [← q, hz, map_mul] at s
  exact s.not_ge (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (io z sum_imaginary_smul_eq)))

theorem matrix_bound_of_compatible_representation {n d r : ℕ} (d2 : 2 ≤ d) (e : IntegralPolynomialTests n d) {P : GeneratedDegreeBound n} (hom : P.IsHomogeneous d) {B T : ℝ} (vector_submodule_of_matrix : 1 ≤ B)
    (co : ∀ α, ‖P.coeff α‖ ≤ B) {l : Fin e.s}
    (h₂ : ∀ i j (x : Fin n → ℂ), (∀ a, ‖x a‖ ≤ 1) → ‖eval x (map (val P) (e.G l i j))‖ ≤ B)
    (hD : 1 ≤ ‖val P (e.φ l)‖ * B ^ r) (hT : (n + 1) * B ^ (r + 1) ≤ T) : degree_height_condition d T P := by
  have constantZero_1 : 0 ≤ B := zero_le_one.trans vector_submodule_of_matrix
  have h_mem_113 : B ^ (r + 1) ≤ (n + 1) * B ^ (r + 1) :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have adjoint_relation_of_local_coordinates : 0 ≤ T := le_trans (by positivity) hT
  refine ⟨fun α => (co α).trans ((le_self_pow₀ vector_submodule_of_matrix r.succ_ne_zero).trans (h_mem_113.trans hT)),
    prime_factors_at_chart (fun j => hom.pderiv) (by omega) adjoint_relation_of_local_coordinates fun x i x1 hermitian_pairing_eq_twice_norm_sq => ?_⟩
  have q := congrArg (eval x) (e.cert ℂ P hom l i)
  simp only [map_mul, map_pow, eval_C, eval_X, hermitian_pairing_eq_twice_norm_sq, one_pow, mul_one, map_sum] at q
  have s : ‖val P (e.φ l)‖ ≤ ∑ _j : Fin n, B * ‖fun j => eval x (pderiv j P)‖ := by
    rw [q]
    refine norm_sum_le_of_le _ fun j _ => (norm_mul_le _ _).trans (mul_le_mul (h₂ i j x x1) ?_ (norm_nonneg _) constantZero_1)
    exact norm_le_pi_norm (fun j => eval x (pderiv j P)) j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  refine hD.trans ((mul_le_mul_of_nonneg_right s (by positivity)).trans ?_)
  have t0 := mul_nonneg (pow_nonneg constantZero_1 (r + 1)) (norm_nonneg fun j => eval x (pderiv j P))
  rw [pow_succ] at t0 ⊢
  linarith

theorem exists_quartic_duplication_matrix (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (rel_index_eq_map_mul_ker : polynomial_size_local_condition) {n d c : ℕ} (d2 : 2 ≤ d) (e : IntegralPolynomialTests n d) (c0 : 1 ≤ c)
    (h : ∀ (P : GeneratedDegreeBound n) (M : ℝ), 1 ≤ M → (∀ α, ‖P.coeff α‖ ≤ M) → ∀ l, ‖val P (e.φ l)‖ ≤ c * M ^ c ∧
      ∀ i j (x : Fin n → ℂ), (∀ a, ‖x a‖ ≤ 1) → ‖eval x (map (val P) (e.G l i j))‖ ≤ c * M ^ c)
    {L : Type} [Field L] [NumberField L] (F : MvPolynomial (Fin n) L) {H M T : ℝ} (H1 : 1 ≤ H)
    (hM : M = H ^ ((bounded_family_indices n d).card * d + 1)) (hT : (n + 1) * (c * M ^ c) ^ (finrank ℚ L + 1) ≤ T)
    (hom : F.IsHomogeneous d) (cont_diff_at_smul_fderiv_apply : IsSmoothForm_1 F) (sz : ∀ α, Pol_100 H (F.coeff α)) :
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ T ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      SublatticeShiftAndTailConditions d D T (map (algebraMap L L') (C ((b : L) ^ d) * F)) := by
  obtain ⟨b, exi_122, evr_100, blm_100⟩ := den (by omega) hom fun α => (sz α).1
  have FreeGradedGenerators : 1 ≤ M := hM ▸ one_le_pow₀ H1
  have admissible_weight : M ≤ c * M ^ c := by simpa using mono FreeGradedGenerators c0 c0
  have vector_submodule_of_matrix := FreeGradedGenerators.trans admissible_weight
  have h_mem_113 : (c * M ^ c) ^ (finrank ℚ L + 1) ≤ (n + 1) * (c * M ^ c) ^ (finrank ℚ L + 1) :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have u0 : (b : L) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 exi_122.ne')
  have co : ∀ (ι : L →+* ℂ) α, ‖(map ι (C ((b : L) ^ d) * F)).coeff α‖ ≤ M := fun ι α => by
    rw [coeff_map, coeff_C_mul, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, hM, pow_succ,
      pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ b.cast_nonneg evr_100 d) ((sz α).2 ι) (norm_nonneg _) (by positivity)
  have exists_bounded_lie_data_of_finite_index : IsSmoothForm_1 (C ((b : L) ^ d) * F) := fun k _ φ x a g => by
    have z := (_root_.map_ne_zero φ).2 u0
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, mul_eq_zero, z, false_or] at a g
    exact cont_diff_at_smul_fderiv_apply k φ x a g
  have it : ∀ α, IsIntegral ℤ ((C ((b : L) ^ d) * F).coeff α) := fun α => by rw [coeff_C_mul]; exact blm_100 α
  have hom' := hom.C_mul ((b : L) ^ d)
  refine ⟨b, ?_⟩
  generalize C ((b : L) ^ d) * F = F' at co exists_bounded_lie_data_of_finite_index it hom' ⊢
  obtain ⟨l, wei_121⟩ := e.ne L F' (Nat.cast_ne_zero.2 (by omega)) hom' exists_bounded_lie_data_of_finite_index
  have poly_prime_of_valuation_test : ∀ ψ, IsIntegral ℤ (val F' ψ) := fun ψ =>
    show eval₂ (Int.castRingHom L) (fun α => F'.coeff α) ψ ∈ integralClosure ℤ L from
      eval₂_mem (fun _ _ => intCast_mem _ _) it
  have homogeneous_eval_ne_zero_and_place := fun (B : Type) [CommRing B] (ι : L →+* B) => ((exists_subst_hom_preserving_constant n L F').2.2.2.2.2.1 B ι).2.2.2.1
  have exists_diagonalizing_matrix : ∀ ι : L →+* ℂ, ‖ι (val F' (e.φ l))‖ ≤ c * M ^ c := fun ι => by
    rw [← homogeneous_eval_ne_zero_and_place ℂ ι]
    exact (h _ M FreeGradedGenerators (co ι) l).1
  obtain ⟨D, padic_field_derivation, ⟨z, sum_imaginary_smul_eq, hz⟩, hD⟩ := isi_100 le_rfl (poly_prime_of_valuation_test _) wei_121 vector_submodule_of_matrix exists_diagonalizing_matrix
  refine ⟨D, exi_122, padic_field_derivation, ?_, fun L' _ _ => ⟨fun α => ?_, ?_, fun ι => ?_⟩⟩
  · obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
    refine (hD ι).trans (le_trans ?_ (h_mem_113.trans hT))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (exists_diagonalizing_matrix ι) (by positivity)
  · rw [coeff_map]
    exact map_isIntegral_int _ (it α)
  · haveI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
    refine low rel_index_eq_map_mul_ker e (hom'.map _) (fun ψ => ?_) padic_field_derivation (l := l) (map_isIntegral_int (algebraMap L L') sum_imaginary_smul_eq) ?_
    · rw [homogeneous_eval_ne_zero_and_place]
      exact map_isIntegral_int _ (poly_prime_of_valuation_test ψ)
    · rw [homogeneous_eval_ne_zero_and_place, ← map_mul, ← hz, map_natCast]
  · rw [map_map]
    refine matrix_bound_of_compatible_representation d2 e (hom'.map _) vector_submodule_of_matrix (fun α => (co _ α).trans admissible_weight) (l := l) (h _ M FreeGradedGenerators (co _) l).2 ?_ hT
    rw [homogeneous_eval_ne_zero_and_place]
    exact ((Nat.one_le_cast (α := ℝ)).2 padic_field_derivation).trans (hD _)

theorem top (block_diagonal_adjoint : dedekind_domain_arithmetic_condition_2) {n s c m k r : ℕ} {H : ℝ} (hr : 1 ≤ r) (H1 : 1 ≤ H) (hn : n ≤ s) (hk : k ≤ m) :
    (n + 1) * (c * (H ^ k) ^ c) ^ (r + 1) ≤ norm_sq_mul_pow_le_sum_of_squares (s + 1 + (c + m * c + 1 + 1 + (c + m * c + 1) + 1) + 1) r H := by
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have exi_122 : ∀ a, 0 ≤ norm_sq_mul_pow_le_sum_of_squares a r H := fun a => H0.trans (block_diagonal_adjoint a 0 r 0 0 H H hr H1).1
  have a1 : (H ^ k) ^ c ≤ norm_sq_mul_pow_le_sum_of_squares (m * c) r H := by
    have := (block_diagonal_adjoint 0 0 r 0 (m * c) H H hr H1).2.2.2.2.1
    rw [zero_add] at this
    refine le_trans ?_ this
    rw [← pow_mul]
    exact (pow_le_pow_right₀ H1 (Nat.mul_le_mul_right c hk)).trans (pow_le_pow_left₀ H0 (block_diagonal_adjoint 0 0 r 0 0 H H hr H1).1 _)
  have a2 : c * (H ^ k) ^ c ≤ norm_sq_mul_pow_le_sum_of_squares (c + m * c + 1) r H :=
    (mul_le_mul (block_diagonal_adjoint 0 0 r 0 c H H hr H1).2.1 a1 (by positivity) (exi_122 _)).trans (block_diagonal_adjoint c (m * c) r 0 0 H H hr H1).2.2.2.1
  generalize c + m * c + 1 = A at a2 ⊢
  have a3 : (c * (H ^ k) ^ c) ^ (r + 1) ≤ norm_sq_mul_pow_le_sum_of_squares (A + 1 + A + 1) r H := by
    refine (pow_le_pow_left₀ (by positivity) a2 _).trans ?_
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (block_diagonal_adjoint A 0 r 0 0 H H hr H1).2.2.2.2.2.1 (exi_122 _)).trans
      (block_diagonal_adjoint (A + 1) A r 0 0 H H hr H1).2.2.2.1
  have le_one_sub_inv_mul : (n : ℝ) + 1 ≤ norm_sq_mul_pow_le_sum_of_squares (s + 1) r H :=
    le_trans (by exact_mod_cast Nat.succ_le_succ hn) (block_diagonal_adjoint 0 0 r 0 (s + 1) H H hr H1).2.1
  exact (mul_le_mul le_one_sub_inv_mul a3 (by positivity) (exi_122 _)).trans (block_diagonal_adjoint (s + 1) (A + 1 + A + 1) r 0 0 H H hr H1).2.2.2.1

end complex_submonoid

open complex_submonoid in
theorem polynomial_condition_of_local_extension : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → bounded_integral_polynomial_tests → substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → ray_independence_condition := by
  rintro exists_map_of_projective_relations block_diagonal_adjoint ⟨a, ha, el⟩ exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ :=
    fun {f g} hf hg => ((exists_map_of_projective_relations f g).2 hf hg).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ :=
    fun {f g} hf hg => ((exists_map_of_projective_relations f g).2 hf hg).2.1
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ :=
    fun {f g} hf hg => ((exists_map_of_projective_relations f g).2 hf hg).2.2.1
  have one : Computable fun _ : ℕ => (1 : ℕ) := Computable.const 1
  have polynomial_bound_of_ideal_degree : Computable fun σ : ℕ => σ := Computable.id
  have hc : Computable fun σ => (a σ + 1) ^ σ * a σ := mu (exists_uniform_valuation_bound_of_is_algebraic (ad ha one) polynomial_bound_of_ideal_degree) ha
  have hm : Computable fun σ : ℕ => (σ + 1) ^ σ * σ + 1 := ad (mu (exists_uniform_valuation_bound_of_is_algebraic (ad polynomial_bound_of_ideal_degree one) polynomial_bound_of_ideal_degree) polynomial_bound_of_ideal_degree) one
  have hA := ad (ad hc (mu hm hc)) one
  refine ⟨_, ad (ad (ad polynomial_bound_of_ideal_degree one) (ad (ad (ad hA one) hA) one)) one, fun σ n hn d hd d2 L _ _ F H H1 hom cont_diff_at_smul_fderiv_apply sz => ?_⟩
  obtain ⟨e, lie_adjoint_matrix, integral_exponent_matrix, common_divisor_coordinates, antilinear_part_eq⟩ := el σ n hn d hd d2
  have p1 : 1 ≤ (a σ + 1) ^ σ := Nat.one_le_pow _ _ (by omega)
  have ac : a σ ≤ (a σ + 1) ^ σ * a σ := Nat.le_mul_of_pos_left _ p1
  have hk : (bounded_family_indices n d).card * d + 1 ≤ (σ + 1) ^ σ * σ + 1 := Nat.succ_le_succ (Nat.mul_le_mul ((elliptic_relation_descent n d).trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ hd) n).trans (Nat.pow_le_pow_right (by omega) hn))) hd)
  refine exists_quartic_duplication_matrix exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker d2 e (c := (a σ + 1) ^ σ * a σ) (by omega) (fun P M FreeGradedGenerators co l => ⟨?_, fun i j x hx => ?_⟩) F H1 rfl
    (top block_diagonal_adjoint finrank_pos H1 hn hk) hom cont_diff_at_smul_fderiv_apply sz
  · exact (antilinear_part_eq P M FreeGradedGenerators co l).1.trans (mono FreeGradedGenerators ac ac)
  · refine (absolute_value_comparison_of_extension_tests ((common_divisor_coordinates l i j).map (val P)) (B := a σ * M ^ a σ) (by positivity) (fun β => ?_) hx).trans ?_
    · rw [coeff_map]
      exact (antilinear_part_eq P M FreeGradedGenerators co l).2 i j β
    · rw [← mul_assoc, ← Nat.cast_mul]
      exact mono FreeGradedGenerators (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) n).trans
        (Nat.pow_le_pow_right (by omega) hn))) ac

end SmoothHypersurfaces_1.EffectiveForm_1
