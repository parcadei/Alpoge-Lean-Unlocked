import P.EtaleSolution_M12200

set_option autoImplicit false
noncomputable section
open PolynomialMethods.IntegralPolynomial_7 (relation_idempotent_presentation le_iterate_succ_of_le_cube coordinate_subspace)
namespace finite_scale_index.IntegralPolynomial_2
open Matrix Polynomial Finset Function
theorem galois_stable_rational_family (fx : ∀ a : ℂ, (∀ σ : ℂ ≃+* ℂ, σ a = a) → IsIntegral ℤ a → ∃ k : ℤ, a = k) (n κ : ℕ) (h_ne_zero_319 : 0 < κ) : ∀ (R : Finset ℂ) (m : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] (l : R → V), R.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, ∀ b ∈ R, σ b ∈ R) → 0 < m → (∀ b ∈ R, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → Injective l →
    (∀ a b d : R, d.1 = a * b → l d = l a + l b) → ∃ (θ : ℕ → R → ℂ) (F : ℕ → ℕ), ∀ z, 2 ≤ z → 0 < F z ∧ (F z).Coprime z ∧
      F z ≤ (z * m) ^ le_iterate_succ_of_le_cube n κ ∧ Eqv (θ z) ∧ (∀ a b d : R, d.1 = a * b → θ z d = θ z a * θ z b) ∧ (∀ b, θ z b ≠ 0 ∧
        ∀ x, x = θ z b ∨ x = (θ z b)⁻¹ → IsIntegral ℤ (F z * x) ∧ ‖F z * x‖ ≤ (z * m) ^ le_iterate_succ_of_le_cube n κ) ∧
      {z' | 2 ≤ z' ∧ ∃ b b', b ≠ b' ∧ (θ z' b * θ z b') ^ κ = (θ z' b' * θ z b) ^ κ}.encard ≤ le_iterate_succ_of_le_cube n κ := by
  classical
  have hc := PolynomialMethods.stable_under_bounded_equations.exists_injective_finite_additive_labels n
  unfold le_iterate_succ_of_le_cube relation_idempotent_presentation
  generalize PolynomialMethods.stable_under_bounded_equations.K n = c at hc ⊢
  generalize blo_104 : (4 * c + 1) ^ n = J
  generalize hK : n * (J * (4 * c) + 1) ^ (4 * c) + 1 = K
  intro R m V _ _ l k hR m0 h i a
  have k' := (Fintype.card_coe R).trans_le k
  let I := {ν : R → Fin (4 * c + 1) // Injective ν ∧ ∀ a b d : R, d.1 = a * b → ν d + 2 * c = ν a + ν b}
  obtain ⟨finset_spec⟩ : Nonempty I := nonempty_subtype.2 (hc R V _ l k' i a)
  have pre_100 : Fintype.card I ≤ J := (Fintype.card_subtype_le _).trans (by
    rw [Fintype.card_fun, Fintype.card_fin, ← blo_104]; exact Nat.pow_le_pow_right (by omega) k')
  let L := fun ν : I => ∑ b : R, monomial (ν.1 b) (m * b : ℂ)
  have exi_122 : ∀ b : R, (m * b : ℂ) ≠ 0 := fun b => mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') (norm_ne_zero_iff.1 ((h b b.2).1 ▸ one_ne_zero))
  have co : ∀ (ν : I) b, (L ν).coeff (ν.1 b) = m * b := fun ν b => by
    rw [finsetSum_coeff, sum_eq_single b (fun a _ k => coeff_monomial_of_ne _ (Fin.val_ne_of_ne (ν.2.1.ne k).symm)) (by simp), coeff_monomial_same]
  have inst_normalized_inverse_data_linear : ∀ ν, (L ν).natDegree ≤ 4 * c := fun ν => natDegree_sum_le_of_forall_le _ _ fun b _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (ν.1 b).2)
  obtain ⟨β, hβ⟩ : ∃ β : Fin (J * (4 * c) + 1), R → ∀ ν, (if ν = finset_spec then L finset_spec else L ν - L finset_spec).eval (β.1 : ℂ) ≠ 0 := by
    by_contra! z
    obtain ⟨b, -⟩ := z 0
    obtain ⟨ν, -, e⟩ := prod_eq_zero_iff.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (∏ ν, if ν = finset_spec then L finset_spec else L ν - L finset_spec)
      (Nat.cast_injective.comp Fin.val_injective) (fun β => let ⟨_, ν, e⟩ := z β; (eval_prod _ _ _).trans (prod_eq_zero (mem_univ ν) e))
      ((Nat.lt_succ_of_le (det_one_sub_sum_projections (fun ν => by split_ifs; exacts [inst_normalized_inverse_data_linear _, (natDegree_sub_le _ _).trans (max_le (inst_normalized_inverse_data_linear _) (inst_normalized_inverse_data_linear _))]) pre_100)).trans_eq
        (Fintype.card_fin _).symm))
    split_ifs at e with k
    · exact exi_122 b (by rw [← co finset_spec, e, coeff_zero])
    refine k (Subtype.ext (funext fun b => ?_))
    have e1 := co finset_spec b
    rw [← sub_eq_zero.1 e] at e1
    obtain ⟨a, -, e2⟩ := exists_ne_zero_of_sum_ne_zero (((finsetSum_coeff _ _ _).symm.trans e1).trans_ne (exi_122 b))
    have spe_100 : (finset_spec.1 b : ℕ) = ν.1 a := by_contra fun k => e2 (coeff_monomial_of_ne _ k)
    rw [spe_100, co] at e1
    exact Fin.ext (Subtype.ext (mul_left_cancel₀ (Nat.cast_ne_zero.2 m0.ne') e1) ▸ spe_100.symm)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : I → ℂ, ∀ ν, ℓ ν = (L ν).eval (β.1 : ℂ) := ⟨_, fun _ => rfl⟩
  have l1 : ∀ ν, ℓ ν = ∑ b : R, (m * b : ℂ) * (β.1 : ℂ) ^ (ν.1 b).1 := fun ν => by simp only [hℓ, L, eval_finsetSum, eval_monomial]
  let A := (integralClosure ℤ ℂ).toSubring
  have h_mem_1591 : ∀ ν, ℓ ν ∈ A := fun ν => l1 ν ▸ sum_mem fun b _ => mul_mem (h b b.2).2 (pow_mem (natCast_mem _ _) _)
  let G := fun (e : I → ℕ) (z : ℕ) => ∏ ν, (1 + ℓ ν * z) ^ e ν
  have h_mem_2255 : ∀ e z, G e z ∈ A := fun e z => prod_mem fun ν _ => pow_mem (add_mem (one_mem _) (mul_mem (h_mem_1591 ν) (natCast_mem _ _))) _
  have mG : ∀ e e' z, G e z * G e' z = G (e + e') z := fun e e' z => by simp only [G, ← prod_mul_distrib, ← pow_add, Pi.add_apply]
  have h_le_391 : ∀ e z, 2 ≤ z → (∀ ν, e ν ≤ 4 * c) → ‖G e z‖ ≤ (z * m) ^ ((K + 1) * (4 * c) * J + n * (n * (κ * (J * (4 * c))))) := fun e z determinant_product_equations_of_fintype he => by
    have unit_equation_ratio_height_le : (2 : ℝ) ≤ z * m := by exact_mod_cast determinant_product_equations_of_fintype.trans (Nat.le_mul_of_pos_right _ m0)
    have map_zeta_ratio_inv_action : (1 : ℝ) ≤ z * m := by linarith
    refine le_trans ?_ (pow_le_pow_right₀ map_zeta_ratio_inv_action le_self_add)
    rw [pow_mul, pow_mul]
    refine norm_prod_le_pow_of_card_le (one_le_pow₀ (one_le_pow₀ map_zeta_ratio_inv_action)) (fun ν => (norm_pow _ _).trans_le ((pow_le_pow_left₀ (norm_nonneg _) ?_ _).trans
      (pow_le_pow_right₀ (one_le_pow₀ map_zeta_ratio_inv_action) (he ν)))) pre_100
    have h1 : ‖ℓ ν‖ ≤ ((K : ℝ) - 1) * m := by
      rw [l1, ← hK, Nat.cast_succ, add_sub_cancel_right, Nat.cast_mul, mul_assoc]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => ?_).trans ((nsmul_eq_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k') (by positivity))))
      rw [norm_mul, norm_mul, (h b b.2).1, mul_one, norm_pow, Complex.norm_natCast, Complex.norm_natCast, mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left β.2.le _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (ν.1 b).2)))
    have h2 : (K : ℝ) ≤ (z * m) ^ K := (by exact_mod_cast Nat.lt_two_pow_self.le : (K : ℝ) ≤ 2 ^ K).trans (pow_le_pow_left₀ two_pos.le unit_equation_ratio_height_le _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_natCast, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) z), mul_le_mul_of_nonneg_right h2 (zero_le_one.trans map_zeta_ratio_inv_action)]
  have h_loc_16674 : ∀ (σ : ℂ ≃+* ℂ), ∃ τ : I → I, (∀ ν (b b' : R), σ b = b' → (τ ν).1 b = ν.1 b') ∧ ∀ e z, σ (G e z) = G (e ∘ τ) z := fun σ => by
    obtain ⟨ε, hε⟩ := exists_perm_iff_constant_on_classes hR σ
    let τ := fun ν : I => (⟨ν.1 ∘ ε, ν.2.1.comp ε.injective, fun a b d e => ν.2.2 _ _ _ (by rw [← hε, ← hε, ← hε, e, map_mul])⟩ : I)
    refine ⟨τ, fun ν b b' e => congrArg ν.1 (Subtype.ext ((hε b).symm.trans e)), fun e z => (map_prod σ _ _).trans (Fintype.prod_bijective τ
      (Finite.injective_iff_bijective.1 fun _ _ k => Subtype.ext (ε.surjective.injective_comp_right (congrArg Subtype.val k))) _ _
        fun ν => ?_).symm⟩
    simp only [map_pow, map_add, map_mul, map_one, map_natCast, l1, map_sum, hε]
    rw [← ε.sum_comp]; rfl
  have : ∀ z : ℕ, 2 ≤ z → ∃ F : ℕ, 0 < F ∧ F.Coprime z ∧ F = G (fun _ => 2 * c) z ∧ ∀ e, G e z ≠ 0 := fun z determinant_product_equations_of_fintype => by
    have z0 : (z : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    obtain ⟨t, inu_100, ht⟩ : ∃ t ∈ A, G 1 z = 1 + t * z := prod_induction _ (fun x => ∃ t ∈ A, x = 1 + t * z) (by
      rintro _ _ ⟨s, a, rfl⟩ ⟨t, b, rfl⟩
      exact ⟨s + t + s * t * z, add_mem (add_mem a b) (mul_mem (mul_mem a b) (natCast_mem _ _)), by ring⟩) ⟨0, zero_mem _, by simp⟩
      fun ν _ => ⟨_, h_mem_1591 ν, pow_one _⟩
    obtain ⟨t, rfl⟩ := fx t (fun σ => by
      obtain ⟨τ, -, e⟩ := h_loc_16674 σ
      have : σ (G 1 z) = G 1 z := e 1 z
      rw [ht, map_add, map_one, map_mul, map_natCast] at this
      exact mul_right_cancel₀ z0 (add_left_cancel this)) inu_100
    have c1 : (1 + t * z).natAbs.Coprime z := Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_one_left.add_mul_right_left t)
    have c2 : (1 + t * z).natAbs ≠ 0 := fun e => by rw [e, Nat.coprime_zero_left] at c1; omega
    refine ⟨_, pow_pos c2.bot_lt (2 * c), c1.pow_left _, ?_, fun e => prod_ne_zero_iff.2 fun ν m => pow_ne_zero _ (pow_one (1 + ℓ ν * z) ▸
      prod_ne_zero_iff.1 (ht.trans_ne (by exact_mod_cast Int.natAbs_ne_zero.1 c2)) ν m)⟩
    rw [← Int.cast_natCast, Nat.cast_pow, pow_mul, Int.natAbs_sq, ← pow_mul]
    push_cast
    rw [← ht]
    simp only [G, ← prod_pow, Pi.one_apply, pow_one]
  choose! F f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine using this
  refine ⟨fun z b => G (fun ν => ν.1 b) z / F z, F, fun z determinant_product_equations_of_fintype => ?_⟩
  have pair_eq_code_of_equality : ∀ z, 2 ≤ z → (F z : ℂ) ≠ 0 := fun z determinant_product_equations_of_fintype => Nat.cast_ne_zero.2 (f1 z determinant_product_equations_of_fintype).ne'
  refine ⟨f1 z determinant_product_equations_of_fintype, f2 z determinant_product_equations_of_fintype, ?_, fun σ b b' e => ?_, fun a b d e => ?_, fun b => ⟨div_ne_zero (lie_bracket_matrix_intertwine z determinant_product_equations_of_fintype _) (pair_eq_code_of_equality z determinant_product_equations_of_fintype), ?_⟩, ?_⟩
  · have := h_le_391 _ z determinant_product_equations_of_fintype fun _ => show 2 * c ≤ 4 * c by omega
    rw [← map_ring_bifiltration_exp_mul_exp z determinant_product_equations_of_fintype, Complex.norm_natCast] at this
    exact_mod_cast this
  · obtain ⟨τ, a, k⟩ := h_loc_16674 σ
    rw [map_div₀, map_natCast, k]
    exact congrArg (G · z / F z) (funext fun ν => congrArg Fin.val (a ν b b' e))
  · rw [div_mul_div_comm, mG, ← div_div, ← show (fun ν : I => (ν.1 d).1) + (fun _ => 2 * c) = _ + _ from funext fun ν => ν.2.2 a b d e,
      ← mG, ← map_ring_bifiltration_exp_mul_exp z determinant_product_equations_of_fintype, mul_div_cancel_right₀ _ (pair_eq_code_of_equality z determinant_product_equations_of_fintype)]
  · rintro _ (rfl | rfl)
    · rw [mul_div_cancel₀ _ (pair_eq_code_of_equality z determinant_product_equations_of_fintype)]
      exact ⟨h_mem_2255 _ _, h_le_391 _ z determinant_product_equations_of_fintype fun ν => Nat.le_of_lt_succ (ν.1 b).2⟩
    · rw [inv_div, ← mul_div_assoc, map_ring_bifiltration_exp_mul_exp z determinant_product_equations_of_fintype, mG, (div_eq_iff (lie_bracket_matrix_intertwine z determinant_product_equations_of_fintype _)).2 (((mG (fun ν => 4 * c - ν.1 b) _ z).trans
        (congrArg (G · z) (funext fun ν => by have := (ν.1 b).2; simp only [Pi.add_apply]; omega))).symm)]
      exact ⟨h_mem_2255 _ _, h_le_391 _ z determinant_product_equations_of_fintype fun ν => Nat.sub_le _ _⟩
  let P := fun b b' : R => (∏ ν, (1 + C (ℓ ν) * X) ^ (ν.1 b).1) * C (G (fun ν => ν.1 b') z)
  have bounded_bilinear_relation_complexity : ∀ b b', (P b b').natDegree ≤ J * (4 * c) := fun b b' => (natDegree_mul_C_le _ _).trans (det_one_sub_sum_projections (fun ν =>
    (natDegree_pow_le_of_le (m := 1) _ (by compute_degree)).trans (by have := (ν.1 b).2; omega)) pre_100)
  refine (Set.encard_le_encard ?_).trans (polynomial_relation_of_integral (P := ∏ b, ∏ b', if b = b' then 1 else P b b' ^ κ - P b' b ^ κ)
    (prod_ne_zero_iff.2 fun b _ => prod_ne_zero_iff.2 fun b' _ => ?_) ((det_one_sub_sum_projections (fun b => det_one_sub_sum_projections (fun b' => ?_) k') k').trans le_add_self))
  · rintro y ⟨y2, b, b', ne, e⟩
    rw [div_mul_div_comm, div_mul_div_comm, div_pow, div_pow, div_left_inj' (pow_ne_zero _ (mul_ne_zero (pair_eq_code_of_equality y y2) (pair_eq_code_of_equality z determinant_product_equations_of_fintype)))] at e
    refine (eval_prod _ _ _).trans (prod_eq_zero (mem_univ b) ((eval_prod _ _ _).trans (prod_eq_zero (mem_univ b') ?_)))
    simpa [ne, P, eval_prod, sub_eq_zero] using e
  · split_ifs with ne
    · exact one_ne_zero
    have analytic_at_of_local_condition : ℓ finset_spec ≠ 0 := by simpa [hℓ] using hβ b finset_spec
    have : ∀ b b' : R, ((∏ ν ∈ univ.erase finset_spec, (1 + C (ℓ ν) * X) ^ (ν.1 b).1) * C (G (fun ν => ν.1 b') z)).eval (-(ℓ finset_spec)⁻¹) ≠ 0 := fun b b' => by
      rw [eval_mul, eval_C, eval_prod]
      refine mul_ne_zero (prod_ne_zero_iff.2 fun ν m => (eval_pow _).trans_ne (pow_ne_zero _ fun e => hβ b ν ?_)) (lie_bracket_matrix_intertwine z determinant_product_equations_of_fintype _)
      rw [if_neg (ne_of_mem_erase m), eval_sub, ← hℓ, ← hℓ]
      simp only [eval_add, eval_one, eval_mul, eval_C, eval_X] at e
      field_simp at e
      linear_combination -e
    refine fun e => ne (finset_spec.2.1 (Fin.ext (Nat.eq_of_mul_eq_mul_right h_ne_zero_319 (valuation_pow_degree_le_of_total_degree_le (u := 1 + C (ℓ finset_spec) * X) (fun e => by simpa using congrArg (·.eval 0) e) (by simp [analytic_at_of_local_condition])
      ((eval_pow κ).trans_ne (pow_ne_zero _ (this b b'))) ((eval_pow κ).trans_ne (pow_ne_zero _ (this b' b))) ?_))))
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_assoc, ← mul_assoc, mul_prod_erase _ (fun ν : I => (1 + C (ℓ ν) * X) ^ (ν.1 b).1) (mem_univ _),
      mul_prod_erase _ (fun ν : I => (1 + C (ℓ ν) * X) ^ (ν.1 b').1) (mem_univ _)]
    exact sub_eq_zero.1 e
  · split_ifs; exacts [natDegree_one.trans_le (Nat.zero_le _), (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le_of_le κ (bounded_bilinear_relation_complexity _ _)) (natDegree_pow_le_of_le κ (bounded_bilinear_relation_complexity _ _)))]

end finite_scale_index.IntegralPolynomial_2
namespace finite_scale_index.RankedValueSpace.IntegralPolynomial_2
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open has_prescribed_valuation_exponents (definable_coordinate_bounds finite_coordinate_estimates)
theorem rational_projector_uniform_bound (n κ : ℕ) (h_ne_zero_319 : 0 < κ) : ∀ (p m B Q : ℕ) (δ : transform_compatible n ℚ), (minpoly ℚ δ).Separable → has_prescribed_valuation_exponents.CartierOperator 3 δ 1 → 0 < m → 0 < B → 2 ≤ Q →
    (∀ b ∈ ArithmeticProjectorData δ, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → (∀ (s : Finset ℕ) (x : ℕ → (transform_compatible n ℚ)ˣ) (F : ℕ → ℕ),
      (∀ i ∈ s, (0 < F i ∧ ∃ P, has_prescribed_valuation_exponents.rational_polynomial_condition (definable_coordinate_bounds δ) P ∧ (x i).1 = aeval δ P) ∧ (F i : ℚ) • (x i).1 ∈ rational_matrix_submonoid δ ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ rational_matrix_submonoid δ) → B < s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∀ q : prime_matrix_type p, ¬ q.1.1 ∣ F i * F j → CartierOperator q 1 (le_pow_of_exponent_le p ((x i ^ κ)⁻¹ * x j ^ κ)).1) →
    ∃ F Δ : ℕ, 0 < F ∧ F.Coprime Q ∧ F ≤ (Q * B * m) ^ coordinate_subspace n κ ∧ 0 < Δ ∧ Δ ≤ (Q * B * m) ^ coordinate_subspace n κ ∧
      ∀ q : prime_matrix_type p, ¬ q.1.1 ∣ F → ∀ o ∈ rational_matrix_submonoid δ, CartierOperator q 1 ((Δ : EventuallyRingHom p) • skew_adjoint_of_hermitian_contraction p o) := by
  have pro_100 := finite_scale_index.IntegralPolynomial_2.galois_stable_rational_family projection_sum_smul_eq_self n κ h_ne_zero_319
  unfold coordinate_subspace
  generalize le_iterate_succ_of_le_cube n κ = c at pro_100 ⊢
  intro p m B Q δ s curve_point_vanishing_of_fiber_hypotheses m0 constantZero_1 weighted_value_condition h cn
  obtain ⟨V, _, _, l, l1, exists_square_decomposition_of_quartic⟩ := idempotent_fixed_of_congruence curve_point_vanishing_of_fiber_hypotheses
  have nat_matrix_to_real : (ArithmeticProjectorData δ).card ≤ n := (Set.ncard_eq_toFinset_card _ _).symm.trans_le ((ncard_rootSet_le _ _).trans
    ((natDegree_le_of_dvd δ.minpoly_dvd_charpoly δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))))
  have hR := fun (σ : ℂ ≃+* ℂ) b (m : b ∈ ArithmeticProjectorData δ) => mem_theta_addition_law_iff.2 (has_prescribed_valuation_exponents.factorization_residue_coordinates σ (mem_theta_addition_law_iff.1 m))
  obtain ⟨θ, F, f⟩ := pro_100 _ m V l nat_matrix_to_real hR m0 h l1 exists_square_decomposition_of_quartic
  have determinant_product_equations_of_fintype : ∀ i, 2 ≤ Q * (i + 1) := fun i => weighted_value_condition.trans (Nat.le_mul_of_pos_right _ i.succ_pos)
  choose f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed bracket_map_of_fixed_vector trace_matrix_mul_vec_eq_zero using fun i => f _ (determinant_product_equations_of_fintype i)
  choose P hP using fun i => separately_polynomial_bound (lie_bracket_matrix_intertwine i)
  choose x P' x1 deformed_anticommutator cubic_parameter_bound using fun i => exists_adjoin_coeffs_of_valuation_cover s (lie_bracket_matrix_intertwine i) (fun b => (bracket_map_of_fixed_vector i b).1) (hP i)
  let r := fun i j => ∃ b b', b ≠ b' ∧ (θ (Q * (i + 1)) b * θ (Q * (j + 1)) b') ^ κ = (θ (Q * (i + 1)) b' * θ (Q * (j + 1)) b) ^ κ
  obtain ⟨i, m768693, j, exists_uniform_theta_exponent, galois_valuation_estimate, k⟩ : ∃ i ∈ Finset.range (B * (2 * c + 1) + 1), ∃ j ∈ Finset.range (B * (2 * c + 1) + 1), ¬ r i j ∧
      ∀ q : prime_matrix_type p, ¬ q.1.1 ∣ F (Q * (i + 1)) * F (Q * (j + 1)) → CartierOperator q 1 (le_pow_of_exponent_le p ((x i ^ κ)⁻¹ * x j ^ κ)).1 := by_contra fun no => by
    have d : ∀ j, {i | r i j}.encard ≤ c := fun j => (trace_matrix_mul_vec_eq_zero j).trans' (Set.encard_le_encard_of_injOn (f := fun i => Q * (i + 1))
      (fun i m => ⟨determinant_product_equations_of_fintype i, m⟩) fun _ _ _ _ e => Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) e))
    have := finite_scale_index.IntegralPolynomial_2.alg_100 (Finset.range (B * (2 * c + 1) + 1)) r (B := B) (fun t residue_approximation_of_discrete_norm l =>
      let ⟨i, a, j, b, c, d⟩ := cn t x _ (fun i _ => ⟨⟨f1 i, _, fun a m => ⟨(hP i ⟨a, mem_theta_addition_law_iff.2 m⟩).trans_ne (bracket_map_of_fixed_vector i _).1, fun b m' m'' =>
        (hP i ⟨_, mem_theta_addition_law_iff.2 m''⟩).trans ((bracket_eq_zero_of_fixed i ⟨a, mem_theta_addition_law_iff.2 m⟩ ⟨b, mem_theta_addition_law_iff.2 m'⟩ _ rfl).trans (by rw [← hP, ← hP]))⟩, x1 i⟩,
        x1 i ▸ smul_aeval_mem_of_integral fun b => ((bracket_map_of_fixed_vector i b).2 _ (.inl (hP i b))).1, deformed_anticommutator i ▸ smul_aeval_mem_of_integral fun b => ((bracket_map_of_fixed_vector i b).2 _ (.inr (cubic_parameter_bound i b))).1⟩) l
      ⟨i, a, j, b, c, by_contra fun galois_valuation_estimate => no ⟨i, residue_approximation_of_discrete_norm a, j, residue_approximation_of_discrete_norm b, galois_valuation_estimate, d⟩⟩) fun j _ => ⟨(d j).trans' (Set.encard_le_encard fun _ m => m.2),
        (d j).trans' (Set.encard_le_encard fun _ ⟨_, b, b', a, e⟩ => ⟨b', b, a.symm, by rw [mul_comm, e, mul_comm]⟩)⟩
    rw [Finset.card_range] at this
    omega
  have log_product_ratio_le_matrix_bound : 2 ≤ Q * B * m := weighted_value_condition.trans ((Nat.le_mul_of_pos_right _ constantZero_1).trans (Nat.le_mul_of_pos_right _ m0))
  have norm_sq_mul_pow_le_sum_of_squares : ∀ i ∈ Finset.range (B * (2 * c + 1) + 1), (Q * (i + 1) * m) ^ c ≤ (Q * B * m) ^ ((2 * c + 3) * c) := fun i m768693 => by
    rw [pow_mul, pow_succ]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_pow_self log_product_ratio_le_matrix_bound).le)) _
    rw [show (2 * c + 2) * (Q * B * m) = Q * (B * (2 * c + 1) + B) * m by ring]
    have := Finset.mem_range.1 m768693
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  generalize Q * B * m = Y at log_product_ratio_le_matrix_bound norm_sq_mul_pow_le_sum_of_squares
  have AnalyticPolynomials_1 : (1 : ℝ) ≤ Y := by exact_mod_cast one_le_two.trans log_product_ratio_le_matrix_bound
  have e : ∀ b : ArithmeticProjectorData δ, (((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)) ^ κ).map (algebraMap ℚ ℂ)).eval b.1 =
      (F (Q * (i + 1)) * (θ (Q * (i + 1)) b)⁻¹ * (F (Q * (j + 1)) * θ (Q * (j + 1)) b)) ^ κ := fun b => by
    rw [eval_map_algebraMap, map_pow, map_smul, map_mul, cubic_parameter_bound, hP, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, mul_mul_mul_comm]
  obtain ⟨Δ, d0, d1, d2⟩ := finite_scale_index.IntegralPolynomial_2.scaled_ball_mean_le_integral hR projection_sum_smul_eq_self (Z := Y ^ ((2 * c + 3) * c * 2 * κ)) (one_le_pow₀ AnalyticPolynomials_1) nat_matrix_to_real (bind_constants_eq_eval s)
    (x := ((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)) ^ κ).map (algebraMap ℚ ℂ))
    (fun σ a b e => by simp only [eval_map_algebraMap]; rw [has_prescribed_valuation_exponents.polynomial_intertwine_of_linear, e]) (fun a b k => by_contra fun ne => galois_valuation_estimate ⟨a, b, ne, by
      have k := (e a).symm.trans (k.trans (e b))
      have := (bracket_map_of_fixed_vector i a).1; have := (bracket_map_of_fixed_vector i b).1; have := Nat.cast_ne_zero (R := ℂ).2 (f1 i).ne'; have := Nat.cast_ne_zero (R := ℂ).2 (f1 j).ne'
      replace k := congrArg (· * (θ (Q * (i + 1)) a * θ (Q * (i + 1)) b / (F (Q * (i + 1)) * F (Q * (j + 1)))) ^ κ) k
      simp only [← mul_pow] at k
      convert k.symm using 2 <;> field_simp⟩) fun b m => by
      obtain ⟨a1, a2⟩ := (bracket_map_of_fixed_vector i ⟨b, m⟩).2 _ (.inr rfl)
      obtain ⟨evr_100, blm_100⟩ := (bracket_map_of_fixed_vector j ⟨b, m⟩).2 _ (.inl rfl)
      rw [e ⟨b, m⟩, norm_pow, norm_mul, pow_mul, pow_mul, pow_two]
      exact ⟨(a1.mul evr_100).pow κ, pow_le_pow_left₀ (by positivity) (mul_le_mul (a2.trans (by exact_mod_cast norm_sq_mul_pow_le_sum_of_squares i m768693)) (blm_100.trans (by exact_mod_cast norm_sq_mul_pow_le_sum_of_squares j exists_uniform_theta_exponent)) (norm_nonneg _) (by positivity)) κ⟩
  refine ⟨_, Δ, mul_pos (f1 i) (f1 j), (f2 i).coprime_mul_right_right.mul_left (f2 j).coprime_mul_right_right,
    (Nat.mul_le_mul ((map_ring_bifiltration_exp_mul_exp i).trans (norm_sq_mul_pow_le_sum_of_squares i m768693)) ((map_ring_bifiltration_exp_mul_exp j).trans (norm_sq_mul_pow_le_sum_of_squares j exists_uniform_theta_exponent))).trans ((pow_add _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (le_trans (by have := Nat.le_mul_of_pos_right ((2 * c + 3) * c * 2) h_ne_zero_319; omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))), d0, ?_, ?_⟩
  · refine (show Δ ≤ (2 * Y ^ ((2 * c + 3) * c * 2 * κ)) ^ (n * n) by exact_mod_cast d1).trans ?_
    rw [pow_mul _ (_ + 1), pow_succ' Y]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ log_product_ratio_le_matrix_bound) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  rintro q hq _ ⟨y, hy, rfl⟩
  obtain ⟨d, A, -, a, b⟩ := exists_local_integral_of_valuation_mem {q} one_pos (α := ((x i ^ κ)⁻¹ * x j ^ κ).1) (by rintro _ rfl; rw [Nat.cast_one, norm_one]; exact k _ hq)
  rw [Nat.cast_one, one_smul, Units.val_mul, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, x1, deformed_anticommutator, ← map_pow, ← map_pow,
    ← map_mul, ← mul_pow] at b
  have := d2 d (y.map (algebraMap ℚ ℂ)) (fun u v => by
    have := congrArg (fun z : ℚ => (z : ℂ)) (congrFun₂ b u v)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, pairing_condition_of_abs_det_le, Matrix.map_apply, Rat.cast_intCast] at this
    rw [aeval_complexification, _root_.smul_pow, ← Nat.cast_pow, map_smul, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, mul_left_comm, this, Rat.cast_natCast]
    exact (isIntegral_natCast _).mul (isIntegral_intCast _)) fun b m => eval_map_algebraMap y b ▸ Submonoid.mem_iInf.1 hy ⟨b, m⟩
  choose Z int_109 using fun u v => integral_rational_is_integer (a := Δ * ((d ^ (ArithmeticProjectorData δ).card : ℕ) * aeval δ y u v)) (by
    convert this u v using 1
    rw [aeval_complexification, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses, Matrix.map_apply]; push_cast; ring)
  exact cartier_operator_of_scaled_relation (fun k => a q rfl (q.1.2.dvd_of_dvd_pow k)) ⟨.of Z, Matrix.ext int_109⟩

end finite_scale_index.RankedValueSpace.IntegralPolynomial_2
