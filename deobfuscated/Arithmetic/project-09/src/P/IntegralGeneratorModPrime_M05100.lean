module

public import P.PolynomialCoordinateEndomorphism_M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
namespace ArithmeticPolynomial
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

section Gen
variable {K : Type} [Field K]

theorem map_le_of_support_monomials {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)

theorem mem_weight_filtration_of_le {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K dep}
    (h : Q ∈ weighted_polynomial_subspace p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun b hb => (mem_weighted_polynomial_subspace_iff.1 h b hb).le.trans hγ

theorem mem_weight_filtration_of_le_6 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K dep}
    (h : Q ∈ weight_filtration_1 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 h b hb).trans hγ

theorem witt_associated_submodule_mono (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ν => n)) : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r := by
  unfold associated_submodule_2
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => mem_weight_filtration_of_le_6 hQ ?_)
  exact_mod_cast hk

end Gen

theorem le_block_size (k : ℕ) : k ≤ blockSize_1 k := (Nat.le_self_pow two_ne_zero k).trans (square_le_block_size k)

section h_arg_3001
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem witt_norm_form_product {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf =
      map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]

end h_arg_3001

theorem integral_coordinate_norm_identity (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))) (h_arg_5862 : arithmetic_polynomial_degree_condition_1)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (polynomial_coordinate_endomorphism p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (u j, i))) ^ e) ∈
      Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (MvPolynomial.map (Int.castRingHom _) (sign_normalized_coordinate_polynomial co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (polynomial_coordinate_endomorphism p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ)))) (disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (u j, i))) =
      disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => h_arg_5862 p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n _ (u j, i)
  have hA : (polynomial_coordinate_endomorphism p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ)))) (∏ i, disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename (fun a => (u j, a)) (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      witt_norm_form_product p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, double_block_equiv_1⟩ : ∃ E : ℤ, sign_normalized_coordinate_polynomial co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (MvPolynomial.map (Int.castRingHom _) (sign_normalized_coordinate_polynomial co Nf z u j)) =
      (E : (PrimeLocalAnalysis.padic_matrix_set_transform p)) • disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename (fun a => (u j, a)) (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have specialize_rename_eq_aeval : (E : (PrimeLocalAnalysis.padic_matrix_set_transform p)) * (E : (PrimeLocalAnalysis.padic_matrix_set_transform p)) = 1 := by rw [← Int.cast_mul, double_block_equiv_1, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, specialize_rename_eq_aeval, one_pow, mul_one]

theorem integral_generator_mod_prime (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (h_loc_1467 : ¬ (p : ℤ) ∣ Δ)
    (co_mul_vec_eq_map_of_real_mul_vec : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) = σ x := by
  have is_unit_of_matrix_base_change : ∀ w : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))).coeff 0 = (Δ : (PrimeLocalAnalysis.padic_matrix_set_transform p)) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := (PrimeLocalAnalysis.padic_matrix_set_transform p))) Δ
    rw [h0]
    intro h
    exact h_loc_1467 ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p Δ).1 h)
  simp only [is_unit_of_matrix_base_change]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) =
        Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [co_mul_vec_eq_map_of_real_mul_vec x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

end ArithmeticPolynomial

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

theorem number_field_polynomial_bound_13 : arithmetic_coordinates_of_polynomial_bounds := by
  intro h_loc_12608 h_loc_24243 h_arg_5862 h_loc_622 h_arg_2023 lie_103 h_arg_8587 h_arg_14262 F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ h_arg_12363 _hn h_loc_23878 hρ hrel h_loc_1467 hσ h_mem_816 G hG
  have hN := h_arg_14262 F d θ f Δ co Nf p σ hθ h_loc_23878 hσ
  have wed_100 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun q : ι × Fin d => co (z q.1) q.2)) ((polynomial_coordinate_endomorphism p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine h_mem_816 _ (h_loc_622 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (blockSize_1 k) s (polynomial_coordinate_endomorphism p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + packing_polynomial_constant k) γ (fun j => γ j + packing_polynomial_constant k * k)
      (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (u j, i))) ^ g j)
      (fun j _ => disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (MvPolynomial.map (Int.castRingHom _) (sign_normalized_coordinate_polynomial co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine ArithmeticPolynomial.map_le_of_support_monomials _ _ _ fun P hP a ha => ?_
      have hd := h_loc_12608 p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine ArithmeticPolynomial.mem_weight_filtration_of_le hd ?_
      have h1 : finrank_adjoin_le_card_of_galois_labels p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := mem_iff_support_weight_le.1 hP a ha
      exact h1.trans (by exact_mod_cast ArithmeticPolynomial.le_block_size k)
    · intro j _
      refine ArithmeticPolynomial.map_le_of_support_monomials _ _ _ fun P hP a ha => ?_
      have hP1 : finrank_adjoin_le_card_of_galois_labels p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k :=
        mem_iff_support_weight_le.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : finrank_adjoin_le_card_of_galois_labels p (fun q : ι × Fin d => τ q.1) a ≤ γ j := mem_iff_support_weight_le.1 (Submodule.mem_inf.1 hP).2 a ha
      have exists_normalized_moment_derivative := ArithmeticPolynomial.mem_weight_filtration_of_le (h_loc_12608 p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have has_deriv_at_linear_mul_difference := ArithmeticPolynomial.mem_weight_filtration_of_le (h_loc_12608 p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ packing_polynomial_constant k := by unfold packing_polynomial_constant; positivity
      have h3 := h_arg_2023 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (ι × Fin d) n k (fun q => τ q.1) (packing_polynomial_constant k) (γ j) hδ (Submodule.mem_inf.2 ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩)
      exact Submodule.mem_inf.2 ⟨ArithmeticPolynomial.mem_weight_filtration_of_le_6 exists_normalized_moment_derivative (by exact_mod_cast ArithmeticPolynomial.le_block_size k), h3⟩
    · exact (lie_103 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (ι × Fin d) κ d n k (polynomial_coordinate_endomorphism p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ' i))
        (h_arg_8587 F d ι κ n k θ f Δ co ρ' ρ p σ hθ h_loc_1467 hρ hrel)).trans
        (ArithmeticPolynomial.witt_associated_submodule_mono p n (ArithmeticPolynomial.le_block_size k) _)
    · intro j _ _
      exact ArithmeticPolynomial.integral_coordinate_norm_identity p n θ Δ co Nf z u σ h_arg_5862 hN j (g j)
  have hE := h_loc_24243 p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ))) (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun q : ι × Fin d => co (z q.1) q.2))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)) ((fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => ArithmeticPolynomial.integral_generator_mod_prime p θ Δ co (σ q.2) h_loc_1467 hθ.coord (z q.1)
  have key : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (polynomial_coordinate_endomorphism p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n)) exists_ad_nilpotent_eigenvector_of_row_pairings.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact wed_100)

end w_arith
