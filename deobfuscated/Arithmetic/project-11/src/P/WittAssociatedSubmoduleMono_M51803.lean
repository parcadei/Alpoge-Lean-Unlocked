import P.ExistsHomogeneousExtension_M82765
import P.EvEqOfTruncateEq_M82162
import P.CoeffEqOfTruncateEq_M97101
import P.WittVectorCharZero_M52148

section

noncomputable section

namespace ExplicitBounds_1.ArithmeticCoefficients

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

private theorem constant_depth_weight_filtration_mono {p : ℕ} [Fact p.Prime] {K ν : Type} [Field K] {n : ℕ} {ω : ν → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p (fun _ : ν => n) K ω γ ≤ weight_filtration_1 p (fun _ : ν => n) K ω γ' :=
  restrictSupport_mono K fun _ ha => (show _ ≤ γ from ha).trans h

private theorem witt_associated_submodule_mono (p : ℕ) [Fact p.Prime] {K ν κ : Type} [Field K] (n : ℕ) {k k' : ℕ}
    (hk : k ≤ k') (r : WittCoordinateLift p κ (Pol_101 K
        fun _ : ν => n)) : w_arith.associated_submodule_2 p K n k r ≤ w_arith.associated_submodule_2 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (constant_depth_weight_filtration_mono (by exact_mod_cast hk)))

private theorem le_pairing_degree_bound (k : ℕ) : k ≤ scaled_sum_of_pairing_degree_bounds k :=
  (Nat.le_self_pow two_ne_zero k).trans (square_le_pairing_degree_bound k)

private theorem coordinate_range_le_filtration (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (γ : ℝ) :
    (weight_filtration_1 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ).map
      (polynomial_coordinate_endomorphism p K ι d n c).toLinearMap ≤
        weight_filtration_1 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ := by
  conv_lhs => rw [weight_filtration_1, restrictSupport_eq_span]
  rw [Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  exact restrictSupport_mono K (fun b hb => (show finrank_adjoin_le_card_of_galois_labels p _ b = _ from hb).trans_le ha)
    (transformed_monomial_mem_weighted_subspace p K ι d n c ω a)

private theorem norm_form_factorization (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K]
    [CharP K p] {d n : ℕ} (δ : WittVector p K) (w : Fin d → Fin d → WittVector p K)
    (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf)
    (l : ι) (ε : ℤ) (hε : ε * ε = 1) :
    ∃ t : K, polynomial_coordinate_endomorphism p K ι d n (fun q a => δ * w q a)
        (∏ i, disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) K (X (l, i))) =
      t • disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) K
        (map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf)) := by
  set φ : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  have hφ : ∀ x : WittVector p K, x.coeff 0 ^ p ^ (n - 1) = φ x := fun _ => rfl
  have key : (∏ i : Fin d, ∑ a : Fin d, C (φ (w i a)) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
    rw [← RingHom.ext_int (φ.comp (Int.castRingHom _)) (Int.castRingHom K), ← map_map, ← hN]
    simp [map_prod, map_sum]
  have exists_mvpolynomial_of_bivariate : (∏ i : Fin d, ∑ a : Fin d, C (φ (δ * w i a)) * X (l, a) :
      MvPolynomial (ι × Fin d) K) =
      (φ δ ^ d * ε : K) • map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf) := by
    simp only [map_mul φ, C_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, key,
      map_mul, map_C, map_rename, smul_eq_C_mul, eq_intCast, ← mul_assoc, ← C_pow, ← C_mul,
      mul_assoc, ← Int.cast_mul, hε, Int.cast_one, mul_one]
  refine ⟨φ δ ^ d * ε, ?_⟩
  rw [map_prod]
  simp only [eval_universal_variable_1, hφ]
  rw [← map_prod, exists_mvpolynomial_of_bivariate, map_smul]

private theorem integral_basis_witt_expansion {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {p : ℕ} [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ)
    (co_mul_vec_eq_map_of_real_mul_vec : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ))
    (σ : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (x : 𝓞 F) :
    ∑ a : Fin d, Ring.inverse (Δ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) * σ (θ ^ (a : ℕ)) *
      (co x a : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) = σ x := by
  have hu := ExplicitBounds_1.witt_vector_ring.is_unit_int_cast_of_not_dvd p (PrimeLocalAnalysis.padic_matrix_set_transform p) Δ hp
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (σ _), ← zsmul_eq_mul, ← map_zsmul, ← map_sum,
    ← co_mul_vec_eq_map_of_real_mul_vec, map_mul, map_intCast]
  exact Ring.inverse_mul_cancel_left _ _ hu

theorem norm_coordinate_substitution {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {n s k : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {Nf : MvPolynomial (Fin d) ℤ}
    {ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ} {z : ι → 𝓞 F} {ρ : κ → MvPolynomial ι (𝓞 F)}
    {u : ℕ → ι} {g : ℕ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {p : ℕ} [Fact p.Prime]
    {σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))} (hT : NumberFieldPresentation F d θ f Δ co)
    (h_loc_23878 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (exists_weighted_homogeneous_monic_relation : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (exists_homogeneous_extension (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hp : ¬ (p : ℤ) ∣ Δ)
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (h_mem_816 : bounded_polynomial_substitution_data p n s (scaled_sum_of_pairing_degree_bounds k) ρ'
      (fun q => τ q.1 + packing_polynomial_constant k) (fun j => γ j + packing_polynomial_constant k * k)
      (norm_coordinate_polynomial co Nf z u) g (fun q => co (z q.1) q.2)) :
    witt_integral_coordinates p n s k σ z ρ u g τ γ := by
  intro G hG
  set c : Fin d → Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) := fun q a =>
    Ring.inverse (Δ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) * σ q (θ ^ (a : ℕ))
  have hk : (k : ℝ) ≤ scaled_sum_of_pairing_degree_bounds k := by exact_mod_cast le_pairing_degree_bound k
  have hδ : 0 ≤ packing_polynomial_constant k := by unfold packing_polynomial_constant; positivity
  have is_unit_of_matrix_base_change := coordinate_range_le_filtration p (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (ι := ι) (n := n) c
  have hD : (weight_filtration_1 p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k).map
      (polynomial_coordinate_endomorphism p _ ι d n c).toLinearMap ≤
      weight_filtration_1 p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (scaled_sum_of_pairing_degree_bounds k) :=
    (is_unit_of_matrix_base_change (fun _ => 1) k).trans (constant_depth_weight_filtration_mono hk)
  have hB : ∀ j < s, (weight_filtration_1 p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ⊓
      weight_filtration_1 p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun q => τ q.1) (γ j)).map
        (polynomial_coordinate_endomorphism p _ ι d n c).toLinearMap ≤
      weight_filtration_1 p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (scaled_sum_of_pairing_degree_bounds k) ⊓
        weight_filtration_1 p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun q => τ q.1 + packing_polynomial_constant k)
          (γ j + packing_polynomial_constant k * k) := by
    intro j _
    have e := weighted_filtration_inclusion p (PrimeLocalAnalysis.padic_matrix_set_transform p) (ι × Fin d) n k (fun q => τ q.1) (γ j) hδ
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hD) ?_)
    exact (inf_le_inf (is_unit_of_matrix_base_change (fun _ => 1) k) (is_unit_of_matrix_base_change τ (γ j))).trans e
  have h0 := (witt_coordinate_lift_comparison p k (polynomial_coordinate_endomorphism p _ ι d n c)
    (fun q b => Ring.inverse (Δ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ (k + 1) * σ q (θ ^ (b : ℕ)))
    (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
      (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (ρ q.1))
    (fun i => aeval (exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ' i))
    (integral_polynomial_witt_evaluation n k θ Δ ρ' ρ p σ hp exists_weighted_homogeneous_monic_relation hrel)).trans
      (witt_associated_submodule_mono p n (le_pairing_degree_bound k) _)
  have hN := norm_form_evaluation θ Nf p σ h_loc_23878 hσ
  have hU : ∀ j < s, ∀ _ : Unit, polynomial_coordinate_endomorphism p _ ι d n c
      ((∏ i, disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (u j, i))) ^ g j) ∈
      Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (map (Int.castRingHom _) (norm_coordinate_polynomial co Nf z u j)) ^ g j} := by
    intro j _ _
    obtain ⟨t, ht⟩ := norm_form_factorization p (n := n) _ (fun q a => σ q (θ ^ (a : ℕ)))
      Nf hN (u j) (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) (by split_ifs <;> norm_num)
    rw [map_pow, ht, smul_pow]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have wed_100 := h_mem_816 _ (coordinate_lift_compatibility_1 p hD hB h0 hU (Submodule.mem_map_of_mem hG))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun q : ι × Fin d => ∑ a : Fin d,
      WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (c q.2 a) *
        integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) =
      fun q => σ q.2 (z q.1) := by
    funext q
    simp only [Algebra.algebraMap_self, WittVector.map_id, integer_witt_lift]
    exact integral_basis_witt_expansion hp hT.mul_eq_sum_support_product (σ q.2) (z q.1)
  rw [← exists_ad_nilpotent_eigenvector_of_row_pairings, ← eval_comp_coordinate_endomorphism]
  exact wed_100

end ExplicitBounds_1.ArithmeticCoefficients
