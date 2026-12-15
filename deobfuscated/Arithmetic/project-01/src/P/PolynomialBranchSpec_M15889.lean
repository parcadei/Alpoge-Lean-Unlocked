module
public import P.ExistsAlgClosedValuationExtension_M90671

@[expose] public section

namespace w_arith.AbelianHeights_1


section h_arg_10212

variable {R W : Type*} [CommRing R] [CommRing W]

open Polynomial in
private theorem eval_eq_sum_mod_monic (c F : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (has_matrix_derivative_at_ratio : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) :
    F.eval ρ = ∑ i : Fin d, (F %ₘ c).coeff i * ρ ^ (i : ℕ) := by
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have hlt : (F %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt F hc hc1
  have h1 : F.eval ρ = (F %ₘ c).eval ρ := by
    conv_lhs => rw [← modByMonic_add_div F c]
    simp [hρ]
  rw [h1, eval_eq_sum_range' hlt]
  exact (Fin.sum_univ_eq_sum_range (fun i => (F %ₘ c).coeff i * ρ ^ i) d).symm

open Polynomial in
private theorem eval_dvd_weighted_coeff_of_root (c h : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (has_matrix_derivative_at_ratio : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) : h.eval ρ ∣ weighted_coeff c d h := by
  classical
  set π := Ideal.Quotient.mk (Ideal.span {h.eval ρ})
  have hs : π (h.eval ρ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  set M := π.mapMatrix (polynomial_multiplication_matrix c d h)
  set v : Fin d → _ := fun i => π (ρ ^ (i : ℕ))
  have wed_100 : Matrix.vecMul v M = 0 := by
    funext j
    have hj := eval_eq_sum_mod_monic c (X ^ (j : ℕ) * h) hc hd has_matrix_derivative_at_ratio ρ hρ
    simp only [eval_mul, eval_pow, eval_X] at hj
    have : Matrix.vecMul v M j = π (ρ ^ (j : ℕ) * h.eval ρ) := by
      rw [hj, map_sum]
      simp only [Matrix.vecMul, dotProduct, v, M, RingHom.mapMatrix_apply, Matrix.map_apply,
        polynomial_multiplication_matrix, truncated_coefficient_vector, Matrix.of_apply, map_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, map_mul, hs, mul_zero]
    rfl
  have dif_105 : M.det • v = 0 := by
    have := congrArg (fun w => Matrix.vecMul w M.adjugate) wed_100
    simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul] using this
  have h0 : M.det = 0 := by
    have := congrFun dif_105 ⟨0, has_matrix_derivative_at_ratio⟩
    simpa [v] using this
  have : π (weighted_coeff c d h) = 0 := by
    rw [weighted_coeff, RingHom.map_det]
    exact h0
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

open Polynomial in
private theorem map_weighted_coeff (φ : R →+* W) (c h : R[X]) (hc : c.Monic) (d : ℕ) :
    φ (weighted_coeff c d h) = weighted_coeff (c.map φ) d (h.map φ) := by
  rw [weighted_coeff, RingHom.map_det, weighted_coeff]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polynomial_multiplication_matrix, truncated_coefficient_vector,
    Matrix.of_apply]
  rw [show (X ^ (j : ℕ) * h.map φ : W[X]) = (X ^ (j : ℕ) * h).map φ by simp,
    ← map_modByMonic φ hc, coeff_map]

end h_arg_10212

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial number_field_polynomial_2

section h_arg_1075

private theorem aeval_succ_eq_pow_mul {ι W : Type} [CommRing W] (T : ι → Prop) [DecidablePred T] (n : ι)
    (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (polynomial_condition_succ T n E) = f n ^ (E.support.sup (multiindex_size T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (multiindex_size T)
  conv_rhs => rw [E.as_sum]
  simp only [polynomial_condition_succ, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : multiindex_size T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have height_bound_prod : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ multiindex_size T m := by
    simp only [Finsupp.prod, multiindex_size, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [height_bound_prod]
  have hD : f n ^ D = f n ^ (D - multiindex_size T m) * f n ^ multiindex_size T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ multiindex_size T m * u ^ multiindex_size T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - multiindex_size T m)) * hu'

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_unit_power_factor (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxiliary_number_field_polynomial)) (E : indexed_int_mv_polynomial 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval x (transform_polynomial E) = U * witt_eval_hom x E := by
  classical
  unfold transform_polynomial
  rw [aeval_succ_eq_pow_mul _ _ x _ (Ring.mul_inverse_cancel _ h₁)]
  rw [aeval_succ_eq_pow_mul _ _ _ (Ring.inverse (x (den false))) (by
    simpa [has_boolean_tag, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [aeval_succ_eq_pow_mul _ _ _ (Ring.inverse (x auxiliary_number_field_polynomial)) (by
    simpa [has_boolean_tag, auxiliary_number_field_polynomial] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [has_boolean_tag, den]
  have e₂ : ¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true auxiliary_number_field_polynomial := by
    simp [has_boolean_tag, auxiliary_number_field_polynomial]
  have e₃ : ¬ has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false auxiliary_number_field_polynomial := by
    simp [has_boolean_tag, auxiliary_number_field_polynomial]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ?_, congrArg₂ (· * ·) rfl ?_⟩
  · exact ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _)
  rw [witt_eval_hom, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  congr 1
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [polynomial_witt_coordinate, has_boolean_tag, is_right_left_right, den, auxiliary_number_field_polynomial]

end h_arg_1075

section Roots

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem polynomial_branch_spec (c : Bool) : (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold branch_polynomial
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem eval_map_witt_aeval (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ρ : WittVector p S) {κ : Type}
    (q : κ → Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')) (G : MvPolynomial κ ℤ) :
    ((aeval q G).map (witt_eval_hom x)).eval ρ = aeval (fun v => ((q v).map (witt_eval_hom x)).eval ρ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G₁ G₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X G v h => simp [h]

private theorem eval_lift_witt_coordinates (c : Bool) (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ((aeval (frame_rank_coordinates c) G).map (witt_eval_hom x)).eval ρ = aeval (lift_witt_coordinates c x ρ) G :=
  eval_map_witt_aeval x ρ _ G

private theorem witt_branch_root_evaluation (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxiliary_number_field_polynomial))
    (ρ : WittVector p S)
    (h_monic_17 : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).Monic)
    (exists_weighted_homogeneous_monic_relation : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).natDegree = d')
    (has_matrix_derivative_at_ratio : 0 < d')
    (hρ : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).eval ρ = 0)
    (H : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d'))
    (hN : (aeval x (transform_polynomial (weighted_coeff (branch_polynomial true) d' H))).coeff 0 ≠ 0) :
    ((H.map (witt_eval_hom x)).eval ρ).coeff 0 ≠ 0 := by
  obtain ⟨U, -, hU⟩ := witt_unit_power_factor x h₁ h₂ h₃ (weighted_coeff (branch_polynomial true) d' H)
  rw [hU, map_weighted_coeff _ _ _ (polynomial_branch_spec true)] at hN
  obtain ⟨k, hk⟩ := eval_dvd_weighted_coeff_of_root _ (H.map (witt_eval_hom x)) h_monic_17 exists_weighted_homogeneous_monic_relation has_matrix_derivative_at_ratio ρ hρ
  rw [hk, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at hN
  exact left_ne_zero_of_mul (right_ne_zero_of_mul hN)

private theorem witt_branch_root_relation (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxiliary_number_field_polynomial))
    (ρ : WittVector p S)
    (h_monic_17 : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).Monic)
    (exists_weighted_homogeneous_monic_relation : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).natDegree = d')
    (has_matrix_derivative_at_ratio : 0 < d')
    (hρ : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).eval ρ = 0)
    (F : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d'))
    (hF : ∀ k, aeval x (transform_polynomial (polynomial_coefficient_vector true F k)) = 0) :
    (F.map (witt_eval_hom x)).eval ρ = 0 := by
  rw [eval_eq_sum_mod_monic _ _ h_monic_17 exists_weighted_homogeneous_monic_relation has_matrix_derivative_at_ratio ρ hρ]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨U, hU, hE⟩ := witt_unit_power_factor x h₁ h₂ h₃ (polynomial_coefficient_vector true F k)
  rw [hF k] at hE
  have h0 : witt_eval_hom x ((F %ₘ branch_polynomial true).coeff k) = 0 := (hU.mul_right_eq_zero).mp hE.symm
  rw [← Polynomial.map_modByMonic _ (polynomial_branch_spec true), Polynomial.coeff_map, h0, zero_mul]

end Roots

private theorem proportionality_of_power_relations {K ι : Type} [Field K] [Fintype ι] (p g : ℕ) [Fact p.Prime]
    [CharP K p] (B w Q : ι → K) (G : K) (hG : G ≠ 0) (hbz : ∑ f, B f * w f ^ g = G ^ g)
    (h_loc_11455 : ∀ f f', w f' ^ (p * g) * Q f = w f ^ (p * g) * Q f') (f₀ : ι) (hf₀ : Q f₀ ≠ 0) :
    ∑ f, B f ^ p * Q f ≠ 0 := by
  intro hsum
  have key : (∑ f, B f ^ p * Q f) * w f₀ ^ (p * g) = (G ^ g) ^ p * Q f₀ := by
    rw [← hbz, sum_pow_char, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_assoc, mul_comm (Q f), h_loc_11455 f f₀]
    ring
  rw [hsum, zero_mul] at key
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hG)) hf₀ key.symm

theorem prime_index_condition_4 : eventual_witt_nonvanishing_transfer := by
  intro 𝒞 d₀ d' g e b a a' a₀ α
  refine ⟨0, fun p _ _ _ P hP R hR x ρ h_loc_8005 hunit hsplit hP0 => ?_⟩
  classical
  have hu := isUnit_iff_ne_zero.mp hunit
  simp only [theta_parameter_polynomial, map_mul, Fintype.prod_bool, aeval_X, WittVector.mul_coeff_zero,
    mul_ne_zero_iff] at hu
  obtain ⟨⟨⟨⟨⟨⟨h_arg_1514, h_df⟩, h_arg_4374⟩, ⟨⟨_, hA⟩, hG⟩, _⟩, h_loc_24857⟩, h_loc_6648⟩, _⟩ := hu
  have hu₁ : IsUnit (x (den true)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_arg_1514
  have hu₂ : IsUnit (x (den false)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_df
  have hu₃ : IsUnit (x auxiliary_number_field_polynomial) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_arg_4374
  have h_mem_1036 : ∀ i, aeval x (transform_polynomial (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i))
      = 0 := fun i => h_loc_8005 (Sum.inl (true, i))
  obtain ⟨-, -, h_loc_19996⟩ := hR
  rw [h_loc_19996 (PrimeLocalAnalysis.padic_matrix_set_transform p) x ρ h_mem_1036 (isUnit_iff_ne_zero.mpr h_arg_1514) hsplit]
  have h_monic_17 : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).Monic := by
    rw [hsplit]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have exists_weighted_homogeneous_monic_relation : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).natDegree = d' := by
    rw [hsplit, Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  have scaled_root_bound : ∀ σ, ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).eval (ρ σ)
      = 0 := fun σ => by
    rw [hsplit, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  refine mul_ne_zero (pow_ne_zero _ h_arg_1514) (Finset.prod_ne_zero_iff.mpr fun σ _ => ?_)
  have has_matrix_derivative_at_ratio : 0 < d' := Fin.pos σ
  have nz := fun H hN => witt_branch_root_evaluation x hu₁ hu₂ hu₃ (ρ σ) h_monic_17 exists_weighted_homogeneous_monic_relation has_matrix_derivative_at_ratio (scaled_root_bound σ) H hN
  have mem_zero_locus_iff := fun F hF => witt_branch_root_relation x hu₁ hu₂ hu₃ (ρ σ) h_monic_17 exists_weighted_homogeneous_monic_relation has_matrix_derivative_at_ratio (scaled_root_bound σ) F hF
  have h_loc_2928 := nz _ hA
  rw [Polynomial.map_comp, Polynomial.eval_comp] at h_loc_2928
  have h_ne_zero_71 : (lift_witt_coordinates true x (ρ σ) (Sum.inl a₀)).coeff 0 ≠ 0 := nz _ h_loc_24857
  have hrel : ∀ G ∈ 𝒞.defining_polynomials, aeval (lift_witt_coordinates true x (ρ σ)) G = 0 := fun G hG => by
    have := mem_zero_locus_iff _ fun k => h_loc_8005 (Sum.inl (true, Sum.inr (Sum.inl (⟨G, hG⟩, k))))
    rwa [eval_lift_witt_coordinates] at this
  have exists_ad_nilpotent_eigenvector_of_row_pairings : 𝒞.DifferentialGenericPoint (lift_witt_coordinates true x (ρ σ)) := by
    refine ⟨fun G hG => ?_, α, isUnit_iff_ne_zero.mpr ?_⟩
    · have hlo_136 : Ideal.span (𝒞.defining_polynomials : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
        Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
      have hle : Ideal.span (𝒞.defining_polynomials : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
          RingHom.ker (aeval (lift_witt_coordinates true x (ρ σ))) :=
        Ideal.span_le.mpr fun G' hG' => RingHom.mem_ker.mpr (hrel G' hG')
      exact RingHom.mem_ker.mp (hle (by rw [hlo_136]; exact hG))
    · have := nz _ h_loc_6648
      rwa [eval_lift_witt_coordinates] at this
  have hbz := mem_zero_locus_iff _ fun k => h_loc_8005 (Sum.inl (true, Sum.inr (Sum.inr k)))
  simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    eval_lift_witt_coordinates] at hbz
  have h_loc_12018 := congrArg WittVector.constantCoeff hbz
  simp only [map_sub, map_sum, map_mul, map_pow, map_zero, sub_eq_zero] at h_loc_12018
  have hG₀ := nz _ hG
  obtain ⟨f₀, hf₀⟩ := hP0 σ
  have h_loc_11455 := (hP.2 (PrimeLocalAnalysis.padic_matrix_set_transform p) (lift_witt_coordinates true x (ρ σ)) exists_ad_nilpotent_eigenvector_of_row_pairings).1
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_loc_2928) (pow_ne_zero _ ?_)) (pow_ne_zero _ h_ne_zero_71)
  exact proportionality_of_power_relations p g _
    (fun f => (aeval (lift_witt_coordinates true x (ρ σ)) (𝒞.W f)).coeff 0) _ _ hG₀ h_loc_12018 h_loc_11455 f₀ hf₀

end w_arith.AbelianHeights_1
