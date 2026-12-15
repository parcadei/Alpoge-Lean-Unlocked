module
public import P.ThetaCoordinatePair_M33885

@[expose] public section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private theorem eval_comp_eq_eval_map {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (P : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f P z = eval₂ i (fun c => f c z) P := by
  have h := map_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f
    (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hc] at h
  exact h

private theorem mem_theta_ideal_iff {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Der_100 g M) L) :
    P ∈ period_relation_ideal L i τ M ↔ ∀ z, eval₂ i (fun c => the_102 M τ z c) P = 0 := by
  unfold period_relation_ideal
  rw [RingHom.mem_ker]
  constructor
  · intro h z
    have hz := congrFun h z
    rw [eval_comp_eq_eval_map] at hz
    exact hz
  · intro h
    funext z
    rw [eval_comp_eq_eval_map]
    exact h z

private theorem period_evaluation_polynomial_compatibility {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} (hρ : period_evaluation_compatible L i τ M F ρ)
    (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ)
    (hz : eval₂ i (fun c => the_102 M τ z c) P ≠ 0) : ρ P ≠ 0 := by
  intro h
  have hmem : P ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
  rw [hρ, mem_theta_ideal_iff] at hmem
  exact hz (hmem z)

private theorem eval_specialize_variable_block {L : Type} [Field L] (i : L →+* ℂ)
    (y : Der_100 g M → L) (v : Der_100 g M → ℂ)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) L) :
    eval₂ i v (specialize_variable_block y P) = eval₂ i (Sum.elim (i ∘ y) v) P := by
  unfold specialize_variable_block
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext c
  cases c <;> simp

private theorem eval_homogeneous_smul_left {σ τ L : Type} [CommSemiring L] (i : L →+* ℂ) (κ : ℂ)
    (u : σ → ℂ) (v : τ → ℂ) (P : MvPolynomial (σ ⊕ τ) L) (d : ℕ)
    (hP : P.IsWeightedHomogeneous (Sum.elim (fun _ => 1) fun _ => 0) d) :
    eval₂ i (Sum.elim (κ • u) v) P = κ ^ d * eval₂ i (Sum.elim u v) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod]
  have key : ∀ x, Sum.elim (κ • u) v x ^ m x =
      κ ^ (m x * Sum.elim (fun _ => 1) (fun _ => 0) x) * Sum.elim u v x ^ m x := by
    intro x
    cases x with
    | inl a => simp [mul_pow]
    | inr b => simp
  rw [Finset.prod_congr rfl fun x _ => key x, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ m.support, m x * Sum.elim (fun _ => 1) (fun _ => 0) x = d := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hsum]
  ring

private theorem is_homogeneous_specialize_variable_block {L : Type} [Field L] (y : Der_100 g M → L)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) L) (e : ℕ)
    (hP : P.IsWeightedHomogeneous (rank_condition_index g M) e) :
    (specialize_variable_block y P).IsHomogeneous e := by
  classical
  unfold specialize_variable_block
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, Finsupp.prod]
  have height_bound_prod : (∏ x ∈ m.support, (Sum.elim (fun c => C (y c)) X x :
      MvPolynomial (Der_100 g M) L) ^ m x).IsHomogeneous
        (∑ x ∈ m.support, rank_condition_index g M x * m x) := by
    refine IsHomogeneous.prod _ _ _ fun x _ => ?_
    cases x with
    | inl c => simpa [rank_condition_index] using (isHomogeneous_C _ (y c)).pow (m (Sum.inl c))
    | inr c => simpa [rank_condition_index] using (isHomogeneous_X L c).pow (m (Sum.inr c))
  have hsum : ∑ x ∈ m.support, rank_condition_index g M x * m x = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul, mul_comm]
  rw [hsum] at height_bound_prod
  simpa [algebraMap_eq] using height_bound_prod.C_mul (P.coeff m)

private theorem frobenius_substitution_bound {σ L : Type} [Field L] (i : L →+* ℂ) (A : MvPolynomial σ ℂ)
    (hA : ∀ m, A.coeff m ∈ i.range) : ∃ A' : MvPolynomial σ L, A'.map i = A := by
  classical
  have h : A ∈ Set.range (MvPolynomial.map i) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact RingHom.mem_range.mp (hA m)
  exact h

private theorem weighted_homogeneous_of_map {σ L : Type} [Field L] (i : L →+* ℂ) {w : σ → ℕ}
    {n : ℕ} {P : MvPolynomial σ L} (h : (P.map i).IsWeightedHomogeneous w n) :
    P.IsWeightedHomogeneous w n := by
  intro m hm
  apply h
  rw [coeff_map]
  exact (map_ne_zero i).mpr hm

private theorem exists_theta_value_ne_zero {T : Finset (Der_100 g M)}
    (τ : Matrix (Fin g) (Fin g) ℂ) (hT : admissible_rank_indices M T)
    (h : eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T) ≠ 0) : ∃ c, theta_value_at_level M τ c ≠ 0 := by
  have h0 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨Nat.zero_lt_two, Nat.zero_lt_two⟩
  obtain ⟨c, hc, -⟩ := hT.2.2.2 h0
  refine ⟨c, ?_⟩
  simp only [rank_condition_polynomial_1, map_prod, eval_X] at h
  exact (Finset.prod_ne_zero_iff.mp h) c hc

theorem number_field_extension_condition_holds_4 : number_field_extension_condition_92 := by
  intro h_loc_4299 h_loc_15221 hMod h_loc_2886 h_loc_17789 h_arg_9759 h_loc_11407 h_loc_19073 hcyc ring_hom_ext_of_surjective_mod h_loc_19782 h_loc_15538 _ g
  obtain ⟨M₁, hM₁, h_arg_1262⟩ := h_loc_4299 g
  obtain ⟨M₂, hM₂, h_arg_1567⟩ := h_arg_9759 g
  obtain ⟨M₃, h_loc_4806, h_arg_7351⟩ := h_loc_19782 g
  refine ⟨M₁ * M₂ * M₃ * 4, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM₁ hM₂) h_loc_4806) (by norm_num),
    fun M hM hdvd => ?_⟩
  have h1 : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * 4, by ring⟩ hdvd
  have h2 : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * 4, by ring⟩ hdvd
  have h3 : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * 4, by ring⟩ hdvd
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  intro τ hτ L _ _ i y hy hζ F _ _ ρ hρ
  obtain ⟨I, hI⟩ := h_arg_7351 M hM h3 τ hτ 0
  obtain ⟨T, hT, h_ne_zero_192⟩ := h_loc_15538 g M hM h4 τ hτ
  obtain ⟨b, hb⟩ := exists_theta_value_ne_zero τ hT h_ne_zero_192
  obtain ⟨A, B, d, e, hAK, hBK, hA, hB, local_valuation_transfer_of_variable_family, z₁, h_mem_1702, h_loc_23649⟩ := h_arg_1262 M hM h1 τ hτ I b hb ⟨0, hI⟩
  have hrhs : (2 * Real.pi * Complex.I) ^ g * eval (theta_coordinate_pair_1 M τ z₁) A *
      theta_value_at_level M τ b ^ 2 * the_102 M τ z₁ (I none) ^ (g + 1) ≠ 0 := by
    rw [← local_valuation_transfer_of_variable_family τ hτ z₁]
    exact mul_ne_zero h_mem_1702 h_loc_23649
  have h_loc_7099 : eval (theta_coordinate_pair_1 M τ z₁) A ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  have hc₀ : the_102 M τ z₁ (I none) ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  obtain ⟨⟨ζ', hζ'⟩, -⟩ := hcyc M hM L i i hζ
  obtain ⟨scale_dominates_family, rfl⟩ := frobenius_substitution_bound i A fun m => h_loc_19073 M L i ζ' hζ' _ (hAK m)
  obtain ⟨local_basis_condition, rfl⟩ := frobenius_substitution_bound i B fun m => h_loc_19073 M L i ζ' hζ' _ (hBK m)
  have h_loc_18930 : is_bihomogeneous scale_dominates_family d e :=
    ⟨weighted_homogeneous_of_map i hA.1, weighted_homogeneous_of_map i hA.2⟩
  have h_loc_12207 : is_bihomogeneous local_basis_condition d e :=
    ⟨weighted_homogeneous_of_map i hB.1, weighted_homogeneous_of_map i hB.2⟩
  obtain ⟨infinite_place_bounds_1, h_ne_zero_697⟩ := hy
  have hsub : ∀ (z : Fin g → ℂ) (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) L),
      P.IsWeightedHomogeneous (paired_derivation_degree g M) d →
      eval (theta_coordinate_pair_1 M τ z) (P.map i) =
        infinite_place_bounds_1 ^ d * eval₂ i (fun c => the_102 M τ z c) (specialize_variable_block y P) := by
    intro z P hP
    rw [eval_map, eval_specialize_variable_block, ← eval_homogeneous_smul_left i infinite_place_bounds_1 _ _ P d hP]
    unfold theta_coordinate_pair_1
    rw [h_ne_zero_697]
  have h_le_5125 : ρ (specialize_variable_block y scale_dominates_family) ≠ 0 := by
    refine period_evaluation_polynomial_compatibility hρ _ z₁ fun h => h_loc_7099 ?_
    rw [hsub z₁ scale_dominates_family h_loc_18930.1, h, mul_zero]
  have h_loc_19218 : ρ (specialize_variable_block y local_basis_condition) ≠ 0 := by
    refine period_evaluation_polynomial_compatibility hρ _ z₁ fun h => h_mem_1702 ?_
    rw [hsub z₁ local_basis_condition h_loc_12207.1, h, mul_zero]
  have h_ne_zero_464 : ρ (X (I none)) ≠ 0 :=
    period_evaluation_polynomial_compatibility hρ _ z₁ (by rwa [eval₂_X])
  obtain ⟨z₀, hz₀⟩ := h_loc_11407 g M τ hM hτ (standard_derivation_conditions hM)
  have h_lt_505 : ρ (X (standard_derivation_conditions hM)) ≠ 0 :=
    period_evaluation_polynomial_compatibility hρ _ z₀ (by rwa [eval₂_X])
  have hyb : y b ≠ 0 := by
    intro h
    apply hb
    rw [h_ne_zero_697]
    simp [h]
  have hgen := h_arg_1567 M hM h2 τ hτ L i y ⟨infinite_place_bounds_1, h_ne_zero_697⟩ hζ
  obtain ⟨x, hx, h_loc_6446⟩ := h_loc_17789 g M hM τ hτ L i F ρ hρ h_lt_505 hgen I ⟨z₁, h_loc_23649⟩
  obtain ⟨m₀, parabolic_automorphism_and_mul_inv, hmf⟩ := hMod g M hM L y F ρ b (specialize_variable_block y scale_dominates_family)
    (specialize_variable_block y local_basis_condition) e x (is_homogeneous_specialize_variable_block y scale_dominates_family e h_loc_18930.2)
    (is_homogeneous_specialize_variable_block y local_basis_condition e h_loc_12207.2) h_le_5125 h_loc_19218 hyb h_lt_505 h_loc_6446
  refine ⟨m₀, fun s k hk galois_compatibility_of_surjective_hom σ hσ τ' κ hτ' exists_det_difference_representation h_loc_13536 => ?_⟩
  obtain ⟨φ, hφ⟩ := ring_hom_ext_of_surjective_mod L i s
  have h_surj_15 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  have h_loc_8490 : φ (complex_level_coefficient M 1) = complex_level_coefficient M k := by
    rw [← hζ', hφ, galois_compatibility_of_surjective_hom ζ' hζ']
  have hlo_166 := h_loc_15221 g M hM φ k hk h_loc_8490 σ hσ I b (scale_dominates_family.map i) (local_basis_condition.map i) hAK hBK local_valuation_transfer_of_variable_family τ' hτ'
  simp only [map_map, h_surj_15] at hlo_166
  have hε : ∀ c : Der_100 g M, rank_condition_coefficient M k c ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hκ : κ ≠ 0 := by
    obtain ⟨T', hT', h_loc_2101⟩ := h_loc_15538 g M hM h4 τ' hτ'
    obtain ⟨c', hc'⟩ := exists_theta_value_ne_zero τ' hT' h_loc_2101
    intro h
    have hc := congrFun h_loc_13536 (σ.symm c')
    simp only [h, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at hc
    exact mul_ne_zero (hε _) hc' hc
  exact h_loc_2886 g M hM L y F ρ m₀ I b scale_dominates_family local_basis_condition d e s τ' σ (rank_condition_coefficient M k) κ h_loc_18930 h_loc_12207 hyb hκ h_le_5125 h_ne_zero_464
    (fun j => by rw [parabolic_automorphism_and_mul_inv j]; exact hx j) hmf hτ' hε exists_det_difference_representation h_loc_13536 hlo_166

end w_arith.AbelianHeights_1
