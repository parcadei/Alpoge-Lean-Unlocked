import P.ModelLiftingPrinciples_M15797
import P.AevalConstantsEqConstant_M80583
import P.SuccSuccSqLeEx_M13837
import P.LaurentConditionOfNormalizedGapBasis_M90030
import P.TorusApproximationOfLinearMaps_M81413
import P.EffectiveFormBoundMono_M69782
import P.IterateDominatesQuadratic_M19678

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
open OppositeUnipotentFactorization
open HahnSeries (single)
open PolynomialFactorization MvPolynomialLift

variable {g : ℕ}


section Maps

variable {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']

private theorem map_map_1 (C : FixedPairDecomposition A g) (ρ : A →+* A') (ρ' : A' →+* A'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem family_bound_map (C : FixedPairDecomposition A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).fif_100 (ρ ∘ b) = (C.fif_100 b).map ρ := by
  ext n
  simp [FixedPairDecomposition.fif_100, FixedPairDecomposition.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem map_tensor_retraction {N : ℕ} (C : FixedPairDecomposition A g) (ρ : A →+* A') (co : Fin N → ℕ × ℤ) (p : Fin N) :
    (C.map ρ).exists_embedding_tensor_retraction co p = ρ (C.exists_embedding_tensor_retraction co p) := rfl

private theorem laurent_equiv_compatibility (specializes_to_endomorphism_polynomial : BoundedPolynomialPresentation) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : laurent_series_condition a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : has_unit_multiplier 1 Φ)
    (h_loc_10489 : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : has_unit_multiplier 1 Ψ)
    (h_arg_1823 : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', h_analytic_55, hcomm⟩ := (((specializes_to_endomorphism_polynomial.submodule_eq_2 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at h_analytic_55
  have h_monic_17 : laurent_series_condition a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, h_loc_10489, BaseChange.map_single_1, map_one]
  have := (specializes_to_endomorphism_polynomial.root A' a (y.map ρ) ha hu' h_monic_17).unique ⟨hΨ, h_arg_1823⟩ ⟨h_analytic_55, h1⟩
  intro z
  rw [this, hcomm]

private theorem laurent_functional_map (C : FixedPairDecomposition A g) (ρ : A →+* A') {Φ : A⸨X⸩ → A⸨X⸩} {Ψ : A'⸨X⸩ → A'⸨X⸩}
    (h : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ) (S : Finset ℕ) :
    (C.map ρ).laurent_finite_functional Ψ S = ρ (C.laurent_finite_functional Φ S) := by
  unfold FixedPairDecomposition.laurent_finite_functional
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [FixedPairDecomposition.map, h, RingHom.mapMatrix_apply, HahnSeries.map_coeff]

private theorem aeval_rename_eq_map {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

private theorem right_inverse_unique {a x y : A} (hx : a * x = 1) (hy : a * y = 1) : x = y := by
  calc x = x * (a * y) := by rw [hy, mul_one]
    _ = (a * x) * y := by ring
    _ = y := by rw [hx, one_mul]

private theorem is_unit_double_genus (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem sup_lt_twice_genus (hg : 0 < g) {S : Finset ℕ} (hS : bounded_triple g S) : S.sup id < 2 * g :=
  (Finset.sup_lt_iff (by simp; omega)).2 fun i hi => (hS.2 i hi).2

private theorem aeval_of_compatible_coordinates {σ V L : Type} [CommRing L] [Algebra A L] {δ : σ → A} (m : A)
    [IsLocalization.Away m L] (h : Function.Surjective (aeval δ : MvPolynomial σ ℤ → A)) (γ : V → L) (e : σ → V)
    (i : V) (he : ∀ k, γ (e k) = algebraMap A L (δ k)) (hi : γ i = IsLocalization.Away.invSelf m) :
    Function.Surjective (aeval γ : MvPolynomial V ℤ → L) := by
  have key : ∀ q : MvPolynomial σ ℤ, aeval (γ ∘ e) q = algebraMap A L (aeval δ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, he]
  intro z
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj m z
  obtain ⟨q, rfl⟩ := h a
  refine ⟨rename e q * X i ^ n, ?_⟩
  rw [map_mul, map_pow, aeval_rename, aeval_X, hi, key, ← hz]
  try simp only [map_pow]
  rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

end Maps

theorem polynomial_auxiliary_condition_1 : model_lifting_reduction_hypothesis := by
  intro cells polynomial_compatibility_9 log_exp_condition auxiliary_condition_33 base_condition_24 base_condition_16 g N S₀ co hg h_loc_5334 co_mul_vec_eq_map_of_real_mul_vec hrange S hS
  obtain ⟨U, _, t, SeparatingPolynomialData, ht, h_loc_20016, h_arg_10495, hsurj, huniv, noe_100⟩ := auxiliary_condition_33 g N S₀ co hg h_loc_5334 hrange
  have specializes_to_endomorphism_polynomial := cells.specializes_to_endomorphism_polynomial
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let finite_size_condition_1 := SeparatingPolynomialData.map ιB
  have hCB : finite_size_condition_1.theta_value_entry_nonvanishing := BaseChange.normalized_gap_basis_map ιB h_loc_20016
  have h_loc_9423 : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have h_loc_3016 : laurent_series_condition (2 * g) (finite_size_condition_1.fif_100 (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    PolynomialRestriction_3.laurent_condition_of_normalized_gap_basis_1 hCB le_rfl _
  obtain ⟨h_arg_12639, ⟨h_ne_zero_136, h_arg_1984⟩, -⟩ := specializes_to_endomorphism_polynomial.root _ (2 * g) (finite_size_condition_1.fif_100 X) (by omega) (is_unit_double_genus hg h_loc_9423) h_loc_3016
  obtain ⟨m0, hm0⟩ : ∃ m, m = finite_size_condition_1.laurent_finite_functional h_arg_12639 S := ⟨_, rfl⟩
  let lam : MvPolynomial (Fin (2 * g)) U →+* Localization.Away m0 := algebraMap _ _
  let intermediate_field_matrix_condition_8 := finite_size_condition_1.map lam
  have intermediate_field_matrix_2 : intermediate_field_matrix_condition_8.theta_value_entry_nonvanishing := BaseChange.normalized_gap_basis_map lam hCB
  have h_le_2284 : (small g : Localization.Away m0) * lam (ιB t) = 1 := by
    rw [← map_natCast lam, ← map_mul, h_loc_9423, map_one]
  have h_loc_19759 : intermediate_field_matrix_condition_8.fif_100 (lam ∘ X) = (finite_size_condition_1.fif_100 X).map lam := family_bound_map finite_size_condition_1 lam X
  obtain ⟨h_arg_8194, ⟨h_arg_8821, h_arg_9365⟩, -⟩ := specializes_to_endomorphism_polynomial.root _ (2 * g) (intermediate_field_matrix_condition_8.fif_100 (lam ∘ X)) (by omega)
    (is_unit_double_genus hg h_le_2284) (PolynomialRestriction_3.laurent_condition_of_normalized_gap_basis_1 intermediate_field_matrix_2 le_rfl _)
  have h_loc_12891 : ∀ z, h_arg_8194 (z.map lam) = (h_arg_12639 z).map lam :=
    laurent_equiv_compatibility specializes_to_endomorphism_polynomial lam (by omega) (is_unit_double_genus hg h_loc_9423) h_loc_3016 h_ne_zero_136 h_arg_1984 h_arg_8821 (by rw [← h_loc_19759]; exact h_arg_9365)
  have h_loc_11530 : intermediate_field_matrix_condition_8.laurent_finite_functional h_arg_8194 S = lam m0 := by
    rw [laurent_functional_map finite_size_condition_1 lam h_loc_12891 S]
    congr 1
    exact hm0.symm
  obtain ⟨C', hC', h_arg_10037, h_arg_10456⟩ := (specializes_to_endomorphism_polynomial.move _ g intermediate_field_matrix_condition_8 1 h_arg_8194 S intermediate_field_matrix_2 h_arg_8821 hS).1
    (by rw [h_loc_11530]; exact IsLocalization.Away.algebraMap_isUnit m0)
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (SeparatingPolynomialData.exists_embedding_tensor_retraction co p)) (Sum.elim X fun _ => ιB t)
  have h_surj_36 : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine PolynomialDegree_1.aeval_surjective_of_factorization γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (PolynomialDegree_1.aeval_surjective_sum_variables (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  let γ₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Localization.Away m0 :=
    Sum.elim (fun p => lam (ιB (SeparatingPolynomialData.exists_embedding_tensor_retraction co p)))
      (Sum.elim (fun h => lam (X h)) ![lam (ιB t), IsLocalization.Away.invSelf (S := Localization.Away m0) m0])
  have h_loc_9982 := aeval_of_compatible_coordinates (L := Localization.Away m0) m0 h_surj_36 γ₁
    (Sum.elim Sum.inl (Sum.elim (fun h => Sum.inr (Sum.inl h)) fun _ => Sum.inr (Sum.inr 0)) :
      Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin (2 * g) ⊕ Fin 2) (Sum.inr (Sum.inr 1))
    (fun k => by
      rcases k with p | h | i
      · rfl
      · rfl
      · rw [Fin.fin_one_eq_zero i]; rfl) rfl
  obtain ⟨finset_spec, h_lt_557, h_loc_18427, h_arg_13795⟩ := polynomial_compatibility_9.1 _ _ γ₀ h_surj_36
  obtain ⟨ν₁, hν₁, h_loc_11100, h_arg_4323⟩ := polynomial_compatibility_9.1 _ _ γ₁ h_loc_9982
  have hfB := noe_100 _ ιB finset_spec h_lt_557 (h_loc_18427 (Sum.inr (Sum.inr 0))) (fun p => h_loc_18427 (Sum.inl p))
  have h_le_4646 : ∀ j, has_normalized_inverse_data ν₁ (ex^[20 * (g + j + 1)] g) (intermediate_field_matrix_condition_8.f j) :=
    noe_100 _ (lam.comp ιB) ν₁ hν₁ (h_loc_11100 (Sum.inr (Sum.inr 0))) (fun p => h_loc_11100 (Sum.inl p))
  obtain ⟨h_loc_11109, h_arg_14429, h_monic_31⟩ := h_arg_13795 m0 _ (hm0 ▸ gap_basis_coefficient_bound log_exp_condition base_condition_24 finset_spec h_lt_557 hg hCB h_loc_9423
    (h_loc_18427 (Sum.inr (Sum.inr 0))) X (fun h => h_loc_18427 (Sum.inr (Sum.inl h))) hfB h_ne_zero_136 h_arg_1984 S)
  have hw : intermediate_field_matrix_condition_8.laurent_finite_functional h_arg_8194 C'.card_mul_error_le * IsLocalization.Away.invSelf (S := Localization.Away m0) m0 = 1 := by
    rw [h_arg_10037, h_loc_11530, IsLocalization.Away.mul_invSelf]
  obtain ⟨h_loc_2086, hcoeff⟩ := normalized_gap_basis_estimate log_exp_condition base_condition_24 base_condition_16 ν₁ hν₁ hg intermediate_field_matrix_2 hC' h_le_2284
    (h_loc_11100 (Sum.inr (Sum.inr 0))) (lam ∘ X) (fun h => h_loc_11100 (Sum.inr (Sum.inl h))) h_le_4646 h_arg_8821 h_arg_9365 h_arg_10456 hw
    (h_loc_11100 (Sum.inr (Sum.inr 1)))
  obtain ⟨h_arg_8582, h_arg_9846, h_ne_zero_1135⟩ := h_arg_4323 _ _ h_loc_2086
  have htop : C'.top < 2 * g := by
    simpa [FixedPairDecomposition.top, h_arg_10037] using sup_lt_twice_genus hg hS
  choose h_loc_24132 h_arg_9468 hQe using fun h : Fin (2 * g) =>
    h_arg_4323 ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) _ (hcoeff _ (by omega) _ (by
      have : (0 : ℤ) ≤ ((4 * g + 2) ^ 2 : ℤ) := by positivity
      omega))
  have height_bound_scaled_monomial : ∀ p, co p ∈ bounded_standard_monomials g := fun p => by
    have : co p ∈ Set.range co := ⟨p, rfl⟩
    rw [hrange] at this
    exact this
  choose eq_zero_of_quadratic_nonpos h_arg_930 hQz using fun p : Fin N =>
    h_arg_4323 (C'.exists_embedding_tensor_retraction co p) _ (by
      have hp := height_bound_scaled_monomial p
      simp only [bounded_standard_monomials, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      exact hcoeff _ (by omega) _ (by omega))
  let h_loc_11538 : Fin 3 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun k => Sum.inr (Sum.inr (Fin.natAdd (2 * g) k))
  let joint_relation_ideal : Fin (2 * g) → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))
  let e₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim joint_relation_ideal fun _ => h_loc_11538 0)
  let e₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim joint_relation_ideal fun i => h_loc_11538 (Fin.castSucc i))
  have he₀ : Function.Injective e₀ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₀, joint_relation_ideal, h_loc_11538, Fin.ext_iff] at hh ⊢ <;> omega
  have he₁ : Function.Injective e₁ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₁, joint_relation_ideal, h_loc_11538, Fin.ext_iff] at hh ⊢ <;> omega
  let E : Fin 3 ⊕ Fin (2 * g) ⊕ Fin (2 * g) ⊕ Fin N → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ :=
    Sum.elim ![((small g : ℕ) : MvPolynomial _ ℤ) * X (h_loc_11538 0) - 1, rename e₀ h_loc_11109 * X (h_loc_11538 1) - 1,
        rename e₁ h_arg_8582 * X (h_loc_11538 2) - 1]
      (Sum.elim (fun h => if h.1 ∈ S₀ then X (joint_relation_ideal h) else 0)
        (Sum.elim (fun h => if h.1 ∉ S then rename e₁ (h_loc_24132 h) else 0)
          fun p => X (Sum.inr (Sum.inl p)) - rename e₁ (eq_zero_of_quadratic_nonpos p)))
  have hL2 : 2 ≤ ex^[109 * g + 68] g :=
    le_trans (by omega) (NatArithmetic_1.linear_pow_add_le_iterate_ex g (k := 109 * g + 68) (by omega))
  have h_loc_18716 : small g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := by
    have h1 := NatArithmetic_1.small_bound_le_pow_iterate g (k := 2) le_rfl
    have h2 : ex^[2] g ≤ ex^[109 * g + 68] g := NatArithmetic_1.monotone_iterate_ex_1 g (by omega)
    have h3 : 2 ^ ex^[2] g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h_loc_3752 : ∀ j, Bounded_1 (ex^[109 * g + 68] g + 3) (E j) := by
    rintro (k | h | h | p)
    · fin_cases k
      · exact bounded_nat_mul_var_sub_one h_loc_18716 _
      · exact bounded_mul_variable_sub_one (bounded_rename_of_le he₀ h_arg_14429) _
      · exact bounded_mul_variable_sub_one (bounded_rename_of_le he₁ h_arg_9846) _
    · show Bounded_1 _ (if h.1 ∈ S₀ then X (joint_relation_ideal h) else 0)
      split_ifs
      · exact degree_coeff_bound_variable (by omega) _
      · exact bounded_zero_1 _
    · show Bounded_1 _ (if h.1 ∉ S then rename e₁ (h_loc_24132 h) else 0)
      split_ifs
      all_goals first
        | exact bounded_zero_1 _
        | exact effective_form_bound_mono (s := ex^[109 * g + 68] g + 1) (by omega) (bounded_rename_of_le he₁ (h_arg_9468 h))
    · exact effective_form_bound_mono (by omega) (bounded_variable_sub (bounded_rename_of_le he₁ (h_arg_930 p)) _)
  have h_le_4222 : ex^[109 * g + 68] g + 3 ≤ geometric_bound_le_ack g := by
    have h1 := NatArithmetic_1.growth_dominates_twice_plus_one (ex^[109 * g + 68] g)
    have h2 : ex (ex^[109 * g + 68] g) = ex^[109 * g + 69] g := (Function.iterate_succ_apply' ex _ g).symm
    have h3 := NatArithmetic_1.iterate_ex_lt_geometric_bound (g := g) (k := 109 * g + 69) (by omega)
    omega
  obtain ⟨P, hPb, hP⟩ := exists_bounded_polynomial_system (card_auxiliary_indices_le co co_mul_vec_eq_map_of_real_mul_vec hrange) E h_loc_3752
  refine ⟨P, fun i => effective_form_bound_mono h_le_4222 (hPb i), ?_⟩
  intro L R _ _ _ ρ C hC z b
  have hvu : ∀ (u : Fin 3 → R) (k : Fin 3), Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u)) (h_loc_11538 k) = u k :=
    fun u k => by simp [h_loc_11538]
  have hvb : ∀ (u : Fin 3 → R) (h : Fin (2 * g)),
      Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u)) (joint_relation_ideal h) = b h := fun u h => by simp [joint_relation_ideal]
  have hE : ∀ u : Fin 3 → R, (∀ j, aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u))) (E j) = 0) ↔
      ((small g : R) * u 0 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u))) (rename e₀ h_loc_11109) * u 1 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u))) (rename e₁ h_arg_8582) * u 2 = 1) ∧
      (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) ∧
      (∀ h : Fin (2 * g), h.1 ∉ S →
        aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u))) (rename e₁ (h_loc_24132 h)) = 0) ∧
      ∀ p, z p = aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u))) (rename e₁ (eq_zero_of_quadratic_nonpos p)) := by
    intro u
    constructor
    · intro H
      refine ⟨⟨?_, ?_, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun p => ?_⟩
      · have := H (Sum.inl 0)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 1)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 2)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inr (Sum.inl h))
        simpa [E, hh, hvb] using this
      · have := H (Sum.inr (Sum.inr (Sum.inl h)))
        simpa [E, hh] using this
      · have := H (Sum.inr (Sum.inr (Sum.inr p)))
        simpa [E, sub_eq_zero] using this
    · rintro ⟨⟨h0, h1, h2⟩, analytic_polynomial_condition_of_special_linear, heq, hz⟩ (k | h | h | p)
      · fin_cases k
        · simp [E, hvu, h0]
        · simp [E, hvu, h1]
        · simp [E, hvu, h2]
      · by_cases hh : h.1 ∈ S₀
        · simp [E, hh, hvb, analytic_polynomial_condition_of_special_linear h hh]
        · simp [E, hh]
      · by_cases hh : h.1 ∈ S
        · simp [E, hh]
        · simp [E, hh, heq h hh]
      · simp [E, ← hz p]
  obtain ⟨σ, hσ⟩ := huniv L C (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hC.1 hC.2.2.1 hC.2.2.2
  let h_mem_1110 : MvPolynomial (Fin (2 * g)) U →+* R := MvPolynomial.eval₂Hom (ρ.comp σ) b
  have h_loc_18825 : ∀ a, h_mem_1110 (ιB a) = ρ (σ a) := fun a => MvPolynomial.eval₂Hom_C _ _ _
  have h_loc_6306 : ∀ h, h_mem_1110 (X h) = b h := fun h => MvPolynomial.eval₂Hom_X' _ _ _
  have h_loc_19439 : (small g : R) * ρ (σ t) = 1 := by
    rw [← map_natCast ρ, ← map_mul, ← map_natCast σ, ← map_mul, ht, map_one, map_one]
  have h_loc_8108 : IsUnit (small g : R) := ⟨⟨_, _, h_loc_19439, by rw [mul_comm]; exact h_loc_19439⟩, rfl⟩
  have projective_scalar_extension : C.map ρ = finite_size_condition_1.map h_mem_1110 := by
    rw [← hσ, map_map_1, map_map_1]
    congr 1
    exact RingHom.ext fun a => (h_loc_18825 a).symm
  have h_loc_8407 : (C.map ρ).theta_value_entry_nonvanishing := BaseChange.normalized_gap_basis_map ρ hC.1
  have h_loc_15746 : (C.map ρ).card_mul_error_le = S₀ := hC.2.2.2
  have h_loc_8395 : ∀ u : Fin 3 → R, u 0 = ρ (σ t) →
      ∀ k, h_mem_1110 (γ₀ k) = Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u)) (e₀ k) := by
    intro u hu
    rintro (p | h | i)
    · show h_mem_1110 (ιB _) = ρ (C.exists_embedding_tensor_retraction co p)
      rw [h_loc_18825, ← hσ, map_tensor_retraction]
    · show h_mem_1110 (X h) = Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u)) (joint_relation_ideal h)
      rw [h_loc_6306, hvb]
    · show h_mem_1110 (ιB t) = Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u)) (h_loc_11538 0)
      rw [h_loc_18825, hvu, hu]
  have h_loc_21812 : ∀ u : Fin 3 → R, u 0 = ρ (σ t) → ∀ hm : IsUnit (h_mem_1110 m0), h_mem_1110 m0 * u 1 = 1 →
      ∀ k, IsLocalization.Away.lift m0 hm (γ₁ k) =
        Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u)) (e₁ k) := by
    intro u hu hm h1
    have hψ : ∀ a, IsLocalization.Away.lift m0 hm (lam a) = h_mem_1110 a := IsLocalization.Away.lift_eq m0 hm
    rintro (p | h | i)
    · show IsLocalization.Away.lift m0 hm (lam (ιB _)) = ρ (C.exists_embedding_tensor_retraction co p)
      rw [hψ, h_loc_18825, ← hσ, map_tensor_retraction]
    · show IsLocalization.Away.lift m0 hm (lam (X h)) =
        Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u)) (joint_relation_ideal h)
      rw [hψ, h_loc_6306, hvb]
    · fin_cases i
      · show IsLocalization.Away.lift m0 hm (lam (ιB t)) =
          Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u)) (h_loc_11538 0)
        rw [hψ, h_loc_18825, hvu, hu]
      · show IsLocalization.Away.lift m0 hm (IsLocalization.Away.invSelf (S := Localization.Away m0) m0) =
          Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u)) (h_loc_11538 1)
        rw [hvu]
        refine right_inverse_unique (a := h_mem_1110 m0) ?_ (by simpa using h1)
        rw [← hψ m0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h_loc_8508 : ∀ hm : IsUnit (h_mem_1110 m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (C.map ρ).pair_decomposition_compatibility_1 S b (C'.map (IsLocalization.Away.lift m0 hm)) := by
    intro hm analytic_polynomial_condition_of_special_linear
    have h_loc_8354 : C.map ρ = intermediate_field_matrix_condition_8.map (IsLocalization.Away.lift m0 hm) := by
      rw [projective_scalar_extension, map_map_1]
      exact congrArg finite_size_condition_1.map (IsLocalization.Away.lift_comp (S := Localization.Away m0) m0 hm).symm
    have h_loc_2016 : b = IsLocalization.Away.lift m0 hm ∘ (lam ∘ X) := funext fun h => by
      simp only [Function.comp_apply]
      rw [IsLocalization.Away.lift_eq, h_loc_6306]
    obtain ⟨Φ', h_analytic_55, hcomm⟩ := (((specializes_to_endomorphism_polynomial.submodule_eq_2 _).2 1).2 h_arg_8194 h_arg_8821).2.2.1 R (IsLocalization.Away.lift m0 hm)
    have hiso := BaseChange.ordered_family_iso_map (IsLocalization.Away.lift m0 hm) h_arg_10456 h_analytic_55 hcomm
    rw [map_one] at h_analytic_55 hiso
    refine ⟨fun h hh => analytic_polynomial_condition_of_special_linear h (h_loc_15746 ▸ hh), BaseChange.normalized_gap_basis_map _ hC', h_arg_10037, Φ', by rw [h_loc_8354]; exact hiso, ?_⟩
    rw [h_loc_8354, h_loc_2016, family_bound_map, hcomm, h_arg_9365, BaseChange.map_single_1, map_one]
  have normal : ∀ hm : IsUnit (h_mem_1110 m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (∀ h : Fin (2 * g), h.1 ∉ S →
        IsLocalization.Away.lift m0 hm ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) = 0) →
      (C'.map (IsLocalization.Away.lift m0 hm)).RelatedMatrixImages := by
    intro hm analytic_polynomial_condition_of_special_linear heq
    refine ⟨((cells.finite_set_bound_12 R g (C.map ρ) hg h_loc_8108 h_loc_8407).1 S b _ (h_loc_8508 hm analytic_polynomial_condition_of_special_linear)).1, fun h hh hnot => ?_⟩
    exact heq ⟨h, hh⟩ (by simpa [FixedPairDecomposition.map, h_arg_10037] using hnot)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨D, hD, hDz⟩
    have analytic_polynomial_condition_of_special_linear : ∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0 := fun h hh => hD.1.1 h (h_loc_15746.symm ▸ hh)
    obtain ⟨-, h_loc_17076, h_loc_2606, h_arg_13740, h_arg_6042, h_arg_2043⟩ := hD.1
    obtain ⟨h_arg_899, h_arg_13067, h_arg_8556⟩ := (((specializes_to_endomorphism_polynomial.submodule_eq_2 _).2 1).2 h_arg_12639 h_ne_zero_136).2.2.1 R h_mem_1110
    rw [map_one] at h_arg_13067
    have h_loc_15380 : (C.map ρ).fif_100 b = (finite_size_condition_1.fif_100 X).map h_mem_1110 := by
      rw [projective_scalar_extension, ← family_bound_map]
      congr 1
      exact funext fun h => (h_loc_6306 h).symm
    have h_loc_9625 : laurent_series_condition (2 * g) ((C.map ρ).fif_100 b) := PolynomialRestriction_3.laurent_condition_of_normalized_gap_basis_1 h_loc_8407 le_rfl b
    have h_loc_1929 : h_arg_13740 = h_arg_899 := (specializes_to_endomorphism_polynomial.root R (2 * g) _ (by omega) (is_unit_double_genus hg h_loc_19439) h_loc_9625).unique
      ⟨h_arg_6042.1, h_arg_2043⟩ ⟨h_arg_13067, by rw [h_loc_15380, h_arg_8556, h_arg_1984, BaseChange.map_single_1, map_one]⟩
    have hm : IsUnit (h_mem_1110 m0) := by
      have hu := (specializes_to_endomorphism_polynomial.move R g (C.map ρ) 1 h_arg_13740 S h_loc_8407 h_arg_6042.1 hS).2 ⟨D, h_loc_17076, h_loc_2606, h_arg_6042⟩
      rw [h_loc_1929, projective_scalar_extension, laurent_functional_map finite_size_condition_1 h_mem_1110 h_arg_8556 S, ← hm0] at hu
      exact hu
    have h_loc_10294 : D = C'.map (IsLocalization.Away.lift m0 hm) :=
      ((cells.finite_set_bound_12 R g (C.map ρ) hg h_loc_8108 h_loc_8407).1 S b _ (h_loc_8508 hm analytic_polynomial_condition_of_special_linear)).2.1 D hD.1
    let u : Fin 3 → R := ![ρ (σ t), ↑hm.unit⁻¹, ↑hD.2.2.unit⁻¹]
    have hu0 : u 0 = ρ (σ t) := rfl
    have h1 : h_mem_1110 m0 * u 1 = 1 := hm.mul_val_inv
    refine ⟨u, fun i => ?_⟩
    revert i
    rw [hP R]
    refine (hE u).2 ⟨⟨h_loc_19439, ?_, ?_⟩, analytic_polynomial_condition_of_special_linear, fun h hh => ?_, fun p => ?_⟩
    · rw [aeval_rename_eq_map γ₀ e₀ _ h_mem_1110 (h_loc_8395 u hu0) h_loc_11109, h_monic_31]
      exact h1
    · rw [aeval_rename_eq_map γ₁ e₁ _ _ (h_loc_21812 u hu0 hm h1) h_arg_8582, h_ne_zero_1135, ← BaseChange.map_section_derivative_matrix, ← h_loc_10294]
      exact hD.2.2.mul_val_inv
    · rw [aeval_rename_eq_map γ₁ e₁ _ _ (h_loc_21812 u hu0 hm h1) (h_loc_24132 h), hQe h]
      have := hD.2.1.2 h.1 h.2 (by rw [h_loc_2606]; exact hh)
      rw [h_loc_10294] at this
      exact this
    · rw [aeval_rename_eq_map γ₁ e₁ _ _ (h_loc_21812 u hu0 hm h1) (eq_zero_of_quadratic_nonpos p), hQz p, ← map_tensor_retraction, ← h_loc_10294, hDz]
  · rintro ⟨u, hu⟩
    rw [hP R] at hu
    obtain ⟨⟨h0, h1, h2⟩, analytic_polynomial_condition_of_special_linear, heq, hz⟩ := (hE u).1 hu
    have hu0 : u 0 = ρ (σ t) := right_inverse_unique h0 h_loc_19439
    rw [aeval_rename_eq_map γ₀ e₀ _ h_mem_1110 (h_loc_8395 u hu0) h_loc_11109, h_monic_31] at h1
    have hm : IsUnit (h_mem_1110 m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [aeval_rename_eq_map γ₁ e₁ _ _ (h_loc_21812 u hu0 hm h1) h_arg_8582, h_ne_zero_1135] at h2
    refine ⟨C'.map (IsLocalization.Away.lift m0 hm), ⟨h_loc_8508 hm analytic_polynomial_condition_of_special_linear, normal hm analytic_polynomial_condition_of_special_linear fun h hh => ?_, ?_⟩, ?_⟩
    · have := heq h hh
      rwa [aeval_rename_eq_map γ₁ e₁ _ _ (h_loc_21812 u hu0 hm h1) (h_loc_24132 h), hQe h] at this
    · rw [BaseChange.map_section_derivative_matrix]
      exact ⟨⟨_, _, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    · funext p
      rw [map_tensor_retraction, ← hQz p, ← aeval_rename_eq_map γ₁ e₁ _ _ (h_loc_21812 u hu0 hm h1) (eq_zero_of_quadratic_nonpos p), ← hz p]
  · intro u hu u' hu'
    simp only [Set.mem_ofPred_eq] at hu hu'
    rw [hP R] at hu hu'
    obtain ⟨⟨h0, h1, h2⟩, -⟩ := (hE u).1 hu
    obtain ⟨⟨h_loc_23187, h_loc_21736, h2'⟩, -⟩ := (hE u').1 hu'
    have hu0 : u 0 = ρ (σ t) := right_inverse_unique h0 h_loc_19439
    have h_loc_19033 : u' 0 = ρ (σ t) := right_inverse_unique h_loc_23187 h_loc_19439
    rw [aeval_rename_eq_map γ₀ e₀ _ h_mem_1110 (h_loc_8395 u hu0) h_loc_11109, h_monic_31] at h1
    rw [aeval_rename_eq_map γ₀ e₀ _ h_mem_1110 (h_loc_8395 u' h_loc_19033) h_loc_11109, h_monic_31] at h_loc_21736
    have hm : IsUnit (h_mem_1110 m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [aeval_rename_eq_map γ₁ e₁ _ _ (h_loc_21812 u hu0 hm h1) h_arg_8582, h_ne_zero_1135] at h2
    rw [aeval_rename_eq_map γ₁ e₁ _ _ (h_loc_21812 u' h_loc_19033 hm h_loc_21736) h_arg_8582, h_ne_zero_1135] at h2'
    funext k
    fin_cases k
    · exact hu0.trans h_loc_19033.symm
    · exact right_inverse_unique h1 h_loc_21736
    · exact right_inverse_unique h2 h2'

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
