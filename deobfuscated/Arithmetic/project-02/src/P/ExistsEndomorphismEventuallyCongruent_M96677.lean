import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem map_id_1 (C : FixedPairDecomposition R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk card_mul_error_le f =>
    simp only [FixedPairDecomposition.map, FixedPairDecomposition.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem map_gap_series {R' : Type} [CommRing R'] (C : FixedPairDecomposition R g) (ρ : R →+* R') (b : Fin (2 * g) → R) :
    (C.fif_100 b).map ρ = (C.map ρ).fif_100 (ρ ∘ b) := by
  ext n
  simp [FixedPairDecomposition.fif_100, FixedPairDecomposition.map, HahnSeries.coeff_sum]

private theorem decomposition_invariant_map {R' : Type} [CommRing R'] (C : FixedPairDecomposition R g) (ρ : R →+* R') (h : ℕ) :
    (C.map ρ).alg_hom_eq_of_separable_pow h = ρ (C.alg_hom_eq_of_separable_pow h) := rfl

private theorem map_laurent_functional {R' : Type} [CommRing R'] (C : FixedPairDecomposition R g) (ρ : R →+* R')
    (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (hΦ : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) (S : Finset ℕ) :
    (C.map ρ).laurent_finite_functional Φ' S = ρ (C.laurent_finite_functional Φ S) := by
  unfold FixedPairDecomposition.laurent_finite_functional
  rw [RingHom.map_det]
  congr 1
  ext a c
  simp [FixedPairDecomposition.map, hΦ]

private theorem principal_part_coeff (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) (j i : ℕ) (hi : i ∉ C.card_mul_error_le) :
    (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  by_cases hj : j ∈ C.card_mul_error_le
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hC.zero j hj, hij]
  · exact hC.exists_optimal_coeff_minor j hj i hi

private theorem coeff_negative_index (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) (b : Fin (2 * g) → R) (i : ℕ)
    (hi : i ∉ C.card_mul_error_le) :
    (C.fif_100 b).coeff (-(i : ℤ)) = (if i = 2 * g then 1 else 0) + ∑ h : Fin (2 * g), b h * if i = h.1 then 1 else 0 := by
  simp only [FixedPairDecomposition.fif_100, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul,
    principal_part_coeff C hC _ i hi]

private theorem not_mem_exceptional_of_two_genus_le (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) (i : ℕ) (hi : 2 * g ≤ i) : i ∉ C.card_mul_error_le :=
  fun h => absurd (hC.range i h).2 (not_lt.mpr hi)

private theorem laurent_condition_of_normalized_gap_basis_1 (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) (b : Fin (2 * g) → R) : laurent_series_condition (2 * g) (C.fif_100 b) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_negative_index C hC b _ (not_mem_exceptional_of_two_genus_le C hC _ le_rfl)]
    rw [Finset.sum_eq_zero (fun h _ => by simp [show 2 * g ≠ h.1 by omega]), add_zero]
    simp
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
    have hi : 2 * g < i := by omega
    rw [coeff_negative_index C hC b _ (not_mem_exceptional_of_two_genus_le C hC _ hi.le),
      Finset.sum_eq_zero (fun h _ => by simp [show i ≠ h.1 by omega]), add_zero]
    simp [show i ≠ 2 * g by omega]

private theorem coeff_gap_series (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) (b : Fin (2 * g) → R) (h : Fin (2 * g))
    (hh : h.1 ∉ C.card_mul_error_le) : (C.fif_100 b).coeff (-(h.1 : ℤ)) = b h := by
  rw [coeff_negative_index C hC b _ hh]
  simp [show h.1 ≠ 2 * g by omega, Fin.val_inj]

private theorem is_unit_double_genus (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit ?_ hs
  exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))

private theorem presentation_mod_ideal (specializes_to_endomorphism_polynomial : BoundedPolynomialPresentation) (finite_set_bound_12 : number_field_size_condition) (C C₁ C₂ : FixedPairDecomposition R g)
    (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.theta_value_entry_nonvanishing) (b β : Fin (2 * g) → R)
    (h₁ : C.pair_decomposition_compatibility_1 C.card_mul_error_le b C₁) (h₂ : C₁.pair_decomposition_compatibility_1 C.card_mul_error_le β C₂) (I : Ideal R) (hβ : ∀ h, β h ∈ I) :
    ∃ b', C.pair_decomposition_compatibility_1 C.card_mul_error_le b' C₂ ∧ ∀ h, b' h - b h ∈ I := by
  obtain ⟨analytic_polynomial_condition_of_special_linear, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩ := h₁
  obtain ⟨h_ne_zero_1056, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩ := h₂
  have hΨ : has_unit_multiplier 1 (Φ₁.trans Φ₂) := by
    simpa using (((specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 1).2 Φ₁ hΦ₁).2.1 1 Φ₂ hΦ₂
  have hiso : C.ring.map ((Φ₁.trans Φ₂ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = C₂.ring := by
    rw [← hr₂, ← hr₁, Subalgebra.map_map]
    rfl
  have h_loc_417 : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((finite_set_bound_12 R g C hg hs hC).1 C.card_mul_error_le b C₁ ⟨analytic_polynomial_condition_of_special_linear, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩).1
  have h_loc_24979 : C₂.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((finite_set_bound_12 R g C₁ hg hs hC₁).1 C.card_mul_error_le β C₂ ⟨h_ne_zero_1056, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩).1
  obtain ⟨b', hb', h_arg_4672⟩ := (finite_set_bound_12 R g C hg hs hC).2 C₂ (Φ₁.trans Φ₂) hC₂ ⟨hΨ, hiso⟩ h_loc_24979
  rw [hg₂] at hb'
  refine ⟨b', hb', fun h => ?_⟩
  by_cases hh : h.1 ∈ C.card_mul_error_le
  · rw [hb'.1 h hh, analytic_polynomial_condition_of_special_linear h hh, sub_zero]
    exact I.zero_mem
  have key : C₁.fif_100 β = Φ₁ (C.fif_100 b') := by
    apply Φ₂.injective
    rw [hf₂, ← h_arg_4672]
    rfl
  have hdiff : C.fif_100 b' - C.fif_100 b = ∑ h', β h' • Φ₁.symm (C₁.f h') := by
    apply Φ₁.injective
    rw [map_sub, ← key, map_sum, FixedPairDecomposition.fif_100, h_loc_417, ← hf₁]
    simp only [series_equiv_map_smul, AlgEquiv.apply_symm_apply]
    abel
  have hcoeff := congrArg (fun y : R⸨X⸩ => y.coeff (-(h.1 : ℤ))) hdiff
  simp only [HahnSeries.coeff_sub, coeff_gap_series C hC _ h hh, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul] at hcoeff
  rw [hcoeff]
  exact I.sum_mem fun h' _ => I.mul_mem_right _ (hβ h')

private theorem pair_decomposition_compatible_map (specializes_to_endomorphism_polynomial : BoundedPolynomialPresentation) (finite_set_bound_12 : number_field_size_condition) {R' : Type} [CommRing R']
    (C C₁ : FixedPairDecomposition R g) (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.theta_value_entry_nonvanishing) (b : Fin (2 * g) → R)
    (h₁ : C.pair_decomposition_compatibility_1 C.card_mul_error_le b C₁) (h_loc_2086 : IsUnit C₁.exists_section_derivative_matrix) (ρ : R →+* R')
    (h_mem_1469 : ∀ h < 2 * g, h ∉ C.card_mul_error_le → ρ (C₁.alg_hom_eq_of_separable_pow h) = 0) :
    (C.map ρ).pair_decomposition_compatible_1 C.card_mul_error_le (ρ ∘ b) (C₁.map ρ) := by
  have hl := (finite_set_bound_12 R g C hg hs hC).1 C.card_mul_error_le b C₁ h₁
  refine ⟨hl.2.2 R' ρ, ⟨?_, fun h hh weight_difference_bound => ?_⟩, ?_⟩
  · change (C₁.f (2 * g)).map ρ = _
    rw [hl.1]
    ext n
    simp [HahnSeries.coeff_single]
  · change (C₁.map ρ).alg_hom_eq_of_separable_pow h = 0
    rw [decomposition_invariant_map]
    exact h_mem_1469 h hh (h₁.2.2.1 ▸ weight_difference_bound)
  · rw [((specializes_to_endomorphism_polynomial.core_identity_2 R g C₁ h₁.2.1).2.2.2.2.2.1 R' ρ).2.1]
    exact h_loc_2086.map ρ

private theorem map_single_eq_smul_single {R' : Type} [CommRing R'] (ρ : R →+* R') (a : ℤ) :
    (single a (1 : R)).map ρ = single a (1 : R') := by
  ext n
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem presentation_gap_coefficients (specializes_to_endomorphism_polynomial : BoundedPolynomialPresentation) (finite_set_bound_12 : number_field_size_condition) {O : Type} [CommRing O]
    [IsLocalRing O] (C : FixedPairDecomposition O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.theta_value_entry_nonvanishing)
    (b : Fin (2 * g) → O) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → b h = 0) (D : FixedPairDecomposition (ResidueField O) g)
    (hD : (C.map (residue O)).pair_decomposition_compatibility_1 C.card_mul_error_le (residue O ∘ b) D) :
    ∃ C₁, C.pair_decomposition_compatibility_1 C.card_mul_error_le b C₁ ∧ C₁.map (residue O) = D := by
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have h_le_7483 : (C.map (residue O)).theta_value_entry_nonvanishing :=
    ((specializes_to_endomorphism_polynomial.core_identity_2 O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  have hcell : bounded_triple g C.card_mul_error_le := ⟨hC.card, hC.range⟩
  obtain ⟨Φ, ⟨h_cont_19, h_loc_10489⟩, -⟩ := specializes_to_endomorphism_polynomial.root O (2 * g) (C.fif_100 b) (by omega) (is_unit_double_genus hg hs)
    (laurent_condition_of_normalized_gap_basis_1 C hC b)
  obtain ⟨Φ', h_arg_4616, h_arg_2406⟩ := (((specializes_to_endomorphism_polynomial.submodule_eq_2 O).2 1).2 Φ h_cont_19).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at h_arg_4616
  obtain ⟨-, h_loc_17076, h_loc_2606, Ψ, hΨ, h_arg_1823⟩ := hD
  have h_loc_5043 : Φ' ((C.map (residue O)).fif_100 (residue O ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← map_gap_series, h_arg_2406, h_loc_10489, map_single_eq_smul_single]
  have h_loc_20667 : Φ' = Ψ := by
    obtain ⟨Θ, -, hΘ⟩ := specializes_to_endomorphism_polynomial.root (ResidueField O) (2 * g) ((C.map (residue O)).fif_100 (residue O ∘ b))
      (by omega) (is_unit_double_genus hg hsk) (laurent_condition_of_normalized_gap_basis_1 _ h_le_7483 _)
    rw [hΘ Φ' ⟨h_arg_4616, h_loc_5043⟩, hΘ Ψ ⟨hΨ.1, h_arg_1823⟩]
  have hk : IsUnit ((C.map (residue O)).laurent_finite_functional Ψ C.card_mul_error_le) :=
    (specializes_to_endomorphism_polynomial.move (ResidueField O) g (C.map (residue O)) 1 Ψ C.card_mul_error_le h_le_7483 hΨ.1 hcell).mpr ⟨D, h_loc_17076, h_loc_2606, hΨ⟩
  rw [← h_loc_20667, map_laurent_functional C (residue O) Φ Φ' h_arg_2406] at hk
  have hunit : IsUnit (C.laurent_finite_functional Φ C.card_mul_error_le) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hk.ne_zero
  obtain ⟨C₁, h_loc_7984, h_arg_13493, h_loc_16911⟩ := (specializes_to_endomorphism_polynomial.move O g C 1 Φ C.card_mul_error_le hC h_cont_19 hcell).mp hunit
  have h_loc_15186 : C.pair_decomposition_compatibility_1 C.card_mul_error_le b C₁ := ⟨hb, h_loc_7984, h_arg_13493, Φ, h_loc_16911, h_loc_10489⟩
  refine ⟨C₁, h_loc_15186, ?_⟩
  have is_unit_of_matrix_base_change := ((finite_set_bound_12 O g C hg hs hC).1 C.card_mul_error_le b C₁ h_loc_15186).2.2 (ResidueField O) (residue O)
  exact ((finite_set_bound_12 (ResidueField O) g (C.map (residue O)) hg hsk h_le_7483).1 C.card_mul_error_le (residue O ∘ b) D
    ⟨fun h hh => by simp [hb h hh], h_loc_17076, h_loc_2606, Ψ, hΨ, h_arg_1823⟩).2.1 _ is_unit_of_matrix_base_change

private theorem matrix_vanishing_criterion (specializes_to_endomorphism_polynomial : BoundedPolynomialPresentation) (finite_set_bound_12 : number_field_size_condition) (exists_lift_of_jacobian_ne_zero : absolute_value_compatibility) {O : Type}
    [CommRing O] [IsLocalRing O] (C C₁ : FixedPairDecomposition O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.theta_value_entry_nonvanishing)
    (b : Fin (2 * g) → O) (h₁ : C.pair_decomposition_compatibility_1 C.card_mul_error_le b C₁) (h_loc_2086 : IsUnit C₁.exists_section_derivative_matrix) (n : ℕ)
    (h_mem_1469 : ∀ h < 2 * g, h ∉ C.card_mul_error_le → C₁.alg_hom_eq_of_separable_pow h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ b' C₂, C.pair_decomposition_compatibility_1 C.card_mul_error_le b' C₂ ∧ IsUnit C₂.exists_section_derivative_matrix ∧
      (∀ h < 2 * g, h ∉ C.card_mul_error_le → C₂.alg_hom_eq_of_separable_pow h ∈ maximalIdeal O ^ (n + 2)) ∧
      ∀ h, b' h - b h ∈ maximalIdeal O ^ (n + 1) := by
  have h_loc_7984 : C₁.theta_value_entry_nonvanishing := h₁.2.1
  have h_loc_11985 : C₁.card_mul_error_le = C.card_mul_error_le := h₁.2.2.1
  have hf : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((finite_set_bound_12 O g C hg hs hC).1 C.card_mul_error_le b C₁ h₁).1
  set I := maximalIdeal O ^ (n + 1) with hI
  have h_loc_6593 : I ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact Ideal.pow_le_self (by omega)
  let M : Matrix {h : Fin (2 * g) // h.1 ∉ C₁.card_mul_error_le} {h : Fin (2 * g) // h.1 ∉ C₁.card_mul_error_le} O :=
    Matrix.of fun h h' => C₁.conjugate_dual_list_criterion C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
      LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h.1)))
  have hM : IsUnit M.det := h_loc_2086
  let e : {h : Fin (2 * g) // h.1 ∉ C₁.card_mul_error_le} → O := fun h => -((2 * g : ℕ) : O) * C₁.alg_hom_eq_of_separable_pow h.1
  have he : ∀ h, e h ∈ I := fun h => I.mul_mem_left _ (h_mem_1469 h.1.1 h.1.2 (h_loc_11985 ▸ h.2))
  let β' := Matrix.mulVec M⁻¹ e
  have h_loc_22424 : Matrix.mulVec M β' = e := by
    simp only [β', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  let β : Fin (2 * g) → O := fun h => if hh : h.1 ∉ C₁.card_mul_error_le then β' ⟨h, hh⟩ else 0
  have h_mem_2042 : ∀ h, β h ∈ I := by
    intro h
    by_cases hh : h.1 ∉ C₁.card_mul_error_le
    · simp only [β, hh, β', Matrix.mulVec, dotProduct]
      exact I.sum_mem fun j _ => I.mul_mem_left _ (he j)
    · simp only [β, hh, ↓reduceDIte]
      exact I.zero_mem
  have h_loc_1810 : ∀ h : Fin (2 * g), h.1 ∈ C₁.card_mul_error_le → β h = 0 := by
    intro h hh
    simp [β, hh]
  obtain ⟨C₂, hS, hcong, hnew⟩ := exists_lift_of_jacobian_ne_zero O g C₁ I β hg hs h_loc_7984 hf h_loc_6593 h_mem_2042 h_loc_1810
  have h_loc_12178 : C₂.card_mul_error_le = C₁.card_mul_error_le := hS.2.2.1
  have h_loc_20975 : C₂.theta_value_entry_nonvanishing := hS.2.1
  obtain ⟨b', hb', hdiff⟩ := presentation_mod_ideal specializes_to_endomorphism_polynomial finite_set_bound_12 C C₁ C₂ hg hs hC b β h₁ (h_loc_11985 ▸ hS) I h_mem_2042
  refine ⟨b', C₂, hb', ?_, ?_, hdiff⟩
  · have is_unit_of_matrix_base_change : C₂.map (residue O) = C₁.map (residue O) := by
      unfold FixedPairDecomposition.map
      congr 1
      funext j
      ext w
      simp only [HahnSeries.map_coeff]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      have := hcong j (w + j)
      simp only [FixedPairDecomposition.c, add_sub_cancel_right] at this
      exact Ideal.pow_le_self (by omega) this
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,
      ← ((specializes_to_endomorphism_polynomial.core_identity_2 O g C₂ h_loc_20975).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1, is_unit_of_matrix_base_change,
      ((specializes_to_endomorphism_polynomial.core_identity_2 O g C₁ h_loc_7984).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1,
      IsLocalRing.residue_ne_zero_iff_isUnit]
    exact h_loc_2086
  · intro h hh weight_difference_bound
    have h_loc_20831 : h ∉ C₁.card_mul_error_le := h_loc_11985 ▸ weight_difference_bound
    have key := hnew h hh
    have hsum : ∑ h' : Fin (2 * g), β h' * C₁.conjugate_dual_list_criterion C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
        LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = e ⟨⟨h, hh⟩, h_loc_20831⟩ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun h' : Fin (2 * g) => h'.1 ∉ C₁.card_mul_error_le)]
      have h0 : ∑ h' : {h' : Fin (2 * g) // ¬ h'.1 ∉ C₁.card_mul_error_le}, β h'.1 * C₁.conjugate_dual_list_criterion C₁.top
          (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1.1 * LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = 0 :=
        Finset.sum_eq_zero fun h' _ => by rw [h_loc_1810 h'.1 (not_not.mp h'.2), zero_mul]
      rw [h0, add_zero, ← h_loc_22424]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [β, h'.2, not_false_eq_true, ↓reduceDIte, Subtype.coe_eta]
      rw [mul_comm]
    rw [hsum] at key
    have h2 : ((2 * g : ℕ) : O) * C₂.alg_hom_eq_of_separable_pow h ∈ I ^ 2 := by
      have : ((2 * g : ℕ) : O) * C₂.alg_hom_eq_of_separable_pow h =
          ((2 * g : ℕ) : O) * (C₂.alg_hom_eq_of_separable_pow h - C₁.alg_hom_eq_of_separable_pow h) - e ⟨⟨h, hh⟩, h_loc_20831⟩ := by
        simp only [e]; ring
      rw [this]; exact key
    obtain ⟨u, hu⟩ := is_unit_double_genus hg hs
    have h3 : C₂.alg_hom_eq_of_separable_pow h ∈ I ^ 2 := by
      have := (I ^ 2).mul_mem_left (↑u⁻¹ : O) h2
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
    rw [hI, ← pow_mul] at h3
    exact Ideal.pow_le_pow_right (by omega) h3

private theorem exists_endomorphism_eventually_congruent {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] {ι : Type}
    (b : ℕ → ι → O) (hb : ∀ n h, b (n + 1) h - b n h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ L : ι → O, ∀ n h, b n h - L h ∈ maximalIdeal O ^ n := by
  have h_loc_22550 : ∀ h {m n : ℕ}, m ≤ n → b m h - b n h ∈ maximalIdeal O ^ m := by
    intro h m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := (maximalIdeal O ^ m).sub_mem ih (Ideal.pow_le_pow_right (by omega) (hb n h))
      convert this using 1
      abel
  have hL : ∀ h, ∃ L : O, ∀ n, b n h - L ∈ maximalIdeal O ^ n := by
    intro h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal O) inferInstance (f := fun n => b n h)
      (fun hmn => by rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact h_loc_22550 h hmn)
    exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this⟩
  choose L hL using hL
  exact ⟨L, fun n h => hL h n⟩

private theorem eval_mod_ideal {σ : Type} (I : Ideal R) (x : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ (Ideal.Quotient.mk I) (Ideal.Quotient.mk I ∘ x) p =
      Ideal.Quotient.mk I (MvPolynomial.eval x p) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem eval_sub_eval_mem_ideal {σ : Type} (I : Ideal R) (x y : σ → R) (hxy : ∀ i, x i - y i ∈ I)
    (p : MvPolynomial σ R) : MvPolynomial.eval x p - MvPolynomial.eval y p ∈ I := by
  rw [← Ideal.Quotient.eq, ← eval_mod_ideal, ← eval_mod_ideal]
  congr 1
  funext i
  exact Ideal.Quotient.eq.mpr (hxy i)

theorem polynomial_auxiliary_relation : height_finiteness_condition := by
  intro specializes_to_endomorphism_polynomial finite_set_bound_12 multivariate_polynomial_condition_82 exists_lift_of_jacobian_ne_zero normalForm O _ _ _ g C hg hs hC h_loc_22401
  set m := maximalIdeal O with hm
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have h_le_7483 : (C.map (residue O)).theta_value_entry_nonvanishing :=
    ((specializes_to_endomorphism_polynomial.core_identity_2 O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨-, ⟨b₀, D, ⟨hD, h_exists_127, h_le_2821⟩, -⟩, -⟩ := normalForm (ResidueField O) g (C.map (residue O)) hg hsk h_le_7483 h_loc_22401
  choose lift hlift using IsLocalRing.residue_surjective (R := O)
  let b : Fin (2 * g) → O := fun h => if h.1 ∈ C.card_mul_error_le then 0 else lift (b₀ h)
  have hb : ∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → b h = 0 := fun h hh => by simp [b, hh]
  have h_loc_19016 : residue O ∘ b = b₀ := by
    funext h
    by_cases hh : h.1 ∈ C.card_mul_error_le
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, map_zero]
      exact (hD.1 h hh).symm
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, hlift]
  rw [← h_loc_19016] at hD
  obtain ⟨C₁, hC₁, h_le_660⟩ := presentation_gap_coefficients specializes_to_endomorphism_polynomial finite_set_bound_12 C hg hs hC b hb D hD
  have h_loc_10938 : IsUnit C₁.exists_section_derivative_matrix := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := ((specializes_to_endomorphism_polynomial.core_identity_2 O g C₁ hC₁.2.1).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1
    rw [← this, h_le_660]
    exact h_le_2821.ne_zero
  have h_mem_2310 : ∀ h < 2 * g, h ∉ C.card_mul_error_le → C₁.alg_hom_eq_of_separable_pow h ∈ m ^ (0 + 1) := by
    intro h hh weight_difference_bound
    rw [zero_add, pow_one, hm, ← IsLocalRing.residue_eq_zero_iff, ← decomposition_invariant_map, h_le_660]
    exact h_exists_127.2 h hh (hD.2.2.1 ▸ weight_difference_bound)
  let Num_100 : ℕ → (Fin (2 * g) → O) × FixedPairDecomposition O g → Prop := fun n p =>
    C.pair_decomposition_compatibility_1 C.card_mul_error_le p.1 p.2 ∧ IsUnit p.2.exists_section_derivative_matrix ∧ ∀ h < 2 * g, h ∉ C.card_mul_error_le → p.2.alg_hom_eq_of_separable_pow h ∈ m ^ (n + 1)
  have step : ∀ n p, Num_100 n p → ∃ q, Num_100 (n + 1) q ∧ ∀ h, q.1 h - p.1 h ∈ m ^ (n + 1) := by
    rintro n ⟨b', C'⟩ ⟨h₁, hj, he⟩
    obtain ⟨b'', C'', h₂, hj₂, he₂, hd⟩ := matrix_vanishing_criterion specializes_to_endomorphism_polynomial finite_set_bound_12 exists_lift_of_jacobian_ne_zero C C' hg hs hC b' h₁ hj n he
    exact ⟨(b'', C''), ⟨h₂, hj₂, he₂⟩, hd⟩
  choose next hnext hdiff using step
  let seq : (n : ℕ) → {p // Num_100 n p} := fun n =>
    Nat.rec ⟨(b, C₁), hC₁, h_loc_10938, h_mem_2310⟩ (fun n p => ⟨next n p.1 p.2, hnext n p.1 p.2⟩) n
  have hseq : ∀ n h, (seq (n + 1)).1.1 h - (seq n).1.1 h ∈ m ^ (n + 1) :=
    fun n h => hdiff n (seq n).1 (seq n).2 h
  obtain ⟨L, hL⟩ := exists_endomorphism_eventually_congruent (fun n => (seq n).1.1) hseq
  obtain ⟨P, μ, hrep⟩ := multivariate_polynomial_condition_82 O g C C.card_mul_error_le hg hs hC
  have orbit_height : ∀ n, IsUnit (MvPolynomial.eval (seq n).1.1 μ) ∧
      ∀ i, MvPolynomial.eval (seq n).1.1 (P i) ∈ m ^ (n + 1) := by
    intro n
    obtain ⟨hS, hU, hE⟩ := (seq n).2
    have hle : m ^ (n + 1) ≤ m := Ideal.pow_le_self (by omega)
    have eva_108 : m ^ (n + 1) ≠ ⊤ := fun htop => (maximalIdeal.isMaximal O).ne_top (top_le_iff.mp (htop ▸ hle))
    have : Nontrivial (O ⧸ m ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr eva_108
    have hme_100 := pair_decomposition_compatible_map specializes_to_endomorphism_polynomial finite_set_bound_12 C (seq n).1.2 hg hs hC (seq n).1.1 hS hU
      (Ideal.Quotient.mk (m ^ (n + 1))) (fun h hh weight_difference_bound => Ideal.Quotient.eq_zero_iff_mem.mpr (hE h hh weight_difference_bound))
    obtain ⟨hunit, house_zero_2⟩ := (hrep (O ⧸ m ^ (n + 1)) (Ideal.Quotient.mk (m ^ (n + 1)))
      (Ideal.Quotient.mk (m ^ (n + 1)) ∘ (seq n).1.1)).mp ⟨_, hme_100⟩
    simp only [eval_mod_ideal] at hunit house_zero_2
    refine ⟨?_, fun i => Ideal.Quotient.eq_zero_iff_mem.mp (house_zero_2 i)⟩
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := (hunit.map (Ideal.Quotient.factor hle)).ne_zero
    rwa [Ideal.Quotient.factor_mk] at this
  have h_loc_18935 : IsUnit (MvPolynomial.eval L μ) := by
    have h1 := eval_sub_eval_mem_ideal m (seq 1).1.1 L (fun h => by have := hL 1 h; rwa [pow_one] at this) μ
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at h1
    rw [← h1, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact (orbit_height 1).1
  have h_loc_17380 : ∀ i, MvPolynomial.eval L (P i) = 0 := by
    intro i
    apply IsHausdorff.haus (I := m) inferInstance
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have h1 := eval_sub_eval_mem_ideal (m ^ n) ((seq n).1.1) L (hL n) (P i)
    have h2 := Ideal.pow_le_pow_right (I := m) (Nat.le_succ n) ((orbit_height n).2 i)
    have h3 := (m ^ n).sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨C', hC'⟩ := (hrep O (RingHom.id O) L).mpr ⟨h_loc_18935, h_loc_17380⟩
  rw [map_id_1] at hC'
  exact ⟨L, C', hC'⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
