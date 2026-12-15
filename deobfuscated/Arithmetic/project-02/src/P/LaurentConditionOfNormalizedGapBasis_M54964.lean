import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
open HahnSeries (single)

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem map_map_1 (C : FixedPairDecomposition R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [FixedPairDecomposition.map]
  congr 1

private theorem map_single_one_1 (n : ℤ) (ρ : R →+* R') : (single n (1 : R)).map ρ = single n 1 := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_linear_combination (C : FixedPairDecomposition R g) {a : ℕ} (b : Fin a → R) (n : ℤ) :
    (C.fif_100 b).coeff n = (C.f a).coeff n + ∑ h, b h * (C.f h).coeff n := by
  simp [FixedPairDecomposition.fif_100, HahnSeries.coeff_sum, HahnSeries.coeff_smul]

private theorem binary_polynomial_value_map (C : FixedPairDecomposition R g) {a : ℕ} (b : Fin a → R) (ρ : R →+* R') :
    (C.map ρ).fif_100 (ρ ∘ b) = (C.fif_100 b).map ρ := by
  ext n
  simp [coeff_linear_combination, FixedPairDecomposition.map, map_sum]

private theorem laurent_functional_map (C : FixedPairDecomposition R g) (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (ρ : R →+* R')
    (S : Finset ℕ) (h : ∀ y, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).laurent_finite_functional Φ' S = ρ (C.laurent_finite_functional Φ S) := by
  simp only [FixedPairDecomposition.laurent_finite_functional, RingHom.map_det]
  congr 1
  ext a b
  simp [FixedPairDecomposition.map, h]

private theorem monic_plane_model_map (C : FixedPairDecomposition R g) (ρ : R →+* R') (h : ℕ) : (C.map ρ).alg_hom_eq_of_separable_pow h = ρ (C.alg_hom_eq_of_separable_pow h) := by
  simp [FixedPairDecomposition.alg_hom_eq_of_separable_pow, FixedPairDecomposition.map, FixedPairDecomposition.top]

private theorem laurent_condition_of_normalized_gap_basis_1 (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) (hm : laurent_series_condition (2 * g) (C.f (2 * g)))
    (b : Fin (2 * g) → R) : laurent_series_condition (2 * g) (C.fif_100 b) := by
  have hz : ∀ (h : Fin (2 * g)) (n : ℤ), n ≤ -(2 * g : ℕ) → (C.f h).coeff n = 0 := by
    intro h n hn
    by_cases hh : h.1 ∈ C.card_mul_error_le
    · simp [hC.zero _ hh]
    · have hi : (-n).toNat ∉ C.card_mul_error_le := fun hi => by have := (hC.range _ hi).2; omega
      have e : n = -(((-n).toNat : ℕ) : ℤ) := by omega
      rw [e, hC.exists_optimal_coeff_minor h.1 hh _ hi]
      exact ite_eq_right_iff.mpr fun h' => absurd h'    (by omega)
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_linear_combination, hm.1, Finset.sum_eq_zero fun h _ => by rw [hz h _ le_rfl, mul_zero], add_zero]
  · rw [coeff_linear_combination, hm.2 n hn, Finset.sum_eq_zero fun h _ => by rw [hz h _ hn.le, mul_zero], add_zero]

private theorem is_unit_double_genus (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private theorem forall_fin_four_mul_iff (p : ℕ → Prop) :
    (∀ i : Fin (4 * g), p i.1) ↔ (∀ h < 2 * g, p h) ∧ ∀ h < 2 * g, p (h + 2 * g) := by
  refine ⟨fun H => ⟨fun h hh => H ⟨h, by omega⟩, fun h hh => H ⟨h + 2 * g, by omega⟩⟩, fun H i => ?_⟩
  by_cases hi : i.1 < 2 * g
  · exact H.1 _ hi
  · have := H.2 (i.1 - 2 * g) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

private theorem is_unit_small_map (hs : IsUnit (small g : R)) (ρ : R →+* R') : IsUnit (small g : R') := by
  simpa using hs.map ρ

private theorem exists_laurent_equiv_map (hc : mv_polynomial_absolute_value_condition_2) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier 1 Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, has_unit_multiplier 1 Φ' ∧ ∀ y, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', h1, h2⟩ := (((hc R).2 1).2 Φ hΦ).2.2.1 R' ρ
  exact ⟨Φ', by simpa using h1, h2⟩

theorem multivariate_auxiliary_condition : recursive_estimate_condition := by
  intro hs exists_bounded_automorphy_factor_1 R _ g C S hg eval2_smul_of_is_homogeneous hC
  classical
  have hB := hs.core_identity_2
  by_cases hS : bounded_triple g S
  swap
  · refine ⟨0, 0, fun R' _ _ ρ b => ⟨fun ⟨C', hC'⟩ => absurd ?_ hS, fun h => absurd h.1 (by simp)⟩⟩
    obtain ⟨-, wed_100, h_le_396, -⟩ := hC'.1
    rw [← h_le_396]
    exact ⟨wed_100.card, wed_100.range⟩
  have h_monic_17 : ∀ {T : Type} [CommRing T] (D : FixedPairDecomposition T g), D.theta_value_entry_nonvanishing → laurent_series_condition (2 * g) (D.f (2 * g)) :=
    fun D hD => (hB _ g D hD).2.1 _ le_rfl
  let A := MvPolynomial (Fin (2 * g)) R
  let ι : R →+* A := MvPolynomial.C
  let CA := C.map ι
  have hCA : CA.theta_value_entry_nonvanishing := ((hB R g C hC).2.2.2.2.2.1 A ι).1
  let b' : Fin (2 * g) → A := fun h => if h.1 ∈ C.card_mul_error_le then 0 else MvPolynomial.X h
  obtain ⟨Φ, ⟨h_cont_19, h_loc_10489⟩, -⟩ := hs.root A (2 * g) (CA.fif_100 b') (by omega)
    (is_unit_double_genus hg (is_unit_small_map eval2_smul_of_is_homogeneous ι)) (laurent_condition_of_normalized_gap_basis_1 CA hCA (h_monic_17 CA hCA) b')
  let m0 := CA.laurent_finite_functional Φ S
  let L := Localization.Away m0
  let κ : A →+* L := algebraMap A L
  let intermediate_field_matrix_condition_8 := CA.map κ
  have intermediate_field_matrix_2 : intermediate_field_matrix_condition_8.theta_value_entry_nonvanishing := ((hB A g CA hCA).2.2.2.2.2.1 L κ).1
  obtain ⟨h_arg_8194, h_arg_9477, h_arg_8821⟩ := exists_laurent_equiv_map hs.submodule_eq_2 h_cont_19 κ
  have h_loc_22077 : IsUnit (intermediate_field_matrix_condition_8.laurent_finite_functional h_arg_8194 S) := by
    rw [laurent_functional_map CA Φ h_arg_8194 κ S h_arg_8821]
    exact IsLocalization.Away.algebraMap_isUnit m0
  obtain ⟨C', h_loc_10454, h_arg_6628, h_arg_13088⟩ := (hs.move L g intermediate_field_matrix_condition_8 1 h_arg_8194 S intermediate_field_matrix_2 h_arg_9477 hS).1 h_loc_22077
  have h_loc_15186 : intermediate_field_matrix_condition_8.pair_decomposition_compatibility_1 S (κ ∘ b') C' := by
    refine ⟨fun h hh => ?_, h_loc_10454, h_arg_6628, h_arg_8194, h_arg_13088, ?_⟩
    · have hh' : h.1 ∈ C.card_mul_error_le := hh
      simp [b', hh']
    · rw [binary_polynomial_value_map CA b' κ, h_arg_8821, h_loc_10489, map_single_one_1]
  have special_linear := (exists_bounded_automorphy_factor_1 L g intermediate_field_matrix_condition_8 hg (is_unit_small_map eval2_smul_of_is_homogeneous (κ.comp ι)) intermediate_field_matrix_2).1 S _ C' h_loc_15186
  let num : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.1
  let den : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.2
  have hnum : ∀ z, z * κ (den z) = κ (num z) := fun z =>
    (IsLocalization.surj (Submonoid.powers m0) z).choose_spec
  have hden : ∀ z, ∃ k : ℕ, den z = m0 ^ k := fun z => by
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      (IsLocalization.surj (Submonoid.powers m0) z).choose.2.2
    exact ⟨k, hk.symm⟩
  let Q : ℕ → A := fun n => if hn : n < 2 * g then (if n ∈ C.card_mul_error_le then MvPolynomial.X ⟨n, hn⟩ else 0)
    else if n - 2 * g ∉ S then num (C'.alg_hom_eq_of_separable_pow (n - 2 * g)) else 0
  refine ⟨fun i => Q i.1, m0 * num C'.exists_section_derivative_matrix, fun R' _ _ ρ b => ?_⟩
  let psi_cast_add : A →+* R' := MvPolynomial.eval₂Hom ρ b
  have h_le_5472 : C.map ρ = CA.map psi_cast_add := by
    rw [map_map_1, MvPolynomial.eval₂Hom_comp_C]
  have exi_115 : ∀ p : A, p.eval₂ ρ b = psi_cast_add p := fun p => rfl
  have hX : ∀ h, psi_cast_add (MvPolynomial.X h) = b h := fun h => MvPolynomial.eval₂_X ρ b h
  simp only [exi_115]
  have hP : (∀ i : Fin (4 * g), psi_cast_add (Q i.1) = 0) ↔ (∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → b h = 0) ∧
      ∀ h < 2 * g, h ∉ S → psi_cast_add (num (C'.alg_hom_eq_of_separable_pow h)) = 0 := by
    rw [forall_fin_four_mul_iff (g := g) (fun n => psi_cast_add (Q n) = 0)]
    refine and_congr ⟨fun H h hh => ?_, fun H h hh => ?_⟩ (forall₂_congr fun h hh => ?_)
    · simpa [Q, hX, h.2, hh] using H h.1 h.2
    · by_cases hg' : h ∈ C.card_mul_error_le
      · simpa [Q, hX, hh, hg'] using H ⟨h, hh⟩ hg'
      · simp [Q, hh, hg']
    · have hn : ¬ (h + 2 * g < 2 * g) := by omega
      by_cases hh' : h ∈ S <;> simp [Q, hn, hh']
  have hb' : (∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → b h = 0) → psi_cast_add ∘ b' = b := fun H => funext fun h => by
    by_cases hh : h.1 ∈ C.card_mul_error_le <;> simp [b', hX, hh, H]
  have key : ∀ ψ : L →+* R', ψ.comp κ = psi_cast_add → (∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → b h = 0) →
      (C.map ρ).pair_decomposition_compatibility_1 S b (C'.map ψ) := by
    intro ψ hψ H
    have h1 := special_linear.2.2 R' ψ
    have e1 : intermediate_field_matrix_condition_8.map ψ = C.map ρ := by
      rw [h_le_5472, ← hψ]
      exact map_map_1 CA κ ψ
    have e2 : ψ ∘ (κ ∘ b') = b := by
      rw [← Function.comp_assoc, ← RingHom.coe_comp, hψ, hb' H]
    rwa [e1, e2] at h1
  have lift : IsUnit (psi_cast_add m0) → ∃ ψ : L →+* R', ψ.comp κ = psi_cast_add := fun hu =>
    ⟨IsLocalization.Away.lift (S := L) m0 hu, IsLocalization.Away.lift_comp m0 hu⟩
  have h_loc_8012 : ∀ ψ : L →+* R', ψ.comp κ = psi_cast_add → ∀ z, ψ z * psi_cast_add (den z) = psi_cast_add (num z) := by
    intro ψ hψ z
    have := congrArg ψ (hnum z)
    rwa [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at this
  have h_loc_1852 : IsUnit (psi_cast_add m0) → ∀ z, IsUnit (psi_cast_add (den z)) := fun hu z => by
    obtain ⟨k, hk⟩ := hden z
    rw [hk, map_pow]
    exact hu.pow k
  have h_loc_2086 : ∀ ψ : L →+* R', (C'.map ψ).exists_section_derivative_matrix = ψ C'.exists_section_derivative_matrix := fun ψ =>
    ((hB L g C' h_loc_10454).2.2.2.2.2.1 R' ψ).2.1
  have h_loc_11985 : ∀ (ψ : L →+* R') (h : ℕ), h ∉ (C'.map ψ).card_mul_error_le ↔ h ∉ S := fun ψ h => by
    change h ∉ C'.card_mul_error_le ↔ _
    rw [h_arg_6628]
  rw [map_mul, IsUnit.mul_iff, hP]
  constructor
  · rintro ⟨C'', hme_100⟩
    have H : ∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → b h = 0 := hme_100.1.1
    obtain ⟨-, hv'', hS'', h_arg_899, hi'', h_loc_10606⟩ := hme_100.1
    obtain ⟨h_loc_6272, h_arg_2436, h_loc_3015⟩ := exists_laurent_equiv_map hs.submodule_eq_2 h_cont_19 psi_cast_add
    have pairing_neg_left : (C.map ρ).fif_100 b = (CA.fif_100 b').map psi_cast_add := by
      rw [← binary_polynomial_value_map, hb' H, ← h_le_5472]
    have h_loc_23972 : (C.map ρ).theta_value_entry_nonvanishing := ((hB R g C hC).2.2.2.2.2.1 R' ρ).1
    have heq : h_loc_6272 = h_arg_899 := (hs.root R' (2 * g) ((C.map ρ).fif_100 b) (by omega)
      (is_unit_double_genus hg (is_unit_small_map eval2_smul_of_is_homogeneous ρ)) (laurent_condition_of_normalized_gap_basis_1 _ h_loc_23972 (h_monic_17 _ h_loc_23972) b)).unique
      ⟨h_arg_2436, by rw [pairing_neg_left, h_loc_3015, h_loc_10489, map_single_one_1]⟩ ⟨hi''.1, h_loc_10606⟩
    have hu : IsUnit (psi_cast_add m0) := by
      rw [← laurent_functional_map CA Φ h_loc_6272 psi_cast_add S h_loc_3015, ← h_le_5472, heq]
      exact (hs.move R' g (C.map ρ) 1 h_arg_899 S h_loc_23972 hi''.1 hS).2 ⟨C'', hv'', hS'', hi''⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    have hC'' : C'' = C'.map ψ :=
      ((exists_bounded_automorphy_factor_1 R' g (C.map ρ) hg (is_unit_small_map eval2_smul_of_is_homogeneous ρ) h_loc_23972).1 S b _ (key ψ hψ H)).2.1 C'' hme_100.1
    subst hC''
    obtain ⟨-, hN, blo_104⟩ := hme_100
    refine ⟨⟨hu, ?_⟩, H, fun h hh hS' => ?_⟩
    · rw [← h_loc_8012 ψ hψ, ← h_loc_2086]
      exact blo_104.mul (h_loc_1852 hu _)
    · have := hN.2 h hh ((h_loc_11985 ψ h).2 hS')
      change (C'.map ψ).alg_hom_eq_of_separable_pow h = 0 at this
      rw [monic_plane_model_map] at this
      rw [← h_loc_8012 ψ hψ, this, zero_mul]
  · rintro ⟨⟨hu, blo_104⟩, H, hE⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    refine ⟨C'.map ψ, key ψ hψ H, ⟨?_, fun h hh hS' => ?_⟩, ?_⟩
    · change (C'.f (2 * g)).map ψ = _
      rw [special_linear.1, map_single_one_1]
    · change (C'.map ψ).alg_hom_eq_of_separable_pow h = 0
      rw [monic_plane_model_map]
      have := hE h hh ((h_loc_11985 ψ h).1 hS')
      rw [← h_loc_8012 ψ hψ] at this
      exact (h_loc_1852 hu _).mul_left_eq_zero.mp this
    · rw [h_loc_2086]
      rw [← h_loc_8012 ψ hψ] at blo_104
      exact isUnit_of_mul_isUnit_left blo_104

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
