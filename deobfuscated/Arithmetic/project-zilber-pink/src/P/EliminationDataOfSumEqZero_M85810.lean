import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

namespace SiegelGeometry.F

variable {κ : Type}

private theorem elimination_data_of_sum_eq_zero (x : κ → ℂ) : HomogeneousEliminationData x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

private theorem homogeneous_elimination_transfer_2 {a b y z : κ → ℂ} (hy : HomogeneousEliminationData a y) (hz : HomogeneousEliminationData b z) (hyz : HomogeneousEliminationData y z) :
    HomogeneousEliminationData a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  refine ⟨t⁻¹ * u * s, by simp [hs, ht, hu], funext fun c => ?_⟩
  have hc := congrFun h c
  simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢
  calc b c = t⁻¹ * (t * b c) := by field_simp
    _ = t⁻¹ * u * s * a c := by rw [hc]; ring

private theorem ideal_degree_of_homogeneous_elimination {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : complex_polynomial_ideal_degree_condition E d x) (hp : HomogeneousEliminationData x y) :
    complex_polynomial_ideal_degree_condition E d y := by
  obtain ⟨L, hL, hr, hx⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  refine ⟨L, hL, hr, fun c₀ c => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hs]
  exact hx c₀ c

private theorem mem_filtration_of_le_2 {E : Subfield ℂ} {d D : ℕ} {x : κ → ℂ} (h : complex_polynomial_ideal_degree_condition E d x) (h_loc_20489 : d ≤ D) :
    complex_polynomial_ideal_degree_condition E D x := by
  obtain ⟨L, hL, hr, hx⟩ := h
  exact ⟨L, hL, hr.trans h_loc_20489, hx⟩

private theorem exists_bound_of_sublinear_growth (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ,
    (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ (1 / (2 * (k : ℝ) + 2)) → d ≤ D := by
  refine ⟨⌈max C 1 ^ (2 * k + 2) * (c + 1)⌉₊, fun d hd => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | has_matrix_derivative_at_ratio
  · exact Nat.zero_le _
  set T : ℝ := ((c * d ^ k + 1 : ℕ) : ℝ) with h_arg_14208
  set y : ℝ := T ^ (1 / (2 * (k : ℝ) + 2)) with h_arg_2900
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hT _
  have hyT : y ^ (2 * k + 2) = T := by
    rw [h_arg_2900, ← Real.rpow_natCast, ← Real.rpow_mul hT]
    have hk : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have : 1 / (2 * (k : ℝ) + 2) * ((2 * k + 2 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast has_matrix_derivative_at_ratio
  have hM : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (d : ℝ) ≤ max C 1 * y := hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
  have h2 : (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := by
    rw [← hyT, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ exists_normalized_moment_derivative
  have h_le_3913 : T ≤ ((c : ℝ) + 1) * (d : ℝ) ^ k := by
    rw [h_arg_14208]
    push_cast
    nlinarith
  have h3 : (d : ℝ) ^ k * (d : ℝ) ^ (k + 2) ≤ (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by
    rw [← pow_add, show k + (k + 2) = 2 * k + 2 by ring]
    calc (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := h2
      _ ≤ max C 1 ^ (2 * k + 2) * (((c : ℝ) + 1) * (d : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left h_le_3913 (by positivity)
      _ = (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by ring
  have h4 : (d : ℝ) ^ (k + 2) ≤ max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (d : ℝ) ≤ (d : ℝ) ^ (k + 2) := le_self_pow₀ exists_normalized_moment_derivative (by omega)
  exact_mod_cast (h5.trans h4).trans (Nat.le_ceil _)

private theorem closed_and_subset_of_closure {A : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {V : Set A}
    (hV : Closed_1 X (complex_point_set θ K) V) : Closed_1 X (exists_valuation_comparison_family θ) V ∧ V ⊆ X := by
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨⟨T, fun f hf => ?_, rfl⟩, fun τ hτ => hτ.1⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hT hf
  exact ⟨k, P, hP, fun _ => Set.mem_univ _, rfl⟩

end SiegelGeometry.F

theorem SiegelGeometry.F.exists_embedding_of_height_and_distance : SiegelGeometry.F.complex_automorphism_orbit_laws → SiegelGeometry.F.finite_place_chordal_distance_properties → SiegelGeometry.F.exists_embedding_of_dvd_discr := by
  classical
  intro h_loc_103 h_loc_4302 A κ _ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS hO E hE hζ h_loc_16694 V hV
  obtain ⟨c, k, h_loc_24255⟩ := h_loc_16694
  obtain ⟨h_arg_10682, h_le_6203⟩ := SiegelGeometry.F.closed_and_subset_of_closure hV
  obtain ⟨C, hC⟩ := hO V h_arg_10682 (1 / (2 * (k : ℝ) + 2)) (by positivity)
  obtain ⟨D, hD⟩ := SiegelGeometry.F.exists_bound_of_sublinear_growth C c k
  refine ((Set.finite_le_nat (c * D ^ k)).biUnion fun N _ => hS.fin N).subset ?_
  rintro _ ⟨p, hpV, halg, hnj, rfl⟩
  have hpX := h_le_6203 hpV
  obtain ⟨d, σ, h_le_4059, h_loc_6959, hpd, h_arg_7876⟩ := (h_loc_103 E hE).2.2 κ (θ p) (hM.ne p hpX) halg
  have hconj : ∀ i, ∃ q, SiegelGeometry.F.FilteredMatrixExpansion X θ (σ i) p q ∧
      SiegelGeometry.F.dim X (SiegelGeometry.F.exists_valuation_comparison_family θ) (sp q) = SiegelGeometry.F.dim X (SiegelGeometry.F.exists_valuation_comparison_family θ) (sp p) :=
    fun i => hS.exists_independent_descent (σ i) (h_le_4059 i ζ hζ) p hpX
  choose q hq h_arg_11764 using hconj
  have hqV : ∀ i, q i ∈ V ∧ ¬ SiegelGeometry.F.theta_locus_at X θ sp V (q i) := by
    intro i
    have hσ := ((h_loc_4302 A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ hM hS).2.2 (σ i) (h_le_4059 i ζ hζ)).2 p (q i) (hq i)
    obtain ⟨hmem, h_loc_18270⟩ := (hσ.2 (E : Set ℂ) (h_le_4059 i)).2 V hV
    exact ⟨hmem.1 hpV, fun h => hnj (h_loc_18270 h)⟩
  have h_exists_103 : ∀ i, ∃ N ≤ c * d ^ k, BoundedCoefficientFamily (sp (q i)) N := fun i =>
    h_loc_24255 d (q i) (hq i).2.1 (SiegelGeometry.F.ideal_degree_of_homogeneous_elimination (h_loc_6959 i) (hq i).2.2)
  have hinj : ∀ i j, SiegelGeometry.HomogeneousEliminationData (θ (q i)) (θ (q j)) → i = j := fun i j h =>
    h_arg_7876 i j (SiegelGeometry.F.homogeneous_elimination_transfer_2 (hq i).2.2 (hq j).2.2 h)
  have h_inj_84 : Function.Injective q := fun i j h => hinj i j (by rw [h]; exact SiegelGeometry.F.elimination_data_of_sum_eq_zero _)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ h_inj_84, Finset.card_univ, Fintype.card_fin]
  have h_loc_20489 : d ≤ D := by
    apply hD d
    by_contra hlt
    have h_mem_2308 : ∀ p' ∈ Finset.univ.image q, p' ∈ V ∧
        SiegelGeometry.F.dim X (SiegelGeometry.F.exists_valuation_comparison_family θ) (sp p') = SiegelGeometry.F.dim X (SiegelGeometry.F.exists_valuation_comparison_family θ) (sp p) ∧
        ∃ N ≤ c * d ^ k + 1, BoundedCoefficientFamily (sp p') N := by
      intro p' hp'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨N, hN, hcx⟩ := h_exists_103 i
      exact ⟨(hqV i).1, h_arg_11764 i, N, hN.trans (Nat.le_succ _), hcx⟩
    have h_mem_2541 : ∀ p' ∈ Finset.univ.image q, ∀ p'' ∈ Finset.univ.image q,
        SiegelGeometry.HomogeneousEliminationData (θ p') (θ p'') → p' = p'' := by
      intro p' hp' p'' hp'' to_homogeneous_elimination_data
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp''
      rw [hinj i j to_homogeneous_elimination_data]
    obtain ⟨p', hp', hj⟩ := hC (SiegelGeometry.F.dim X (SiegelGeometry.F.exists_valuation_comparison_family θ) (sp p)) (c * d ^ k + 1) (Finset.univ.image q)
      (Nat.le_add_left 1 _) h_mem_2308 h_mem_2541 (by rw [hcard]; exact lt_of_not_ge hlt)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact (hqV i).2 hj
  obtain ⟨N, hN, hcx⟩ := h_loc_24255 D p hpX (SiegelGeometry.F.mem_filtration_of_le_2 hpd h_loc_20489)
  exact Set.mem_biUnion hN ⟨(hS.least p hpX).1.1, hcx⟩
