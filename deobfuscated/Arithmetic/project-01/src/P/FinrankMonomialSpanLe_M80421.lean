module
public import P.PeriodBoundOfLinearRelations_M93852
public import P.ResidueCharacterPowPeriod_M78028
public import P.ExistsFiniteRationalPolynomialFamily_M78373
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem defined_over_of_mem_monomial_span {M d : ℕ} (hM : 0 < M) {G : polynomial_index_space_1 g} (hG : G ∈ bounded_monomial_span g M d) :
    defined_over_with_bound ⊤ M G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact (defined_over_of_mem_alg_fin hM (rational_polynomial_subalgebra_le g M hF.1)).mono le_top
  | zero => simpa using defined_over_algebra_map (g := g) (L := ⊤) M (Subfield.zero_mem _)
  | add F G _ _ hF hG => exact hF.add hG
  | smul a F _ hF => exact hF.smul (Subfield.mem_top a)

private theorem torus_map_eq_on_span {M d : ℕ} (hM : 0 < M) {Γ Γ' : SmoothDomainSurjection g M}
    (h : Γ.modular_permutation_data = Γ'.modular_permutation_data) {G : polynomial_index_space_1 g} (hG : G ∈ bounded_monomial_span g M d) : Γ.torus_approximation_of_linear_maps G = Γ'.torus_approximation_of_linear_maps G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact SmoothDomainSurjection.torus_approximation_eq hM h hF.1
  | zero => rw [map_zero, map_zero]
  | add F G _ _ hF hG => rw [map_add, map_add, hF, hG]
  | smul a F _ hF => rw [map_smul, map_smul, hF]

private theorem exists_left_inverse_on_span {M d : ℕ} (Γ : SmoothDomainSurjection g M) :
    ∃ L : bounded_monomial_span g M d →ₗ[ℂ] bounded_monomial_span g M d,
      ∀ G F : bounded_monomial_span g M d, Γ.torus_approximation_of_linear_maps (G : polynomial_index_space_1 g) = F → L F = G := by
  set P : bounded_monomial_span g M d →ₗ[ℂ] polynomial_index_space_1 g := Γ.torus_approximation_of_linear_maps.toLinearMap ∘ₗ (bounded_monomial_span g M d).subtype
  have hP : Function.Injective P := Γ.torus_approximation_injective.comp Subtype.val_injective
  let p : Submodule ℂ (bounded_monomial_span g M d) := (LinearMap.range P).comap (bounded_monomial_span g M d).subtype
  let f : p →ₗ[ℂ] bounded_monomial_span g M d := (LinearEquiv.ofInjective P hP).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range P) ((bounded_monomial_span g M d).subtype ∘ₗ p.subtype)
      fun x => Submodule.mem_comap.1 x.2
  obtain ⟨L, hL⟩ := LinearMap.exists_extend f
  refine ⟨L, fun G F h_loc_23403 => ?_⟩
  have hF : F ∈ p := ⟨G, h_loc_23403⟩
  have h := LinearMap.congr_fun hL ⟨F, hF⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [LinearMap.codRestrict_apply, LinearEquiv.ofInjective_apply]
  simp [P, h_loc_23403]

private theorem abs_entry_le_triangular_weight {m : upper_triangular_indices g → ℤ} (hm : triangular_exponent_condition m)
    (p : upper_triangular_indices g) : |m p| ≤ triangular_index_weight_1 m := by
  have hdiag : ∀ j, 0 ≤ m (diagonal_index j) := fun j => by
    have h := hm (diagonal_index j)
    change 2 * |m (diagonal_index j)| ≤ m (diagonal_index j) + m (diagonal_index j) at h
    linarith [abs_nonneg (m (diagonal_index j)), le_abs_self (m (diagonal_index j))]
  have hle : ∀ j, m (diagonal_index j) ≤ triangular_index_weight_1 m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagonal_index k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

theorem finrank_monomial_span_le {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (bounded_monomial_span g M d) ∧
      Module.finrank ℂ (bounded_monomial_span g M d) ≤ C * (d + 1) ^ Fintype.card (upper_triangular_indices g) := by
  classical
  have first_period_eq : 0 < M := hL.localized_indicator_weight_sub_eq
  obtain ⟨C, hC⟩ := fourier_coefficient_vanishing_criterion hL
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  let K := Equiv.Perm (Der_100 g M) × (Der_100 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) ×
    ZMod (8 * M ^ 2)
  set N : ℕ := ⌈C⌉₊
  set n := Fintype.card (upper_triangular_indices g) with hn
  refine ⟨Fintype.card K * (2 * N + 1) ^ n, fun d => ?_⟩
  set T : ℕ := N * (d + 1) with hT
  have h_loc_3778 : ∀ k : K, ∃ L : bounded_monomial_span g M d →ₗ[ℂ] bounded_monomial_span g M d, ∀ Γ : SmoothDomainSurjection g M, Γ.modular_permutation_data = k →
      ∀ G F : bounded_monomial_span g M d, Γ.torus_approximation_of_linear_maps (G : polynomial_index_space_1 g) = F → L F = G := by
    intro k
    by_cases hk : ∃ Γ : SmoothDomainSurjection g M, Γ.modular_permutation_data = k
    · obtain ⟨h_arg_13397, h_loc_19774⟩ := hk
      obtain ⟨L, hL⟩ := exists_left_inverse_on_span (d := d) h_arg_13397
      refine ⟨L, fun Γ hΓ G F h_loc_23403 => hL G F ?_⟩
      rw [torus_map_eq_on_span first_period_eq (h_loc_19774.trans hΓ.symm) G.2, h_loc_23403]
    · exact ⟨0, fun Γ hΓ => absurd ⟨Γ, hΓ⟩ hk⟩
  choose L h_loc_3778 using h_loc_3778
  let ι := K × (upper_triangular_indices g → Set.Icc (-(T : ℤ)) T)
  let Φ : bounded_monomial_span g M d →ₗ[ℂ] ι → ℂ := LinearMap.pi fun i =>
    fourier_coefficient_linear_map M d (fun p => (i.2 p : ℤ)) ∘ₗ (bounded_monomial_span g M d).subtype ∘ₗ L i.1
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun F hF => Subtype.ext ?_
    refine hC d F.1 F.2 fun Γ G hG h_loc_23403 m hm => ?_
    by_cases hadm : triangular_exponent_condition m
    · have trace_bound_of_entry_bounds : triangular_index_weight_1 m ≤ (T : ℤ) := by
        have h1 : (triangular_index_weight_1 m : ℝ) ≤ (T : ℝ) := by
          refine hm.trans ?_
          rw [hT, Nat.cast_mul]
          push_cast
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
        exact_mod_cast h1
      have height_bound_scaled_monomial : ∀ p, m p ∈ Set.Icc (-(T : ℤ)) T := fun p =>
        abs_le.1 ((abs_entry_le_triangular_weight hadm p).trans trace_bound_of_entry_bounds)
      have h_loc_10339 : L Γ.modular_permutation_data F = ⟨G, hG⟩ := h_loc_3778 _ Γ rfl ⟨G, hG⟩ F h_loc_23403
      have h0 := congr_fun hF (Γ.modular_permutation_data, fun p => ⟨m p, height_bound_scaled_monomial p⟩)
      simpa [Φ, h_loc_10339] using h0
    · exact (defined_over_of_mem_monomial_span first_period_eq hG).fourier_coefficient_eq_zero_of_not_triangular first_period_eq d hadm
  have : FiniteDimensional ℂ (bounded_monomial_span g M d) := Module.Finite.of_injective Φ hΦ
  refine ⟨this, ?_⟩
  have h_loc_14752 : Fintype.card (Set.Icc (-(T : ℤ)) T) = 2 * T + 1 := by
    have h1 := Int.card_fintype_Icc_of_le (a := -(T : ℤ)) (b := T) (by omega)
    omega
  have hcard : Fintype.card ι = Fintype.card K * (2 * T + 1) ^ n := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, h_loc_14752, hn]
  have hbound : 2 * T + 1 ≤ (2 * N + 1) * (d + 1) := by
    rw [hT]
    nlinarith
  calc Module.finrank ℂ (bounded_monomial_span g M d) ≤ Module.finrank ℂ (ι → ℂ) := LinearMap.finrank_le_finrank_of_injective hΦ
    _ = Fintype.card K * (2 * T + 1) ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcard]
    _ ≤ Fintype.card K * ((2 * N + 1) * (d + 1)) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound n)
    _ = Fintype.card K * (2 * N + 1) ^ n * (d + 1) ^ n := by rw [mul_pow, mul_assoc]

theorem monomial_span_finrank_bound (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (bounded_monomial_span g M d) ∧
      Module.finrank ℂ (bounded_monomial_span g M d) ≤ C * (d + 1) ^ Fintype.card (upper_triangular_indices g) := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 => finrank_monomial_span_le (h_loc_3537 M hM first_period_eq h4)⟩

end w_arith.AbelianHeights_1
