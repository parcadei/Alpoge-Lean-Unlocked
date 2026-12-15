module
public import P.NumField_Finset_M67439
public import P.UniformizationRowSum_M31066
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.NumberFieldResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

private theorem house_prod_le_pow_card (s : Finset ℕ) (g : ℕ → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ i, NumberField.house ((g i : 𝓞 L) : L) ≤ H) :
    NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) ≤ H ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (((∏ i ∈ (∅ : Finset ℕ), g i : 𝓞 L)) : L) = ((1 : ℤ) : L) := by simp
    rw [h1, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hm : (((g a * ∏ i ∈ s, g i : 𝓞 L)) : L) = ((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L) := by
      push_cast
      rfl
    rw [hm]
    calc NumberField.house (((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L))
        ≤ NumberField.house ((g a : 𝓞 L) : L) * NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) :=
          NumberField.house_mul_le _ _
      _ ≤ H * H ^ s.card := mul_le_mul (hg a) ih (NumberField.house_nonneg _) hH
      _ = H ^ s.card * H := by ring

variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem admissible_pair_error_le_inv {j k : ℕ} (hj : j < G.N) (hk : k < G.n) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω))) ≠ exists_uniform_adjoint_residual_bound b (G.X k ω) + G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω)) ≤
      1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n)
      (fun i : Fin G.n => mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀))).prodCongr
      (Equiv.refl (mem_of_coordinate_extension D G.B₀ × mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × mem_of_coordinate_extension D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have h_mem_1269 : siegel_uniformization_1 fun ω => e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω)) := FiniteMeasureModels.siegel_uniformization_comp_equiv G.eventually_norm_sub_fderiv_le_second_variable e
  obtain ⟨h_loc_3096, -, hind⟩ := (uniform_pair_iff
    (E := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω))).1)
    (E' := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω))).2)).mp h_mem_1269
  have hF : observable_relation (fun ω => G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω)) (fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω,
      G.R ω, fun i : Fin G.N => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω))).2) := by
    intro ω ω' h
    have h2 := congrArg (fun p => (p.2.2.2 ⟨j, hj⟩).1) h
    have hR : G.admissible_parameter_pair j ω = G.admissible_parameter_pair j ω' := h2
    show G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω) = G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω')
    rw [hR]
  have h_loc_9900 : siegel_uniformization_1 (G.X k) := h_loc_3096
  have h_loc_10636 : Indep (G.X k) (fun ω => G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω)) := hind.mono (fun _ _ h => h) hF
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.MonotoneOrbitBounds k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have h_ne_zero_817 : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have h_le_5475 : 0 ≤ G.prime_weight_2 := by linarith [G.one_le_value]
  have hPi : NumberField.house ((G.scaled_coordinate_measure k : 𝓞 L) : L) ≤ G.prime_weight_2 ^ (G.n - k) := by
    have := house_prod_le_pow_card (Finset.Ico k G.n) G.π h_le_5475 G.norm_embedding_le_mul_height_of_ne_zero
    rw [Nat.card_Ico] at this
    exact this
  have hK0 : 0 ≤ c ^ 3 * G.prime_weight_2 ^ (G.n - k) * (G.is_conjugate_at_level : ℝ) :=
    mul_nonneg (mul_nonneg hc3 (pow_nonneg h_le_5475 _)) (Nat.cast_nonneg _)
  have hB : ∀ ω, basis_coordinate_size b (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω)) ≤ ⌊c ^ 3 * G.prime_weight_2 ^ (G.n - k) * (G.is_conjugate_at_level : ℝ)⌋₊ := by
    intro ω
    apply Nat.le_floor
    have hlt : (basis_coordinate_size b (exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω)) : ℝ) ≤ (G.is_conjugate_at_level : ℝ) := by
      exact_mod_cast (residual_coordinate_size_lt b (G.admissible_parameter_pair j ω)).le
    calc (basis_coordinate_size b (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω)) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.scaled_coordinate_measure k : 𝓞 L) : L) * basis_coordinate_size b (exists_uniform_adjoint_residual_bound b (G.admissible_parameter_pair j ω)) :=
          G.law.basis_coordinate_size_mul_le _ _
      _ ≤ c ^ 3 * G.prime_weight_2 ^ (G.n - k) * (G.is_conjugate_at_level : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPi hc3) hlt (Nat.cast_nonneg _)
            (mul_nonneg hc3 (pow_nonneg h_le_5475 _))
  have hKu : c ^ 4 * G.prime_weight_2 ^ (G.n - k) * (G.is_conjugate_at_level : ℝ) * (G.u : ℝ) ≤ (G.MonotoneOrbitBounds k : ℝ) := by
    obtain ⟨m, hm⟩ : ∃ m, G.n - k = m + 1 := ⟨G.n - k - 1, by omega⟩
    have hm' : G.n - k - 1 = m := by omega
    have h_loc_15795 : (G.MonotoneOrbitBounds k : ℝ) = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by
      simp only [IntegralBasisPrimeParameters.MonotoneOrbitBounds, IntegralBasisPrimeParameters.u, IntegralBasisPrimeParameters.s]
      rw [hm']
      push_cast
      ring
    have hle : c ^ 4 * G.prime_weight_2 * (G.is_conjugate_at_level : ℝ) ≤ (G.B₀ : ℝ) := G.scaled_prime_power_le
    have h_loc_19585 : G.prime_weight_2 ≤ (G.u : ℝ) := by
      have h4 : 1 ≤ c ^ 4 := one_le_pow₀ hc1
      have h5 : c ^ 4 * G.prime_weight_2 ≤ (G.u : ℝ) := G.le_u
      nlinarith
    have hus : (G.u : ℝ) ≤ (G.s : ℝ) := by
      have finite_family_of_valuation_bound : (G.s : ℝ) = (G.u : ℝ) * (G.u : ℝ) := by
        simp only [IntegralBasisPrimeParameters.s, IntegralBasisPrimeParameters.u]
        push_cast
        ring
      have hu1 : (1 : ℝ) ≤ (G.u : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
      rw [finite_family_of_valuation_bound]
      nlinarith
    have ten_101 : G.prime_weight_2 ^ m ≤ (G.s : ℝ) ^ m := pow_le_pow_left₀ h_le_5475 (h_loc_19585.trans hus) m
    rw [h_loc_15795, hm, pow_succ]
    calc c ^ 4 * (G.prime_weight_2 ^ m * G.prime_weight_2) * (G.is_conjugate_at_level : ℝ) * (G.u : ℝ)
        = (c ^ 4 * G.prime_weight_2 * (G.is_conjugate_at_level : ℝ)) * (G.prime_weight_2 ^ m * (G.u : ℝ)) := by ring
      _ ≤ (G.B₀ : ℝ) * ((G.s : ℝ) ^ m * (G.u : ℝ)) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_right ten_101 hu.le)
            (mul_nonneg (pow_nonneg h_le_5475 _) hu.le) (Nat.cast_nonneg _)
      _ = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by ring
  refine (modular_shift_error_bound b h_loc_9900 h_loc_10636 hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.prime_weight_2 ^ (G.n - k) * (G.is_conjugate_at_level : ℝ)⌋₊ : ℝ) ≤ c ^ 3 * G.prime_weight_2 ^ (G.n - k) * (G.is_conjugate_at_level : ℝ) :=
    Nat.floor_le hK0
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.prime_weight_2 ^ (G.n - k) * (G.is_conjugate_at_level : ℝ)⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.prime_weight_2 ^ (G.n - k) * (G.is_conjugate_at_level : ℝ)) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_ne_zero_817 hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.prime_weight_2 ^ (G.n - k) * (G.is_conjugate_at_level : ℝ) * (G.u : ℝ) := by ring
    _ ≤ (G.MonotoneOrbitBounds k : ℝ) := hKu
    _ = 1 * (G.MonotoneOrbitBounds k : ℝ) := by ring

end com_125.Field.NumberFieldResidues
