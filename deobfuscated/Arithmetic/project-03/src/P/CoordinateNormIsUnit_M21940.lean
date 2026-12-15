module
public import P.ChartDenPowMemSpanMinors_M19866

@[expose] public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

private theorem tensor_dual_frame_expansion {B T M ι : Type} [CommRing B] [CommRing T] [Algebra B T]
    [AddCommGroup M] [Module B M] [Fintype ι] (l : ι → M →ₗ[B] B) (s : ι → M)
    (hs : ∀ m, m = ∑ i, l i m • s i) (t : T ⊗[B] M) :
    t = ∑ i, base_change_functional B T (l i) t • ((1 : T) ⊗ₜ[B] s i) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    conv_lhs => rw [hs m, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [base_change_functional, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      AlgebraTensorModule.rid_tmul, smul_tmul', smul_eq_mul, mul_one, smul_tmul]
  | add t t' ht ht' =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← ht, ← ht']

private theorem coordinate_norm_is_unit {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : ProjectiveChartData R K g} {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : CompatibleCoordinateModel F B) (i : Fin g) : IsUnit (π.weighted_norm_mul_le i) := by
  unfold CompatibleCoordinateModel.weighted_norm_mul_le coordinate_factor_2
  split_ifs
  exacts [isUnit_one, π.polynomial_compatibility_7]

theorem submodule_polynomial_criterion : polynomial_independence_condition_2 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ hlo_168 h_loc_15005 hμ
  classical
  obtain ⟨-, -, -, h_loc_84, h_loc_23654, -, -⟩ := h_loc_15005
  obtain ⟨s, hs⟩ := π.local_polynomial_condition_3
  have h_loc_2874 : ∀ z, z ∈ 𝒟.exists_polynomial_of_independent_ratios (F.order + 2) ↔
      z ∈ LinearMap.range (base_change_coordinate_map F B T (F.order + 2)) := fun z => by
    rw [← (hlo_168.2.2.2.2 (F.order + 2) (by omega)).2 z]
    change (∀ c, 𝒟.pole c ^ (F.order + 2) * z ∈ 𝒟.exists_chart_for_parameter_fiber c) ↔ _
    simp only [h_loc_23654, h_loc_84]
  have h_loc_17562 : ∀ ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord,
      ω ∈ 𝒟.filtered_piece_le_homogeneous_image ↔ ∀ i, ω i ∈ LinearMap.range (base_change_coordinate_map F B T (F.order + 2)) := fun ω => by
    simp [ApproximateRootTranslations.filtered_piece_le_homogeneous_image, Submodule.mem_pi, h_loc_2874]
  have h_loc_8800 := (hF B K _ _ g F.coord π.polynomial_eq_1 π.injective).2.2.1 π.base
  have complex_function_pairing : ∀ (ω : 𝒟.filtered_piece_le_homogeneous_image) j l t, base_change_coordinate_map F B T _ t =
      algebraMap B T (π.weighted_norm_mul_le j) • (ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) j →
      μ.form (π.base, j, l) ω = base_change_functional B T (π.form l) t := fun ω j l t ht =>
    hμ.2 _ _ _ _ _ <| by
      rw [ht, smul_smul, ← map_mul, Finset.sum_eq_single j]
      · simp [CompatibleCoordinateModel.exists_nonzero_coeff_expansion]
      · intro i _ hij
        simp [CompatibleCoordinateModel.exists_nonzero_coeff_expansion, h_loc_8800, hij]
      · simp
  let c : Fin g → T := fun j => ((((coordinate_norm_is_unit π j).map (algebraMap B T)).unit)⁻¹ : Tˣ)
  have hc : ∀ j, c j * algebraMap B T (π.weighted_norm_mul_le j) = 1 := fun j =>
    ((coordinate_norm_is_unit π j).map (algebraMap B T)).val_inv_mul
  let Φ : Fin g → T ⊗[B] local_sq_error_cutoff_estimate B F.coord (F.order + 2) →ₗ[T] Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord :=
    fun j => LinearMap.single T _ j ∘ₗ base_change_coordinate_map F B T _
  have hΦ : ∀ j t, Φ j t ∈ 𝒟.filtered_piece_le_homogeneous_image := fun j t => (h_loc_17562 _).2 fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simp [Φ]
    · simp [Φ, hij]
  let ω : (Fin g → F.rank_condition_eq) × Fin g × F.CommonFormallyEtaleHypersurfaceChart → 𝒟.filtered_piece_le_homogeneous_image := fun e =>
    if e.1 = π.base then c e.2.1 • ⟨_, hΦ e.2.1 (1 ⊗ₜ s e.2.2)⟩ else 0
  refine ⟨ω, fun η => ?_⟩
  have ht : ∀ j, ∃ t, base_change_coordinate_map F B T _ t =
      algebraMap B T (π.weighted_norm_mul_le j) • (η : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) j := fun j =>
    (h_loc_17562 _).1 (𝒟.filtered_piece_le_homogeneous_image.smul_mem (algebraMap B T (π.weighted_norm_mul_le j)) η.2) j
  choose t ht using ht
  have hj : ∀ j, ∑ l, μ.form (π.base, j, l) η • (ω (π.base, j, l) : Fin g → _) =
      Pi.single j ((η : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) j) := fun j => by
    simp only [ω, ↓reduceIte, complex_function_pairing η j _ _ (ht j), Submodule.coe_smul, smul_comm _ (c j),
      ← Finset.smul_sum]
    rw [← Finset.sum_congr rfl fun l _ => (Φ j).map_smul _ _, ← map_sum,
      ← tensor_dual_frame_expansion _ _ hs]
    simp only [Φ, LinearMap.comp_apply, LinearMap.single_apply, ht, ← Pi.single_smul, smul_smul,
      hc, one_smul]
  ext1
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single π.base fun E hE => by simp [ω, hE],
    Fintype.sum_prod_type, Submodule.coe_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul, hj, Finset.univ_sum_single]

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
