module

public import P.GeneratedFunctionAlgebraMulSl_M36975
public import P.DetMapIntCastReal_M56013
public import P.BivariateExpansionOfModularExpansion_M62849
public import P.PlaneInterpolationBound_M58280
public import P.ExistsIntegralSpecialLinearLift_M18020

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

private theorem det_reduce_eq_one (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem generated_function_algebra_mul_sl (g : SL(2, ℤ)) (hψ : ψ.GeneratedFunctionAlgebra t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).GeneratedFunctionAlgebra t := by
  exact hψ.height_estimate_of_quartic_duplication g

private theorem generated_function_algebra_mul_reduction (g : SL(2, ℤ)) (hψ : ψ.GeneratedFunctionAlgebra t) :
    (ψ * g.1.map ((↑) : ℤ → ZMod p)).GeneratedFunctionAlgebra t := by
  exact hψ.right (by simp [det_reduce_eq_one])

private theorem reduced_matrix_inverse_identities (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem adjugate_modular_reduction (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate = (g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).adjugate =
    (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1
  rw [← RingHom.map_adjugate, Matrix.SpecialLinearGroup.coe_inv]

private theorem generated_algebra_of_transform (hψ : ψ.GeneratedFunctionAlgebra t) : ψ.uniform_basis_bound_adjugate.GeneratedFunctionAlgebra t := by
  exact hψ.exists_spanning_families_of_power_bound

omit [Fact p.Prime] in
private theorem has_sum_bilinear_right_series {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, has_fourier_expansion_2 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem has_sum_bilinear_left_series {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, has_fourier_expansion_2 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem bilinear_sum_congr {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, has_fourier_expansion_2 p A (b i) (β i)) {M M' : Fin r → Fin r → ℂ}
    (h : ∀ k l, ∑ i, ∑ i', M i i' * β i k * β i' l = ∑ i, ∑ i', M' i i' * β i k * β i' l)
    (τ₁ τ₂ : ℍ) :
    ∑ i, ∑ i', M i i' * b i τ₁ * b i' τ₂ = ∑ i, ∑ i', M' i i' * b i τ₁ * b i' τ₂ := by
  have height_bihomogeneous_le : ∀ k, ∑ i, ∑ i', M i i' * β i k * b i' τ₂ = ∑ i, ∑ i', M' i i' * β i k * b i' τ₂ := by
    intro k
    have h1 := has_sum_bilinear_right_series hb M (fun i => β i k) τ₂
    have h2 := has_sum_bilinear_right_series hb M' (fun i => β i k) τ₂
    simp only [h k] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  have h1 := has_sum_bilinear_left_series hb M (fun i' => b i' τ₂) τ₁
  have h2 := has_sum_bilinear_left_series hb M' (fun i' => b i' τ₂) τ₁
  simp only [height_bihomogeneous_le] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

private theorem fin_two_single_add_single (e : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
  ext i
  fin_cases i <;> simp

private theorem exists_prime_generator_pow (σ : prime_complex_subring p ≃+* prime_complex_subring p) :
    ∃ s : ZMod p, s ≠ 0 ∧ σ (prime_subring_element p) = prime_subring_element p ^ s.val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hζ : ((prime_subring_element p : prime_complex_subring p) : ℂ) = ZMod.stdAddChar (1 : ZMod p) := rfl
  have ten_101 : ∀ l : ℕ, ((prime_subring_element p : prime_complex_subring p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [hζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  have hprim : IsPrimitiveRoot ((prime_subring_element p : prime_complex_subring p) : ℂ) p := by
    refine ⟨by rw [ten_101, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
    rw [ten_101, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)
  have scaled_root_bound : prime_subring_element p ^ p = 1 := Subtype.ext (by push_cast; exact hprim.pow_eq_one)
  have h_le_1770 : ((σ (prime_subring_element p) : prime_complex_subring p) : ℂ) ^ p = 1 := by
    have h1 : σ (prime_subring_element p) ^ p = 1 := by rw [← map_pow, scaled_root_bound, map_one]
    exact_mod_cast congrArg (fun x : prime_complex_subring p => (x : ℂ)) h1
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one h_le_1770
  have com_102 : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hi
  refine ⟨(i : ZMod p), fun h0 => ?_, ?_⟩
  · have mul_vec_mem_kernel : i = 0 := by rw [← com_102, h0, ZMod.val_zero]
    subst mul_vec_mem_kernel
    have h1 : σ (prime_subring_element p)     = σ 1 := by
      refine Subtype.ext ?_
      rw [map_one, ← hi', pow_zero]
      rfl
    have h2 := σ.injective h1
    have h3 : ZMod.stdAddChar   (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
      rw [AddChar.map_zero_eq_one, ← hζ, h2]
      rfl
    exact one_ne_zero (ZMod.injective_stdAddChar h3)
  · refine Subtype.ext ?_
    rw [com_102]
    push_cast
    exact hi'.symm

theorem core_of_filtered_valuation_hypotheses : valuation_extension_condition_5 := fun p _ t N₀ m₀ c F A hp ht H hA h_loc_23654 => by
  classical
  have hF := prime_residue_condition_holds_17
  obtain ⟨cusp_norm_bounds, S, K, r, e, n, m, R, hn, hT⟩ := H.kernel_series_criterion hF hp ht hA
  obtain ⟨G, hG, -⟩ := H.modular_kernel_expansion_1 ht hA
  have h_loc_11455 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      cusp_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) = cusp_norm_bounds ψ k τ := by
    intro ψ hψ g k τ
    have h := (hT ψ hψ).2.2.1 g k τ
    rw [H.paired_residue_value_invariant hF hp ht hψ g, sub_self] at h
    rw [h]
    split_ifs with hk
    · exact absurd hk (not_lt.mpr (Int.natCast_nonneg k))
    · simp
  have aeval_smul_of_homogeneous_2 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ (g : SL(2, ℤ)) k τ,
      cusp_norm_bounds ψ k (g • τ) = cusp_norm_bounds ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) k τ := by
    intro ψ hψ g k τ
    have h := h_loc_11455 _ (generated_function_algebra_mul_sl g⁻¹ hψ) g k τ
    rwa [PairedCoordinateIndices.residue_action_assoc, reduced_matrix_inverse_identities, PairedCoordinateIndices.one_mul_paired_coordinates] at h
  let b : Fin r → ℍ → ℂ := fun i => cusp_norm_bounds (e i).1.1 (e i).2
  let β : Fin r → ℕ → prime_complex_subring p := fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1)
  have hb : ∀ i, has_fourier_expansion_2 p A (b i) fun j => (β i j : ℂ) := fun i => (hT _ (e i).1.2).2.1 _
  have hm : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) :=
    fun ψ hψ => (hT ψ hψ).2.2.2.2.1
  refine ⟨r, b, β, n, m, R,
    { pos := ⟨H.1, hn⟩
      pole := h_loc_23654
      expansion := hb
      modular_reindex := ?_
      level := ?_
      tensor := fun ψ τ₁ τ₂ hψ => (hT ψ hψ).2.2.2.2.2.1 τ₁ τ₂
      twist := ?_
      filtration_transport_of_isometry := ?_
      integral := fun ψ hψ k l => ⟨_, hm ψ hψ k l⟩
      agree := fun ψ hψ => (hT ψ hψ).2.2.2.2.2.2.2.2
      valuation_le_of_differential_comparison := hA
      shape := fun ψ hψ => ⟨G ψ, fun x => by
        rw [hm ψ hψ, fin_two_single_add_single, represents_bivariate_expansion.plane_interpolation_bound (hT ψ hψ).1 (hG ψ hψ),
          mul_comm (G ψ)]⟩ }⟩
  ·
    intro g i
    refine ⟨e.symm (⟨(g⁻¹).1.map ((↑) : ℤ → ZMod p) * (e i).1.1, generated_function_algebra_mul_sl g⁻¹ (e i).1.2⟩,
      (e i).2), fun τ => ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact aeval_smul_of_homogeneous_2 _ (e i).1.2 g _ τ
  ·
    intro g i hg τ
    have h := h_loc_11455 _ (e i).1.2 g (e i).2 τ
    rwa [show g.1.map ((↑) : ℤ → ZMod p) = 1 from hg, PairedCoordinateIndices.one_mul_paired_coordinates] at h
  ·
    intro σ
    obtain ⟨s, hs, hσ⟩ := exists_prime_generator_pow σ
    let D : PairedCoordinateIndices p → PairedCoordinateIndices p := fun ψ => !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]
    let D' : PairedCoordinateIndices p → PairedCoordinateIndices p := fun ψ => !![1, 0; 0, s] * ψ * !![1, 0; 0, s⁻¹]
    have hd₁ : (!![1, 0; 0, s⁻¹] : residue_ring_mod_nat p) * !![1, 0; 0, s] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hd₂ : (!![1, 0; 0, s] : residue_ring_mod_nat p) * !![1, 0; 0, s⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have h_loc_19842 : ∀ {ψ : PairedCoordinateIndices p}, ψ.GeneratedFunctionAlgebra t → (D ψ).GeneratedFunctionAlgebra t := fun h => h.conj hs
    have h_loc_15736 : ∀ {ψ : PairedCoordinateIndices p}, ψ.GeneratedFunctionAlgebra t → (D' ψ).GeneratedFunctionAlgebra t := fun h => (h.left (by simpa using hs)).right (by simpa using hs)
    have h_loc_17824 : ∀ ψ, D (D' ψ) = ψ := fun ψ => by
      simp only [D, D', PairedCoordinateIndices.paired_mul_assoc, PairedCoordinateIndices.residue_action_assoc, PairedCoordinateIndices.paired_action_assoc, hd₁, PairedCoordinateIndices.one_mul_paired_coordinates, PairedCoordinateIndices.paired_mul_one]
    have h_loc_4775 : ∀ ψ, D' (D ψ) = ψ := fun ψ => by
      simp only [D, D', PairedCoordinateIndices.paired_mul_assoc, PairedCoordinateIndices.residue_action_assoc, PairedCoordinateIndices.paired_action_assoc, hd₂, PairedCoordinateIndices.one_mul_paired_coordinates, PairedCoordinateIndices.paired_mul_one]
    let exists_ring_maps_with_nilpotent_images : {ψ : PairedCoordinateIndices p // ψ.GeneratedFunctionAlgebra t} × Fin (K + 1) ≃
        {ψ : PairedCoordinateIndices p // ψ.GeneratedFunctionAlgebra t} × Fin (K + 1) :=
      { toFun := fun x => (⟨D x.1.1, h_loc_19842 x.1.2⟩, x.2)
        invFun := fun x => (⟨D' x.1.1, h_loc_15736 x.1.2⟩, x.2)
        left_inv := fun x => Prod.ext (Subtype.ext (h_loc_4775 _)) rfl
        right_inv := fun x => Prod.ext (Subtype.ext (h_loc_17824 _)) rfl }
    let u : Equiv.Perm (Fin r) := (e.trans exists_ring_maps_with_nilpotent_images).trans e.symm
    have hu : ∀ i, e (u i) = exists_ring_maps_with_nilpotent_images (e i) := fun i => by simp [u]
    have h_loc_7492 : ∀ i k, σ (β i k) = β (u i) k := by
      intro i k
      have is_unit_of_matrix_base_change := H.bivariate_expansion_of_modular_expansion ht (e i).1.2 σ hs hσ (hT _ (e i).1.2).1
        (hT _ (h_loc_19842 (e i).1.2)).1
      simp only [β, hu]
      have h :=
        congrArg (MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)) is_unit_of_matrix_base_change
      rw [MvPowerSeries.coeff_map] at h
      exact h
    refine ⟨u, h_loc_7492, fun ψ hψ => ⟨D ψ, h_loc_19842 hψ, fun τ₁ τ₂ => ?_⟩⟩
    have h_loc_20481 : (D ψ).GeneratedFunctionAlgebra t := h_loc_19842 hψ
    have is_unit_of_matrix_base_change := H.bivariate_expansion_of_modular_expansion ht hψ σ hs hσ (hT ψ hψ).1 (hT _ h_loc_20481).1
    rw [(hT _ h_loc_20481).2.2.2.2.2.1 τ₁ τ₂]
    have twisted_real_part_cosine_bound : ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂ =
        ∑ j, ∑ j', (σ (m ψ (u.symm j) (u.symm j')) : ℂ) * b j τ₁ * b j' τ₂ :=
      Fintype.sum_equiv u _ _ fun i => Fintype.sum_equiv u _ _ fun i' => by simp
    rw [twisted_real_part_cosine_bound]
    refine bilinear_sum_congr hb (fun k l => ?_) τ₁ τ₂
    have key : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
        n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S (D ψ)) := by
      have h1 : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
          σ (∑ i, ∑ i', m ψ i i' * β i k * β i' l) := by
        rw [map_sum]
        symm
        refine Fintype.sum_equiv u _ _ fun i => ?_
        rw [map_sum]
        refine Fintype.sum_equiv u _ _ fun i' => ?_
        simp only [Equiv.symm_apply_apply, map_mul, h_loc_7492]
      rw [h1, hm ψ hψ, map_mul, map_natCast]
      congr 1
      have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l)) is_unit_of_matrix_base_change
      rw [MvPowerSeries.coeff_map] at h
      exact h
    have h2 := congrArg (fun x : prime_complex_subring p => (x : ℂ)) key
    have h3 := congrArg (fun x : prime_complex_subring p => (x : ℂ)) (hm _ h_loc_20481 k l)
    push_cast at h2 h3
    rw [h3, ← h2]
  ·
    suffices k : ∀ (ψ : PairedCoordinateIndices p) (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.GeneratedFunctionAlgebra t →
        R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
          R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂ from fun ψ g h τ₁ τ₂ hψ =>
      (congrArg (R · τ₁ (g • τ₂)) ((PairedCoordinateIndices.paired_mul_assoc _ _ ψ).trans (PairedCoordinateIndices.fiber_sum_eq_sum_indicator _ _ ψ)).symm).trans
        ((k _ h g τ₁ τ₂ (generated_function_algebra_mul_reduction h hψ)).1.trans (k ψ h g τ₁ τ₂ hψ).2.symm)
    intro ψ g₁ g₂ τ₁ τ₂ hψ
    have h_loc_7442 : ψ.uniform_basis_bound_adjugate.GeneratedFunctionAlgebra t := generated_algebra_of_transform hψ
    constructor
    · have h1 := (hT _ (generated_function_algebra_mul_sl g₂ hψ)).2.2.2.2.2.2.1 τ₁ (g₂ • τ₂)
      have h2 := (hT ψ hψ).2.2.2.2.2.2.1 τ₁ τ₂
      simp only [h_loc_11455 ψ hψ g₂] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
    · have h1 := (hT ψ hψ).2.2.2.2.2.2.2.1 (g₁ • τ₁) τ₂
      have h2 := (hT _ (generated_function_algebra_mul_reduction g₁ hψ)).2.2.2.2.2.2.2.1 τ₁ τ₂
      have hadj : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).uniform_basis_bound_adjugate =
          (g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ.uniform_basis_bound_adjugate := by
        rw [PairedCoordinateIndices.adjugate_right_action, adjugate_modular_reduction]
      simp only [aeval_smul_of_homogeneous_2 _ h_loc_7442 g₁, ← hadj] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

end PrimeValuations.E
