import P.ResidueMatrixCondition_M90018
import P.DifferentialHeightDataMono_M70020

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.OrderedFamilyIso
open Matrix
open SiegelGeometry (DifferentialHeightData)
open PolynomialMatrix_4 (ContainsSpecialLinear_1)
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem pow_mul_mem_of_span_mul_le {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ local_parameter ℝ a * L.j = L'.j * local_parameter ℝ a ∧ ∀ s ∈ Δ, local_parameter compatible_residues a * L.ρ s = L'.ρ s * local_parameter compatible_residues a := Iff.rfl

theorem comp {L₁ : DerivationEmbeddingInvariance Γ ι} {L₂ : DerivationEmbeddingInvariance Γ κ} {L₃ : DerivationEmbeddingInvariance Γ μ} {Δ Δ₁ Δ₂ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L₁ L₂ Δ₁) (hb : b ∈ Hom L₂ L₃ Δ₂) (h₁ : Δ ≤ Δ₁) (h₂ : Δ ≤ Δ₂) :
    b * a ∈ Hom L₁ L₃ Δ := by
  rw [pow_mul_mem_of_span_mul_le] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [local_parameter_mul, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [local_parameter_mul, Matrix.mul_assoc, ha.2 s (h₁ hs), ← Matrix.mul_assoc, hb.2 s (h₂ hs), Matrix.mul_assoc]

theorem inj {a : Matrix κ ι ℤ} {δ : ℕ} (u : GL κ ℤ) (v : GL ι ℤ) (h : point_set_degree_condition a δ) : point_set_degree_condition (u.1 * (a * v.1)) δ := by
  unfold TorsionPoints_1.point_set_degree_condition at h ⊢
  obtain ⟨hδ, a', ha'⟩ := h
  refine ⟨hδ, v⁻¹.1 * (a' * u⁻¹.1), ?_⟩
  calc v⁻¹.1 * (a' * u⁻¹.1) * (u.1 * (a * v.1)) = v⁻¹.1 * (a' * (u⁻¹.1 * u.1) * a * v.1) := by
        simp only [Matrix.mul_assoc]
    _ = δ • 1 := by
        rw [Units.inv_mul, Matrix.mul_one, ha', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Units.inv_mul]

theorem compatible_level_correspondences_transfer {L₁ L : DerivationEmbeddingInvariance Γ ι} (γ : GL ι ℤ) (h : γ.1 ∈ Hom L₁ L ⊤) : bounded_trace_orthogonal_approximation L₁ L := by
  have hi : point_set_degree_condition γ.1 1 := by
    unfold TorsionPoints_1.point_set_degree_condition
    exact ⟨one_pos, γ⁻¹.1, by rw [one_smul, Units.inv_mul]⟩
  unfold TorsionPoints_1.bounded_trace_orthogonal_approximation
  exact ⟨rfl, γ.1, h, 1, hi⟩

theorem finsupp_weight_bound {n : ℕ} {Q : Matrix ι ι ℝ} {w : ι → ℝ} (hn : card ι ≤ n)
    (h : DifferentialHeightData (1 / (card ι + 1).factorial) Q w) : DifferentialHeightData (1 / (n + 1).factorial) Q w :=
  (SiegelGeometry.type_a_root_relations_1 ι ι _ Q w (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) h).1 _
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_le.2 (Nat.factorial_le (by omega))))

end TorsionPoints_1.P.OrderedFamilyIso

open TorsionPoints_1 TorsionPoints_1.P.OrderedFamilyIso in
theorem TorsionPoints_1.P.symplectic_similitude_product_transport (h1 : TorsionPoints_1.residue_matrix_condition_6) (h2 : TorsionPoints_1.valuation_reduction_principle) (h3 : TorsionPoints_1.number_field_absolute_value_condition_17) (h4 : TorsionPoints_1.product_locus_dimension_bound_1) (h5 : TorsionPoints_1.finite_fiber_closure) : TorsionPoints_1.square_corner_polynomial_hypothesis := by
  intro Γ ι κ _ _ _ _ _ L L' R X χ Δ hR hn hP hP' hF
  unfold TorsionPoints_1.OrderedFamilyIso
  rintro ⟨a0, ha0, δ0, mul_vec_mem_kernel⟩
  obtain ⟨γ, L₁, E, w, hγ, h_loc_4694, hE, hw⟩ := h2 Γ ι L χ hP
  obtain ⟨γ', L₁', E', w', hγ', h_arg_4744, hle_121, hw'⟩ := h2 Γ κ L' χ hP'
  have hS := (h1 Γ ι κ L L').2.2.2.1 L₁ L₁' (compatible_level_correspondences_transfer γ hγ) (compatible_level_correspondences_transfer γ' hγ')
  obtain ⟨N, hNX, hN⟩ := hF _ hS
  have hB : PolynomialMatrix_4.ContainsSpecialLinear_1 (PolynomialMatrix_4.E 1 R) := hR.E 1
  have hn' : Fintype.card ι + Fintype.card κ ≤ PolynomialMatrix_4.E 1 R := PolynomialMatrix_4.exists_alg_hom_of_relations 1 hn
  have hf : (Fintype.card ι + Fintype.card κ + 1).factorial ≤ PolynomialMatrix_4.E 1 R :=
    PolynomialMatrix_4.valuation_comparison_of_relations hR (PolynomialMatrix_4.Le.norm_group_error_le (PolynomialMatrix_4.Le.add (j := 0) (PolynomialMatrix_4.Le.measure_singleton_eq_zero hn) PolynomialMatrix_4.Le.exists_exponential_counting_parameters)).mono
  have eval2_smul_of_is_homogeneous := h3 Γ ι κ L₁ L₁' (PolynomialMatrix_4.E 1 R) N (1 / (Fintype.card ι + Fintype.card κ + 1).factorial) χ E E' w w' Δ hB hn'
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) (by rw [one_div, inv_inv]; exact_mod_cast hf)
    hE hle_121 (finsupp_weight_bound (by omega) hw) (finsupp_weight_bound (by omega) hw') hN
  obtain ⟨b, hb, δ, hδ, b', prime_bound_le, hb', -⟩ := h4 ι κ (PolynomialMatrix_4.E 1 R) _ (Hom L₁ L₁' Δ) hB hn' eval2_smul_of_is_homogeneous
    ⟨_, comp (comp hγ ha0 le_top le_rfl) h_arg_4744 le_rfl le_top, δ0, inj _ _ mul_vec_mem_kernel⟩
  refine ⟨γ'.1 * (b * γ⁻¹.1), comp (comp h_loc_4694 hb le_top le_rfl) hγ' le_rfl le_top, δ, ?_, inj _ _ ?_⟩
  · rw [(h5.2.1 12 R N hR).2.1, (h5.2.1 1 R _ hR).2.1] at hδ
    exact hδ.trans (h5.1 _ (12 + 1) 16 R _ X hR (by norm_num) (by norm_num)
      (by unfold TorsionPoints_1.exists_uniform_valuation_bound_of_is_algebraic; exact Nat.pow_le_pow_left (by omega) _))
  · unfold TorsionPoints_1.point_set_degree_condition
    exact ⟨prime_bound_le, b', hb'⟩
