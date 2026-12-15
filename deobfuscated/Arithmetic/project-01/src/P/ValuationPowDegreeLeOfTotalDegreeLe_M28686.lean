import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.valuation_neighborhood_condition
open Matrix
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem local_parameter_one_1 (R : Type) [Ring R] : local_parameter R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem local_parameter_intertwines_1 {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ local_parameter ℝ a * L.j = L'.j * local_parameter ℝ a ∧ ∀ s ∈ Δ, local_parameter compatible_residues a * L.ρ s = L'.ρ s * local_parameter compatible_residues a := Iff.rfl

theorem theta_hom_mul {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} {L'' : DerivationEmbeddingInvariance Γ μ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L L' Δ) (hb : b ∈ Hom L' L'' Δ) : b * a ∈ Hom L L'' Δ := by
  rw [local_parameter_intertwines_1] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [local_parameter_mul, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [local_parameter_mul, Matrix.mul_assoc, ha.2 s hs, ← Matrix.mul_assoc, hb.2 s hs, Matrix.mul_assoc]

theorem theta_hom_of_hom_top {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := local_parameter_intertwines_1.2 ⟨(local_parameter_intertwines_1.1 ha).1, fun s _ => (local_parameter_intertwines_1.1 ha).2 s (Subgroup.mem_top s)⟩

def exists_matrix_of_integral_pairing (L : DerivationEmbeddingInvariance Γ ι) (Δ : Subgroup Γ) : Subring (Matrix ι ι ℤ) where
  carrier := {a | a ∈ Hom L L Δ}
  mul_mem' {a b} ha hb := theta_hom_mul (L := L) (L' := L) (L'' := L) hb ha
  one_mem' := local_parameter_intertwines_1.2 ⟨by rw [local_parameter_one_1, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [local_parameter_one_1, Matrix.one_mul, Matrix.mul_one]⟩
  add_mem' ha hb := (Hom L L Δ).add_mem ha hb
  zero_mem' := (Hom L L Δ).zero_mem
  neg_mem' ha := (Hom L L Δ).neg_mem ha

theorem mem_pairing_matrices_iff {L : DerivationEmbeddingInvariance Γ ι} {Δ : Subgroup Γ} {a : Matrix ι ι ℤ} : a ∈ exists_matrix_of_integral_pairing L Δ ↔ a ∈ Hom L L Δ := Iff.rfl

theorem projective_point_field_condition_mono_1 {X Y : ℕ} {S : Set (Matrix κ ι ℤ)} (h : projective_point_field_condition X S) (hXY : X ≤ Y) : projective_point_field_condition Y S := by
  unfold projective_point_field_condition at h ⊢
  refine fun a ha => AddSubgroup.closure_mono (h := {b ∈ S | ∀ i j, |b i j| ≤ (X : ℤ)})
    (k := {b ∈ S | ∀ i j, |b i j| ≤ (Y : ℤ)}) ?_ (h ha)
  intro b hb
  exact ⟨hb.1, fun i j => (hb.2 i j).trans (by exact_mod_cast hXY)⟩

theorem order_mono {X Y : ℕ} {O : Subring (Matrix ι ι ℤ)} (h : Order X O) (hXY : X ≤ Y) : Order Y O := by
  obtain ⟨h1, r, b, h0, h2⟩ := h
  exact ⟨projective_point_field_condition_mono_1 h1 hXY, r, b, h0, h2.trans (by exact_mod_cast hXY)⟩

theorem factorial_le_matrix_bound {R n : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (hn : n ≤ R) : (n + 1).factorial ≤ PolynomialMatrix_4.E 1 R :=
  PolynomialMatrix_4.valuation_comparison_of_relations hR ((PolynomialMatrix_4.Le.norm_group_error_le (PolynomialMatrix_4.Le.add (PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := 0) hn) PolynomialMatrix_4.Le.exists_exponential_counting_parameters)).mono)

theorem prime_specialization_of_uniformizer (h1 : residue_matrix_condition_6) (h2 : residue_ring_matrix_condition) (h3 : valuation_reduction_principle) (h4 : modular_residue_matrix_condition) (h5 : eliminant_differential_continuity_condition) (abv_100 : finite_fiber_closure) : even_theta_compatibility := by
  intro Γ ι _ _ _ L R X χ Δ hR hn mem_adjoint_orbit_approximation_1 h_loc_12449
  obtain ⟨γ, L₁, E, w, hγ, hγ', hinv, hw⟩ := h3 Γ ι L χ mem_adjoint_orbit_approximation_1
  have hiso : bounded_trace_orthogonal_approximation L₁ L := ⟨rfl, γ.1, hγ, 1, one_pos, γ⁻¹.1, by rw [one_smul]; exact γ.inv_mul⟩
  obtain ⟨N, hN, hP⟩ := h_loc_12449 L₁ hiso
  have hadj := (h2 Γ ι L₁ χ E Δ hinv).1
  have hc : (0 : ℝ) < 1 / ((card ι + 1).factorial : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have hc' : (1 / ((card ι + 1).factorial : ℝ))⁻¹ ≤ (PolynomialMatrix_4.E 1 R : ℝ) := by
    rw [one_div, inv_inv]; exact Nat.cast_le.2 (factorial_le_matrix_bound hR hn)
  have hS := h4 ι (PolynomialMatrix_4.E 1 R) N (1 / ((card ι + 1).factorial : ℝ)) _ w (Hom L₁ L₁ Δ) (hR.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hn)
    hc hc' hw hadj hP
  rw [(abv_100.2.1 12 R N hR).2.1] at hS
  have hO := h5 ι R _ _ (exists_matrix_of_integral_pairing L₁ Δ) hR hn hinv.2.1.2 hadj hS
  refine ⟨γ, exists_matrix_of_integral_pairing L₁ Δ, order_mono hO ?_, ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · refine abv_100.1 2 13 16 R _ X hR (by norm_num) (by norm_num) ?_
    unfold exists_uniform_valuation_bound_of_is_algebraic
    exact Nat.pow_le_pow_left (by omega) _
  · intro m a hm ha
    exact (h1 Γ ι ι L₁ L₁).1 Δ m a hm ha
  · exact theta_hom_mul (theta_hom_of_hom_top hγ') (theta_hom_mul (mem_pairing_matrices_iff.1 ha) (theta_hom_of_hom_top hγ))
  · have h := theta_hom_mul (theta_hom_of_hom_top hγ) (theta_hom_mul ha (theta_hom_of_hom_top hγ'))
    rw [show γ⁻¹.1 * (γ.1 * a * γ⁻¹.1) * γ.1 = a by
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]] at h
    exact mem_pairing_matrices_iff.2 h

end TorsionPoints_1.P.valuation_neighborhood_condition

theorem TorsionPoints_1.P.valuation_pow_degree_le_of_total_degree_le (h1 : TorsionPoints_1.residue_matrix_condition_6) (h2 : TorsionPoints_1.residue_ring_matrix_condition) (h3 : TorsionPoints_1.valuation_reduction_principle) (h4 : TorsionPoints_1.modular_residue_matrix_condition) (h5 : TorsionPoints_1.eliminant_differential_continuity_condition) (abv_100 : TorsionPoints_1.finite_fiber_closure) : TorsionPoints_1.even_theta_compatibility :=
  TorsionPoints_1.P.valuation_neighborhood_condition.prime_specialization_of_uniformizer h1 h2 h3 h4 h5 abv_100
