module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.DomainMul_M02695
public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.LocalLiftingMulAddKernel_M66627
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.MatrixActionMemOfMapsLe_M07785
public import P.OnePointFactorNeZero_M86677

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102
namespace GaloisTower

def rational_matrix_entry (Q : ℚ) (i j : ℕ) : ℚ := if j ≤ i then -(Q⁻¹) ^ (i - j + 1) else 0

def rational_transition_matrix (Q : ℚ) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) ℚ := fun i j => rational_matrix_entry Q i j

theorem left_inverse_linear_form_matrix {Q : ℚ} (hQ : Q ≠ 0) (e : ℕ) :
    rational_transition_matrix Q e * weighted_atlas_transform.linear_form_mul_matrix (1 : ℚ) (-Q) e = 1 := by
  have hq : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ
  ext i k
  have hk : (k : ℕ) < e := k.isLt
  rw [Matrix.mul_apply]
  simp only [rational_transition_matrix, weighted_atlas_transform.linear_form_mul_matrix]
  rw [Fin.sum_univ_eq_sum_range (fun j => rational_matrix_entry Q i j *
    ((if j = (k : ℕ) + 1 then (1 : ℚ) else 0) + if j = (k : ℕ) then -Q else 0)) (e + 1)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), Matrix.one_apply]
  unfold rational_matrix_entry
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : ¬ ((k : ℕ) ≤ i) := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_neg a, if_neg b, if_neg c]
    ring
  · have c : i = k := Fin.ext h
    have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : (k : ℕ) ≤ i := by omega
    rw [if_neg a, if_pos b, if_pos c, show (i : ℕ) - k + 1 = 1 by omega]
    linear_combination hq
  · have a : (k : ℕ) + 1 ≤ i := by omega
    have b : (k : ℕ) ≤ i := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_pos a, if_pos b, if_neg c]
    obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) - (k + 1) + 1 = n + 1 := ⟨(i : ℕ) - (k + 1), rfl⟩
    rw [hn, show (i : ℕ) - k + 1 = n + 2 by omega]
    linear_combination (Q⁻¹) ^ (n + 1) * hq

theorem abs_left_inverse_entry_le {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (i : Fin e) (j : Fin (e + 1)) :
    |((rational_transition_matrix (Q : ℚ) e i j : ℚ) : ℝ)| ≤ 1 / (Q : ℝ) := by
  have h_loc_16921 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h0 : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_loc_16921
  simp only [rational_transition_matrix, rational_matrix_entry]
  split_ifs
  · push_cast
    rw [abs_neg, abs_of_nonneg (pow_nonneg h0 _), one_div]
    exact pow_le_of_le_one h0 h1 (by omega)
  · simp only [Rat.cast_zero, abs_zero]
    positivity

theorem reciprocal_integral_log_bound (d e : ℕ) (hd : 1 ≤ d) :
    2 * scaled_observable_preserves_invariant_tensors ((e + 1) * d + e * d) ≤ d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  unfold scaled_observable_preserves_invariant_tensors
  have hc : (((e + 1) * d + e * d : ℕ) : ℝ) = ((e : ℝ) + 1) * d + e * d := by push_cast; ring
  rw [hc]
  have h1 : ((e : ℝ) + 1) * d + e * d ≤ 2 * ((e : ℝ) + 1) * d := by nlinarith
  have h2 : (1 : ℝ) ≤ 2 * (((e : ℝ) + 1) * d + e * d) := by nlinarith
  have hlo_200 : 0 ≤ Real.log (2 * (((e : ℝ) + 1) * d + e * d)) := Real.log_nonneg h2
  have hl : Real.log (2 * (((e : ℝ) + 1) * d + e * d)) ≤ Real.log (4 * d * ((e : ℝ) + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  calc 2 * ((((e : ℝ) + 1) * d + e * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d)))
      ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d))) := by gcongr
    _ ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (4 * d * ((e : ℝ) + 1))) := by gcongr
    _ = d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by ring

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem rank_log_height_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ {e : ℕ} (S : h.W.M.Sub (Fin e)), h.W.GeneratedSublattice S → ∀ {Q : ℕ}, 1 ≤ Q →
    h.finite_model_statistic (S.map (weighted_atlas_transform.linear_form_mul_matrix (1 : L) (-(Q : L)) e)) ≤
      h.finite_model_statistic S - Fin_101.eta_100 S * Real.log Q +
        c * ((e : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((e : ℝ) + 1)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro e S hS Q hQ
  have h_le_5408 : 1 ≤ Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast h_le_5408
  have h_ne_zero_368 : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have h_lt_421 : (0 : ℝ) < 1 / (Q : ℝ) := div_pos one_pos (by exact_mod_cast (show 0 < Q by omega))
  set m : Matrix (Fin (e + 1)) (Fin e) L := weighted_atlas_transform.linear_form_mul_matrix (1 : L) (-(Q : L)) e with hm
  have h_loc_17958 : m = (weighted_atlas_transform.linear_form_mul_matrix (1 : ℚ) (-(Q : ℚ)) e).map (algebraMap ℚ L) := by
    rw [weighted_atlas_transform.linear_form_map]; simp [hm]
  set h_iff_61 : Matrix (Fin (e + 1)) (Fin e) (𝓞 L) := weighted_atlas_transform.linear_form_mul_matrix (1 : 𝓞 L) (-(Q : 𝓞 L)) e with h_le_1884
  have definable_is_homogeneous : m = toF h_iff_61 := by
    simp only [toF, h_le_1884]; rw [weighted_atlas_transform.linear_form_map]; simp [hm]
  have h_loc_17113 : h_iff_61 = (weighted_atlas_transform.linear_form_mul_matrix (1 : ℤ) (-(Q : ℤ)) e).map (Int.castRingHom (𝓞 L)) := by
    rw [weighted_atlas_transform.linear_form_map]; simp [h_le_1884]
  obtain ⟨sZ, h_ne_zero_1119⟩ := PrimeMatrixConstructions.exists_left_inverse_linear_form_matrix (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) e
  set satisfies_polynomial_system := derivation_frame_base_change h.ω h_iff_61 with h_le_4271
  have hsplit : derivation_frame_base_change h.ω (sZ.map (Int.castRingHom (𝓞 L))) * satisfies_polynomial_system = 1 := by
    rw [h_le_4271, ← domain_mul, h_loc_17113, ← Matrix.map_mul, h_ne_zero_1119, Matrix.map_one _ (map_zero _) (map_one _), equivariant_domain_map_of_growth]
  set M := derivation_frame_base_change h.b m with hM
  have h_loc_10337 : M = cast_int_matrix ℚ satisfies_polynomial_system := by rw [hM, definable_is_homogeneous]; exact derivation_frame_map_cast h.ω h.b h.b_eq h_iff_61
  set T := derivation_frame_base_change h.b ((rational_transition_matrix (Q : ℚ) e).map (algebraMap ℚ L)) with hT
  have h_le_1485 : T * M = 1 := by
    rw [hT, hM, ← domain_mul, h_loc_17958, ← Matrix.map_mul, left_inverse_linear_form_matrix h_ne_zero_368,
      Matrix.map_one _ (map_zero _) (map_one _), equivariant_domain_map_of_growth]
  have h_loc_13634 : rational_matrix_height_bound T (1 / (Q : ℝ)) := by
    intro p q
    have com_102 : T p q = rational_transition_matrix (Q : ℚ) e p.1 q.1 * Finsupp.single q.2 (1 : ℚ) p.2 := by
      rw [hT]
      show h.b.repr (algebraMap ℚ L (rational_transition_matrix (Q : ℚ) e p.1 q.1) * h.b q.2) p.2 = _
      rw [← Algebra.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    have h1 := abs_left_inverse_entry_le hQ e p.1 q.1
    have h2 : |((Finsupp.single q.2 (1 : ℚ) p.2 : ℚ) : ℝ)| ≤ 1 := by
      rw [Finsupp.single_apply]; split_ifs <;> simp
    rw [com_102, Rat.cast_mul, abs_mul]
    calc _ ≤ (1 / (Q : ℝ)) * 1 := mul_le_mul h1 h2 (abs_nonneg _) h_lt_421.le
      _ = _ := mul_one _
  have hw1 := h.generated_sublattice_restrict_scalars S hS
  have exists_norm_reduction : h.A.GeneratedSublattice ((h.e (Fin e) S).map M) := DenseRationalPlaceSystem.generated_sublattice_map_2 M hw1
  have hS2 : h.e (Fin (e + 1)) (S.map m) = (h.e (Fin e) S).map M := h.e_map m S
  have hmul := h.deg.rational_matrix_weight_comp hw1 T M
  rw [h_le_1485, int_102.Sub.comap_valuation_eq_one_iff_3, inf_bot_eq, h.deg.matrix_log_one hw1,
    h.deg.matrix_log_eq_zero_of_map_bot DenseRationalPlaceSystem.generated_sublattice_bot_1 (int_102.Sub.map_bot_1 M)] at hmul
  have wed_100 : h.deg.rational_matrix_weight_1 (h.e (Fin e) S) M =
      h.deg.deg (h.e (Fin e) S) - h.deg.deg ((h.e (Fin e) S).map M) := by
    have exists_det_difference_representation : h.e (Fin e) S ⊓ int_102.Sub.exi_108 M ⊥ = ⊥ := by
      refine eq_bot_iff.2 (inf_le_right.trans ?_)
      calc int_102.Sub.exi_108 M (⊥ : h.A.M.Sub (Fin (e + 1) × h.D))
          ≤ int_102.Sub.exi_108 M (int_102.Sub.exi_108 T ⊥) := int_102.Sub.monotone_setoid_comap M bot_le
        _ = ⊥ := by rw [int_102.Sub.matrix_pullback_comp, h_le_1485, int_102.Sub.comap_valuation_eq_one_iff_3]
    rw [h_loc_10337, h.deg.density_cast_int_matrix hw1]
    unfold SubspaceDegree.compact_chart_density_gluing
    simp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, DenseRationalPlaceSystem.local_bound_matrix_image]
    rw [← h_loc_10337, exists_det_difference_representation, h.deg.degree_bound_of_coordinates_mem, has_hilbert_growth.local_lifting_eq_zero_of_left_inverse hsplit]
    ring
  have hle := h.deg.matrix_weight_le_rank_bound exists_norm_reduction h_lt_421 h_loc_13634
  rw [int_102.Sub.ring_map_comp_compatible, h_le_1485, int_102.Sub.map_one_1, h.rank_map_eq_card_mul] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  rw [one_div, Real.log_inv] at hle
  have hb := reciprocal_integral_log_bound (Fintype.card h.D) e h_le_5408
  unfold Ext.finite_model_statistic
  rw [hS2, div_le_iff₀ hd, add_mul, sub_mul, div_mul_cancel₀ _ hd.ne']
  have hfin : h.deg.deg ((h.e (Fin e) S).map M) =
      h.deg.deg (h.e (Fin e) S) + h.deg.rational_matrix_weight_1 ((h.e (Fin e) S).map M) T := by linarith
  rw [hfin]
  nlinarith [hle, hb]

end GaloisTower
end com_125.Field
