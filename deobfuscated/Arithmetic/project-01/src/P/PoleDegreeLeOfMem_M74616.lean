import P.ExistsChartForParameterFiber_M12966
import P.BoundedAdjoinMono_M31482

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation polynomial_elimination_condition_70)
open w_arith.FixedDegree_1.WittEvaluationSpaces

namespace polynomial_parameter_transfer

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem witt_expression_bound_prod {ι : Type} [Fintype ι] (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, witt_expression_bound p m K w c (f i)) :
    witt_expression_bound p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact finset_prod_bound hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact finset_prod_bound hL w Finset.univ fun i _ => hf' i

theorem exists_bounded_witt_matrix {N : ℕ} (hL : polynomial_elimination_condition_70) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, bounded_adjoin_representation p K (m + 1) w c (a i k)) (hd : ∀ i, witt_expression_bound p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, bounded_adjoin_representation p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have dif_105 : witt_expression_bound p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := witt_expression_bound_prod hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := exists_matrix_of_bounded_witt_det hL w a h dif_105
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem pole_degree_le_of_mem {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) = 2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end polynomial_parameter_transfer

open polynomial_parameter_transfer in
theorem transfer_polynomial_parameters : polynomial_parameter_transfer := by
  intro hL lin trace_mul_nilpotent_eq_zero p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB I hI exists_weighted_homogeneous_monic_relation
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.deg_101
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, h_loc_15316⟩ := hC.val_111
  obtain ⟨-, -, h_loc_7991⟩ := h_loc_15316 f
  obtain ⟨-, house_zero_2, hfr, -⟩ := h_loc_7991 j
  obtain ⟨⟨-, u', huu', -⟩, ⟨wed_100, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have h_loc_123 : witt_expression_bound p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', wed_100⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, bounded_adjoin_representation p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hlo_136 : ∀ i k, bounded_adjoin_representation p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact boa_100 hL w (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (bounded_adjoin_representation_mul hL w (hb (i, k)) (bounded_adjoin_representation_pow hL w hv' (P.σ j k)))
  have hdiag : ∀ i, witt_expression_bound p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact witt_expression_bound_mono hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (witt_expression_bound_mul hL w ((hU j).2 f i) (witt_expression_bound_pow hL w h_loc_123 (P.σ j i)))
  have h_loc_16003 : a.BlockTriangular id := fun i k hki => by
    rw [ha, house_zero_2 (i, k) hki, zero_mul]
  obtain ⟨M, haM, h_loc_6215, hM⟩ := exists_bounded_witt_matrix hL w a h_loc_16003 hlo_136 hdiag
  have h_loc_8438 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by rw [← mul_pow, hvv', one_pow]
  have hcol : P.indexed_block_matrix z j = P.exists_chart_for_parameter_fiber z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [SplitIndexSystem.indexed_block_matrix, SplitIndexSystem.exists_chart_for_parameter_fiber, Matrix.mul_apply, ha]
    calc z.x l * P.valuation_comparison_of_linear_forms z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.valuation_comparison_of_linear_forms z j l k) := by
          linear_combination (-(z.x l * P.valuation_comparison_of_linear_forms z j l k * (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.valuation_comparison_of_linear_forms z j l k * h_loc_8438 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have h_loc_84 : P.exists_chart_for_parameter_fiber z j f = P.indexed_block_matrix z j * M := by rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := trace_mul_nilpotent_eq_zero hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.indexed_block_matrix z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => h_loc_6215 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 exists_weighted_homogeneous_monic_relation)
  rw [h_loc_84]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (witt_evaluation_submodule_mono hL w ?_) key
  exact_mod_cast pole_degree_le_of_mem (s := s) (r := r) (by omega) (by omega)

end w_arith.FixedDegree_1
