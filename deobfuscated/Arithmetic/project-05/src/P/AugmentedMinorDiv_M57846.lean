module
public import P.DirectionalDerivativeNonnegCriterion_M94209
public import P.KernelEmbeddingEstimate_M29303

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open Function Matrix AmpleCotangent_1 AmpleCotangent_1.PolynomialHeights AmpleCotangent_1.PolynomialHeights.linear_system_solution_quot_size_bound

namespace exists_normalized_basis_minor_bound

variable {K : Type} [Field K] {κ : Type} {q : ℕ}

theorem exists_augmented_minor_ne_zero_1 [Fintype κ] (z : κ → K) (y : Fin q → κ → K)
    (hli : LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K)) : ∃ I, augmented_minor z y I ≠ 0 := by
  classical
  set M : Matrix (Fin (q + 1)) κ K := Matrix.of (Fin.cons z y : Fin (q + 1) → κ → K)
  have hrank : M.rank = q + 1 := by
    have hrows : LinearIndependent K M.row := hli
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrows, Fintype.card_fin]
  have htop : Submodule.span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨ι, a, -, hlo_136, hind⟩ := exists_linearIndependent' K M.col
  rw [htop] at hlo_136
  have : Finite ι := hind.finite
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = q + 1 := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hind hlo_136.ge)
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin (q + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (augmented_evaluation_matrix z y (a ∘ e)).col := hind.comp e e.injective
  rw [← det_augmented_evaluation_matrix, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_cols_iff_isUnit.mp hcols

theorem augmented_minor_div (z : κ → K) (y : Fin q → κ → K) (μ : κ → K) (I : Fin (q + 1) → κ) :
    augmented_minor (fun l => z l / μ l) (fun k l => y k l / μ l) I = augmented_minor z y I / ∏ t, μ (I t) := by
  have hM : (Matrix.of fun j i =>
      (Fin.cons (fun l => z l / μ l) (fun k l => y k l / μ l) : Fin (q + 1) → κ → K) j (I i)) =
      (Matrix.of fun j i => (Fin.cons z y : Fin (q + 1) → κ → K) j (I i)) *
        Matrix.diagonal fun i => (μ (I i))⁻¹ := by
    ext j i
    rw [Matrix.mul_diagonal]
    cases j using Fin.cases <;> simp [div_eq_mul_inv]
  rw [augmented_minor, hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rfl

theorem exists_valuation_normalized_row_operations [Fintype κ] (v : AbsoluteValue K ℝ) (z : κ → K) (y : Fin q → κ → K) (b : κ)
    (hp : augmented_minor z y ≠ 0) (hb : z b ≠ 0) :
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (augmented_minor z y I) := by
  classical
  obtain ⟨I₁, h_arg_6531, hI₁⟩ := exists_augmented_minor_ne_zero z y b hp hb
  have : Nonempty {J : Fin (q + 1) → κ // J 0 = b} := ⟨⟨I₁, h_arg_6531⟩⟩
  obtain ⟨⟨I, h_le_1237⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (q + 1) → κ // J 0 = b} => v (augmented_minor z y J)
  have hpos : 0 < v (augmented_minor z y I) := (v.pos hI₁).trans_le (hmax ⟨I₁, h_arg_6531⟩)
  have hI : augmented_minor z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (augmented_evaluation_matrix z y I)⁻¹ j.succ k.succ, fun j => (augmented_evaluation_matrix z y I)⁻¹ j.succ 0,
    fun j l => ?_, ?_⟩
  · have height_bihomogeneous_le : ∑ k, (Matrix.of fun j k : Fin q => (augmented_evaluation_matrix z y I)⁻¹ j.succ k.succ) j k * y k l +
        (augmented_evaluation_matrix z y I)⁻¹ j.succ 0 * z l =
        ((augmented_evaluation_matrix z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (q + 1) → κ → K) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [height_bihomogeneous_le, coordinate_eq_minor_ratio z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, h_le_1237]⟩
  · have dif_105 := det_inverse_minor_mul_det (augmented_evaluation_matrix z y I) (by rwa [det_augmented_evaluation_matrix])
    have h_loc_2140 : augmented_evaluation_matrix z y I 0 0 = z b := by simp [augmented_evaluation_matrix, h_le_1237]
    rw [det_augmented_evaluation_matrix, h_loc_2140] at dif_105
    rw [← dif_105, map_mul]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range fun J => v (augmented_minor z y J)).bddAbove I) (v.nonneg _)

end exists_normalized_basis_minor_bound

open exists_normalized_basis_minor_bound

theorem exists_normalized_basis_with_minor_bound : exists_normalized_basis_minor_bound := by
  intro K _ v κ _ q z y μ b hli hμ hb
  have hp : augmented_minor (fun l => z l / μ l) (fun k l => y k l / μ l) ≠ 0 := by
    obtain ⟨I, hI⟩ := exists_augmented_minor_ne_zero_1 z y hli
    refine Function.ne_iff.mpr ⟨I, ?_⟩
    rw [Pi.zero_apply, augmented_minor_div]
    exact div_ne_zero hI (Finset.prod_ne_zero_iff.mpr fun t _ => hμ (I t))
  have hzb : z b / μ b = 1 := by rw [← hb, div_self (hμ b)]
  obtain ⟨G, c, hle, dif_105⟩ := exists_valuation_normalized_row_operations v _ _ b hp (by rw [hzb]; exact one_ne_zero)
  refine ⟨G, c, fun j l => ?_, ?_⟩
  · have heq : ∑ k, G j k * y k l + c j * z l = μ l * (∑ k, G j k * (y k l / μ l) + c j * (z l / μ l)) := by
      rw [mul_add, Finset.mul_sum]
      field_simp [hμ l]
    rw [heq, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (hle j l)
  · rw [hzb, map_one] at dif_105
    simpa only [augmented_minor_div, map_div₀, map_prod] using dif_105

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
