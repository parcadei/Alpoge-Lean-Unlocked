import P.WittCoordinateLift_M11873
import P.ExistsBallEventuallyRegular_M05599
import P.IsIntegralOfPrimeLocalTests_M07877
set_option autoImplicit false

namespace HomogeneousFieldForms.CompatibleValuationFamily
open ValuedFieldExtensions_3.CompatibleValuationFamily MvPolynomial Filter ValuedFieldExtensions_6 E291425
variable {ι K : Type} [Fintype ι] [Field K] [NumberField K]
theorem affine_height_outer_product_le {ι' : Type} [Fintype ι'] (x : ι → base_field) (y : ι' → base_field) : affineHeight_1 (fun p : ι × ι' => x p.1 * y p.2) ≤ affineHeight_1 x + affineHeight_1 y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, affine_height_const]
    exact add_nonneg (affine_height_nonneg_2 _) (affine_height_nonneg_2 _)
  · exact (affine_height_tensor (not_or.1 h).1 (not_or.1 h).2).le
theorem affine_height_prod_le_sum (d : ℕ) (v : Fin d → ι → base_field) : affineHeight_1 (exists_ring_model_of_product_independence v) ≤ ∑ s, affineHeight_1 (v s) := by
  induction d with
  | zero => exact ((congrArg affineHeight_1 (funext fun J => Fin.prod_univ_zero _)).trans (affine_height_const 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show exists_ring_model_of_product_independence v = (fun p : ι × (Fin d → ι) => v 0 p.1 * exists_ring_model_of_product_independence (fun s => v s.succ) p.2) ∘ fun J => (J 0, fun s => J s.succ) from
      funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (ValuedFieldExtensions_3.EmbeddingParameters.affine_height_comp_le _ _).trans ((affine_height_outer_product_le _ _).trans (add_le_add le_rfl (ih _)))
theorem affine_height_eq_normalized_log_height (e : K →ₐ[ℚ] base_field) (x : ι → K) : affineHeight_1 (fun j => e (x j)) = Height.logHeight x / Module.finrank ℚ K := by
  obtain ⟨K', ε, h⟩ : ∃ (K' : translated_modular_norm) (ε : K ≃ₐ[ℚ] K'.F), ∀ a, e a = ε a := ⟨⟨e.fieldRange,
    (AlgEquiv.ofInjectiveField e).toLinearEquiv.finiteDimensional⟩, AlgEquiv.ofInjectiveField e, fun _ => rfl⟩
  letI := ε.toRingEquiv.toRingHom.toAlgebra
  have q : Height.logHeight (fun j => ε (x j)) = _ := log_height_algebra_map_eq_finrank_mul_2 (L := K'.F) x
  have : 0 < Module.finrank K K'.F := Nat.pos_of_ne_zero fun z => (Module.finrank_pos (R := ℚ) (M := K'.F)).ne' (by
    rw [← Module.finrank_mul_finrank ℚ K K'.F, z, mul_zero])
  rw [funext fun j => h (x j), affine_height_embedding_1 K' fun j => ε (x j), q, ← Module.finrank_mul_finrank ℚ K K'.F, Nat.cast_mul, mul_comm,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.2 this.ne')]
theorem analytic_growth_of_local_bounds {N e : ℕ} (e2 : 2 ≤ e) (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N e) (x : Fin (N + 1) → K) :
    ∃ C, ∀ n, Height.logHeight (f.arithmeticAction_1^[n] x) ≤ f.iff_exists_bounded_block_data x * e ^ n + C := by
  obtain ⟨C, h⟩ := E291425.exists_homogeneous_height_bound f.F e f.hom f.eq_zero_of_residue_pairings
  have C0 := (abs_nonneg _).trans (h 0)
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have p : ∀ n, (0 : ℝ) < e ^ n := fun n => by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun n => Height.logHeight (f.arithmeticAction_1^[n] x) := ⟨_, rfl⟩
  replace h : ∀ n, -C ≤ H (n + 1) - e * H n ∧ H (n + 1) - e * H n ≤ C := fun n => by
    simp only [hH, Function.iterate_succ_apply']; exact abs_le.1 (h _)
  have m : Monotone fun n => (H n - C) / e ^ n := monotone_nat_of_le_succ fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by linarith)).2
      (by linarith [(h n).1, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have a : Antitone fun n => (H n + C) / e ^ n := antitone_nat_of_succ_le fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).2
      (by linarith [(h n).2, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have b : BddAbove (Set.range fun n => (H n - C) / e ^ n) := ⟨_, Set.forall_mem_range.2 fun n =>
    (div_le_div_of_nonneg_right (by linarith) (p n).le).trans (a n.zero_le)⟩
  have t := (tendsto_atTop_ciSup m b).add ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le e1)).const_div_atTop C)
  simp only [← add_div, sub_add_cancel, add_zero] at t
  have := fun n => (div_le_iff₀ (p n)).1 ((le_ciSup b n).trans_eq t.limUnder_eq.symm)
  subst hH
  exact ⟨C, fun n => sub_le_iff_le_add.1 (this n)⟩
end HomogeneousFieldForms.CompatibleValuationFamily
