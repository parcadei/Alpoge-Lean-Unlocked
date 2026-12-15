import P.TopDifferentialForm_M12723

noncomputable section

namespace w_arith.witt_homogeneous_certificate.discriminant_error_bound

open NumberField Height MvPolynomial

private def complementary_indices : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![2, 0], ![0, 1]]

private lemma det_minor_eq_cross_product {F : Type} [Field F] (z y : Fin 3 → F) (a : Fin 3) :
    (Matrix.of fun s t =>
      (Fin.cons z (fun _ : Fin 1 => y) : Fin 2 → Fin 3 → F) s (complementary_indices a t)).det = crossProduct z y a := by
  rw [Matrix.det_fin_two]
  fin_cases a <;> simp [complementary_indices, cross_apply]

private lemma prod_reindex_complement {M : Type} [CommMonoid M] (h : Fin 3 → M) (a : Fin 3) :
    ∏ t, h (complementary_indices a t) = ∏ l ∈ Finset.univ.erase a, h l := by
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)]
    simp [complementary_indices, Fin.prod_univ_two]
  · rw [show Finset.univ.erase (1 : Fin 3) = {2, 0} by decide, Finset.prod_pair (by decide)]
    simp [complementary_indices, Fin.prod_univ_two]
  · rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]
    simp [complementary_indices, Fin.prod_univ_two]

private lemma prod_ratio_eq_pow_div_prod {F : Type} [Field F] (Λ : Finset (Fin 3)) (z : Fin 3 → F) (w : F) (a : Fin 3) :
    ∏ t, (if complementary_indices a t ∈ Λ then w / z (complementary_indices a t) else 1) =
      w ^ (Λ.erase a).card / ∏ l ∈ Λ.erase a, z l := by
  rw [prod_reindex_complement (fun l => if l ∈ Λ then w / z l else 1), Finset.prod_ite_mem, Finset.erase_inter,
    Finset.univ_inter, Finset.prod_div_distrib, Finset.prod_const]

private lemma exists_filtered_matrix_family {F : Type} [Field F] (Λ : Finset (Fin 3)) (z : Fin 3 → F) (a : Fin 3) :
    ∏ l ∈ Λ, z l = (if a ∈ Λ then z a else 1) * ∏ l ∈ Λ.erase a, z l := by
  split_ifs with ha
  · exact (Finset.mul_prod_erase Λ z ha).symm
  · rw [Finset.erase_eq_of_notMem ha, one_mul]

private lemma jacobian_minor_of_cross_product {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
    (z y : Fin 3 → F) (c : F) (hz : ∀ l ∈ Λ, z l ≠ 0)
    (hzy : crossProduct z y = c • fun i => eval z (pderiv i G)) (p : Fin 3 × Fin 3) :
    jacobian_minor (Λ : Set (Fin 3)) z (Fin.cons z fun _ : Fin 1 => y) (complementary_indices p.1) (fun _ => p.2) =
      c / (∏ l ∈ Λ, z l) * eval z (top_differential_form Λ G p) := by
  obtain ⟨a, j⟩ := p
  have h_loc_4251 : crossProduct z y a = c * eval z (pderiv a G) := by simpa using congrFun hzy a
  have h_mem_588 : ∏ l ∈ Λ.erase a, z l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl => hz l (Finset.mem_of_mem_erase hl)
  unfold jacobian_minor
  simp only [Finset.mem_coe]
  rw [det_minor_eq_cross_product, h_loc_4251, prod_ratio_eq_pow_div_prod, exists_filtered_matrix_family Λ z a]
  simp only [top_differential_form, eval_mul, eval_pow, eval_X, apply_ite (eval z), map_one]
  split_ifs with ha
  · have hza : z a ≠ 0 := hz a ha
    field_simp
  · field_simp

theorem multivariate_number_field_condition : number_field_polynomial_condition_35 := by
  intro F _ _ Λ G z y c hc hz hzy
  have hs : c / ∏ l ∈ Λ, z l ≠ 0 := div_ne_zero hc (Finset.prod_ne_zero_iff.mpr hz)
  have h_loc_7336 : (fun p => eval z (top_differential_form Λ G p)) = (c / ∏ l ∈ Λ, z l)⁻¹ •
      ((fun q : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) =>
        jacobian_minor (Λ : Set (Fin 3)) z (Fin.cons z fun _ : Fin 1 => y) q.1 q.2) ∘
        fun p : Fin 3 × Fin 3 => (complementary_indices p.1, fun _ => p.2)) := by
    funext p
    rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, jacobian_minor_of_cross_product Λ G z y c hz hzy p,
      ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [h_loc_7336, logHeight_smul_eq_logHeight _ (inv_ne_zero hs)]
  exact logHeight_comp_le _ _

end w_arith.witt_homogeneous_certificate.discriminant_error_bound
