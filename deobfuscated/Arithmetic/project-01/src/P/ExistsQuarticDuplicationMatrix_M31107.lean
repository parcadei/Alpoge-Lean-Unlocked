import P.EvalEqZeroOfMappedThetaVanishing_M85682

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.ValuedPolynomialMaps
variable {s N d : ℕ} {A : Type} [CommRing A]
theorem det_rename_update_eq_update_row (G : Fin (s + 1) → is_polynomial_map N A) (j : Fin (s + 1)) (u : is_polynomial_map N A) : analytic_germ_comparison_1 (Function.update G j u) =
    ((Matrix.of fun j l => rename (fun i => (l, i)) (G j) : Matrix _ _ (matrix_coordinate_polynomial s N A)).updateRow j fun l => rename (fun i => (l, i)) u).det := by
  refine congrArg Matrix.det (Matrix.ext fun j' l => ?_)
  by_cases e : j' = j
  · subst e
    simp
  · simp [Matrix.updateRow_ne e, Function.update_of_ne e]
theorem update_add_span_eq_add_multiple (G : Fin (s + 1) → is_polynomial_map N A) (j : Fin (s + 1)) (u : is_polynomial_map N A) {v : is_polynomial_map N A} (h : v ∈ Submodule.span A (Set.range G)) :
    ∃ c : A, analytic_germ_comparison_1 (Function.update G j (u + v)) = analytic_germ_comparison_1 (Function.update G j u) + C c * analytic_germ_comparison_1 G := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 h
  refine ⟨c j, ?_⟩
  rw [det_rename_update_eq_update_row, det_rename_update_eq_update_row, analytic_germ_comparison_1, ← smul_eq_mul, ← Matrix.det_updateRow_sum _ j fun i => (C (c i) : matrix_coordinate_polynomial s N A), ← Matrix.det_updateRow_add]
  refine congrArg (fun r => (Matrix.updateRow _ j r).det) (funext fun l => ?_)
  simp [smul_eq_C_mul]
theorem matrix_action_preserves_homogeneity (Y : Matrix (Fin N) (Fin N) A) {f : is_polynomial_map N A} (h : f.IsHomogeneous d) (p : 0 < d) : (arithmeticAction_1 Y f).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
    have := ((isHomogeneous_X A j).mul (h.pderiv (i := i))).C_mul (Y i j)
    rwa [Nat.add_sub_cancel' p] at this
theorem witt_action_add (Y : Matrix (Fin N) (Fin N) A) (f g : is_polynomial_map N A) : arithmeticAction_1 Y (f + g) = arithmeticAction_1 Y f + arithmeticAction_1 Y g := by
  simp only [arithmeticAction_1, map_add, mul_add, Finset.sum_add_distrib]
theorem matrix_action_smul (Y : Matrix (Fin N) (Fin N) A) (a : A) (f : is_polynomial_map N A) : arithmeticAction_1 Y (a • f) = a • arithmeticAction_1 Y f := by
  simp only [arithmeticAction_1, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]
theorem matrix_transform_add_smul (Y Z : Matrix (Fin N) (Fin N) A) (a : A) (F : matrix_coordinate_polynomial s N A) : transform_matrix_polynomial (Y + a • Z) F = transform_matrix_polynomial Y F + C a * transform_matrix_polynomial Z F := by
  simp only [transform_matrix_polynomial, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem exists_quartic_duplication_matrix (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (st : analytic_polynomial_condition_14) (ms : adjoint_quadratic_local_valuation_hypothesis) (tb : arithmetic_valuation_hypothesis) (pb : matrix_polynomial_derivation_sum_rule) (matrix_family_bilinear_form : chart_polynomial_condition_1) : Tangent_1 := by
  intro s N n d a b k E _ _ _ _ F D exists_iterate_stable_prime_subset ⟨e, g, h1, h2, h3⟩
  obtain ⟨G, upper_half_plane_twist, hG⟩ := matrix_family_bilinear_form s N n d a b E F exists_iterate_stable_prime_subset
  have bounded_polynomial_projection : ∀ (f : is_polynomial_map N E) α, (derive_coefficients D f).coeff α = D (f.coeff α) := fun f => ((exists_subst_hom_preserving_constant N E f).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨⟨ε, -, hε⟩, tb⟩ := tb s N d
  have hT := (tb E F exists_iterate_stable_prime_subset.multiadditive_extension).1
  have h_loc_1471 : ∀ β, exists_ratio_generators d (derive_matrix_polynomial D F) β = derive_coefficients D (exists_ratio_generators d F β) := fun β => MvPolynomial.ext _ _ fun α => by
    rw [hε, bounded_polynomial_projection, hε, ((ms s N E F).2.2.2.2.2.2.2.2.2 k D).1]
  have : ∀ i, ∃ c : Fin N → E, ∀ l, g i l - X l ^ e * ∑ j, C (c j) * X j ∈ eval_eq_zero_of_mapped_theta_vanishing d F := fun i => by
    obtain ⟨f, p, q⟩ := exists_iterate_stable_prime_subset.nice.2.2.1 e (g i) (h1 i) (h2 i)
    have p : f ∈ homogeneousSubmodule (Fin N) E 1 := p
    rw [homogeneousSubmodule_one_eq_span_X] at p
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 p
    exact ⟨c, by simpa only [smul_eq_C_mul, eval_eq_zero_of_mapped_theta_vanishing] using q⟩
  choose Y hY using this
  have m1 : ∀ β, derive_coefficients D (exists_ratio_generators d F β) - arithmeticAction_1 (.of Y) (exists_ratio_generators d F β) ∈ Submodule.span E (Set.range G) := fun β => by
    refine (hG _).2 ⟨?_, (((exists_subst_hom_preserving_constant N E _).2.2.2.2.2.2.2.2.2 k D).2.1 d (hT β)).sub (matrix_action_preserves_homogeneity _ (hT β) exists_iterate_stable_prime_subset.pos)⟩
    rw [eval_eq_zero_of_mapped_theta_vanishing, ← (st N E _).2.1]
    refine fun l => ⟨e, ?_⟩
    have p : ∑ i, pderiv i (exists_ratio_generators d F β) * g i l - X l ^ e * exists_ratio_generators d (derive_matrix_polynomial D F) β ∈ eval_eq_zero_of_mapped_theta_vanishing d F := h3 β l
    show _ ∈ eval_eq_zero_of_mapped_theta_vanishing d F
    convert (eval_eq_zero_of_mapped_theta_vanishing d F).sub_mem ((eval_eq_zero_of_mapped_theta_vanishing d F).sum_mem fun i (_ : i ∈ Finset.univ) => (eval_eq_zero_of_mapped_theta_vanishing d F).mul_mem_left (pderiv i (exists_ratio_generators d F β)) (hY i l)) p using 1
    rw [h_loc_1471]
    simp only [mul_sub, Finset.sum_sub_distrib, arithmeticAction_1, Finset.mul_sum, Matrix.of_apply, sub_sub_sub_cancel_left]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hh : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  obtain ⟨-, -, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, -, -, -, eip_100, h_loc_6805⟩ := pb s N d E G hh
  rw [← upper_half_plane_twist] at projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul eip_100 h_loc_6805
  have dot_product_singleton_words : ∀ f ∈ Submodule.span E (Set.range (exists_ratio_generators d F)), f ∈ Submodule.span E (Set.range G) ∧ derive_coefficients D f - arithmeticAction_1 (.of Y) f ∈ Submodule.span E (Set.range G) := fun f m => by
    induction m using Submodule.span_induction with
    | mem x h => obtain ⟨β, rfl⟩ := h; exact ⟨projection_eq_of_bracket_eq_zero β, m1 β⟩
    | zero => exact ⟨zero_mem _, by simp [derive_coefficients, arithmeticAction_1]⟩
    | add x y _ _ p q =>
      refine ⟨add_mem p.1 q.1, ?_⟩
      have : derive_coefficients D (x + y) = derive_coefficients D x + derive_coefficients D y := MvPolynomial.ext _ _ fun α => by simp [bounded_polynomial_projection]
      rw [this, witt_action_add, add_sub_add_comm]
      exact add_mem p.2 q.2
    | smul c x _ p =>
      refine ⟨Submodule.smul_mem _ c p.1, ?_⟩
      have : derive_coefficients D (c • x) = c • derive_coefficients D x + D c • x := MvPolynomial.ext _ _ fun α => by simp [bounded_polynomial_projection, mul_comm]
      rw [this, matrix_action_smul, add_sub_right_comm, ← smul_sub]
      exact add_mem (Submodule.smul_mem _ c p.2) (Submodule.smul_mem _ _ p.1)
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 exists_iterate_stable_prime_subset.ne
  choose c hc using fun j => update_add_span_eq_add_multiple G j (arithmeticAction_1 (.of Y) (G j)) (dot_product_singleton_words _ ((Submodule.smul_mem_iff _ hα).1 (transpose_mul_form_eq_form_mul α j))).2
  refine ⟨.of Y + ((∑ j, c j) / (((s + 1) * d : ℕ) : E)) • 1, ?_⟩
  rw [matrix_transform_add_smul, ((ms s N E F).2.2.2.1 d exists_iterate_stable_prime_subset.multiadditive_extension).2.2.1, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos exists_iterate_stable_prime_subset.pos).ne'), eip_100, h_loc_6805, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [upper_half_plane_twist, ← hc, add_sub_cancel]
end ProjectiveVarieties_1.ValuedPolynomialMaps
