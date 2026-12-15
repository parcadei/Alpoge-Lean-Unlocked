import P.GradedCoefficientSystem_M40050

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

namespace FiniteSupport_2

variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F)

theorem lie_retract_add (n : ℤ) (a : Derivation ℤ F F) (f g : F) : exists_simple_lie_retract X n a (f + g) = exists_simple_lie_retract X n a f + exists_simple_lie_retract X n a g := by
  unfold exists_simple_lie_retract
  rw [map_add]
  ring

theorem local_special_dimension_add {n : ℤ} {z : F} {P : Place_1 k F}
    (log_height_add_le_of_finrank_le : ∀ i f g, P.exists_nonzero_coeff_expansion z i (f + g) = P.exists_nonzero_coeff_expansion z i f + P.exists_nonzero_coeff_expansion z i g) (i : ℤ) (f g : F) :
    eval_two_relation_of_algebraic_coefficients X n z P i (f + g) = eval_two_relation_of_algebraic_coefficients X n z P i f + eval_two_relation_of_algebraic_coefficients X n z P i g := by
  unfold eval_two_relation_of_algebraic_coefficients
  rw [add_div, log_height_add_le_of_finrank_le]

theorem expansion_sub {z : F} {P : Place_1 k F}
    (log_height_add_le_of_finrank_le : ∀ i f g, P.exists_nonzero_coeff_expansion z i (f + g) = P.exists_nonzero_coeff_expansion z i f + P.exists_nonzero_coeff_expansion z i g) (i : ℤ) (f g : F) :
    P.exists_nonzero_coeff_expansion z i (f - g) = P.exists_nonzero_coeff_expansion z i f - P.exists_nonzero_coeff_expansion z i g := by
  have h := log_height_add_le_of_finrank_le i (f - g) g
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem local_derivative_order_bound {n : ℤ} {z : F} {P : Place_1 k F} (has_independent_restrictions : ∀ i f, P.finrank_le_sum_local_contributions i f ↔ ∀ l < i, P.exists_nonzero_coeff_expansion z l f = 0)
    (height_ratio_le : ∀ (n i : ℤ) q, P.finrank_le_sum_local_contributions (i - n * X.K P) q ↔ P.finrank_le_sum_local_contributions i (q / X.D z ^ n)) {M : ℤ} {f : F}
    (hf : P.finrank_le_sum_local_contributions (-(n * X.K P) - M) f) {l : ℤ} (hl : l < -M) : eval_two_relation_of_algebraic_coefficients X n z P l f = 0 := by
  have h := (height_ratio_le n (-M) f).1 (by rwa [show -M - n * X.K P = -(n * X.K P) - M by ring])
  exact (has_independent_restrictions _ _).1 h l hl

theorem coefficient_expansion_of_constants {n : ℤ} {z : F} {P : Place_1 k F}
    (log_height_add_le_of_finrank_le : ∀ i f g, P.exists_nonzero_coeff_expansion z i (f + g) = P.exists_nonzero_coeff_expansion z i f + P.exists_nonzero_coeff_expansion z i g)
    (hshift : ∀ (i j : ℤ) f, P.exists_nonzero_coeff_expansion z i (z ^ j * f) = P.exists_nonzero_coeff_expansion z (i - j) f)
    (hconst : ∀ i c, P.exists_nonzero_coeff_expansion z i (algebraMap k F c) = if i = 0 then c else 0)
    (has_independent_restrictions : ∀ i f, P.finrank_le_sum_local_contributions i f ↔ ∀ l < i, P.exists_nonzero_coeff_expansion z l f = 0)
    (height_ratio_le : ∀ (n i : ℤ) q, P.finrank_le_sum_local_contributions (i - n * X.K P) q ↔ P.finrank_le_sum_local_contributions i (q / X.D z ^ n)) (hDz : X.D z ≠ 0)
    {e : ℕ → F} (he : ∀ i j, eval_two_relation_of_algebraic_coefficients X n z P (polynomial_family_relation_of_det_bound i) (e j) = if i = j then 1 else 0) (j : ℕ) :
    P.finrank_le_sum_local_contributions (-(n * X.K P)) (e j - z ^ polynomial_family_relation_of_det_bound j * X.D z ^ n) := by
  rw [show -(n * X.K P) = 0 - n * X.K P by ring, height_ratio_le, has_independent_restrictions]
  intro l hl
  have hl' : l = polynomial_family_relation_of_det_bound (-l - 1).toNat := by unfold polynomial_family_relation_of_det_bound; omega
  have h1 : P.exists_nonzero_coeff_expansion z (l - polynomial_family_relation_of_det_bound j) 1 = if l - polynomial_family_relation_of_det_bound j = 0 then 1 else 0 := by simpa using hconst (l - polynomial_family_relation_of_det_bound j) 1
  have h2 : P.exists_nonzero_coeff_expansion z l (e j / X.D z ^ n) = if (-l - 1).toNat = j then 1 else 0 := by
    have h := he (-l - 1).toNat j
    unfold eval_two_relation_of_algebraic_coefficients at h
    rwa [← hl'] at h
  rw [sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), expansion_sub log_height_add_le_of_finrank_le, hshift, h1, h2]
  split_ifs with ha hb hb <;> first | (exfalso; unfold polynomial_family_relation_of_det_bound at *; omega) | simp

end FiniteSupport_2

open FiniteSupport_2 in
theorem integral_matrix_finsupp_criterion : integrality_condition_4 := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift mem_adjoint_orbit_approximation_1 hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.finrank_le_sum_local_contributions 0 (a (z' P)) := by
    intro P hP h_loc_22298
    have hp := P.rec_101 hL.algebraic_extension_condition_3
    refine (((hO k F X d a hlift).2 P P.exists_bounded_homogeneous_reduction hp).2.1 (mem_adjoint_orbit_approximation_1.2 P h_loc_22298) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => mem_adjoint_orbit_approximation_1.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases h_loc_22298 : P ∈ D
    · rw [hz P h_loc_22298]
      exact P.place_order_antitone (by omega) (mem_adjoint_orbit_approximation_1.1 P h_loc_22298).2
    · exact P.place_order_antitone (by omega) (hnew P hP h_loc_22298)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.finrank_le_sum_local_contributions (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      eval_two_relation_of_algebraic_coefficients X n (z' P) P l (exists_simple_lie_retract X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, has_independent_restrictions, -, -, -, height_ratio_le, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases h_loc_22298 : P ∈ D
    · simp only [h_loc_22298, ↓reduceIte] at hl
      exact local_derivative_order_bound X has_independent_restrictions height_ratio_le ((h1 N (by rw [hz P h_loc_22298]; exact (mem_adjoint_orbit_approximation_1.1 P h_loc_22298).2) _ f hf).2 n) hl
    · simp only [h_loc_22298, ↓reduceIte, Nat.cast_zero] at hl
      exact local_derivative_order_bound X has_independent_restrictions height_ratio_le (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP h_loc_22298) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      eval_two_relation_of_algebraic_coefficients X n (z' P) P (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (e' P j)) - P.exists_nonzero_coeff_expansion (z' P) 1 (a (z' P)) * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨log_height_add_le_of_finrank_le, -, hshift, hconst, has_independent_restrictions, -, -, -, height_ratio_le, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.deriv_ne_zero_of_order_one_1 hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 P (hz' P hP)
    have hreg := coefficient_expansion_of_constants X log_height_add_le_of_finrank_le hshift hconst has_independent_restrictions height_ratio_le hDz (fun i j => ((hpe P hP) j).2 i) j
    have hsplit : e' P j = (e' P j - z' P ^ polynomial_family_relation_of_det_bound j * X.D (z' P) ^ n) + z' P ^ polynomial_family_relation_of_det_bound j * X.D (z' P) ^ n := by ring
    rw [hsplit, FiniteSupport_2.lie_retract_add, local_special_dimension_add X log_height_add_le_of_finrank_le, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (polynomial_family_relation_of_det_bound j) (polynomial_family_relation_of_det_bound j)]
    · simp
    · unfold polynomial_family_relation_of_det_bound
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : Place_1 k F), P.finrank_le_sum_local_contributions (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.algebraic_extension_condition_1 k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, par_101⟩ := hτ
  unfold local_approximation_condition_2 finite_expansion_condition
  beta_reduce at hm1 par_101 ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, par_101.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z' x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', eval_two_relation_of_algebraic_coefficients X n (z' x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_le_4657 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at h_le_4657; unfold polynomial_family_relation_of_det_bound; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold polynomial_family_relation_of_det_bound; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (e x j)) -
          x.exists_nonzero_coeff_expansion (z x) 1 (a (z x)) * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (eval_two_relation_of_algebraic_coefficients X n (z' x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (e' x j)) -
          x.exists_nonzero_coeff_expansion (z' x) 1 (a (z' x)) * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (eval_two_relation_of_algebraic_coefficients X n (z' x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (e' x j)) -
          x.exists_nonzero_coeff_expansion (z' x) 1 (a (z' x)) * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_le_4657 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using h_le_4657)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
