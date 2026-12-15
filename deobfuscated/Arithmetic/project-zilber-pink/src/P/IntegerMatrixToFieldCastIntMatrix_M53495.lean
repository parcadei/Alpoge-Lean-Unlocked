import P.MaskedLocalMass_M59388

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace local_step_measure_bound

theorem map_cast_int_matrix_residue_specialization (A : MaskedCoefficientBounds) (π : A.IntegralFieldRealization) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (cast_int_matrix (𝓞 A.F) t).map π.exists_residue_specialization = cast_int_matrix _ t := by
  ext k i
  simp

theorem integer_matrix_to_field_cast_int_matrix (A : MaskedCoefficientBounds) {ι κ : Type} (t : Matrix κ ι ℤ) : integer_matrix_to_field (cast_int_matrix (𝓞 A.F) t) = cast_int_matrix A.F t := by
  ext k i
  simp

theorem map_reduction_le_reduction_map (A : MaskedCoefficientBounds) (π : A.IntegralFieldRealization) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (cast_int_matrix _ t) ≤ A.B.red π (S.map (cast_int_matrix A.F t)) := by
  simpa only [map_cast_int_matrix_residue_specialization, integer_matrix_to_field_cast_int_matrix] using A.B.prime_family_compatibility π (cast_int_matrix (𝓞 A.F) t) S

theorem subspace_bound_map_le (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.disjoint_average_norm_dist_bounds ℓ S).map t ≤ A.B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix A.F t)) := by
  simpa only [A.B.matrix_identity_at_prime, integer_matrix_to_field_cast_int_matrix] using A.B.matrix_bound ℓ (cast_int_matrix (𝓞 A.F) t) S

theorem cast_int_reindex_matrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : cast_int_matrix R (reindex_matrix ℤ f) = reindex_matrix R f :=
  map_reindex_matrix (Int.castRingHom R) f

theorem cast_reindex_transpose (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    cast_int_matrix R (reindex_matrix ℤ f).transpose = (reindex_matrix R f).transpose := by
  rw [← cast_int_reindex_matrix R]
  rfl

theorem cast_ones_matrix (R : Type) [CommRing R] (J : Type) :
    cast_int_matrix R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one

theorem coordinate_product_filtration_le (A : MaskedCoefficientBounds) (π : A.IntegralFieldRealization) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (int_102.Sub.wei_100 S) ≤ int_102.Sub.wei_100 fun j => A.B.red π (S j) := by
  rw [int_102.Sub.coordinate_inf_eq fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => int_102.Sub.map_le_iff_le_comap_1.1 ?_
  have h := map_reduction_le_reduction_map A π (reindex_matrix ℤ fun i : Unit => (i, j)) (int_102.Sub.wei_100 S)
  rw [cast_int_reindex_matrix, cast_int_reindex_matrix] at h
  refine h.trans ((A.B.red π).mono (int_102.Sub.map_le_iff_le_comap_1.2 ?_))
  rw [int_102.Sub.coordinate_inf_eq S]
  exact Finset.inf_le (Finset.mem_univ j)

theorem map_ones_matrix (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.disjoint_average_norm_dist_bounds ℓ (S j) ≤ (A.B.disjoint_average_norm_dist_bounds ℓ (int_102.Sub.wei_100 S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (reindex_matrix ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, reindex_matrix]
  have inc : (S j).map (cast_int_matrix A.F (reindex_matrix ℤ fun i : Unit => (i, j)).transpose) ≤ int_102.Sub.wei_100 S := by
    rw [cast_reindex_transpose]
    exact int_102.Sub.map_transpose_le_coordinate_product S j
  have key := int_102.Sub.map_monomial_1 (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((subspace_bound_map_le A ℓ _ (S j)).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono inc))
  rwa [int_102.Sub.ring_map_comp_compatible, one, int_102.Sub.map_one_1] at key

theorem reduction_sup_error_le (A : MaskedCoefficientBounds) (P : Nat.Primes) (s' : Finset (A.Pol_101 →+* witt_vector_ring P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) :
    ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.disjoint_average_norm_dist_bounds P (s.sup S)) (s.sup fun j => A.B.disjoint_average_norm_dist_bounds P (S j)) := by
  have h := A.B.relation_bound_map_int_matrix P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (int_102.Sub.wei_100 fun j : s => S j)
  rw [cast_ones_matrix, int_102.Sub.map_coordinatewise_eq_sup, Finset.univ_eq_attach, Finset.sup_attach s S, cast_ones_matrix] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.rel_antitone_right_1 _ ((int_102.Sub.map_monomial_1 _ (coordinate_product_filtration_le A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [int_102.Sub.map_coordinatewise_eq_sup, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.rel_antitone_right_1 _ (Finset.sup_le fun j hj => map_ones_matrix A P (fun j : s => S j) (⟨j, hj⟩ : s))

end local_step_measure_bound

open local_step_measure_bound in
theorem local_step_of_summable (fin : summable_log_prime_measure) : local_step_measure_bound := by
  intro A y z R P s' i exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have step : ∀ {K : Type} [Field K] {M : Fin_101.{0} K} {y z : M.F}, weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
      (y ⊞₂ z).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (scale_radius_one_iff.2 hy).sum_step_eq_finset_sup one_pos (scale_radius_one_iff.2 hz) i
  have hfin := (fin A y z R i exists_map_of_commuting_action finite_of_separating_valuations hy hz).1 P
  rw [masked_local_mass, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (reduction_sup_error_le A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => Fin_101.rel_ne_top_of_generic_fiberwise _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.dist_le_of_rare_residue_error ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.dist_le_of_rare_residue_error ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) :=
    Finset.sup_le fun j hj => (A.dist_le_of_rare_residue_error ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [MaskedCoefficientBounds.map_to_residue_field_step, step hy hz, step (MaskedCoefficientBounds.bounded_filtration_map_residue _ hy) (MaskedCoefficientBounds.bounded_filtration_map_residue _ hz)]
  simp only [MaskedCoefficientBounds.map_to_residue_field_step]
  refine (Con_101.rel_antitone_right_1 _ (Finset.sup_mono_fun fun j _ => (A.dist_le_of_rare_residue_error ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [Con_101.rel, inf_eq_right.2 low, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, ← Fin_101.relative_rank_eq_sub low]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
