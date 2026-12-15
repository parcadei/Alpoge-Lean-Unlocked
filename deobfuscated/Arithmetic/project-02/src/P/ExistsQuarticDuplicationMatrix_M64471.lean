module
public import P.PresentationGrowthBound_M92014
public import P.ExistsPrimeLeOfDerivativeDetNotMem_M00009
public import P.LocalPresentationMonic_M16532

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : WeightedRingFiltration R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} {i b : ℕ} {σ : ValuativeRankOneBounds}

private theorem ring_relation_of_coefficient (c : σ.Γ) : ring_relation_condition (ι := σ.ChartCoefficientIndex) fun _ _ x => ValuativeRankOneBounds.exists_local_hypersurface_presentation x c :=
  fun _ _ _ _ f x => ValuativeRankOneBounds.hypersurface_map_eq f x c

private theorem filtered_section_relation (c : σ.Γ) (t : σ.FilteredRationalSection) : ring_relation_condition (ι := σ.ChartCoefficientIndex) fun _ _ x => ValuativeRankOneBounds.auxiliary_variable_polynomial_transform x c t :=
  fun _ _ _ _ f x => ValuativeRankOneBounds.map_auxiliary_transform f x c t

private theorem ring_relation_of_generator (c : σ.Γ) :
    ring_relation_condition (ι := σ.ChartCoefficientIndex) fun _ _ x => σ.bivariate_polynomial_1 (ValuativeRankOneBounds.exists_local_hypersurface_presentation x) (ValuativeRankOneBounds.section_polynomial x) c :=
  ValuativeRankOneBounds.bivariate_polynomial_relation ring_relation_of_coefficient (fun t => filtered_section_relation σ.subfield_degree_condition_holds_1 t) c

private theorem affine_chart_sections_map {S : Type} [CommRing S] (f : R →+* S) (E : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y])
    (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) :
    σ.AffineChartSections (fun c => (E c).map (mapRingHom f)) (fun t => (N t).map (mapRingHom f)) c k
        (u.map (mapRingHom f)) (u'.map (mapRingHom f)) ↔
      (E σ.subfield_degree_condition_holds_1).map (mapRingHom f) ∣ (u * (N (σ.s c 0) ^ (σ.eight_times_genus_sub_one + 2) * σ.bivariate_polynomial_1 E N c ^ σ.eight_times_genus_sub_one) ^ k -
        σ.polynomial_coordinate_value N c (k * σ.eight_times_genus_sub_one ^ 2) u' *
          (σ.bivariate_relation_1 E N c * derivative (E σ.subfield_degree_condition_holds_1) ^ (σ.eight_times_genus_sub_one - 1)) ^ k).map (mapRingHom f) := by
  simp only [ValuativeRankOneBounds.AffineChartSections]
  rw [ValuativeRankOneBounds.bivariate_polynomial_map, ValuativeRankOneBounds.polynomial_family_map, ValuativeRankOneBounds.polynomial_coordinate_value_map, derivative_map]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

variable (hG : Num_100 G)
include hG

private theorem projective_coordinate_size_bound (h : indexed_coordinate_family_condition ν (G^[i + 10] b) π ρ) {x : σ.ChartCoefficientIndex → R} {P E : polynomial_family_type_1 σ.ChartCoefficientIndex}
    (hP : ring_relation_condition P) (hE : ring_relation_condition E) (hm : (P R x).Monic) (hPs : ν.energy_gap_le_perturbed_norm_sq.size (P R x) ≤ G^[i] b)
    (h_mem_2178 : ν.energy_gap_le_perturbed_norm_sq.size (E R x) ≤ G^[i] b) (hd : P B (fun l => ρ (x l)) ∣ E B fun l => ρ (x l)) :
    P A (fun l => π (x l)) ∣ E A fun l => π (x l) := by
  rw [hP R B ρ x, hE R B ρ x] at hd
  rw [hP R A π x, hE R A π x]
  exact h.map_dvd_of_size_bound hG hm hPs h_mem_2178 hd

private theorem iterated_window_size_bound (h : indexed_coordinate_family_condition ν (G^[i + 6] b) π ρ) {x : σ.ChartCoefficientIndex → R} {α : Type} [DecidableEq α]
    {d : ℕ} {l : α → degree_polynomial_data d → σ.ChartCoefficientIndex} {v : α → polynomial_family_type_1 σ.ChartCoefficientIndex} (wed_100 : ∀ a, ring_relation_condition (v a))
    (hd : d ≤ G^[i] b) (hx : ∀ w, ν.size (x w) ≤ G^[i] b) (hvs : ∀ a, ν.energy_gap_le_perturbed_norm_sq.size (v a R x) ≤ G^[i] b)
    (H : coefficient_family_condition (fun a q => ρ (x (l a q))) fun a => v a B fun w => ρ (x w)) :
    coefficient_family_condition (fun a q => π (x (l a q))) fun a => v a A fun w => π (x w) := by
  have h_loc_24581 : (fun a => v a B fun w => ρ (x w)) = fun a => (v a R x).map (mapRingHom ρ) :=
    funext fun a => wed_100 a R B ρ x
  have h_loc_1502 : (fun a => v a A fun w => π (x w)) = fun a => (v a R x).map (mapRingHom π) :=
    funext fun a => wed_100 a R A π x
  rw [h_loc_24581] at H
  rw [h_loc_1502]
  exact h.linear_combination_size_bound hG hd (fun a q => hx (l a q)) hvs H

theorem indexed_coordinate_family_condition.uniform_bound_of_monic_family (h : indexed_coordinate_family_condition ν (G^[i + 40] b) π ρ) (hσ : σ.UniformBasisBound (G^[i] b)) {E : σ.Γ → R[X][Y]}
    {N : σ.FilteredRationalSection → R[X][Y]} (hm : (E σ.subfield_degree_condition_holds_1).Monic) (hE : ∀ c, ν.energy_gap_le_perturbed_norm_sq.size (E c) ≤ G^[i] b)
    (hN : ∀ t, ν.energy_gap_le_perturbed_norm_sq.size (N t) ≤ G^[i] b) {c : σ.Γ} {k : ℕ} (hk : k ≤ G^[i] b) {u u' : R[X][Y]}
    (hu : ν.energy_gap_le_perturbed_norm_sq.size u ≤ G^[i] b) (hu' : ν.energy_gap_le_perturbed_norm_sq.size u' ≤ G^[i] b)
    (H : σ.AffineChartSections (fun c => (E c).map (mapRingHom ρ)) (fun t => (N t).map (mapRingHom ρ)) c k
      (u.map (mapRingHom ρ)) (u'.map (mapRingHom ρ))) :
    σ.AffineChartSections (fun c => (E c).map (mapRingHom π)) (fun t => (N t).map (mapRingHom π)) c k
      (u.map (mapRingHom π)) (u'.map (mapRingHom π)) := by
  have hp : σ.eight_times_genus_sub_one ≤ G^[i + 3] b := hσ.genus_expression_le_iterate_add_three hG
  have mem_adjoint_orbit_approximation_1 : ν.energy_gap_le_perturbed_norm_sq.size (σ.bivariate_polynomial_1 E N c) ≤ G^[i + 14] b := hσ.bivariate_size_le_iterate hG hE hN c
  have hwr : ν.energy_gap_le_perturbed_norm_sq.size (σ.bivariate_relation_1 E N c) ≤ G^[i + 20] b := ValuativeRankOneBounds.section_polynomial_size_le hG hE hN c
  have hA : ν.energy_gap_le_perturbed_norm_sq.size (N (σ.s c 0) ^ (σ.eight_times_genus_sub_one + 2) * σ.bivariate_polynomial_1 E N c ^ σ.eight_times_genus_sub_one) ≤ G^[i + 16] b :=
    ν.energy_gap_le_perturbed_norm_sq.mat_101 hG
      (hG.up (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hG.up (hN _) (by omega)) (hG.step_succ_le_step (hG.step_succ_le_step hp))) (by omega))
      (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG mem_adjoint_orbit_approximation_1 (hG.up hp (by omega)))
  have hB : ν.energy_gap_le_perturbed_norm_sq.size (u * (N (σ.s c 0) ^ (σ.eight_times_genus_sub_one + 2) * σ.bivariate_polynomial_1 E N c ^ σ.eight_times_genus_sub_one) ^ k) ≤
      G^[i + 18] b :=
    ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up hu (by omega)) (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG hA (hG.up hk (by omega)))
  have hd : k * σ.eight_times_genus_sub_one ^ 2 ≤ G^[i + 5] b :=
    hG.mat_101 (hG.up hk (by omega)) (hG.pow_le_span_bounded_monomials hp (hG.exists_uniform_auxiliary_threshold (by norm_num)))
  have hC : ν.energy_gap_le_perturbed_norm_sq.size (σ.polynomial_coordinate_value N c (k * σ.eight_times_genus_sub_one ^ 2) u') ≤ G^[i + 13] b :=
    ValuativeRankOneBounds.coordinate_size_le_iterate hG (i := i + 5) (fun t => hG.up (hN t) (by omega)) c hd (hG.up hu' (by omega))
  have hD : ν.energy_gap_le_perturbed_norm_sq.size (σ.bivariate_relation_1 E N c * derivative (E σ.subfield_degree_condition_holds_1) ^ (σ.eight_times_genus_sub_one - 1)) ≤ G^[i + 21] b :=
    ν.energy_gap_le_perturbed_norm_sq.mat_101 hG hwr (hG.up (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG (hE _))
      (hG.up (hG.functional_sub_le_of_replacement hp) (by omega))) (by omega))
  have hF : ν.energy_gap_le_perturbed_norm_sq.size (u * (N (σ.s c 0) ^ (σ.eight_times_genus_sub_one + 2) * σ.bivariate_polynomial_1 E N c ^ σ.eight_times_genus_sub_one) ^ k -
      σ.polynomial_coordinate_value N c (k * σ.eight_times_genus_sub_one ^ 2) u' *
        (σ.bivariate_relation_1 E N c * derivative (E σ.subfield_degree_condition_holds_1) ^ (σ.eight_times_genus_sub_one - 1)) ^ k) ≤ G^[i + 30] b :=
    hG.up (ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (hG.up hB (by omega))
      (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up hC (by omega)) (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG hD (hG.up hk (by omega))))) (by omega)
  exact (affine_chart_sections_map π E N c k u u').2
    (h.map_dvd_of_size_bound hG (i := i + 30) hm (hG.up (hE _) (by omega)) hF ((affine_chart_sections_map ρ E N c k u u').1 H))

section Core

variable (h : indexed_coordinate_family_condition ν (G^[i + 60] b) π ρ) (hσ : σ.UniformBasisBound (G^[i] b)) {x : σ.ChartCoefficientIndex → R}
  (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : ValuativeRankOneBounds.Core fun l => ρ (x l))
include h hσ hx H

private theorem irreducible_remainder_relation (c : σ.Γ) :
    coefficient_family_condition (fun a q => π (x (.irred c a q))) fun a => scalar_extension_ternary (ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l)) c)
      (derivative (ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l)) c)) (indexed_bivariate_polynomial A σ.eight_times_genus_sub_one a) %ₘ
        ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l)) c := by
  have hE : ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c) ≤ G^[i + 10] b := hσ.presentation_growth_bound hG hx c
  have hp : σ.eight_times_genus_sub_one ≤ G^[i + 3] b := hσ.genus_expression_le_iterate_add_three hG
  refine iterated_window_size_bound hG (i := i + 42) (h.exists_prime_le_of_derivative_det_not_mem hG (by omega)) (l := fun a q => .irred c a q)
    (fun a => ((ring_relation_of_coefficient c).scalar_extension_ternary (ring_relation_of_coefficient c).derivative_coeff_bound (ring_relation_condition.indexed_bivariate_polynomial _ a)).submodule_limit_model_mod_by_monic
      (ring_relation_of_coefficient c) fun _ _ y => ValuativeRankOneBounds.local_presentation_monic y c)
    (hG.up (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) hp) (by omega)) (fun w => hG.up (hx w) (by omega))
    (fun a => ?_) (H.irred c)
  exact ν.map_pow_and_aeval_of_map_mul_right.size_mod_by_monic_le hG (i := i + 34)
    (ν.size_scalar_extension_ternary_le hG (hG.up hE (by omega)) (ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG hE)
      (ν.indexed_bivariate_size_le hG (hG.up hp (by omega)) a))
    (hG.up hE (by omega))

private theorem presentation_power_bound (c : σ.Γ) :
    ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l)) c ∣
      ValuativeRankOneBounds.auxiliary_variable_polynomial_transform (fun l => π (x l)) c (σ.s c 0) * ValuativeRankOneBounds.chart_bivariate_polynomial (fun l => π (x l)) c -
      derivative (ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l)) c) ^ (4 * σ.eight_times_genus_sub_one + 1) := by
  have hE : ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c) ≤ G^[i + 10] b := hσ.presentation_growth_bound hG hx c
  have hp : σ.eight_times_genus_sub_one ≤ G^[i + 3] b := hσ.genus_expression_le_iterate_add_three hG
  refine projective_coordinate_size_bound hG (i := i + 16) (h.exists_prime_le_of_derivative_det_not_mem hG (by omega)) (ring_relation_of_coefficient c)
    (((filtered_section_relation c (σ.s c 0)).mul (ring_relation_condition.coordinate_reindex_condition fun q => .unit c q)).fg_adjoin_and_is_transcendence_basis
      ((ring_relation_of_coefficient c).derivative_coeff_bound.pow (4 * σ.eight_times_genus_sub_one + 1))) (ValuativeRankOneBounds.local_presentation_monic x c) (hG.up hE (by omega)) ?_
    (H.unit c)
  exact ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG
    (hG.up (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hσ.auxiliary_transform_iterate_bound hG hx c _) (hσ.local_polynomial_size_le hG hx c)) (by omega))
    (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hG.up (ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG hE) (by omega))
      (hG.up (hG.step_succ_le_step (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) hp)) (by omega)))

private theorem section_remainder_relation (c : σ.Γ) :
    coefficient_family_condition (fun (_ : Unit) q => π (x (.nonzero c q))) fun _ =>
      (ValuativeRankOneBounds.section_polynomial (fun l => π (x l)) (σ.s c 0) *
          σ.bivariate_polynomial_1 (ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l))) (ValuativeRankOneBounds.section_polynomial (fun l => π (x l))) c) %ₘ
        ValuativeRankOneBounds.padic_auxiliary_polynomial_1 (fun l => π (x l)) := by
  have hE : ∀ c, ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c) ≤ G^[i + 10] b := hσ.presentation_growth_bound hG hx
  have hN : ∀ t, ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.section_polynomial x t) ≤ G^[i + 10] b := hσ.auxiliary_transform_iterate_bound hG hx σ.subfield_degree_condition_holds_1
  have hp : σ.eight_times_genus_sub_one ≤ G^[i + 3] b := hσ.genus_expression_le_iterate_add_three hG
  have mem_adjoint_orbit_approximation_1 : ν.energy_gap_le_perturbed_norm_sq.size (σ.bivariate_polynomial_1 (ValuativeRankOneBounds.exists_local_hypersurface_presentation x) (ValuativeRankOneBounds.section_polynomial x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.iterate_le_size_add_mul (by omega) le_rfl)).bivariate_size_le_iterate hG hE hN c
  refine iterated_window_size_bound hG (i := i + 33) (h.exists_prime_le_of_derivative_det_not_mem hG (by omega)) (α := Unit) (l := fun _ q => .nonzero c q)
    (fun _ => ((filtered_section_relation σ.subfield_degree_condition_holds_1 (σ.s c 0)).mul (ring_relation_of_generator c)).submodule_limit_model_mod_by_monic
      (ring_relation_of_coefficient σ.subfield_degree_condition_holds_1) fun _ _ y => ValuativeRankOneBounds.local_presentation_monic y σ.subfield_degree_condition_holds_1)
    (hG.up (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 2) (by norm_num)) (hG.pow_le_span_bounded_monomials hp (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num))))
      (by omega))
    (fun w => hG.up (hx w) (by omega)) (fun _ => ?_) (H.nonzero c)
  exact ν.map_pow_and_aeval_of_map_mul_right.size_mod_by_monic_le hG (i := i + 25)
    (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (hN _) (by omega)) mem_adjoint_orbit_approximation_1) (hG.up (hE _) (by omega))

private theorem auxiliary_dvd_section_1 :
    ValuativeRankOneBounds.padic_auxiliary_polynomial_1 (fun l => π (x l)) ∣
        ValuativeRankOneBounds.section_polynomial (fun l => π (x l)) (σ.s σ.subfield_degree_condition_holds_1 1) -
          C X * ValuativeRankOneBounds.section_polynomial (fun l => π (x l)) (σ.s σ.subfield_degree_condition_holds_1 0) ∧
      ValuativeRankOneBounds.padic_auxiliary_polynomial_1 (fun l => π (x l)) ∣
        ValuativeRankOneBounds.section_polynomial (fun l => π (x l)) (σ.s σ.subfield_degree_condition_holds_1 2) -
          Y * ValuativeRankOneBounds.section_polynomial (fun l => π (x l)) (σ.s σ.subfield_degree_condition_holds_1 0) := by
  have hE : ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.padic_auxiliary_polynomial_1 x) ≤ G^[i + 10] b := hσ.presentation_growth_bound hG hx _
  have hN : ∀ t, ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.section_polynomial x t) ≤ G^[i + 10] b := hσ.auxiliary_transform_iterate_bound hG hx σ.subfield_degree_condition_holds_1
  constructor
  · refine projective_coordinate_size_bound hG (i := i + 12) (h.exists_prime_le_of_derivative_det_not_mem hG (by omega)) (ring_relation_of_coefficient σ.subfield_degree_condition_holds_1)
      ((filtered_section_relation _ (σ.s σ.subfield_degree_condition_holds_1 1)).fg_adjoin_and_is_transcendence_basis (ring_relation_condition.ring_relation_add.mul (filtered_section_relation _ (σ.s σ.subfield_degree_condition_holds_1 0))))
      (ValuativeRankOneBounds.local_presentation_monic x _) (hG.up hE (by omega)) ?_ H.dvd_specialization_sub_const_mul
    exact ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (hG.up (hN _) (by omega))
      (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.cubic_coordinate_le hG (i := i + 9))) (hN _))
  · refine projective_coordinate_size_bound hG (i := i + 12) (h.exists_prime_le_of_derivative_det_not_mem hG (by omega)) (ring_relation_of_coefficient σ.subfield_degree_condition_holds_1)
      ((filtered_section_relation _ (σ.s σ.subfield_degree_condition_holds_1 2)).fg_adjoin_and_is_transcendence_basis (ring_relation_condition.ring_relation_mul.mul (filtered_section_relation _ (σ.s σ.subfield_degree_condition_holds_1 0))))
      (ValuativeRankOneBounds.local_presentation_monic x _) (hG.up hE (by omega)) ?_ H.invariant_siegel_family_mod
    exact ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (hG.up (hN _) (by omega))
      (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (ν.map_pow_and_aeval_of_map_mul_right.cubic_coordinate_le hG (i := i + 9)) (hN _))

private theorem presentation_polynomial_bound (c : σ.Γ) :
    ValuativeRankOneBounds.padic_auxiliary_polynomial_1 (fun l => π (x l)) ∣
      σ.polynomial_coordinate_value (ValuativeRankOneBounds.section_polynomial (fun l => π (x l))) c σ.eight_times_genus_sub_one (ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l)) c) := by
  have hE : ∀ c, ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c) ≤ G^[i + 10] b := hσ.presentation_growth_bound hG hx
  refine projective_coordinate_size_bound hG (i := i + 18) (h.exists_prime_le_of_derivative_det_not_mem hG (by omega)) (ring_relation_of_coefficient σ.subfield_degree_condition_holds_1)
    (ValuativeRankOneBounds.polynomial_coordinate_relation (fun t => filtered_section_relation σ.subfield_degree_condition_holds_1 t) (ring_relation_of_coefficient c) c σ.eight_times_genus_sub_one)
    (ValuativeRankOneBounds.local_presentation_monic x _) (hG.up (hE _) (by omega)) ?_ (H.eqn c)
  exact ValuativeRankOneBounds.coordinate_size_le_iterate hG (hσ.auxiliary_transform_iterate_bound hG hx σ.subfield_degree_condition_holds_1) c (hG.up (hσ.genus_expression_le_iterate_add_three hG) (by omega)) (hE c)

private theorem auxiliary_transform_relation (c : σ.Γ) (t : σ.FilteredRationalSection) :
    σ.AffineChartSections (ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l))) (ValuativeRankOneBounds.section_polynomial (fun l => π (x l))) c (σ.wt t)
      (ValuativeRankOneBounds.section_polynomial (fun l => π (x l)) t) (ValuativeRankOneBounds.auxiliary_variable_polynomial_transform (fun l => π (x l)) c t) := by
  have h_loc_24581 : ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => ρ (x l)) = fun c => (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c).map (mapRingHom ρ) :=
    funext fun c => ValuativeRankOneBounds.hypersurface_map_eq ρ x c
  have h_loc_9012 : ValuativeRankOneBounds.section_polynomial (fun l => ρ (x l)) = fun t => (ValuativeRankOneBounds.section_polynomial x t).map (mapRingHom ρ) :=
    funext fun t => ValuativeRankOneBounds.map_auxiliary_transform ρ x _ t
  have h_loc_1502 : ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l)) = fun c => (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c).map (mapRingHom π) :=
    funext fun c => ValuativeRankOneBounds.hypersurface_map_eq π x c
  have h_loc_3691 : ValuativeRankOneBounds.section_polynomial (fun l => π (x l)) = fun t => (ValuativeRankOneBounds.section_polynomial x t).map (mapRingHom π) :=
    funext fun t => ValuativeRankOneBounds.map_auxiliary_transform π x _ t
  have H' := H.transition c t
  rw [h_loc_24581, h_loc_9012, ValuativeRankOneBounds.map_auxiliary_transform] at H'
  rw [h_loc_1502, h_loc_3691, ValuativeRankOneBounds.map_auxiliary_transform]
  exact (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 50) (by omega)).uniform_bound_of_monic_family hG (i := i + 10) (hσ.mono (hG.iterate_le_size_add_mul (by omega) le_rfl))
    (ValuativeRankOneBounds.local_presentation_monic x _) (hσ.presentation_growth_bound hG hx) (hσ.auxiliary_transform_iterate_bound hG hx _) (hG.up (hσ.weight t) (by omega))
    (hσ.auxiliary_transform_iterate_bound hG hx _ t) (hσ.auxiliary_transform_iterate_bound hG hx c t) H'

private theorem auxiliary_dvd_section (k : Fin 2) (j : Fin 3) :
    ValuativeRankOneBounds.padic_auxiliary_polynomial_1 (fun l => π (x l)) ∣
      ValuativeRankOneBounds.section_polynomial (fun l => π (x l)) (σ.s (σ.base k) j) ^ (4 * σ.eight_times_genus_sub_one + 1) -
      ∑ k', σ.polynomial_coordinate_value (ValuativeRankOneBounds.section_polynomial (fun l => π (x l))) (σ.base k') (3 * σ.eight_times_genus_sub_one + 1)
          (ValuativeRankOneBounds.indexed_bivariate_entry (fun l => π (x l)) k j k') *
        (ValuativeRankOneBounds.section_polynomial (fun l => π (x l)) (σ.s (σ.base k') 0) *
          σ.bivariate_polynomial_1 (ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l))) (ValuativeRankOneBounds.section_polynomial (fun l => π (x l))) (σ.base k')) := by
  have hE : ∀ c, ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c) ≤ G^[i + 10] b := hσ.presentation_growth_bound hG hx
  have hN : ∀ t, ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.section_polynomial x t) ≤ G^[i + 10] b := hσ.auxiliary_transform_iterate_bound hG hx σ.subfield_degree_condition_holds_1
  have hp : σ.eight_times_genus_sub_one ≤ G^[i + 3] b := hσ.genus_expression_le_iterate_add_three hG
  have mem_adjoint_orbit_approximation_1 : ∀ c, ν.energy_gap_le_perturbed_norm_sq.size (σ.bivariate_polynomial_1 (ValuativeRankOneBounds.exists_local_hypersurface_presentation x) (ValuativeRankOneBounds.section_polynomial x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.iterate_le_size_add_mul (by omega) le_rfl)).bivariate_size_le_iterate hG hE hN
  have h3 : 3 * σ.eight_times_genus_sub_one + 1 ≤ G^[i + 10] b :=
    hG.up (hG.step_succ_le_step (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) hp)) (by omega)
  refine projective_coordinate_size_bound hG (i := i + 28) (h.exists_prime_le_of_derivative_det_not_mem hG (by omega)) (ring_relation_of_coefficient σ.subfield_degree_condition_holds_1)
    (((filtered_section_relation _ (σ.s (σ.base k) j)).pow (4 * σ.eight_times_genus_sub_one + 1)).fg_adjoin_and_is_transcendence_basis (ring_relation_condition.pol_100 Finset.univ fun k' _ =>
      (ValuativeRankOneBounds.polynomial_coordinate_relation (fun t => filtered_section_relation σ.subfield_degree_condition_holds_1 t) (ring_relation_condition.coordinate_reindex_condition fun q => .cover k j k' q)
        (σ.base k') (3 * σ.eight_times_genus_sub_one + 1)).mul ((filtered_section_relation _ (σ.s (σ.base k') 0)).mul (ring_relation_of_generator (σ.base k')))))
    (ValuativeRankOneBounds.local_presentation_monic x _) (hG.up (hE _) (by omega)) ?_ (H.cover k j)
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ G^[i + 26] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.exists_uniform_auxiliary_threshold (by norm_num)
  refine ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (hG.up (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hN _)
    (hG.up (hG.step_succ_le_step (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) hp)) (by omega))) (by omega))
    (ν.energy_gap_le_perturbed_norm_sq.bound_of_disjoint_prime_supports hG hcard fun k' _ => ?_)
  exact ν.energy_gap_le_perturbed_norm_sq.mat_101 hG
    (hG.up (ValuativeRankOneBounds.coordinate_size_le_iterate hG hN (σ.base k') h3 (hσ.auxiliary_coefficient_size_le hG hx k j k')) (by omega))
    (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (hN _) (by omega)) (mem_adjoint_orbit_approximation_1 _))

private theorem presentation_section_relation : σ.finite_polynomial_family_condition (ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => π (x l))) (ValuativeRankOneBounds.section_polynomial (fun l => π (x l))) := by
  have hN : ∀ t, ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.section_polynomial x t) ≤ G^[i + 10] b := hσ.auxiliary_transform_iterate_bound hG hx σ.subfield_degree_condition_holds_1
  have hE : ν.energy_gap_le_perturbed_norm_sq.size (ValuativeRankOneBounds.padic_auxiliary_polynomial_1 x) ≤ G^[i + 10] b := hσ.presentation_growth_bound hG hx _
  have hp : σ.eight_times_genus_sub_one ≤ G^[i + 3] b := hσ.genus_expression_le_iterate_add_three hG
  have hn : ∀ {e : ℕ}, e ≤ 1000 → e ≤ G^[i + 10] b := fun he => hG.exists_uniform_auxiliary_threshold (i := i + 8) he
  refine projective_coordinate_size_bound hG (i := i + 19) (h.exists_prime_le_of_derivative_det_not_mem hG (by omega)) (ring_relation_of_coefficient σ.subfield_degree_condition_holds_1)
    (((filtered_section_relation _ (σ.s (σ.base 1) 0)).pow 19).fg_adjoin_and_is_transcendence_basis
      (((filtered_section_relation _ (σ.inf 0)).mul ((filtered_section_relation _ (σ.s σ.subfield_degree_condition_holds_1 0)).pow 9)).add
        ((filtered_section_relation _ (σ.inf 1)).mul (((filtered_section_relation _ (σ.s σ.subfield_degree_condition_holds_1 0)).pow 8).mul
          ((ring_relation_of_coefficient σ.subfield_degree_condition_holds_1).derivative_coeff_bound.pow (4 * σ.eight_times_genus_sub_one))))))
    (ValuativeRankOneBounds.local_presentation_monic x _) (hG.up hE (by omega)) ?_ H.inf
  exact ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (hG.up (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hN _) (hn (by norm_num))) (by omega))
    (hG.up (ν.energy_gap_le_perturbed_norm_sq.lev_100 hG
      (hG.up (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (hN _) (by omega)) (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hN _) (hn (by norm_num))))
        (by omega))
      (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (hN _) (by omega)) (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG
        (hG.up (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hN _) (hn (by norm_num))) (by omega))
        (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG hE)
          (hG.up (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num)) hp) (by omega))))))
      (by omega))

end Core

theorem indexed_coordinate_family_condition.exists_quartic_duplication_matrix (h : indexed_coordinate_family_condition ν (G^[i + 60] b) π ρ) (hσ : σ.UniformBasisBound (G^[i] b)) {x : σ.ChartCoefficientIndex → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : ValuativeRankOneBounds.Core fun l => ρ (x l)) : ValuativeRankOneBounds.Core fun l => π (x l) :=
  ⟨irreducible_remainder_relation hG h hσ hx H, presentation_power_bound hG h hσ hx H, section_remainder_relation hG h hσ hx H, (auxiliary_dvd_section_1 hG h hσ hx H).1,
    (auxiliary_dvd_section_1 hG h hσ hx H).2, presentation_polynomial_bound hG h hσ hx H, auxiliary_transform_relation hG h hσ hx H, auxiliary_dvd_section hG h hσ hx H,
    presentation_section_relation hG h hσ hx H⟩

end w_arith.scalar_extension_condition_1
