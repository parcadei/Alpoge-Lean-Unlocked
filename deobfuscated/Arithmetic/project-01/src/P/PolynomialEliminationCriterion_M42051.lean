module
public import P.PairedMonomialIndex_M74252

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private def monomial_sum_linear_map {X : Type*} (S : Finset (X →₀ ℕ)) :
    (S → ℂ) →ₗ[ℂ] MvPolynomial X ℂ where
  toFun q := ∑ m : S, monomial (m : X →₀ ℕ) (q m)
  map_add' q q' := by simp [Finset.sum_add_distrib]
  map_smul' c q := by simp [Finset.smul_sum, smul_monomial]

private theorem coeff_of_finite_support {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    (m : S) :
    (monomial_sum_linear_map S q).coeff m = q m := by
  classical
  change (∑ m' : S, monomial (m' : X →₀ ℕ) (q m')).coeff m = q m
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp [coeff_monomial]
  · intro b _ hb
    have hb' : (b : X →₀ ℕ) ≠ m := fun h => hb (Subtype.ext h)
    simp [coeff_monomial, hb']
  · exact fun h => absurd (Finset.mem_univ m) h

private theorem coeff_mem_subfield_of_finite_support {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    {K : Subfield ℂ} (hq : ∀ m, q m ∈ K) (n : X →₀ ℕ) :
    (monomial_sum_linear_map S q).coeff n ∈ K := by
  classical
  change (∑ m : S, monomial (m : X →₀ ℕ) (q m)).coeff n ∈ K
  rw [coeff_sum]
  refine sum_mem fun m _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq m
  · exact zero_mem _

private theorem support_of_coefficients_subset {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ) :
    (monomial_sum_linear_map S q).support ⊆ S := by
  classical
  intro n hn
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (support_sum hn)
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact m.2

private theorem reconstruct_from_support {X : Type*} (Q : MvPolynomial X ℂ) :
    monomial_sum_linear_map Q.support (fun m => Q.coeff m) = Q := by
  change ∑ m : Q.support, monomial (m : X →₀ ℕ) (Q.coeff m) = Q
  rw [Finset.sum_coe_sort Q.support (fun m => monomial m (Q.coeff m))]
  exact support_sum_monomial_coeff Q

private theorem bihomogeneous_projection_eq_self_or_zero
    {Q : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, left_multi_degree m = d ∧ right_multi_degree m = e) (d' e' : ℕ) :
    paired_polynomial_transform d' e' Q = Q ∨ paired_polynomial_transform d' e' Q = 0 := by
  unfold paired_polynomial_transform
  by_cases hde : d' = d ∧ e' = e
  · left
    obtain ⟨rfl, rfl⟩ := hde
    rw [Finset.filter_true_of_mem hQ]
    exact support_sum_monomial_coeff Q
  · right
    rw [Finset.filter_false_of_mem]
    · simp
    · rintro m hm ⟨h1, h2⟩
      exact hde ⟨h1.symm.trans (hQ m hm).1, h2.symm.trans (hQ m hm).2⟩

private theorem mem_rank_relation_ideal_of_vanishing
    (hcomp : uniform_polynomial_condition_8 g M) (parabolic_lie_automorphism_exp_of_nilpotent_ad : uniform_dimension_condition g M) (hM : 0 < M)
    {Q : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, left_multi_degree m = d ∧ right_multi_degree m = e)
    (hF : ∀ A v, period_matrix_value_1 Q A v = 0) : Q ∈ rank_relation_ideal g M := by
  rw [hcomp]
  intro d' e' τ z hτ
  have wed_100 : eval (level_coordinate_values M τ z) Q = 0 := by
    obtain ⟨-, hs⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad hM Q τ z hτ
    simp only [hF, zero_mul] at hs
    exact hs.unique hasSum_zero
  rcases bihomogeneous_projection_eq_self_or_zero hQ d' e' with h | h
  · rw [h]; exact wed_100
  · rw [h]; exact map_zero _

private theorem rank_relation_of_siegel_vanishing
    (hfin : bounded_polynomial_condition_1 g M) (parabolic_lie_automorphism_exp_of_nilpotent_ad : uniform_dimension_condition g M)
    (huniq : genus_polynomial_condition g) (h_loc_3002 : nat_pair_condition_1 g M) (hM : 0 < M)
    {Q : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ}
    (hQ : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel_1 τ →
      eval (level_coordinate_values M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : period_matrix_value_1 Q A v = 0 := by
  have h := huniq (M ^ 2) (fun TorsionActionCompatibility => period_matrix_value_1 Q TorsionActionCompatibility.1 TorsionActionCompatibility.2) (pow_pos hM 2) ?_ ?_
  · exact congrFun h (A, v)
  · intro TorsionActionCompatibility eva_108
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
    exact (h_loc_3002 hfin hM m TorsionActionCompatibility.1 TorsionActionCompatibility.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hh⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad hM Q τ z hτ
    rw [hQ τ z hτ] at hh
    exact ⟨hs, hh⟩

private theorem bihomogeneous_rank_relation
    (hcomp : uniform_polynomial_condition_8 g M) (hfin : bounded_polynomial_condition_1 g M)
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : uniform_dimension_condition g M) (h_loc_3002 : nat_pair_condition_1 g M)
    (exists_det_difference_representation : polynomial_family_hypothesis) (hM : 0 < M)
    {Q : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, left_multi_degree m = d ∧ right_multi_degree m = e)
    (hF : ∀ A v, period_matrix_value_1 Q A v = 0) :
    Q ∈ Submodule.span ℂ {P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ |
      P ∈ rank_relation_ideal g M ∧ ∀ m, P.coeff m ∈ coefficient_field M} := by
  classical
  set S := Q.support
  let a : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → S → ℂ :=
    fun TorsionActionCompatibility m =>
      paired_monomial_value (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) TorsionActionCompatibility.1 TorsionActionCompatibility.2
  have ha : ∀ j s, a j s ∈ coefficient_field M := fun j s => (h_loc_3002 hfin hM s.1 j.1 j.2).1
  have hsum : ∀ q : S → ℂ, ∀ TorsionActionCompatibility, period_matrix_value_1 (monomial_sum_linear_map S q) TorsionActionCompatibility.1 TorsionActionCompatibility.2 =
      ∑ s, q s * a TorsionActionCompatibility s := by
    intro q TorsionActionCompatibility
    unfold period_matrix_value_1
    rw [Finset.sum_subset (support_of_coefficients_subset S q)]
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [coeff_of_finite_support]
    · intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
  have hp : ∀ j, ∑ s, (fun m : S => Q.coeff m) s * a j s = 0 := by
    intro j
    rw [← hsum, reconstruct_from_support]
    exact hF j.1 j.2
  have hlo_136 := exists_det_difference_representation (coefficient_field M) S _ a ha _ hp
  have is_unit_of_matrix_base_change := Submodule.mem_map_of_mem (f := monomial_sum_linear_map S) hlo_136
  rw [Submodule.map_span, reconstruct_from_support] at is_unit_of_matrix_base_change
  refine Submodule.span_mono ?_ is_unit_of_matrix_base_change
  rintro _ ⟨q, ⟨h_loc_11889, tan_101⟩, rfl⟩
  refine ⟨mem_rank_relation_ideal_of_vanishing hcomp parabolic_lie_automorphism_exp_of_nilpotent_ad hM (d := d) (e := e) ?_ ?_, ?_⟩
  · intro m hm
    exact hQ m (support_of_coefficients_subset S q hm)
  · intro A v
    rw [hsum q (A, v)]
    exact tan_101 (A, v)
  · exact coeff_mem_subfield_of_finite_support S q h_loc_11889

theorem polynomial_elimination_criterion_2 : genus_level_of_polynomial_family := by
  intro g M hcomp hfin parabolic_lie_automorphism_exp_of_nilpotent_ad huniq h_loc_3002 exists_det_difference_representation hM P hP
  classical
  set B := P.support.image fun m => (left_multi_degree m, right_multi_degree m)
  have hsum : ∑ de ∈ B, paired_polynomial_transform de.1 de.2 P = P := by
    unfold paired_polynomial_transform
    calc ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => left_multi_degree m = de.1 ∧ right_multi_degree m = de.2), monomial m (P.coeff m)
        = ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => (left_multi_degree m, right_multi_degree m) = de), monomial m (P.coeff m) := by
          refine Finset.sum_congr rfl fun de _ => ?_
          congr 1
          ext m
          simp [Prod.ext_iff]
      _ = ∑ m ∈ P.support, monomial m (P.coeff m) :=
          Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _
      _ = P := support_sum_monomial_coeff P
  rw [← hsum]
  refine Submodule.sum_mem _ fun de _ => ?_
  refine bihomogeneous_rank_relation hcomp hfin parabolic_lie_automorphism_exp_of_nilpotent_ad h_loc_3002 exists_det_difference_representation hM (d := de.1) (e := de.2) ?_ ?_
  · intro m hm
    have hm' := support_sum hm
    obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hm'
    rw [Finset.mem_singleton.mp (support_monomial_subset hmn)]
    exact (Finset.mem_filter.mp hn).2
  · exact rank_relation_of_siegel_vanishing hfin parabolic_lie_automorphism_exp_of_nilpotent_ad huniq h_loc_3002 hM
      (fun τ z hτ => (hcomp P).1 hP de.1 de.2 τ z hτ)

end w_arith.AbelianHeights_1
