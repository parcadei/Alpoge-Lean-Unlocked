module
public import P.UpperTriangularIndexCardinality_M43510
public import P.ResidueCharacterPowPeriod_M13120
public import P.UpperTriangularIndexCardinality_M62934
public import P.BoundedRenameEquiv_M97655

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem card_upper_triangular_indices (g : ℕ) : Fintype.card (upper_triangular_indices g) = lattice_pair_comparison g := by
  rw [lattice_pair_comparison, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private def shift_option_variable {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) : MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial m (c ^ m none * P.coeff m)

private theorem coeff_scale_none {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) (m : Option σ →₀ ℕ) :
    (shift_option_variable c P).coeff m = c ^ m none * P.coeff m := by
  classical
  rw [shift_option_variable, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, mul_zero]

private theorem aeval_scale_distinguished_variable {σ : Type} [Fintype σ] (c : ℤ) (P : MvPolynomial (Option σ) ℤ)
    (z : Option σ → ℂ) :
    aeval z (shift_option_variable c P) = aeval (fun o => Option.elim o ((c : ℂ) * z none) fun i => z (some i)) P := by
  conv_rhs => rw [P.as_sum]
  rw [shift_option_variable, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow,
    mul_pow]
  ring

private theorem exponent_le_total_degree_of_mem_support {σ : Type} {P : MvPolynomial σ ℤ} {a : σ →₀ ℕ}
    (ha : a ∈ P.support) (s : σ) : a s ≤ P.totalDegree :=
  (Finsupp.le_degree s a).trans (le_totalDegree ha)

theorem rational_polynomial_subalgebra_relation (hM : 0 < M) {k H E C δ : ℕ} (h_mem_816 : fourier_vanishing_criterion_1 g M C) (hC : 1 ≤ C)
    (hk : 1 ≤ k) (hH : 2 ^ g ≤ H) (hδ : 0 < δ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) (U : polynomial_index_space_1 g)
    (V : height_frame_type g M → polynomial_index_space_1 g) (hU : U ∈ rational_polynomial_subalgebra g M)
    (h_arg_3698 : ∀ x : complex_coordinate_domain g, U.1 x = x.1 none ^ k * u (matrix_of_coordinates x.1))
    (hV : ∀ Γ : SmoothDomainSurjection g M, Γ.torus_approximation_of_linear_maps (V Γ.modular_permutation_data) = (δ : ℂ) • U)
    (h_arg_10516 : ∀ κ, polynomial_matrix_bounds M k H E (V κ)) : matrix_function_level_condition (polynomial_complexity_bound_of_functions g M k H E C δ) M k u := by
  classical
  intro f
  let X : Option (Option (upper_triangular_indices g)) → polynomial_index_space_1 g :=
    fun o => Option.elim o ((δ : ℂ) • U) fun i => theta_constant M (f i)
  let Y : height_frame_type g M → Option (Option (upper_triangular_indices g)) → polynomial_index_space_1 g :=
    fun κ o => Option.elim o (V κ) fun i => modular_polynomial_index κ (f i)
  let w : Option (Option (upper_triangular_indices g)) → ℕ := fun o => Option.elim o k fun _ => 1
  have hcard : Fintype.card (Option (Option (upper_triangular_indices g))) = lattice_pair_comparison g + 2 := by
    rw [Fintype.card_option, Fintype.card_option, card_upper_triangular_indices]
  have hX : ∀ o, X o ∈ rational_polynomial_subalgebra g M ∧ period_degree_condition (w o) (X o) := by
    rintro (_ | i)
    · refine ⟨?_, period_degree_condition.smul ⟨u, h_arg_3698⟩ _⟩
      change (δ : ℂ) • U ∈ rational_polynomial_subalgebra g M
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hU δ
    · exact ⟨derivation_matrix_mem M (f i), theta_constant_period_degree M (f i)⟩
  have hY : ∀ (Γ : SmoothDomainSurjection g M) o, Γ.torus_approximation_of_linear_maps (Y Γ.modular_permutation_data o) = X o := by
    rintro Γ (_ | i)
    · exact hV Γ
    · exact theta_constant_transform hM Γ (f i)
  have h_loc_20671 : ∀ κ o, polynomial_matrix_bounds M (w o) H E (Y κ o) := by
    rintro κ (_ | i)
    · exact h_arg_10516 κ
    · exact ((theta_constant_polynomial_bounds hM (κ.1 (f i))).mono hH (Nat.zero_le E)).matrix_bounds_residue_pow_smul hM _
  have hw : ∀ o, 1 ≤ w o ∧ w o ≤ k := by
    rintro (_ | _)
    · exact ⟨hk, le_rfl⟩
    · exact ⟨le_rfl, hk⟩
  obtain ⟨P, hP0, hPdeg, h_loc_1950, h_loc_19477⟩ := weighted_matrix_bound hM X Y w (some none) hcard.ge rfl hw
    (Nat.one_le_two_pow.trans hH) hC hX hY h_loc_20671 h_mem_816
  rw [hcard] at hPdeg h_loc_1950
  have h_loc_873 : (δ : ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hsub : (shift_option_variable (δ : ℤ) P).support ⊆ P.support := fun m hm => by
    rw [mem_support_iff, coeff_scale_none] at hm
    exact mem_support_iff.mpr (right_ne_zero_of_mul hm)
  refine ⟨shift_option_variable (δ : ℤ) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp hP0
    intro h
    have h' := congrArg (fun q => q.coeff m) h
    rw [coeff_scale_none] at h'
    have h'' : (δ : ℤ) ^ m none * P.coeff m = 0 := h'
    exact hm ((mul_eq_zero.mp h'').resolve_left (pow_ne_zero _ h_loc_873))
  · refine ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)).trans
      (hPdeg.trans (Nat.le_add_right _ _))
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    calc ∑ a ∈ (shift_option_variable (δ : ℤ) P).support, ((shift_option_variable (δ : ℤ) P).coeff a).natAbs
        ≤ ∑ a ∈ P.support, ((shift_option_variable (δ : ℤ) P).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ a ∈ P.support, δ ^ a none * (P.coeff a).natAbs := by
          simp only [coeff_scale_none, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ ∑ a ∈ P.support, δ ^ height_parameter_bound g M (lattice_pair_comparison g + 2) k C * (P.coeff a).natAbs :=
          Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right hδ ((exponent_le_total_degree_of_mem_support ha none).trans hPdeg))
      _ = δ ^ height_parameter_bound g M (lattice_pair_comparison g + 2) k C * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ δ ^ height_parameter_bound g M (lattice_pair_comparison g + 2) k C * absolute_value_ackermann_bound g M (lattice_pair_comparison g + 2) k H E C :=
          Nat.mul_le_mul_left _ h_loc_1950
      _ ≤ polynomial_complexity_bound_of_functions g M k H E C δ := by
          rw [polynomial_complexity_bound_of_functions, mul_comm]
          exact Nat.le_add_left _ _
  · rintro ⟨μ, τ⟩ hτ
    obtain ⟨x, h_loc_24550, h_le_4022⟩ := exists_siegel_lift_with_value hτ μ
    have com_102 : aeval (fun o => (X o).1 x) P = 0 := by
      have h := comp_aeval_apply (f := X) ((w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x).restrictScalars ℤ) P
      rw [h_loc_19477, map_zero] at h
      exact h.symm
    rw [aeval_scale_distinguished_variable]
    refine (congrArg (fun z => aeval z P) (funext fun o => ?_)).trans com_102
    rcases o with _ | i
    · change ((δ : ℤ) : ℂ) * (μ ^ k * u τ) = w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x ((δ : ℂ) • U)
      rw [map_smul, smul_eq_mul]
      change _ = _ * U.1 x
      rw [h_arg_3698, h_loc_24550, h_le_4022, Int.cast_natCast]
    · change μ * theta_value_at_level M τ (f i) = (theta_constant M (f i)).1 x
      rw [theta_coordinate_apply, h_loc_24550, h_le_4022]

end w_arith.AbelianHeights_1.RankOneRootRelations
