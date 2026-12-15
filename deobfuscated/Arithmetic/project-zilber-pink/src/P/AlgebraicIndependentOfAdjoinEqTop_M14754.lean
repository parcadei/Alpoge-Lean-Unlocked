import P.ExistsUniformValuationBoundOfIsAlgebra_M77125
import P.PolynomialGrowthFiltration_M74762

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison MvPolynomial
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data closed_subset_cone)
open SiegelGeometry.F (exists_valuation_comparison_family theta_locus_at)
open finite_scale_index.analytic_on_complex_ball (local_parameter has_normalized_inverse_data)
variable {D' : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {δ r : ℕ}

variable (θ δ) in
def off_diagonal_entry_eq_zero (y : Fin r → complex_coordinate_condition D'.n ℝ) : Set (complex_coordinate_condition D'.n ℝ) := {p ∈ {p ∈ D'.X | ideal_tuple_condition θ δ (Fin.cons p y : Fin (r + 1) → _)} |
  ¬ theta_locus_at D'.X θ D'.witt_lift_neighborhood {p ∈ D'.X | ideal_tuple_condition θ δ (Fin.cons p y : Fin (r + 1) → _)} p}
variable (v : RationalMatrixAlgebraConditions) (zp : matrix_differential_hypothesis_1) (fb : analytic_continuation_hypothesis_1) (B : D'.Base 3 θ 𝒯)
include v zp fb B
theorem algebraic_independent_of_adjoin_eq_top (t : ℕ) : ∀ (D : IsHypersurfacePresentation) (π : Fin r → complex_coordinate_condition D.n ℝ → complex_coordinate_condition D'.n ℝ) 𝓕, (∀ l, EquivariantDomainMap D D' (π l)) → Ari_100 D (D.norm_kronecker_eq_mul 3) 𝓕 →
    ∀ Z, SiegelGeometry.F.matrix_domain_condition D.X 𝓕 Z → ∃ Y c, SiegelGeometry.F.Closed_1 D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < SiegelGeometry.F.local_derivation_defect D.X 𝓕 D.is_subalgebra_orbit_image Z + t → subgroup_growth_condition θ c (off_diagonal_entry_eq_zero θ δ fun l => π l x) := by
  induction t with
  | zero => exact fun D π 𝓕 _ a Z z => (a.exists_common_exceptional_integer v zp z).imp fun Y y => ⟨0, y.1, y.2.1, fun x u w k =>
      absurd (y.2.2 x u w) (by simpa using k)⟩
  | succ t ih =>
    intro D π 𝓕 p a Z z
    obtain ⟨E, e, h⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv D D'
    have b := field_tower_polynomial_criterion v (exists_uniform_integral_span_bound v.lv ((v.reindex_sigma_of_admissible E).1 3 three_pos))
    have a' := arithmetic_family_of_base v B
    have n0 : ¬ Z ⊆ ∅ := fun l => z.2.1.ne_empty (subset_empty_iff.1 l)
    have c0 := (v.n1 _ _ _ b.n).1 _ _ (closed_uniform_arithmetic_locus h v (level_three_submodule_compatibility h v) a a' b z.1 (V := D'.X) ⟨∅, empty_subset _, by simp⟩)
      (ideal_tuple_locus_closed v B b (δ := δ) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
        (Fin.cases (derivation_frame_base_change v h).2 fun l => (p l).comp (derivation_frame_base_change v h).1))
    have q : ∀ x y, (fun l => (Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)) :
        Fin (r + 1) → complex_coordinate_condition E.n ℝ → complex_coordinate_condition D'.n ℝ) l (bound_succ_of_transfer e x y)) = Fin.cons y fun l => π l x := fun x y =>
      funext (Fin.cases (transfer_inr _ _) fun l => congrArg (π l) (transfer_inl _ _))
    by_contra H
    obtain ⟨W, l, w, k⟩ := wronskian_bounds_of_group_data v.n1 b.n (T := fun W => ∃ Y c, SiegelGeometry.F.Closed_1 D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < SiegelGeometry.F.local_derivation_defect D.X 𝓕 D.is_subalgebra_orbit_image Z + (t + 1 : ℕ) → subgroup_growth_condition θ c (off_diagonal_entry_eq_zero θ δ (fun l => π l x) ∩ height_estimate_of_quartic_duplication e x W))
      ⟨∅, 0, a.n.empty, n0, fun _ _ _ _ => subgroup_growth_transfer fun _ u => u.2.elim⟩
      (fun _ _ _ ⟨Y, c, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ ⟨Y', c', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ l => ⟨_, _, a.n.union _ _ mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action,
        fun m => (z.2.2 _ _ mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action m).elim y2 determinant_product_equations_of_fintype, fun x u w k => ((h_le_4472 x u (not_or.1 w).1 k).homogeneous_ideal_linear_specialization (unit_equation_ratio_height_le x u (not_or.1 w).2 k)).mono
          fun _ s => (l s.2).imp (And.intro s.1) (And.intro s.1)⟩) c0
      fun ⟨Y, c, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ => H ⟨Y, c, mixed_anticommutator_eq_scaled_delta, y2, fun x u w k => (h_le_4472 x u w k).mono fun y s => ⟨s, transfer_mem_product_iff.2 ⟨u, s.1.1⟩,
        (mem_product_domain_iff h x y).2 ⟨closed_subset_cone z.1 u, s.1.1⟩, (congrArg (ideal_tuple_condition θ δ) (q x y)).mpr s.1.2⟩⟩
    have wei_121 : ¬ W ⊆ ∅ := fun l => w.2.1.ne_empty (subset_empty_iff.1 l)
    obtain ⟨m, c, W', f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := exists_closed_set_dimension_bound v B a h b w fb z fun x y u => (transfer_mem_product_iff.1 (l u).1).1
    have m0 : m ≠ 0 := fun o => k W' f1 f2 ⟨∅, c, a.n.empty, n0, fun x _ _ _ => (bracket_eq_zero_of_fixed o x).mono inter_subset_right⟩
    obtain ⟨Y, c', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := ih E (fun l z => π l fun i => z (e (.inl i))) _ (fun l => (p l).comp (derivation_frame_base_change v h).1) b W w
    refine k _ (b.n.union _ _ f1 mixed_anticommutator_eq_scaled_delta) (fun m => (w.2.2 _ _ f1 mixed_anticommutator_eq_scaled_delta m).elim f2 y2) ⟨∅, c', a.n.empty, n0, fun x _ _ d =>
      subgroup_growth_transfer fun y u => ?_⟩
    obtain ⟨F, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := lie_bracket_matrix_intertwine x y ⟨u.2.1, (not_or.1 u.2.2).1⟩
    have s := specializes_of_normalized_monomials v B a h b w (Z := Z) (V := {p ∈ D'.X | ideal_tuple_condition θ δ (Fin.cons p fun l => π l x : Fin (r + 1) → _)})
      (fun Y mixed_anticommutator_eq_scaled_delta y2 => by_contra fun h_le_4472 => k ∅ b.n.empty wei_121 ⟨Y, 0, mixed_anticommutator_eq_scaled_delta, h_le_4472, fun x _ o _ =>
      subgroup_growth_transfer fun y u => (o (y2 x y u.2.1)).elim⟩) g1 g2 lift_compatibility_of_intertwining (fun s i => ⟨closed_subset_cone g1.1 i,
        (congrArg (ideal_tuple_condition θ δ) (q x s)).mp (l (lift_compatibility_of_intertwining s i)).2.2⟩) (by omega) (by omega) u.1.2
    have := h_le_4472 _ u.2.1 (not_or.1 u.2.2).2 (by omega)
    simp only [transfer_inl] at this
    exact this.mono inter_subset_left
theorem pro_100 (δ r : ℕ) : ∃ c, ∀ y : Fin r → complex_coordinate_condition D'.n ℝ, (∀ l, y l ∈ D'.X) → subgroup_growth_condition θ c (off_diagonal_entry_eq_zero θ δ y) := by
  obtain ⟨D, π, p, o⟩ := exists_uniform_valuation_bound_of_is_algebraic v D' r
  have a := field_tower_polynomial_criterion v (exists_uniform_integral_span_bound v.lv ((v.reindex_sigma_of_admissible D).1 3 three_pos))
  by_contra H
  obtain ⟨Z, -, z, k⟩ := wronskian_bounds_of_group_data v.n1 a.n (T := fun W => ∃ c, ∀ x ∈ W, subgroup_growth_condition θ c (off_diagonal_entry_eq_zero θ δ fun l => π l x)) (V := D.X) ⟨0, nofun⟩
    (fun _ _ _ ⟨c, y⟩ ⟨c', z⟩ l => ⟨c + c', fun x u => (l u).elim (fun s => (y x s).le le_self_add) fun s => (z x s).le le_add_self⟩)
    ⟨∅, empty_subset _, by simp⟩ fun ⟨c, y⟩ => H ⟨c, fun s u => let ⟨x, i, j⟩ := o s u; j ▸ y x i⟩
  obtain ⟨Y, c, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := algebraic_independent_of_adjoin_eq_top v zp fb B (δ := δ) (D.n + 1) D π _ p a Z z
  refine k Y mixed_anticommutator_eq_scaled_delta y2 ⟨c, fun x u => h_le_4472 x u.1 u.2 ?_⟩
  obtain ⟨T, t⟩ := (a.snd v).2 Z z
  have := bounded_arithmetic_theta_mono v.n1 a.n t.1.2
  have : D.sd x ≤ D.n := (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le)
  rw [defect_eq_dim_sub_of_is_least v.n1 a.n t]
  omega
theorem integral_coordinate_specialization (δ : ℕ) : ∃ c, ∀ V, CutOutInWeight_1 D'.X θ δ V → subgroup_growth_condition θ c {p ∈ V | ¬ theta_locus_at D'.X θ D'.witt_lift_neighborhood V p} := by
  obtain ⟨μ, h⟩ := exists_bounded_galois_extension (X := D'.X) (θ := θ) δ
  choose c k using pro_100 v zp fb B δ
  refine ⟨(Finset.range (μ + 1)).sup c, fun V u => ?_⟩
  obtain ⟨r, l, y, a, rfl⟩ := h V u
  exact (k r y a).le (Finset.le_sup (Finset.mem_range_succ_iff.2 l))

end finite_scale_index.WeightedAutomorphyFactor
