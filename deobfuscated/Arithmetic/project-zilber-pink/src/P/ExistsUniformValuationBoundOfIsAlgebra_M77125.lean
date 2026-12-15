import P.ExistsBoundedIntegerKernelGenerators_M99085
import P.CutOutInWeight_M59887

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison MvPolynomial
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data closed_subset_cone)
open SiegelGeometry.F (exists_valuation_comparison_family theta_locus_at)

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝓕 : Set (A → ℂ)} {c c' δ : ℕ} {V V' : Set A}
theorem subgroup_growth_condition.mono (h : subgroup_growth_condition θ c V) (l : V' ⊆ V) : subgroup_growth_condition θ c V' := fun S a => h S (a.trans l)
theorem subgroup_growth_condition.le (h : subgroup_growth_condition θ c V) (l : c ≤ c') : subgroup_growth_condition θ c' V := fun S a b => (h S a b).trans l
theorem subgroup_growth_transfer (h : ∀ p ∈ V, subgroup_growth_condition θ c V) : subgroup_growth_condition θ c V := fun S a =>
  S.eq_empty_or_nonempty.elim (fun z _ => by simp [z]) fun ⟨p, u⟩ => h p (a u) S a
theorem subgroup_growth_condition.homogeneous_ideal_linear_specialization (h : subgroup_growth_condition θ c V) (h' : subgroup_growth_condition θ c' V') : subgroup_growth_condition θ (c + c') (V ∪ V') := fun S a b => by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (· ∈ V)]
  have k := fun (P : A → Prop) p (u : p ∈ S.filter P) q (w : q ∈ S.filter P) => b p (Finset.mem_filter.1 u).1 q (Finset.mem_filter.1 w).1
  exact add_le_add (h _ (fun _ u => (Finset.mem_filter.1 u).2) (k _))
    (h' _ (fun _ u => (a (Finset.mem_filter.1 u).1).resolve_left (Finset.mem_filter.1 u).2) (by convert k fun p => p ∉ V))
theorem wronskian_bounds_of_group_data (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (n : SiegelGeometry.F.NoetherianHeightHypotheses X 𝓕) {T : Set A → Prop} (t0 : T ∅) (t1 : ∀ Y Z W, T Y → T Z → W ⊆ Y ∪ Z → T W)
    (v : SiegelGeometry.F.Closed_1 X 𝓕 V) (h : ¬ T V) :
    ∃ W ⊆ V, SiegelGeometry.F.matrix_domain_condition X 𝓕 W ∧ ∀ W', SiegelGeometry.F.Closed_1 X 𝓕 W' → ¬ W ⊆ W' → ¬ T (W \ W') := by
  obtain ⟨W, ⟨a, b, c⟩, m⟩ := n.wf {W | SiegelGeometry.F.Closed_1 X 𝓕 W ∧ W ⊆ V ∧ ¬ T W} ⟨V, v, subset_rfl, h⟩ fun _ u => u.1
  have k : ∀ Y, SiegelGeometry.F.Closed_1 X 𝓕 Y → ¬ W ⊆ Y → T (W ∩ Y) := fun Y y z => by_contra fun t =>
    z ((m ⟨(n1 _ _ _ n).1 W Y a y, inter_subset_left.trans b, t⟩ inter_subset_left).trans inter_subset_right)
  exact ⟨W, b, ⟨a, nonempty_iff_ne_empty.2 fun z => c (z ▸ t0), fun Y Z y z l => by_contra fun t => c (t1 _ _ _
    (k Y y (not_or.1 t).1) (k Z z (not_or.1 t).2) fun p u => (l u).imp (And.intro u) (And.intro u))⟩,
    fun Y y z t => c (t1 _ _ _ (k Y y z) t (inter_union_diff W Y).ge)⟩
variable (θ δ) in
def ideal_tuple_condition {r : ℕ} (y : Fin r → A) : Prop :=
  ∀ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous δ) → (of fun i l => eval (θ (y l)) (P i)).det = 0
theorem exists_bounded_galois_extension [Fintype κ] (δ : ℕ) : ∃ μ : ℕ, ∀ V, CutOutInWeight_1 X θ δ V → ∃ r ≤ μ, ∃ y : Fin r → A, (∀ l, y l ∈ X) ∧
    V = {p ∈ X | ideal_tuple_condition θ δ (Fin.cons p y : Fin (r + 1) → A)} := by
  refine ⟨Module.finrank ℂ (restrictTotalDegree κ ℂ δ), fun V ⟨T, t, e⟩ => ?_⟩
  have norm_sq_mul_pow_le_sum_of_squares : Module.finrank ℂ (restrictTotalDegree κ ℂ δ) ∈ upperBounds {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ ideal_tuple_condition θ δ y} := by
    rintro r ⟨y, -, d⟩
    obtain ⟨P, d⟩ := not_forall.1 d
    obtain ⟨p, d⟩ := Classical.not_imp.1 d
    simpa using (LinearIndependent.of_comp (v := fun i => (⟨P i, (mem_restrictTotalDegree _ _ _).2 (p i).totalDegree_le⟩ :
      restrictTotalDegree κ ℂ δ)) ((LinearMap.pi fun l => (aeval (θ (y l))).toLinearMap).comp (Submodule.subtype _))
      (linearIndependent_rows_of_det_ne_zero d)).fintype_card_le_finrank
  have m := Nat.sSup_mem (s := {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ ideal_tuple_condition θ δ y}) ⟨0, Fin.elim0, nofun, fun d => one_ne_zero (det_fin_zero.symm.trans (d Fin.elim0 nofun))⟩ ⟨_, norm_sq_mul_pow_le_sum_of_squares⟩
  obtain ⟨y, a, d⟩ := id m
  refine ⟨_, norm_sq_mul_pow_le_sum_of_squares m, y, fun l => (e.le (a l)).1, Subset.antisymm (fun p u => ⟨(e.le u).1, by_contra fun z =>
    (Nat.lt_succ_self _).not_ge (le_csSup ⟨_, norm_sq_mul_pow_le_sum_of_squares⟩ ⟨_, Fin.cases u a, z⟩)⟩) fun p u => e.ge ⟨u.1, fun Q q => by_contra fun z =>
      d fun P w => ?_⟩⟩
  have := u.2 (Fin.cons Q P) (Fin.cases (t Q q) w)
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by simp [(e.le (a l)).2 Q q], add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by simpa using z)
end

variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {𝓕 : Set (complex_coordinate_condition D.n ℝ → ℂ)} {𝓖 : Set (complex_coordinate_condition E.n ℝ → ℂ)} {δ r : ℕ}
structure EquivariantDomainMap (D D' : IsHypersurfacePresentation) (π : complex_coordinate_condition D.n ℝ → complex_coordinate_condition D'.n ℝ) : Prop where
  mem : ∀ x ∈ D.X, π x ∈ D'.X
  dyadic_quadratic_valuation_bound : ∀ f ∈ D'.affine_pullback_mem, (fun x => f (π x)) ∈ D.affine_pullback_mem
  eqv : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ β ∈ D'.norm_kronecker_eq_mul 3, ∀ x, π (arithmeticAction_1 γ x) = arithmeticAction_1 β (π x)
theorem EquivariantDomainMap.comp {π ρ} (a : EquivariantDomainMap D D' π) (b : EquivariantDomainMap E D ρ) : EquivariantDomainMap E D' fun z => π (ρ z) :=
  ⟨fun z u => a.mem _ (b.mem z u), fun f u => b.dyadic_quadratic_valuation_bound _ (a.dyadic_quadratic_valuation_bound f u), fun γ u =>
    let ⟨β, w, k⟩ := b.eqv γ u; (a.eqv β w).imp fun _ t => ⟨t.1, fun z => (congrArg π (k z)).trans (t.2 _)⟩⟩
variable (v : RationalMatrixAlgebraConditions)
include v
theorem derivation_frame_base_change (h : analytic_polynomial_principle e) : EquivariantDomainMap E D (fun z i => z (e (.inl i))) ∧ EquivariantDomainMap E D' fun z i => z (e (.inr i)) := by
  refine ⟨⟨fun z u => ?_, fun _ => left_coordinate_pullback_mem h v.ch, fun γ u => ?_⟩, fun z u => ?_, fun _ => right_coordinate_pullback_mem h v.ch, fun γ u => ?_⟩
  · obtain ⟨x, y, rfl⟩ := exists_split_fin_vector e z
    exact (transfer_inl x y).symm ▸ ((mem_product_domain_iff h x y).1 u).1
  · obtain ⟨α, a, β, -, rfl⟩ := (level_three_submodule_compatibility h v γ).1 u
    exact ⟨α, a, fun z => by obtain ⟨x, y, rfl⟩ := exists_split_fin_vector e z; rw [arithmetic_action_block_sum, transfer_inl, transfer_inl]⟩
  · obtain ⟨x, y, rfl⟩ := exists_split_fin_vector e z
    exact (transfer_inr x y).symm ▸ ((mem_product_domain_iff h x y).1 u).2
  · obtain ⟨α, -, β, a, rfl⟩ := (level_three_submodule_compatibility h v γ).1 u
    exact ⟨β, a, fun z => by obtain ⟨x, y, rfl⟩ := exists_split_fin_vector e z; rw [arithmetic_action_block_sum, transfer_inr, transfer_inr]⟩
theorem exists_uniform_valuation_bound_of_is_algebraic (D' : IsHypersurfacePresentation) (r : ℕ) : ∃ (D : IsHypersurfacePresentation) (π : Fin r → complex_coordinate_condition D.n ℝ → complex_coordinate_condition D'.n ℝ), (∀ l, EquivariantDomainMap D D' (π l)) ∧
    ∀ y : Fin r → complex_coordinate_condition D'.n ℝ, (∀ l, y l ∈ D'.X) → ∃ x ∈ D.X, (fun l => π l x) = y := by
  induction r with
  | zero => exact ⟨D', Fin.elim0, nofun, fun _ _ => ⟨_, exists_valuation_adapted_coordinates D', funext nofun⟩⟩
  | succ r ih =>
    obtain ⟨D, π, a, b⟩ := ih
    obtain ⟨E, e, h⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv D D'
    refine ⟨E, Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)),
      Fin.cases (derivation_frame_base_change v h).2 fun l => (a l).comp (derivation_frame_base_change v h).1, fun y u => ?_⟩
    obtain ⟨x, w, k⟩ := b (fun l => y l.succ) fun l => u _
    exact ⟨_, (mem_product_domain_iff h x _).2 ⟨w, u 0⟩, funext (Fin.cases (transfer_inr _ _) fun l => (congrArg (π l) (transfer_inl _ _)).trans (congrFun k l))⟩
variable (B : D'.Base 3 θ 𝒯) (a : Ari_100 D (D.norm_kronecker_eq_mul 3) 𝓕)
include B a
theorem ideal_tuple_locus_closed {π : Fin r → complex_coordinate_condition D.n ℝ → complex_coordinate_condition D'.n ℝ} (p : ∀ l, EquivariantDomainMap D D' (π l)) :
    SiegelGeometry.F.Closed_1 D.X 𝓕 {x ∈ D.X | ideal_tuple_condition θ δ fun l => π l x} := by
  refine (a.cl _).2 ⟨saturation_of_divisor_data.2 ⟨fun _ u => u.1, fun x u n => ?_⟩, saturation_eq_self_iff.2 fun γ g x u => ⟨matrix_action_mem_of_maps_le v.lv g u.1, fun P w => ?_⟩⟩
  · obtain ⟨P, d⟩ := not_forall.1 fun z => n ⟨u, z⟩
    obtain ⟨w, d⟩ := Classical.not_imp.1 d
    refine ⟨fun x => (of fun i l => eval (θ (π l x)) (P i)).det, ?_, d, fun y t => t.2 P w⟩
    simp only [det_apply', of_apply]
    exact pointwise_sum_mem (R := dyadic_quadratic_valuation_bound D) fun s _ => mul_mem (constant_mem_dyadic_bound _) (mul_prod_mem_lie_word_functional (R := dyadic_quadratic_valuation_bound D) fun l _ => (p l).dyadic_quadratic_valuation_bound _ (mv_polynomial_eval_mem B.integral_of_derivation_valuation_bounds _))
  · choose β b k using fun l => (p l).eqv γ g
    choose s _ t using fun l => (B.sep _ ((p l).mem x u.1) _ (matrix_action_mem_of_maps_le v.lv (b l) ((p l).mem x u.1))).2 ⟨_, b l, rfl⟩
    simp only [k, t, fun i => ev_algebra_map_mul (w i)]
    exact (det_mul_row (fun l => s l ^ δ) _).trans (mul_eq_zero_of_right _ (u.2 P w))
variable (h : analytic_polynomial_principle e) (b : Ari_100 E (E.norm_kronecker_eq_mul 3) 𝓖) {Z : Set (complex_coordinate_condition D.n ℝ)} {W : Set (complex_coordinate_condition E.n ℝ)} (w : SiegelGeometry.F.matrix_domain_condition E.X 𝓖 W)
include h b w
theorem exists_closed_set_dimension_bound (fb : analytic_continuation_hypothesis_1) (z : SiegelGeometry.F.matrix_domain_condition D.X 𝓕 Z) (l : ∀ x y, bound_succ_of_transfer e x y ∈ W → x ∈ Z) :
    ∃ (m c : ℕ) (W' : Set (complex_coordinate_condition E.n ℝ)), SiegelGeometry.F.Closed_1 E.X 𝓖 W' ∧ ¬ W ⊆ W' ∧ SiegelGeometry.F.dim E.X 𝓖 W ≤ SiegelGeometry.F.dim D.X 𝓕 Z + m ∧
      (∀ x y, bound_succ_of_transfer e x y ∈ W \ W' → ∃ F, SiegelGeometry.F.matrix_domain_condition D'.X (exists_valuation_comparison_family θ) F ∧ y ∈ F ∧ (∀ t ∈ F, bound_succ_of_transfer e x t ∈ W) ∧
        m ≤ SiegelGeometry.F.dim D'.X (exists_valuation_comparison_family θ) F) ∧ (m = 0 → ∀ x, subgroup_growth_condition θ c {y | bound_succ_of_transfer e x y ∈ W \ W'}) := by
  obtain ⟨_, η, 𝒰, B'⟩ := v.bounded_aeval_int D 3 three_pos dvd_rfl
  have e1 := a.e.symm.trans (arithmetic_family_of_base v B').e
  have e2 := b.e.symm.trans (b.congr fun W => (v.finite_condition_of_analytic_bounds D D' E e h 3 _ _ η 𝒰 θ 𝒯 three_pos dvd_rfl B' B W).symm).e
  unfold SiegelGeometry.F.matrix_domain_condition at z w
  unfold SiegelGeometry.F.dim SiegelGeometry.F.exists_convex_interpolation_data SiegelGeometry.F.matrix_domain_condition
  rw [e1] at z ⊢
  rw [e2] at w ⊢
  exact fb _ _ _ _ _ _ _ _ (bound_succ_of_transfer e) η θ _ 𝒰 𝒯 B'.model B.model (exists_split_fin_vector e) (fun x y => ⟨mem_product_domain_iff h x y, product_coordinate_apply η θ⟩) Z W z w l
theorem specializes_of_normalized_monomials {x y F V} (d : ∀ Y, SiegelGeometry.F.Closed_1 D.X 𝓕 Y → (∀ x y, bound_succ_of_transfer e x y ∈ W → x ∈ Y) → Z ⊆ Y)
    (f : SiegelGeometry.F.matrix_domain_condition D'.X (exists_valuation_comparison_family θ) F) (u : y ∈ F) (l : F ⊆ height_estimate_of_quartic_duplication e x W) (l' : F ⊆ V) (m : 1 ≤ SiegelGeometry.F.dim D'.X (exists_valuation_comparison_family θ) F)
    (m' : SiegelGeometry.F.dim E.X 𝓖 W ≤ SiegelGeometry.F.dim D.X 𝓕 Z + SiegelGeometry.F.dim D'.X (exists_valuation_comparison_family θ) F) (j : ¬ theta_locus_at D'.X θ D'.witt_lift_neighborhood V y) :
    E.sd (bound_succ_of_transfer e x y) + SiegelGeometry.F.local_derivation_defect D.X 𝓕 D.is_subalgebra_orbit_image Z < D.sd x + SiegelGeometry.F.local_derivation_defect E.X 𝓖 E.is_subalgebra_orbit_image W := by
  have a' := arithmetic_family_of_base v B
  obtain ⟨T, t⟩ := (b.snd v).2 W w
  obtain ⟨G, g, rfl, k⟩ := addition_formula_derivatives h v (level_three_submodule_compatibility h v) a' b t.1.1 f (fun _ s => t.1.2 (l s)) u
  have i := a.affine_lie_morphism_of_torsion_fixed _ _ (L.lie_compatible_of_small_range (small_range_sequence_restrict h g))
  have shifted_commutator_sandwich_eq_zero := derivation_defect_eq_dim_sub (X := D.X) (𝓕 := 𝓕) (valuative_field_condition_of_matrix_bounds (small_range_sequence_restrict h g)) (d _ i.1.1 fun p q s => by
    obtain ⟨γ, c, z, o, s⟩ := t.1.2 s
    obtain ⟨α, c', β, -, rfl⟩ := (level_three_submodule_compatibility h v γ).1 c
    obtain ⟨p', q', rfl⟩ := exists_split_fin_vector e z
    rw [arithmetic_action_block_sum] at s
    exact ⟨α, c', p', ⟨((mem_product_domain_iff h _ _).1 o.1).1, mem_residue_iff_exists_lift.2 ⟨_, (congrArg (· ∈ derivation_residue_set G) (transfer_sub _ _ _ _)).mp o.2⟩⟩, ((pair_eq_pair_iff_1 _ _ _ _).1 s).1⟩)
  have n := (auxiliary_kernel_bound h g).1
  obtain ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (v.polynomial_matrix_data_5 D' _ y).2 n
  have scaled_product_le_scaled_sq := (v.count_le_succ_height_mul_pi D' _ y (L.lie_subspace_compatible_inf n (L.lie_compatible_of_small_range (L.small_range_sequence_of_det n.1)))).2.2.2.2.2.2.1
  rw [IsHypersurfacePresentation.slice, L.map_inf_eq_inf, inf_inf_distrib_right] at scaled_product_le_scaled_sq
  rw [IsHypersurfacePresentation.slice, IsHypersurfacePresentation.slice, scaled_product_le_scaled_sq] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have connected_invariant_open_comparison := transfer_dimension_le h g
  have o : ∀ p ∈ F, SiegelGeometry.F.dim D'.X (exists_valuation_comparison_family θ) (D'.witt_lift_neighborhood p) = D'.sd p := fun p s =>
    (a'.affine_lie_morphism_of_torsion_fixed _ p (L.lie_compatible_of_small_range (L.small_range_sequence_of_det (closed_subset_cone f.1 s)))).2
  have card_orthogonal_set_le : ¬ D'.dyadic_quadratic_valuation_bound (exists_bounded_integer_kernel_generators e G ⊔ D'.subobject_of_weighted_submodule y) y ≤ D'.sd y + SiegelGeometry.F.dim D'.X (exists_valuation_comparison_family θ) F := fun z => j ⟨F, f, u, l', m, fun p s => by
    rw [o p s, o y u]
    exact ((a'.linearized_chart_bound v (valuative_field_condition_of_matrix_bounds mul_106) (orbit_locus_mono (fun _ c => And.intro c.1 (L.derivation_residue_set_le_iff.2 le_sup_left c.2)) (k s))).trans
      (a'.affine_lie_morphism_of_torsion_fixed _ _ (L.lie_compatible_of_small_range mul_106)).2.le).trans z⟩
  rw [defect_eq_dim_sub_of_is_least v.n1 b.n t, (b.affine_lie_morphism_of_torsion_fixed _ _ (L.lie_compatible_of_small_range g)).2, paired_quadratic_form_add h g]
  rw [i.2] at shifted_commutator_sandwich_eq_zero
  change SiegelGeometry.F.local_derivation_defect D.X 𝓕 D.is_subalgebra_orbit_image Z ≤ _ at shifted_commutator_sandwich_eq_zero
  omega

end finite_scale_index.WeightedAutomorphyFactor
