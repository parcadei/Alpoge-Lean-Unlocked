module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M30984
public import P.IsAlgebraicOfPolynomialRelation_M18057

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis

section com_120
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def realizes_level_measure (N : Sig_100 M) (e : lattice_automorphism_subgroup (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.transform_submodule (N.fif_100 f)) = (e.1 S).transform_submodule (N.fif_100 f)

namespace realizes_level_measure
variable {N : Sig_100 M} {e e' : lattice_automorphism_subgroup (M.Sub Unit)}
theorem tendsto_of_flat_valuation_transfer : realizes_level_measure N 1 :=
  fun _ _ => rfl
theorem mul (h : realizes_level_measure N e) (h' : realizes_level_measure N e') : realizes_level_measure N (e * e') :=
  fun f S => (congrArg e.1 (h' f S)).trans (h f _)
theorem witt_filtration_finset_prod {l : List (lattice_automorphism_subgroup (M.Sub Unit))} (h : ∀ e ∈ l, realizes_level_measure N e) : realizes_level_measure N l.prod :=
  List.prod_induction _ (fun _ _ => mul) tendsto_of_flat_valuation_transfer h
theorem exists_adjoin_coeffs_of_valuation_cover {u : (Moc_101 M)ˣ} (h : N.com_120 u.1) : realizes_level_measure N (unit_action_hom u) :=
  fun f S => by
    change (S.transform_submodule _).transform_submodule u.1 = (S.transform_submodule u.1).transform_submodule _
    rw [← int_102.Sub.transform_submodule_mul, ← int_102.Sub.transform_submodule_mul, (h f).eq]
theorem matrix_norm_scaling_smul (h : realizes_level_measure N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : MatrixNormScaling (N.fif_100 f) x y c) :
    MatrixNormScaling (N.fif_100 f) (e • x) (e • y) c :=
  fun a => by
    rw [lattice_automorphism_subgroup.smul_step_bounds, lattice_automorphism_subgroup.smul_step_bounds, ← h]
    exact e.1.monotone (s a)
theorem unit_action_torus_commute (h : realizes_level_measure N e) (p D : ℕ) (t : Kˣ) :
    e * unit_action_hom (N.tor p D t) = unit_action_hom (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end realizes_level_measure

theorem signed_level_condition.signed_level_condition_smul {N : Sig_100 M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : signed_level_condition N p y)
    {e : ℕ → ι → lattice_automorphism_subgroup (M.Sub Unit)}
    (he : ∀ D i, realizes_level_measure N (e D i)) : signed_level_condition N p fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i f hf hp => (he D i).matrix_norm_scaling_smul (hD i f hf hp)
end com_120

section valuation_tower_compatibility_4
variable {p m : ℕ}
theorem fiber_relation_update {k : ℕ →₀ ℤ} {a : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    fiber_exponent_relation (update_index_pair a u) k k :=
  update_preserves_fiber_exponents (mem_weight_space_iff_support.2 fun l hl => by
    by_cases e : l = a
    · rw [e, Finsupp.erase_same]
    · rw [Finsupp.erase_ne e]
      exact not_not.1 fun hu => hl (h l e hu))
theorem update_index_mul {a : ℕ} (ha : a ≠ 0) {w : weighted_polynomial_submodule_of_lattice_pairs p m} (hw : w 0 = 0) (u : weighted_polynomial_submodule_of_lattice_pairs p m) :
    update_index_pair a w * update_index_pair 0 u = update_index_pair 0 (u + u a • w.erase a) * update_index_pair a w :=
  Subtype.ext (LinearEquiv.ext fun v => Finsupp.ext fun l => by
    change ((update_index_pair a w).1 ((update_index_pair 0 u).1 v)) l = ((update_index_pair 0 _).1 ((update_index_pair a w).1 v)) l
    simp only [transvection_apply_1, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply, smul_eq_mul]
    split_ifs <;> simp_all <;> ring)
theorem linearized_chart_bound_1 (v : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_bound_condition (map_aeval_eq_zero_of_ker_le v) :=
  .inl (Submodule.fg_span_singleton _)
theorem linearized_chart_lie_equations (k : ℕ →₀ ℤ) (a : ℕ) : finsupp_integer_weight_compatibility k (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
  integer_weight_of_coefficient_bounds ((Submodule.span_singleton_le_iff_mem _ _).2
    (mem_weight_space_iff_support.2 fun l hl => Finsupp.single_eq_of_ne fun e => hl (by rw [e])))
end valuation_tower_compatibility_4

variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

namespace EquivariantPrimeFamily
theorem fixed_level_set_realizes_measure {g : fib_100 p m} {N : Sig_100 Ω} (h : X.translate_level_set g N = N) : realizes_level_measure N (X.a g) :=
  fun f S => by
    change (X.act.hom g).app Unit (S.transform_submodule _) = ((X.act.hom g).app Unit S).transform_submodule _
    rw [transform_submodule_naturality, N.fil_100 (X.act.action_measure_preserving g), show N.map (X.act.action_measure_preserving g) = N from h]
theorem weight_of_constant_support {k : ℕ →₀ ℤ} {a : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a)
    (D : ℕ) (t : padic_matrix_set_transform p) :
    realizes_level_measure (X.sq_box_card_le_pow k) (X.recursive_weight_bound a u D t) := by
  unfold recursive_weight_bound
  split
  · exact realizes_level_measure.tendsto_of_flat_valuation_transfer
  · exact ((realizes_level_measure.exists_adjoin_coeffs_of_valuation_cover (X.finite_family_matrix_compatible k _ _).exi_104).mul (X.fixed_level_set_realizes_measure (X.translate_level_set_eq (fiber_relation_update h)))).mul
      (realizes_level_measure.exists_adjoin_coeffs_of_valuation_cover (X.finite_family_matrix_compatible k _ _))
theorem invariant_realizes_level_measure {k : ℕ →₀ ℤ} {𝔴 : prime_power_coordinate_family p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0)
    (D : ℕ) (i : ι) :
    realizes_level_measure (X.sq_box_card_le_pow k) (X.invariant_eq_prod_one_sub_sq 𝔴 D i) := by
  unfold invariant_eq_prod_one_sub_sq exists_simultaneous_valuation_decomposition prime_power_coordinate_family.at
  refine realizes_level_measure.witt_filtration_finset_prod fun e he => ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.weight_of_constant_support (h x hx) D _
theorem linearized_chart_action_eq (k : ℕ →₀ ℤ) (a D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    unit_action_hom ((X.sq_box_card_le_pow k).tor p D t) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) :=
  uni_112 fun c => Sig_100.sta_104 (X.weighted_matrix_condition_of_integer_weight (linearized_chart_bound_1 _) (linearized_chart_lie_equations k a) c) _

theorem invariant_product_cons (x : weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)) (𝔴 : prime_power_coordinate_family p m ι) (D : ℕ) (i : ι) :
    X.invariant_eq_prod_one_sub_sq (x :: 𝔴) D i = X.recursive_weight_bound 0 x.1 D (x.2 i) * X.invariant_eq_prod_one_sub_sq 𝔴 D i := by simp [invariant_eq_prod_one_sub_sq, exists_simultaneous_valuation_decomposition, prime_power_coordinate_family.at]
theorem eval_eq_sum_support_1 (𝔴 : prime_power_coordinate_family p m ι) (D : ℕ) (i : ι) : X.bounded_comparison_of_total_degree 𝔴 D i = X.invariant_eq_prod_one_sub_sq 𝔴 D i • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := rfl
theorem degree_comparison_cons (x : weighted_polynomial_submodule_of_lattice_pairs p m × (ι → padic_matrix_set_transform p)) (𝔴 : prime_power_coordinate_family p m ι) (D : ℕ) (i : ι) :
    X.bounded_comparison_of_total_degree (x :: 𝔴) D i = X.recursive_weight_bound 0 x.1 D (x.2 i) • X.bounded_comparison_of_total_degree 𝔴 D i :=
  (by rw [eval_eq_sum_support_1, eval_eq_sum_support_1, invariant_product_cons, mul_smul])
theorem word_scalar_transform (𝔴 : prime_power_coordinate_family p m ι) (r : ι → (padic_matrix_set_transform p)ˣ) (D : ℕ) (i : ι) :
    unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (r i))⁻¹ * X.invariant_eq_prod_one_sub_sq 𝔴 D i * unit_action_hom ((X.padic_value_prime_zpow 0).tor p D (r i)) =
      X.invariant_eq_prod_one_sub_sq (𝔴.map fun x => (x.1, (fun i => (r i : padic_matrix_set_transform p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [invariant_eq_prod_one_sub_sq, exists_simultaneous_valuation_decomposition, prime_power_coordinate_family.at]
  | cons x 𝔴 ih =>
    simp only [List.map_cons, invariant_product_cons, Pi.mul_apply]
    rw [← ih, ← torus_recursive_weight_mul]
    simp only [map_inv, mul_assoc, mul_inv_cancel_left]
theorem distinct_index_update_coeff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : padic_matrix_set_transform p) :
    X.a (update_index_pair a (lie_preservation_equations b)) * X.recursive_weight_bound 0 u D t = X.recursive_weight_bound 0 (u + u a • lie_preservation_equations b) D t * X.a (update_index_pair a (lie_preservation_equations b)) := by
  have hS : realizes_level_measure (X.padic_value_prime_zpow 0) (X.a (update_index_pair a (lie_preservation_equations b))) := X.fixed_level_set_realizes_measure (X.translate_level_set_eq (fiber_relation_update fun l _ hl => by
    have hlb : l = b := not_not.1 fun e => hl (Finsupp.single_eq_of_ne e)
    rw [hlb, Finsupp.single_eq_of_ne hb, Finsupp.single_eq_of_ne ha]))
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [recursive_weight_bound_zero, recursive_weight_bound_zero, mul_one, one_mul]
  have h1 := hS.unit_action_torus_commute p D t⁻¹
  rw [map_inv] at h1
  have h_loc_20222 : X.a (update_index_pair a (lie_preservation_equations b)) * X.a (update_index_pair 0 u) =
      X.a (update_index_pair 0 (u + u a • lie_preservation_equations b)) * X.a (update_index_pair a (lie_preservation_equations b)) := by
    rw [← map_mul, ← map_mul, update_index_mul ha (Finsupp.single_eq_of_ne hb.symm) u,
      Finsupp.erase_single_ne hab]
  rw [recursive_weight_bound, recursive_weight_bound, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
    ← mul_assoc, ← mul_assoc, h1]
  simp only [mul_assoc]
  rw [← mul_assoc (X.a (update_index_pair a (lie_preservation_equations b))) (X.a (update_index_pair 0 u)), h_loc_20222]
  simp only [mul_assoc, hS.unit_action_torus_commute p D t]
open Classical in
theorem word_expansion_eq_flat_map {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → padic_matrix_set_transform p) (𝔴 : prime_power_coordinate_family p m ι)
    (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (update_index_pair a (lie_preservation_equations b))) • X.bounded_comparison_of_total_degree 𝔴 D i =
      X.bounded_comparison_of_total_degree (𝔴.flatMap fun x => [x, (x.1 a • lie_preservation_equations b,
        (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, coordinate_chart_zero]
    split_ifs
    · exact one_smul _ _
    · rw [X.smul_zeta_eq _ (linearized_chart_bound_1 _), linearized_chart_equivariant, update_preserves_other_lie_equations _ ha.symm]
  | cons x 𝔴 ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, degree_comparison_cons, ← ih, Pi.mul_apply]
    by_cases hs : s i = 0
    · simp only [hs, if_true, zero_mul, recursive_weight_bound_zero, one_smul]
    · simp only [hs, if_false, one_mul]
      conv_lhs => rw [smul_smul, X.distinct_index_update_coeff ha hb hab, X.recursive_weight_add, mul_smul, mul_smul]
end EquivariantPrimeFamily

end Ari_102.Pri_101
