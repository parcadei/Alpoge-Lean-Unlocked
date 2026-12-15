import P.ContDiffClmApplyOfContDiff_M31260

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem ex_add_2 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, Complex.exp_add]
theorem ex_sum_eq_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]
theorem ex_nat_mul_2 (n : ℕ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; ring
theorem is_algebraic_of_subalgebra_inclusion {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t := by
  obtain ⟨P, hP, e⟩ := ht
  exact ⟨P.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hP,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact e⟩
theorem is_algebraic_of_mem_intermediate_field {E : Subfield ℂ} {t : ℂ} (h : t ∈ E) : IsAlgebraic E t := isAlgebraic_algebraMap (⟨t, h⟩ : E)
theorem map_rat_mem_of_inv_nat_mem {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ exists_bounded_conjugate_fields K x :=
  (le_sup_right : _ ≤ exists_bounded_conjugate_fields K x) (Subfield.subset_closure ⟨c₀, c, rfl⟩)
def exi_136 {κ : Type} (x : κ → ℂ) (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
theorem monomial_add_1 {κ : Type} (x : κ → ℂ) (β γ : κ →₀ ℕ) : exi_136 x (β + γ) = exi_136 x β * exi_136 x γ :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem monomial_sum_eq_prod {κ ι : Type} (x : κ → ℂ) (s : Finset ι) (f : ι → κ →₀ ℕ) : exi_136 x (∑ i ∈ s, f i) = ∏ i ∈ s, exi_136 x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exi_136]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, monomial_add_1, ih]
theorem map_matrix_coefficient {κ κ' : Type} (x : κ' → ℂ) (f : κ → κ') (β : κ →₀ ℕ) : exi_136 x (β.mapDomain f) = exi_136 (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem monomial_mul_negative_part {κ : Type} (x t : κ → ℂ) (β : κ →₀ ℕ) : exi_136 (fun k => x k * t k) β = exi_136 x β * exi_136 t β := by
  simp only [exi_136, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
theorem coefficient_ratio_mem_theta_field {M : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) (K : Subfield ℂ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    {β β' : is_admissible_complex_matrix g r M →₀ ℕ} (h : monomial_compatibility 𝔲 β β') : exi_136 (co M T) β / exi_136 (co M T) β' ∈ exists_bounded_conjugate_fields K (D.θ T) := by
  classical
  obtain ⟨γ, e, h0, hj⟩ := D.gen T hT {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, h, ⟨h.1.symm, fun S hS => (h.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨j, e1⟩ := hj β (by simp)
  obtain ⟨j', e2⟩ := hj β' (by simp)
  have n0 : exi_136 (co M T) γ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (h0 k hk)
  rw [← mul_div_mul_right _ _ n0, ← monomial_add_1, ← monomial_add_1, e1, e2, monomial_sum_eq_prod, monomial_sum_eq_prod, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => map_rat_mem_of_inv_nat_mem K (D.θ T) (j' i) (j i)
theorem reindex_monomial_relation {r' M : ℕ} {𝔲 : Sub r} {h_arg_533 : Sub r'} (f : is_admissible_complex_matrix g r M → is_admissible_complex_matrix g r' M)
    (hf : ∀ S' ∈ h_arg_533, ∃ S ∈ 𝔲, ∀ k, exi_110 (f k).1 ⬝ᵥ S' *ᵥ exi_110 (f k).1 = exi_110 k.1 ⬝ᵥ S *ᵥ exi_110 k.1)
    {β β' : is_admissible_complex_matrix g r M →₀ ℕ} (h : monomial_compatibility 𝔲 β β') : monomial_compatibility h_arg_533 (β.mapDomain f) (β'.mapDomain f) := by
  have dg : ∀ γ : is_admissible_complex_matrix g r M →₀ ℕ, (γ.mapDomain f).degree = γ.degree := fun γ =>
    Finsupp.sum_mapDomain_index (h := fun _ e => e) (fun _ => rfl) fun _ _ _ => rfl
  refine ⟨by rw [dg, dg, h.1], fun S' hS' => ?_⟩
  obtain ⟨S, hS, e⟩ := hf S' hS'
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring),
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  simp only [e]; exact h.2 S hS

section
variable {n : ℕ} {R : Type} [CommRing R] {A : Matrix (Fin r) (Fin (r + n)) R}
  (hA : ∀ i j, A i j = if Fin.castAdd n i = j then 1 else 0)
include hA
theorem projection_mul_vec_1 (x : Fin (r + n) → R) : A *ᵥ x = fun i => x (Fin.castAdd n i) := by
  ext i; simp [mulVec, dotProduct, hA]
theorem quadratic_form_initial_block (S : Matrix (Fin r) (Fin r) R) (x : Fin (r + n) → R) :
    x ⬝ᵥ (Aᵀ * S * A) *ᵥ x = (fun i => x (Fin.castAdd n i)) ⬝ᵥ S *ᵥ fun i => x (Fin.castAdd n i) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, projection_mul_vec_1 hA]
theorem projection_mul_transpose_eq_submatrix (Y : Matrix (Fin (r + n)) (Fin (r + n)) R) : A * Y * Aᵀ = Y.submatrix (Fin.castAdd n) (Fin.castAdd n) := by
  ext i j; simp [mul_apply, hA]
theorem mul_transpose_eq_one : A * Aᵀ = 1 := by
  have := projection_mul_transpose_eq_submatrix hA 1
  rwa [Matrix.mul_one, submatrix_one _ (Fin.castAdd_injective _ _)] at this
theorem orthogonal_conjugation_cancel (S : Matrix (Fin r) (Fin r) R) : A * (Aᵀ * S * A) * Aᵀ = S := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_transpose_eq_one hA, Matrix.one_mul, Matrix.mul_assoc, mul_transpose_eq_one hA, Matrix.mul_one]
end
theorem right_coordinate_apply (n : ℕ) (i : Fin r) (j) : adjoin_right_coordinate_eq_one r n i j = if Fin.castAdd n i = j then 1 else 0 := rfl
theorem coordinate_projection_apply (n : ℕ) (i : Fin r) (j) : exists_positive_trace_ratio (adjoin_right_coordinate_eq_one r n) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [exists_positive_trace_ratio, map_apply, right_coordinate_apply]; split_ifs <;> simp
theorem transpose_inclusion_apply (n : ℕ) (i : Fin r) (j) : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (adjoin_right_coordinate_eq_one r n)) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [exists_nonzero_twisted_power_sum, map_apply, coordinate_projection_apply]; split_ifs <;> simp
theorem cast_add_ne_nat_add_1 {n : ℕ} (i : Fin r) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd r j := by
  simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
theorem bounded_reduction_comp {n : ℕ} (o : analytic_index_space (r + n)) : ∃ o₁ : analytic_index_space r, ∀ i, exi_110 o (Fin.castAdd n i) = exi_110 o₁ i := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl⟩
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(a, b), h⟩, fun i => by simp [exi_110]⟩
    | right b => exact ⟨some ⟨(a, a), le_rfl⟩, fun i => by simp [exi_110, cast_add_ne_nat_add_1]⟩
  | right a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(b, b), le_rfl⟩, fun i => by simp [exi_110, cast_add_ne_nat_add_1]⟩
    | right b => exact ⟨none, fun i => by simp [exi_110, cast_add_ne_nat_add_1]⟩
theorem exists_reduction_factorization (n : ℕ) (o₁ : analytic_index_space r) : ∃ o : analytic_index_space (r + n), (∀ i, exi_110 o (Fin.castAdd n i) = exi_110 o₁ i) ∧
    ∀ j, exi_110 o (Fin.natAdd r j) = 0 := by
  rcases o₁ with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨some ⟨(Fin.castAdd n a, Fin.castAdd n b), h⟩, fun i => by simp [exi_110],
      fun j => by simp [exi_110, (cast_add_ne_nat_add_1 _ _).symm]⟩
theorem reduction_eq_zero_or_one (o : analytic_index_space r) (j : Fin r) : exi_110 o j = 0 ∨ exi_110 o j = 1 := by
  rcases o with _ | o
  · exact Or.inl rfl
  · simp only [exi_110, Option.elim]; split_ifs <;> simp

theorem elliptic_parameter_and_semisimple (l : ComplexMatrixIdentities) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r} (hS : S.IsSymm) :
    T + idempotent_glue_mul g S ∈ theta_coordinate_value_pow_four_transform g r ∧ local_component_lifting (T + idempotent_glue_mul g S) = local_component_lifting T ∧ elliptic_quotient_parameter (T + idempotent_glue_mul g S) = elliptic_quotient_parameter T ∧
      is_semisimple_ad_of_commuting (T + idempotent_glue_mul g S) = is_semisimple_ad_of_commuting T + S := by
  obtain ⟨-, a, -, b⟩ := (l.continuous_group_condition g r).1 T hT
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (l.continuous_group_condition g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T + S) (a.add hS)
  rw [b]; exact ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩
theorem pull_preserves_transform (l : ComplexMatrixIdentities) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    pull D T ∈ theta_coordinate_value_pow_four_transform g r' ∧ local_component_lifting (pull D T) = local_component_lifting T ∧ elliptic_quotient_parameter (pull D T) = elliptic_quotient_parameter T * exists_positive_trace_ratio D ∧
      is_semisimple_ad_of_commuting (pull D T) = (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))ᵀ * is_semisimple_ad_of_commuting T * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D) := by
  have a : (is_semisimple_ad_of_commuting T)ᵀ = is_semisimple_ad_of_commuting T := ((l.continuous_group_condition g r).1 T hT).2.1
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (l.continuous_group_condition g r').2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T * exists_positive_trace_ratio D) ((exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))ᵀ * is_semisimple_ad_of_commuting T * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio D))
    (by simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, a, Matrix.mul_assoc])
  exact ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩
theorem finite_relations_of_coordinate_agreement (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) {n M : ℕ} {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (w : Fin n → ℂ) {o : analytic_index_space (r + n)}
    {o₁ : analytic_index_space r} (h : ∀ i, exi_110 o (Fin.castAdd n i) = exi_110 o₁ i) (c : FiniteRelationWitnesses g M) : co M (exists_map_of_aeval_eq_zero_iff T w) (o, c) = co M T (o₁, c) *
      ∏ j, ex ((exi_110 o (Fin.natAdd r j) : ℂ) * (w j * exi_110 o (Fin.natAdd r j)) / 2) := by
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := pull_preserves_transform l (adjoin_right_coordinate_eq_one r n) hT
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := elliptic_parameter_and_semisimple l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) w))
  rw [exists_map_of_aeval_eq_zero_iff, (((evr_100 g (r + n)).1 _ c1).2.2.2 M (o, c)).1, (((evr_100 g r).1 _ hT).2.2.2 M (o₁, c)).1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul,
    ← mulVec_mulVec, projection_mul_vec_1 (coordinate_projection_apply n), add_mulVec, dotProduct_add, quadratic_form_initial_block (transpose_inclusion_apply n), add_div, ex_add_2, ← ex_sum_eq_prod, mul_assoc]
  simp only [h]
  congr 3
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, Finset.sum_div]

theorem le_normalizer_of_rational_blocks (l : ComplexMatrixIdentities) (𝔢 : Sub r) {A : upper_half_plane_relation (g + r) ℚ} (h : rational_block_condition A) : A ∈ (bounded_doubled_coordinates g 𝔢).normalizer := by
  obtain ⟨h1, c, hc⟩ := h
  obtain ⟨a, v, S, ha, -, rfl⟩ := ((l.scalar_field_condition g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => ?_
  obtain ⟨S', hS', rfl⟩ := ((l.scalar_field_condition g r).2.2.1 𝔢 y).1 hy
  refine ((l.scalar_field_condition g r).2.2.1 𝔢 _).2 ⟨(2 * c) • S', 𝔢.smul_mem _ hS', ?_⟩
  rw [Ring.lie_def, ((l.scalar_field_condition g r).1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [PlaceSpecialization])]
  simp [bilinear_operation_bound]
theorem first_factor_comparison {𝔲 h_arg_533 : Sub r} (h : 𝔲 ≤ h_arg_533) : bounded_doubled_coordinates g 𝔲 ≤ bounded_doubled_coordinates g h_arg_533 :=
  LieSubalgebra.lieSpan_mono fun _ ⟨S, a, b⟩ => ⟨S, h a, b⟩
theorem annihilator_bound_mono_2 {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {𝔩 h_arg_6425 : Lie (g + r)} (h : 𝔩 ≤ h_arg_6425) : exi_101 D 𝔩 ≤ exi_101 D h_arg_6425 :=
  LieSubalgebra.lieSpan_mono fun _ ⟨c, a, v, S, x, y⟩ => ⟨c, a, v, S, h x, y⟩

theorem linear_independent_log_lifts {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) {w : ℕ → Fin n → ℂ}
    (hw : ∀ k j, ex (w k j / 2) = κ j + k) : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  have key : ∀ (s : Finset (ℕ × Fin n)) (a : ℕ × Fin n → ℤ), ∑ i ∈ s, a i • w i.1 i.2 = 0 → ∀ i ∈ s, a i ≤ 0 := by
    intro s a e i hi
    by_contra hn
    have e1 : ∑ p ∈ s, ((a p).toNat : ℂ) * (w p.1 p.2 / 2) = ∑ p ∈ s, ((-a p).toNat : ℂ) * (w p.1 p.2 / 2) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← zero_div (2 : ℂ), ← e, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ((a p).toNat : ℂ) - ((-a p).toNat : ℂ) = a p := by exact_mod_cast Int.toNat_sub_toNat_neg (a p)
      rw [← sub_mul, this, zsmul_eq_mul]; ring
    have e2 := congrArg ex e1
    simp only [ex_sum_eq_prod, ex_nat_mul_2, hw] at e2
    have spe_100 : (∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (a p).toNat : MvPolynomial (Fin n) ℚ) =
        ∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (-a p).toNat :=
      algebraicIndependent_iff_injective_aeval.1 h (by simpa using e2)
    have finite_prime_condition_of_max_valuation_diff := congrArg (eval fun j => if j = i.2 then -(i.1 : ℚ) else 1) spe_100
    simp only [map_prod, map_pow, map_add, eval_X, eval_C] at finite_prime_condition_of_max_valuation_diff
    rw [Finset.prod_eq_zero hi (by simp; omega)] at finite_prime_condition_of_max_valuation_diff
    refine Finset.prod_ne_zero_iff.2 (fun p _ => ?_) finite_prime_condition_of_max_valuation_diff.symm
    by_cases hp : p = i
    · rw [hp, show (-a i).toNat = 0 by omega, pow_zero]; exact one_ne_zero
    refine pow_ne_zero _ ?_
    split_ifs with h2
    · intro h3
      have : (p.1 : ℚ) = i.1 := by linarith
      exact hp (Prod.ext (by exact_mod_cast this) h2)
    · positivity
  intro s a e i hi
  have h1 := key s a e i hi
  have h2 := key s (-a) (by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, e, neg_zero]) i hi
  simp only [Pi.neg_apply] at h2
  omega

theorem witt_transform_of_linear_independent (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {n : ℕ} {X' : WittCoordinateLift (g + r)} (hX : X' ∈ theta_coordinate_value_pow_four_transform g r) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (E : Fin n → IteratedIdealBounds r ℚ) {w : ℕ → Fin n → ℂ} (hw : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2)
    (hs : ∀ k, (∑ j, w k j • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (E j))).IsSymm) :
    ∃ k, bounded_doubled_coordinates g (Submodule.span ℚ (Set.range E)) ≤ witt_lie_lift 𝔲 (X' + idempotent_glue_mul g (∑ j, w k j • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (E j)))) := by
  by_contra hn
  simp only [not_exists] at hn
  let U : Set ℂ := insert 1 (Set.range (fun p : Fin r × Fin r => is_semisimple_ad_of_commuting X' p.1 p.2) ∪
    Set.range fun p : power_series_order_ideal g × Fin r => (elliptic_quotient_parameter X' p.1 p.2 : ℂ))
  have fU : U.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert 1
  have key : ∀ k, ∃ β : Fin n → ℚ, β ≠ 0 ∧ ∑ j, β j • w k j ∈ Submodule.span ℚ U := fun k => by
    obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := elliptic_parameter_and_semisimple l hX (hs k)
    have hk := hn k
    generalize X' + idempotent_glue_mul g (∑ j, w k j • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (E j))) = X at c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation hk
    obtain ⟨v₀, s₀, hs₀, hw₀⟩ := (l.analytic_continuity_19 g r X c1).1
    have exists_coordinate_slice_degree_lt_three : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 v₀ s₀) := (((l.group_field_condition g r).1 ℚ).1 _).2 ⟨1, one_mem _, v₀, s₀, hs₀, rfl⟩
    obtain ⟨-, t1, t2, -⟩ := l.analytic_matrix_condition_3 g r _ exists_coordinate_slice_degree_lt_three
    have m1 := ((l.analytic_matrix_condition_20 g r X c1).2.2.2 _ exists_coordinate_slice_degree_lt_three).1
    have A1 := (((l.module_condition_1 g r).2.2 _ m1).2.2.2.2.2 𝔲 hu).1
    have tez_100 : quotient_curve_label g r ∈ witt_lie_lift 𝔲 (upper_half_plane_action (rel_index_bound_and_finite_cover 1 v₀ s₀) X) := (le_sup_left : _ ≤ witt_lie_lift 𝔲 _) hw₀
    obtain ⟨exi_200, le, eq, -⟩ := (l.analytic_continuity_19 g r _ m1).2.2.1 _ A1.2.1 (LieSubalgebra.le_normalizer _ tez_100)
    have cont_diff_at_smul_fderiv_apply := (((l.analytic_continuity_19 g r _ m1).2.1 _ _ _ exi_200).1.1 (eq tez_100 ▸ A1)).2.2
    obtain ⟨j₀, hj⟩ : ∃ j, E j ∉ ana_101 (witt_lie_lift 𝔲 (upper_half_plane_action (rel_index_bound_and_finite_cover 1 v₀ s₀) X)) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      refine hk fun A hA => (t2 𝔲 X c1 A).2 (le ?_)
      obtain ⟨S, hS, e⟩ := ((l.scalar_field_condition g r).2.2.1 _ _).1 ((t1 _ A).1 hA)
      exact LieSubalgebra.subset_lieSpan ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S,
        Submodule.span_le.2 (Set.range_subset_iff.2 hc) hS, e⟩
    obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hj
    let Λ : WittCoordinateLift r →ₗ[ℂ] ℂ := ∑ a, ∑ b, (f (single a b 1) : ℂ) • Matrix.entryLinearMap ℂ ℂ a b
    have h_loc_20432 : ∀ Y, Λ Y = ∑ a, ∑ b, f (single a b 1) • Y a b := fun Y => by
      simp [Λ, LinearMap.sum_apply, Rat.smul_def]
    have h_loc_22137 : ∀ S : IteratedIdealBounds r ℚ, Λ (S.map (Rat.cast : ℚ → ℂ)) = f S := fun S => by
      conv_rhs => rw [matrix_eq_sum_single S]
      simp only [h_loc_20432, map_sum, map_apply, Rat.smul_def]
      push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show single a b (S a b) = S a b • single a b (1 : ℚ) by simp, map_smul, smul_eq_mul]; push_cast; ring
    have aeval_eq_zero_iff_of_prime_relation : ∀ S : IteratedIdealBounds r ℚ, exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S) = S.map (Rat.cast : ℚ → ℂ) := fun S => by ext; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio]
    have z : Λ (is_semisimple_ad_of_commuting (upper_half_plane_action (rel_index_bound_and_finite_cover 1 v₀ s₀) X)) = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker Λ)).2 ?_ cont_diff_at_smul_fderiv_apply
      rintro _ ⟨S, hS, rfl⟩
      have : f S = 0 := f2 hS
      simp [h_loc_22137, this]
    obtain ⟨x1, deformed_anticommutator, -⟩ := (l.continuous_group_condition g r).1 X c1
    have cubic_parameter_bound := ((l.continuous_group_condition g r).2.1 (local_component_lifting X) c1.2 (elliptic_quotient_parameter X) (is_semisimple_ad_of_commuting X) deformed_anticommutator).2.2.2.2 1 (one_mem _) v₀ s₀ hs₀
    have h_loc_9356 : toR (1 : upper_half_plane_relation g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
    rw [x1, ((G.f.matrix_nondegenerate g).2.2.1 _).1, h_loc_9356, Matrix.one_mul] at cubic_parameter_bound
    have auxiliary_polynomial_substitution_1 : (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s₀ + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio v₀) (elliptic_quotient_parameter X))).IsSymm :=
      ((hs₀.map _).add ((((l.scalar_field_condition g r).1 ℝ 0 0 0 0 0 (exists_positive_trace_ratio v₀) (elliptic_quotient_parameter X) 0 0).2.2.2.1).smul _)).map _
    rw [cubic_parameter_bound, ((l.continuous_group_condition g r).2.1 (local_component_lifting X) c1.2 _ _ (deformed_anticommutator.add auxiliary_polynomial_substitution_1)).2.2.2.1, integer_ring_criterion_of_saturation, curve_point_vanishing_of_fiber_hypotheses, map_add, map_add, map_sum] at z
    refine ⟨fun j => f (E j), fun h => f1 (congrFun h j₀), ?_⟩
    have e : ∑ j, f (E j) • w k j = -(Λ (is_semisimple_ad_of_commuting X') + Λ (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s₀ + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio v₀) (elliptic_quotient_parameter X')))) := by
      simp only [map_smul, aeval_eq_zero_iff_of_prime_relation, h_loc_22137, smul_eq_mul] at z
      simp only [Rat.smul_def, mul_comm _ (w k _)]
      linear_combination z
    have wed_100 : ∀ (q : ℚ) i b, ((q : ℂ) * (elliptic_quotient_parameter X' i b : ℂ)) ∈ Submodule.span ℚ U := fun q i b => by
      rw [← Rat.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr ⟨(i, b), rfl⟩)))
    have blo_104 : J (Fin g) ℝ = exists_positive_trace_ratio (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [exists_positive_trace_ratio, J, one_apply, apply_ite]
    rw [e, h_loc_20432, h_loc_20432]
    refine neg_mem (add_mem (sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr (Or.inl ⟨(a, b), rfl⟩)))) (sum_mem fun a _ => sum_mem fun b _ =>
        Submodule.smul_mem _ _ ?_))
    have e2 : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s₀ + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio v₀) (elliptic_quotient_parameter X')) a b = s₀ a b • (1 : ℂ) +
        (∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ j b : ℚ) : ℂ) * (elliptic_quotient_parameter X' i a : ℂ) -
          ∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ i a : ℚ) : ℂ) * (elliptic_quotient_parameter X' j b : ℂ)) := by
      simp only [exists_nonzero_twisted_power_sum, bilinear_operation_bound, blo_104, exists_positive_trace_ratio, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_apply,
        transpose_apply, smul_eq_mul, Rat.smul_def, Finset.sum_mul, mul_sub, Finset.mul_sum]
      push_cast
      congr 2
      · ring
      all_goals exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (sub_mem (sum_mem fun _ _ => sum_mem fun _ _ => wed_100 _ _ _) (sum_mem fun _ _ => sum_mem fun _ _ => wed_100 _ _ _))
  choose β evr_100 blm_100 using key
  have li : LinearIndependent ℚ fun k => ∑ j, β k j • w k j := by
    rw [linearIndependent_iff'] at hw ⊢
    intro s a e k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (evr_100 k)
    have := hw (s ×ˢ Finset.univ) (fun p => a p.1 * β p.1 p.2) (by
      rw [Finset.sum_product, ← e]
      simp only [Finset.smul_sum, mul_smul]) (k, j) (by simp [hk])
    exact (mul_eq_zero.1 this).resolve_right hj
  have := fU.to_subtype
  have := LinearIndependent.finite_of_le_span_finite _ li U (Set.range_subset_iff.2 blm_100)
  exact not_finite ℕ
end is_admissible_matrix
