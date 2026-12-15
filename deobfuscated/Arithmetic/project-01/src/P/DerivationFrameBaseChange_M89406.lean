import P.FgAdjoinAndIsTranscendenceBasis_M14025
import P.ExistsBoundedAnnihilatorOfAeval_M11868
import P.ErdosSzemerediConjecture_M99711
set_option autoImplicit false

namespace AlgebraicCoordinates_1.C
open E291425 MvPolynomial NumberFieldPolynomials_1
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def weighted_norm_bound (K : Type) [Field K] (de B : ℕ) : Prop :=
  ∀ (f : HomogeneousBinaryMap K de) (T : Finset (Option K)), (∀ x ∈ T, binary_map_point_condition f x) → T.card ≤ B
omit [NumberField K] in
theorem adjoin_embedding_of_generators {de B : ℕ} (pp : weighted_norm_bound K de B) (f : HomogeneousBinaryMap K de) {A : Set (Option K)} (hA : A.Finite)
    (h : ∀ x ∈ A, ∃ x' ∈ A, ∃ c : K, f.arithmeticAction_1 (derivation_embedding_entry_1 x) = c • derivation_embedding_entry_1 x') (V : Finset (padic_matrix_set_transform K))
    (hV : ∀ c ∈ V, ∃ a, some a ∈ A ∧ algebraMap K _ a = c) : V.card ≤ B := by
  classical
  choose! g g1 c g2 using h
  have c0 : ∀ x ∈ A, c x ≠ 0 := fun x hx e => by
    have h1 := g2 x hx
    rw [e, zero_smul] at h1
    have h2 : ∀ F, eval (derivation_embedding_entry_1 x) F = 0 → aeval (up (derivation_embedding_entry_1 x)) F = 0 := fun F s =>
      (alg_hom_aeval (Algebra.ofId K (padic_matrix_set_transform K)) _ F).symm.trans ((map_eq_zero _).2 s)
    refine (f.eq_zero_of_residue_pairings (up (derivation_embedding_entry_1 x)) fun s => ?_).elim (· (h2 _ (congrFun h1 0))) (· (h2 _ (congrFun h1 1)))
    rcases x with _ | x
    exacts [one_ne_zero ((map_eq_zero _).1 (congrFun s 0)), one_ne_zero ((map_eq_zero _).1 (congrFun s 1))]
  have it : ∀ x ∈ A, ∀ n, g^[n] x ∈ A ∧ ∃ s : K, s ≠ 0 ∧ f.arithmeticAction_1^[n] (derivation_embedding_entry_1 x) = s • derivation_embedding_entry_1 (g^[n] x) := by
    intro x hx n
    induction n with
    | zero => exact ⟨hx, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨a, s, s0, e⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      refine ⟨g1 _ a, s ^ de * c _, mul_ne_zero (pow_ne_zero _ s0) (c0 _ a), ?_⟩
      rw [mul_smul, ← g2 _ a]
      exact _root_.funext (Fin.forall_fin_two.2 ⟨aeval_smul_of_homogeneous_3 f.first_coordinate_spec s _, aeval_smul_of_homogeneous_3 f.second_coordinate_spec s _⟩)
  choose! a a1 a2 using hV
  rw [← Finset.card_image_of_injOn (f := fun c => some (a c)) (s := V) fun c hc c' hc' e => by
    rw [← a2 c hc, Option.some.inj e, a2 c' hc']]
  refine pp f _ fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨m, n, lt, e⟩ := hA.exists_lt_map_eq_of_forall_mem fun n => (it _ (a1 b hb) n).1
  obtain ⟨s, s0, e1⟩ := (it _ (a1 b hb) m).2
  obtain ⟨t, t0, e2⟩ := (it _ (a1 b hb) n).2
  exact ⟨m, n, lt, t * s⁻¹, mul_ne_zero t0 (inv_ne_zero s0), by rw [e1, e2, e, mul_smul, inv_smul_smul₀ s0]⟩

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
theorem exists_minimal_pole (P : WittCoordinateLift k 2) (O : Place_1 k P.Φ) : ∃ x, MinimalPole O x :=
  let ⟨_, h⟩ := exists_place_not_mem_finset {O}
  (coordinate_pow_mem_of_homogeneous_system P (Finset.notMem_singleton.1 h)).imp fun _ e => e.1
theorem exists_equivariant_map_neg_valuation (P : WittCoordinateLift k 2) (O : Place_1 k P.Φ) (l : ℕ) (h : 1 - (l : ℤ) < exists_bounded_eliminant_of_invariant_family k P.Φ) : ∃ a, EquivariantDomainMap O a ∧ O.valuation_pow_degree_le_of_total_degree_le a = -l :=
  let ⟨_, hx⟩ := exists_minimal_pole P O
  by_contra fun n => (field_tower_derivation_property_of_uniformity hx fun a _ r e => n ⟨a, r, e⟩).not_gt h
def analytic_function_subring (P : WittCoordinateLift k 2) : Prop := ∀ (O : Place_1 k P.Φ) a, EquivariantDomainMap O a → O.valuation_pow_degree_le_of_total_degree_le a ≠ -1
theorem eliminant_degree_eq_two {P : WittCoordinateLift k 2} (h : ¬ analytic_function_subring P) : exists_bounded_eliminant_of_invariant_family k P.Φ = 2 := by
  by_contra n
  exact h fun O a r e => n (eliminant_eq_two_of_simple_pole ⟨r, by omega, fun _ _ _ => by omega⟩ e)
theorem exists_minimal_simple_pole {P : WittCoordinateLift k 2} (h : ¬ analytic_function_subring P) (O : Place_1 k P.Φ) : ∃ x, MinimalPole O x ∧ O.valuation_pow_degree_le_of_total_degree_le x = -1 :=
  let ⟨a, r, e⟩ := exists_equivariant_map_neg_valuation P O 1 (by rw [eliminant_degree_eq_two h]; norm_num)
  ⟨a, ⟨r, by omega, fun _ _ _ => by omega⟩, e⟩
theorem exists_unit_prescribed_valuations {P : WittCoordinateLift k 2} (h : ¬ analytic_function_subring P) {v₀ v₁ : Place_1 k P.Φ} (ne : v₀ ≠ v₁) : ∃ u, MinimalPole v₁ u ∧ v₁.valuation_pow_degree_le_of_total_degree_le u = -1 ∧
    v₀.valuation_pow_degree_le_of_total_degree_le u = 1 ∧ ∀ v, v ≠ v₀ → v ≠ v₁ → v.valuation_pow_degree_le_of_total_degree_le u = 0 := by
  classical
  obtain ⟨x, h1, h2⟩ := exists_minimal_simple_pole h v₁
  obtain ⟨c, hc⟩ := v₀.valuation_specialization_of_injective (h1.reg _ ne)
  obtain ⟨a1, a2, a0⟩ := h1.fg_adjoin_and_is_transcendence_basis c
  obtain ⟨T, t1, t2⟩ := exists_finset_covering_complex_roots (k := k) (x - algebraMap k _ c)
  rw [v₀.domain_condition_iff_valuation_le a0] at hc
  rw [a1.reg.map_ne_zero_and_degree_eq, a2, h2] at t2
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v₀).2 hc)
  refine ⟨_, a1, a2.trans h2, by omega, fun v b b' => ((domain_iff_le_exponent v le_rfl).1 (a1.reg v b')).eq_or_lt.elim Eq.symm fun l => ?_⟩
  have := Finset.add_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 l) ((t1 v₀).2 hc) b
  omega
theorem weierstrass_pole_criterion {P : WittCoordinateLift k 2} (n : analytic_function_subring P) {O : Place_1 k P.Φ} {x y : P.Φ} {p q r : k} (hx : MinimalPole O x) (h2 : O.valuation_pow_degree_le_of_total_degree_le x = -2)
    (h3 : O.valuation_pow_degree_le_of_total_degree_le y = -3) (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (a : k)
    (map_zeta_ratio_inv_action : a ^ 3 + p * a ^ 2 + q * a + r = 0) : 3 * a ^ 2 + 2 * p * a + q ≠ 0 := fun determinant_product_equations_of_fintype => by
  have frame_residual : y ≠ 0 := fun e => by simp [e] at h3
  have rational_matrix_subspace_power_bounds := congrArg (algebraMap k P.Φ) map_zeta_ratio_inv_action
  have polynomial_identity_property_1 := congrArg (algebraMap k P.Φ) determinant_product_equations_of_fintype
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at rational_matrix_subspace_power_bounds polynomial_identity_property_1
  obtain ⟨-, log_product_ratio_le_matrix_bound, first_variable_not_mem_ideal⟩ := hx.fg_adjoin_and_is_transcendence_basis a
  have id : (y / (x - algebraMap k P.Φ a)) ^ 2 = x - algebraMap k P.Φ (-p - 2 * a) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 first_variable_not_mem_ideal)]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    linear_combination e + rational_matrix_subspace_power_bounds + (x - algebraMap k P.Φ a) * polynomial_identity_property_1
  refine n O (y / (x - algebraMap k P.Φ a)) (fun u hu => (domain_iff_le_exponent u le_rfl).2 ?_) (by rw [O.ord_div frame_residual first_variable_not_mem_ideal]; omega)
  have := (domain_iff_le_exponent u le_rfl).1 ((hx.fg_adjoin_and_is_transcendence_basis (-p - 2 * a)).1.reg u hu)
  rw [← id, u.valuation_exponent_pow] at this
  omega
theorem exists_preimage_of_mem_field_range {Φ : Type} [Field Φ] [Algebra k Φ] [IsCurveFunctionField k Φ] {a b : Φ} (O : Place_1 k Φ) (a0 : a ≠ 0) (exi_122 : b ≠ 0)
    (h : ∀ v, v ≠ O → v.valuation_pow_degree_le_of_total_degree_le a = v.valuation_pow_degree_le_of_total_degree_le b) : ∃ c : k, c ≠ 0 ∧ a = algebraMap k Φ c * b := by
  have h1 : EquivariantDomainMap O (a / b) := fun v wed_100 => (domain_iff_le_exponent v le_rfl).2 (by rw [v.ord_div a0 exi_122, h v wed_100, sub_self])
  have h2 := EquivariantDomainMap.le (O := O) (a := b / a) fun v wed_100 => (domain_iff_le_exponent v le_rfl).2 (by rw [v.ord_div exi_122 a0, h v wed_100, sub_self])
  obtain ⟨c, e⟩ := h1.const (by rw [O.ord_div exi_122 a0] at h2; rw [O.ord_div a0 exi_122]; omega)
  exact ⟨c, fun s => div_ne_zero a0 exi_122 (by rw [e, s, map_zero]), by rw [← e, div_mul_cancel₀ _ exi_122]⟩
end

variable {P P' : WittCoordinateLift (padic_matrix_set_transform K) 2} {f : E291425.DifferentialLieComparison (padic_matrix_set_transform K) 2}
theorem bou_100.derivation_frame_base_change {O : Place_1 (padic_matrix_set_transform K) P.Φ} (hO : bou_100 P O) {σ : padic_matrix_set_transform K ≃ₐ[K] padic_matrix_set_transform K} {τ : P.Φ →+* P.Φ} (t : CompatibleLevelOperators P σ τ) {y : P.Φ}
    (h : EquivariantDomainMap O y) : EquivariantDomainMap O (τ y) := fun v wed_100 => h (t.exi_101 v) fun e => wed_100 (Place_1.eq_of_le_of_coatom fun u hu => by
  obtain ⟨u, rfl⟩ := t.surjective_aeval_of_presentation_equiv u
  rw [hO.finrank_le_sum_local_contributions t, ← e]
  exact hu)

theorem pole_orders_two_three_relation (d : HasBoundedRelationComplexity P') (n' : analytic_function_subring P') {O : Place_1 (padic_matrix_set_transform K) P'.Φ} {x y : P'.Φ} {p q r : padic_matrix_set_transform K} (reindex_cast_complex : bou_100 P' O)
    (hx : WeightedAutomorphyFactor P' O x) (h2 : O.valuation_pow_degree_le_of_total_degree_le x = -2) (hy : EquivariantDomainMap O y) (h3 : O.valuation_pow_degree_le_of_total_degree_le y = -3)
    (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (σ : padic_matrix_set_transform K ≃ₐ[K] padic_matrix_set_transform K) :
    σ p - p = 0 ∧ σ q - q = 0 ∧ σ r - r = 0 := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have frame_residual : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨τ, t⟩ := d σ
  have e' := congrArg τ e
  simp only [map_add, map_mul, map_pow, t.1, hx.2 σ τ t] at e'
  have shifted_commutator_sandwich_eq_zero : (τ y - y) * (τ y + y) = algebraMap _ _ (σ p - p) * x ^ 2 + ((σ q - q) • x + algebraMap _ _ (σ r - r)) := by
    simp only [Algebra.smul_def, map_sub]
    linear_combination e' - e
  generalize σ p - p = p', σ q - q = q', σ r - r = r' at shifted_commutator_sandwich_eq_zero
  have mul_106 : O.domain_vector_condition (q' • x + algebraMap _ _ r') (-2) := ((h2 ▸ O.valuation_exponent_spec_1 x).smul q').add ((O.constant_regular_at_place r').mono (by omega))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : p' ≠ 0 → O.valuation_pow_degree_le_of_total_degree_le ((τ y - y) * (τ y + y)) = -4 := fun s => by
    have s1 := O.valuation_exponent_mul ((map_ne_zero (algebraMap _ P'.Φ)).2 s) (pow_ne_zero 2 x0)
    rw [O.order_constant_eq_zero, O.valuation_exponent_pow, h2] at s1
    rw [shifted_commutator_sandwich_eq_zero, (valuation_exponent_add_eq_left (mul_ne_zero ((map_ne_zero _).2 s) (pow_ne_zero 2 x0)) (mul_106.mono (by omega))).2]
    omega
  have scaled_product_le_scaled_sq : (τ y - y) * (τ y + y) = 0 := by_contra fun s => by
    have r1 : EquivariantDomainMap O (τ y - y) := fun v wed_100 => (reindex_cast_complex.derivation_frame_base_change t hy v wed_100).fg_adjoin_and_is_transcendence_basis (hy v wed_100)
    have r2 : EquivariantDomainMap O (τ y + y) := fun v wed_100 => (reindex_cast_complex.derivation_frame_base_change t hy v wed_100).add (hy v wed_100)
    have symmetric_shear_conjugation : O.domain_vector_condition y (-3) := h3 ▸ O.valuation_exponent_spec_1 y
    have g1 := (domain_iff_le_exponent O (by omega)).1 (((reindex_cast_complex.finrank_le_sum_local_contributions t _ _).2 symmetric_shear_conjugation).fg_adjoin_and_is_transcendence_basis symmetric_shear_conjugation)
    have g2 := (domain_iff_le_exponent O (by omega)).1 (((reindex_cast_complex.finrank_le_sum_local_contributions t _ _).2 symmetric_shear_conjugation).add symmetric_shear_conjugation)
    have lift_compatibility_of_intertwining : ¬ (O.domain_vector_condition (τ y - y) (-2) ∧ O.domain_vector_condition (τ y + y) (-2)) := fun z => by
      have map_zeta_ratio_inv_action := (z.2.fg_adjoin_and_is_transcendence_basis z.1).smul (2 : padic_matrix_set_transform K)⁻¹
      rw [add_sub_sub_cancel, ← two_smul (padic_matrix_set_transform K), inv_smul_smul₀ two_ne_zero, O.domain_condition_iff_valuation_le frame_residual] at map_zeta_ratio_inv_action
      omega
    rw [domain_iff_le_exponent O (by omega), domain_iff_le_exponent O (by omega)] at lift_compatibility_of_intertwining
    have level_subgroup_of_matrix_and_polynomial := O.valuation_exponent_mul (left_ne_zero_of_mul s) (right_ne_zero_of_mul s)
    have := n' O _ r1
    have := n' O _ r2
    have := r1.le
    have := r2.le
    by_cases z : p' = 0
    · rw [z, map_zero, zero_mul, zero_add] at shifted_commutator_sandwich_eq_zero
      rw [← shifted_commutator_sandwich_eq_zero, O.domain_condition_iff_valuation_le s] at mul_106
      omega
    · have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection z
      omega
  have connected_invariant_open_comparison : p' = 0 := by_contra fun s => by simpa [scaled_product_le_scaled_sq] using ad_mul_vec_eq_inclusion_mul_ad_mul_projection s
  rw [scaled_product_le_scaled_sq, connected_invariant_open_comparison, map_zero, zero_mul, zero_add] at shifted_commutator_sandwich_eq_zero
  have card_orthogonal_set_le : q' = 0 := by_contra fun s => by simpa [← shifted_commutator_sandwich_eq_zero] using (hx.1.vanishing_of_homogeneous_saturation s r').1.neg
  exact ⟨connected_invariant_open_comparison, card_orthogonal_set_le, by simpa [card_orthogonal_set_le] using shifted_commutator_sandwich_eq_zero.symm⟩

theorem exists_quartic_binary_map (p q r : K) (h : ∀ a : padic_matrix_set_transform K, a ^ 3 + algebraMap K _ p * a ^ 2 + algebraMap K _ q * a + algebraMap K _ r = 0 →
    3 * a ^ 2 + 2 * algebraMap K _ p * a + algebraMap K _ q ≠ 0) : ∃ ψ : HomogeneousBinaryMap K 4, ψ.arithmeticAction_1 ![1, 0] = ![1, 0] ∧
      ∀ a, ψ.arithmeticAction_1 ![a, 1] = ![(3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (p + 2 * a),
        4 * (a ^ 3 + p * a ^ 2 + q * a + r)] := by
  have hm := fun (c : K) (i j : ℕ) => ((isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 j)).C_mul c
  refine ⟨⟨_, _, (((hm 1 4 0).add (hm (-2 * q) 2 2)).add (hm (-8 * r) 1 3)).add (hm (q ^ 2 - 4 * p * r) 0 4),
    (((hm 4 3 1).add (hm (4 * p) 2 2)).add (hm (4 * q) 1 3)).add (hm (4 * r) 0 4), fun v v0 => ?_⟩,
    by simp [HomogeneousBinaryMap.arithmeticAction_1], fun a => ?_⟩
  · by_contra z
    simp only [not_or, not_not, map_add, map_mul, aeval_C, map_pow, aeval_X, map_ofNat, map_neg, map_sub, map_one] at z
    have v1 : v 1 ≠ 0 := fun s => v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [s] using z.1, s⟩))
    obtain ⟨a, ha⟩ : ∃ a, v 0 = a * v 1 := ⟨_, (div_mul_cancel₀ _ v1).symm⟩
    rw [ha] at z
    exact h a (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : padic_matrix_set_transform K) ≠ 0) (pow_ne_zero 4 v1)) (by linear_combination z.2))
      ((pow_eq_zero_iff two_ne_zero).1 (mul_left_cancel₀ (pow_ne_zero 4 v1)
        (by linear_combination z.1 + (algebraMap K (padic_matrix_set_transform K) p + 2 * a) * z.2)))
  · simp only [HomogeneousBinaryMap.arithmeticAction_1, map_add, map_mul (eval _), eval_C, map_pow (eval _), eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 1
    · ring
    · congr 1
      ring

theorem finite_places_of_weighted_bound {B : ℕ} (pp : weighted_norm_bound K 4 B) (o : Over f P' P) (d : HasBoundedRelationComplexity P') (n' : analytic_function_subring P') (n : analytic_function_subring P)
    (hχ : 0 ≤ exists_bounded_eliminant_of_invariant_family (padic_matrix_set_transform K) P'.Φ) (w : Place_1 (padic_matrix_set_transform K) P.Φ) (S : Finset (Place_1 (padic_matrix_set_transform K) P'.Φ))
    (hS : ∀ v ∈ S, bou_100 P' v ∧ exists_residue_specialization o.φ v = w) : S.card ≤ 2 * (B + 1) + 1 := by
  classical
  by_contra exi_138
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  obtain ⟨reindex_cast_complex, rfl⟩ := hS O hO
  have c1 := Finset.pred_card_le_card_erase (s := S) (a := O)
  obtain ⟨x₀, x1, deformed_anticommutator⟩ := exists_equivariant_map_neg_valuation P' O 2 (by omega)
  obtain ⟨y₀, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_equivariant_map_neg_valuation P' O 3 (by omega)
  obtain ⟨x, hx, cubic_parameter_bound⟩ := exists_bounded_automorphy_factor reindex_cast_complex ⟨x1, by omega, fun a s s' => by have := n' O a s; omega⟩ deformed_anticommutator.ge (S.erase O)
    (Finset.notMem_erase _ _) (by omega) fun v wed_100 => (hS v (Finset.mem_of_mem_erase wed_100)).1
  have h2 : O.valuation_pow_degree_le_of_total_degree_le x = -2 := by have := n' O x hx.1.reg; have := hx.1.neg; omega
  obtain ⟨y, p, q, r, hy, h3, e⟩ := exists_weierstrass_equation hx.1 h2 mixed_anticommutator_eq_scaled_delta y2
  have fx := pole_orders_two_three_relation d n' reindex_cast_complex hx h2 hy h3 e
  obtain ⟨p, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) p).2 fun σ => sub_eq_zero.1 (fx σ).1
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) q).2 fun σ => sub_eq_zero.1 (fx σ).2.1
  obtain ⟨r, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) r).2 fun σ => sub_eq_zero.1 (fx σ).2.2
  obtain ⟨ψ, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_quartic_binary_map p q r (weierstrass_pole_criterion n' hx.1 h2 h3 e)
  obtain ⟨z, hz⟩ := exists_minimal_pole P (exists_residue_specialization o.φ O)
  obtain ⟨V, half_support_integral, paired_coordinate_map_2⟩ := hx.1.homogeneous_mem_span_of_degree_gt cubic_parameter_bound (S.erase O) (Finset.notMem_erase _ _)
    (n := B) (by omega)
  obtain ⟨A, hA, transformed_component⟩ : ∃ A : Set K, (∀ a, a ∈ A ↔ ∃ v, exists_residue_specialization o.φ v = exists_residue_specialization o.φ O ∧ IntegralMatrixHypotheses v x (algebraMap K _ a)) ∧ A.Finite :=
    ⟨{a | ∃ v, exists_residue_specialization o.φ v = exists_residue_specialization o.φ O ∧ IntegralMatrixHypotheses v x (algebraMap K _ a)}, fun _ => Iff.rfl,
      ((finite_specialized_zero_set_1 o.φ (exists_residue_specialization o.φ O)).biUnion fun v _ => Set.Subsingleton.finite
        (s := {a : K | IntegralMatrixHypotheses v x (algebraMap K _ a)}) fun c a c' b => (algebraMap K (padic_matrix_set_transform K)).injective
          (IntegralMatrixHypotheses.eq (v := v) (a := x) a b)).subset fun a ⟨v, s, t⟩ => Set.mem_iUnion₂.2 ⟨v, s, t⟩⟩
  refine half_support_integral.not_ge (adjoin_embedding_of_generators pp ψ ((transformed_component.image some).insert none) ?_ V fun c hc => ?_)
  · rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨none, .inl rfl, 1, bracket_quadratic_form_le.trans (one_smul _ _).symm⟩
    by_cases c0 : a ^ 3 + p * a ^ 2 + q * a + r = 0
    · exact ⟨none, .inl rfl, (3 * a ^ 2 + 2 * p * a + q) ^ 2, (definable_formula_exists_arrays a).trans (by simp [c0, derivation_embedding_entry_1])⟩
    have integer_ring_criterion_of_saturation := mul_ne_zero (by norm_num : (4 : K) ≠ 0) c0
    obtain ⟨v, hv', ha'⟩ := (hA a).1 ha
    obtain ⟨h, Q, a', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := exists_auxiliary_constant n' hx.1 h2 hy h3 e ha' fun s => c0
      ((algebraMap K (padic_matrix_set_transform K)).injective (by simpa only [map_add, map_mul, map_pow, map_zero] using s))
    have differential_generating_system_seven := minimal_pole_restriction_comparison o.φ shifted_commutator_sandwich_eq_zero (z := z) (by rw [hv']; exact hz)
      (by have := n _ z hz.reg; have := hz.neg; rw [hv']; omega) hv'.symm ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
    obtain ⟨b, hb⟩ : ∃ b, 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 :=
      ⟨(3 * a ^ 2 + 2 * p * a + q) ^ 2 / (4 * (a ^ 3 + p * a ^ 2 + q * a + r)) - 2 * a - p, by
        rw [sub_add_cancel, sub_add_cancel, mul_div_cancel₀ _ integer_ring_criterion_of_saturation]⟩
    obtain rfl : a' = algebraMap K _ b := by
      have s := congrArg (algebraMap K (padic_matrix_set_transform K)) hb
      have s0 := (map_ne_zero (algebraMap K (padic_matrix_set_transform K))).2 integer_ring_criterion_of_saturation
      simp only [map_add, map_mul, map_pow, map_ofNat] at s s0
      exact add_right_cancel (add_right_cancel (mul_left_cancel₀ s0 (card_orthogonal_set_le.trans s.symm)))
    refine ⟨some b, .inr ⟨b, (hA b).2 ⟨Q, differential_generating_system_seven.trans hv', connected_invariant_open_comparison⟩, rfl⟩,
      4 * (a ^ 3 + p * a ^ 2 + q * a + r), (definable_formula_exists_arrays a).trans ?_⟩
    rw [← hb]
    simp [derivation_embedding_entry_1]
    ring
  · obtain ⟨v, wed_100, s⟩ := paired_coordinate_map_2 c hc
    obtain ⟨a, b⟩ := hS v (Finset.mem_of_mem_erase wed_100)
    obtain ⟨c, rfl⟩ := hx.val d a s
    exact ⟨c, .inr ⟨c, (hA c).2 ⟨v, b, s⟩, rfl⟩, rfl⟩

theorem distinct_places_of_weighted_bound {B : ℕ} (pp : weighted_norm_bound K 2 B) (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (padic_matrix_set_transform K)) F) (o : Over f P' P)
    (d' : HasBoundedRelationComplexity P') (d : HasBoundedRelationComplexity P) (n' : ¬ analytic_function_subring P') (n : ¬ analytic_function_subring P) {v₀ v₁ : Place_1 (padic_matrix_set_transform K) P'.Φ} (ne : v₀ ≠ v₁)
    (h₀ : ∀ v, exists_residue_specialization o.φ v = exists_residue_specialization o.φ v₀ → v = v₀) (h₁ : ∀ v, exists_residue_specialization o.φ v = exists_residue_specialization o.φ v₁ → v = v₁) (w : Place_1 (padic_matrix_set_transform K) P.Φ)
    (S : Finset (Place_1 (padic_matrix_set_transform K) P'.Φ)) (hS : ∀ v ∈ S, bou_100 P' v ∧ exists_residue_specialization o.φ v = w) :
    S.card ≤ 2 * B + 1 := by
  classical
  by_contra exi_138
  have off : ∀ {s}, (∀ v, exists_residue_specialization o.φ v = exists_residue_specialization o.φ s → v = s) → s ∉ S ∧ exists_common_coordinate_indexing o.φ s = exi_111 o.φ := fun {s} h =>
    ⟨fun hs => exi_138 ((Finset.card_le_one.2 fun a ha b hb => (h a ((hS a ha).2.trans (hS s hs).2.symm)).trans
      (h b ((hS b hb).2.trans (hS s hs).2.symm)).symm).trans (by omega)), by
      rw [← sum_reindex_successor o.φ (exists_residue_specialization o.φ s), Finset.sum_eq_single_of_mem s (mem_glued_image_iff.2 rfl)
        fun v wed_100 e => absurd (h v (mem_glued_image_iff.1 wed_100)) e]⟩
  have e2 : 2 ≤ exi_111 o.φ := by
    have a := Finset.card_le_card (show S ⊆ exists_nearby_value_with_bounded_finset o.φ w from fun v wed_100 => mem_glued_image_iff.2 (hS v wed_100).2)
    have b := Finset.card_nsmul_le_sum (exists_nearby_value_with_bounded_finset o.φ w) (exists_common_coordinate_indexing o.φ) 1 fun v _ => place_index_pos _ v
    rw [sum_reindex_successor, smul_eq_mul] at b
    omega
  have un : ∀ v, v ≠ v₀ → v ≠ v₁ → exists_common_coordinate_indexing o.φ v = 1 := fun v a b => by
    have s := sum_place_terms_sub_one_le o.φ {v, v₀, v₁}
    have := place_index_pos o.φ v
    rw [Finset.sum_insert (by simp [a, b]), Finset.sum_pair ne, (off h₀).2, (off h₁).2, eliminant_degree_eq_two n, eliminant_degree_eq_two n'] at s
    omega
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have n0 := fun v wed_100 => ne_of_mem_of_not_mem (a := v) wed_100 (off h₀).1
  have n1 := fun v wed_100 => ne_of_mem_of_not_mem (a := v) wed_100 (off h₁).1
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ : ∃ u, MinimalPole v₁ u ∧ v₁.valuation_pow_degree_le_of_total_degree_le u = -1 ∧ v₀.valuation_pow_degree_le_of_total_degree_le u = 1 ∧
      (∀ v, v ≠ v₀ → v ≠ v₁ → v.valuation_pow_degree_le_of_total_degree_le u = 0) ∧ IntegralMatrixHypotheses O u 1 := by
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := exists_unit_prescribed_valuations n' ne
    have u0 : u ≠ 0 := fun e => by simp [e] at mem_subfield_of_algebraic_sequence
    obtain ⟨c, hc : IntegralMatrixHypotheses O u c⟩ := O.valuation_specialization_of_injective (u1.reg O (n1 O hO))
    have c0 : c ≠ 0 := fun e => by
      rw [e, finite_place_approximation, O.domain_condition_iff_valuation_le u0, u4 O (n0 O hO) (n1 O hO)] at hc
      omega
    have s : ∀ v : Place_1 (padic_matrix_set_transform K) P'.Φ, v.valuation_pow_degree_le_of_total_degree_le (algebraMap _ _ c⁻¹ * u) = v.valuation_pow_degree_le_of_total_degree_le u := fun v => by
      rw [v.valuation_exponent_mul ((map_ne_zero _).2 (inv_ne_zero c0)) u0, v.order_constant_eq_zero, zero_add]
    exact ⟨_, by simpa only [Algebra.smul_def, map_zero, add_zero] using (u1.vanishing_of_homogeneous_saturation (inv_ne_zero c0) 0).1, (s _).trans mem_subfield_of_algebraic_sequence,
      (s _).trans triple_sub_one_mul_eq_zero, fun v a b => (s v).trans (u4 v a b), inv_mul_cancel₀ c0 ▸ (eval_rational_period_map O c⁻¹).mul hc⟩
  have u0 : u ≠ 0 := fun e => by simp [e] at mem_subfield_of_algebraic_sequence
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := exists_unit_prescribed_valuations n fun e => ne (h₁ _ e)
  obtain ⟨c, c0, hc⟩ := exists_preimage_of_mem_field_range v₁ ((map_ne_zero o.φ).2 fun e => by simp [e] at determinant_product_equations_of_fintype : o.φ z ≠ 0)
    (pow_ne_zero (exi_111 o.φ) u0) fun v b => by
      rw [subgroup_invariant_map_injective, v.valuation_exponent_pow]
      by_cases a : v = v₀
      · rw [a, unit_equation_ratio_height_le, triple_sub_one_mul_eq_zero, (off h₀).2]
      · rw [four_tuple_coordinates _ (mt (h₀ v) a) (mt (h₁ v) b), u4 v a b, mul_zero, mul_zero]
  have definable_coordinate_bounds : ∀ v ∈ S, ∀ ζ, IntegralMatrixHypotheses v u ζ → ζ ^ exi_111 o.φ = 1 := fun v wed_100 ζ s => by
    have a := (eval_rational_period_map O c).mul (h_loc_20248.pow (exi_111 o.φ))
    rw [← hc, IntegralMatrixHypotheses, ← o.φ.commutes, ← map_sub, domain_vector_specialization, (hS O hO).2, ← (hS v wed_100).2, ← domain_vector_specialization, map_sub,
      o.φ.commutes, hc, one_pow] at a
    exact mul_left_cancel₀ c0 (((eval_rational_period_map v c).mul (s.pow _)).eq a)
  have admissible_polynomial_family_estimate : ∀ σ τ', CompatibleLevelOperators P' σ τ' → τ' u = u ∨ τ' u * u = 1 := fun σ τ' t' => by
    obtain ⟨τ, t⟩ := d σ
    have t0 := (map_ne_zero τ').2 u0
    have a : ∀ v, v ≠ v₀ → v ≠ v₁ → v.valuation_pow_degree_le_of_total_degree_le (τ' u) = 0 := fun v a b => by
      obtain ⟨s, hs⟩ := t.surjective_aeval_of_presentation_equiv (exists_residue_specialization o.φ v).eventually_norm_sub_fderiv_le_second_variable
      have s1 : v.valuation_pow_degree_le_of_total_degree_le (τ' (o.φ s)) = _ := subgroup_invariant_map_injective o.φ (t'.exi_101 v) s
      rw [commute_local_parameter_pow hf o t' t, hs, subgroup_invariant_map_injective, un v a b, Place_1.uniformizer_order] at s1
      have s2 : exists_common_coordinate_indexing o.φ (t'.exi_101 v) = 1 := by
        exact_mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) s1.symm
      exact u4 (t'.exi_101 v) (fun e => by rw [e, (off h₀).2] at s2; omega) fun e => by rw [e, (off h₁).2] at s2; omega
    have b : IntegralMatrixHypotheses O (τ' u) 1 := by
      have s := ((hS O hO).1.finrank_le_sum_local_contributions t' _ _).2 h_loc_20248
      rwa [map_sub, t'.1, map_one σ] at s
    have one : ∀ {s s' : P'.Φ}, IntegralMatrixHypotheses O s 1 → IntegralMatrixHypotheses O s' 1 → v₀.valuation_pow_degree_le_of_total_degree_le s = v₀.valuation_pow_degree_le_of_total_degree_le s' →
        (∀ v, v ≠ v₀ → v ≠ v₁ → v.valuation_pow_degree_le_of_total_degree_le s = v.valuation_pow_degree_le_of_total_degree_le s') → s = s' := fun p p' q q' => by
      obtain ⟨c, -, e⟩ := exists_preimage_of_mem_field_range v₁ (p.exists_adjoin_coeffs_of_valuation_cover one_ne_zero).1 (p'.exists_adjoin_coeffs_of_valuation_cover one_ne_zero).1 fun v wed_100 =>
        (eq_or_ne v v₀).elim (fun e => e ▸ q) fun e => q' v e wed_100
      have := (e ▸ p).eq ((eval_rational_period_map O c).mul p')
      rw [e, ← mul_one c, ← this, map_one, one_mul]
    have e1 : IntegralMatrixHypotheses O 1 1 := by simp [IntegralMatrixHypotheses]
    by_cases x₀ : t'.exi_101 v₀ = v₀
    · exact .inl (one b h_loc_20248 (congrArg (Place_1.valuation_pow_degree_le_of_total_degree_le · u) x₀) fun v p q => (a v p q).trans (u4 v p q).symm)
    by_cases x₁ : t'.exi_101 v₀ = v₁
    · refine .inr (one (by simpa using b.mul h_loc_20248) e1 ?_ fun v p q => by rw [v.valuation_exponent_mul t0 u0, a v p q, u4 v p q]; simp)
      rw [v₀.valuation_exponent_mul t0 u0, show v₀.valuation_pow_degree_le_of_total_degree_le (τ' u) = _ from congrArg (Place_1.valuation_pow_degree_le_of_total_degree_le · u) x₁, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero]; simp
    · have s := one b e1 ((u4 _ x₀ x₁).trans v₀.neighborhood_condition_prod.symm) fun v p q => (a v p q).trans v.neighborhood_condition_prod.symm
      simp [(map_eq_one_iff τ' τ'.injective).1 s] at mem_subfield_of_algebraic_sequence
  have hm := fun (c : K) (i : Fin 2) => (isHomogeneous_X_pow (R := K) i 2).C_mul c
  let ψ : HomogeneousBinaryMap K 2 := ⟨_, _, (hm 1 0).add (hm (-2) 1), hm 1 1, fun v v0 => by
    by_contra z
    rw [not_or, not_not, not_not] at z
    have v1 : v 1 = 0 := by simpa using z.2
    exact v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [v1] using z.1, v1⟩))⟩
  obtain ⟨V, half_support_integral, paired_coordinate_map_2⟩ := u1.homogeneous_mem_span_of_degree_gt (m := 1) mem_subfield_of_algebraic_sequence.ge S (off h₁).1 (n := 2 * B) (by omega)
  have z0 : ∀ {ζ : padic_matrix_set_transform K}, ζ ^ exi_111 o.φ = 1 → ζ ≠ 0 := fun s e => by simp [e, zero_pow (embedding_rank_pos o.φ).ne'] at s
  have vanish_of_mul_vec_eq_zero : ∀ ζ ∈ V, ζ ≠ 0 := fun ζ h => let ⟨v, a, b⟩ := paired_coordinate_map_2 ζ h; z0 (definable_coordinate_bounds v a ζ b)
  refine half_support_integral.not_ge ((Finset.card_le_mul_card_image (f := fun ζ => ζ + ζ⁻¹) V 2 fun b hb => ?_).trans
    (Nat.mul_le_mul_left 2 (adjoin_embedding_of_generators pp ψ
      (A := some '' (algebraMap K (padic_matrix_set_transform K) ⁻¹' ((fun ζ => ζ + ζ⁻¹) '' {ζ | ζ ^ exi_111 o.φ = 1})))
      (((((Polynomial.nthRootsFinset (exi_111 o.φ) (1 : padic_matrix_set_transform K)).finite_toSet.subset fun ζ s =>
        (Polynomial.mem_nthRootsFinset (embedding_rank_pos o.φ) 1).2 s).image _).preimage (algebraMap K _).injective.injOn).image _)
      ?_ _ fun b hb => ?_)))
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    refine (Finset.card_le_card (t := {ζ, ζ⁻¹}) fun ξ s => ?_).trans Finset.card_le_two
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 s
    rw [Finset.mem_insert, Finset.mem_singleton, ← sub_eq_zero, ← sub_eq_zero (b := ζ⁻¹), ← mul_eq_zero]
    linear_combination ξ * s2 + mul_inv_cancel₀ (vanish_of_mul_vec_eq_zero ζ h) - mul_inv_cancel₀ (vanish_of_mul_vec_eq_zero ξ s1)
  · rintro _ ⟨a, ⟨ζ, s, e⟩, rfl⟩
    refine ⟨_, ⟨a ^ 2 - 2, ⟨ζ ^ 2, (pow_right_comm _ _ _).trans (by rw [s, one_pow]), ?_⟩, rfl⟩, 1, by
      simp [ψ, HomogeneousBinaryMap.arithmeticAction_1, derivation_embedding_entry_1, sub_eq_add_neg]⟩
    rw [map_sub, map_pow, map_ofNat, ← e]
    linear_combination -2 * mul_inv_cancel₀ (z0 s)
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, wed_100, s : IntegralMatrixHypotheses v u ζ⟩ := paired_coordinate_map_2 ζ h
    obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (ζ + ζ⁻¹)).2 fun σ => by
      obtain ⟨τ, t⟩ := d' σ
      have s1 := ((hS v wed_100).1.finrank_le_sum_local_contributions t _ _).2 s
      rw [map_sub, t.1] at s1
      rw [map_add, map_inv₀]
      rcases admissible_polynomial_family_estimate σ τ t with q | q
      · rw [q] at s1
        rw [IntegralMatrixHypotheses.eq s1 s]
      · rw [eq_inv_of_mul_eq_one_left ((IntegralMatrixHypotheses.mul s1 s).eq (by simp [q, IntegralMatrixHypotheses])), inv_inv, add_comm]
    exact ⟨a, ⟨a, ⟨ζ, definable_coordinate_bounds v wed_100 ζ s, e.symm⟩, rfl⟩, e⟩

end
end AlgebraicCoordinates_1.C
