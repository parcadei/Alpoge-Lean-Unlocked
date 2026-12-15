import P.EventuallyAndOfFieldExtensions_M87861
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_6.D ValuedFieldExtensions_6.spanning_family_vanishing_criterion Set
variable {N L W c₀ p₀ : ℕ}
theorem sum_height_le {W G U H u x : ℝ} (w : 2 ≤ W) (g : 1 ≤ G) (dedekind_valuation_condition_1 : 1 ≤ U) (h : U ≤ H) (x0 : 0 ≤ x) (deformed_anticommutator : x ≤ 2) (hu : u ≤ W * H) :
    x * U + G * (U + u) ≤ G * W ^ 3 * H := by
  have a : H ≤ W * H := le_mul_of_one_le_left (by linarith) (by linarith)
  have b : W * H ≤ G * (W * H) := le_mul_of_one_le_left (by linarith) g
  have c : G * (U + u) ≤ G * (W * H + W * H) := by gcongr; linarith
  have d : 4 * (G * (W * H)) ≤ W ^ 2 * (G * (W * H)) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  nlinarith
theorem dyadic_degree_bounds {R n : ℕ} (r : 2 ≤ R) (h : n ≤ R + 1) : (1 + 1 / (R : ℝ)) ^ n * (n + 1) ≤ 16 * R := by
  have r' : (2 : ℝ) ≤ R := by exact_mod_cast r
  have h' : (n : ℝ) ≤ R + 1 := by exact_mod_cast h
  have a : (1 + 1 / (R : ℝ)) ^ n ≤ Real.exp 1 ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) n).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_iff₀ (by linarith)]
    push_cast; linarith
  have b : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact (mul_le_mul (a.trans b) (show (n : ℝ) + 1 ≤ 2 * R by linarith) (by positivity) (by norm_num)).trans_eq (by ring)
theorem local_evaluation_rectangle_identity (differential_system_pairing : absolute_value_height_condition_6) {E D θ} (μ : PlaceAveragingData E p₀ D θ) (c ψ) (a b a' b' : Fin N → base_field) :
    μ.loc_100 c ψ a b' ≤ μ.loc_100 c ψ a b + μ.loc_100 c ψ a' b + μ.loc_100 c ψ a' b' := by
  obtain ⟨d1, d2, -⟩ := differential_system_pairing E p₀ D θ μ
  exact (d2 _ _ _).trans (add_le_add ((d2 _ _ _).trans (add_le_add le_rfl (d1 _ _).le)) le_rfl)
def maximal_valuation_difference {Ω : Type} [Field Ω] [Algebra base_field Ω] (P : CanonicalAnticommutationRelations N) (k : ℕ) (ξ η : Fin N → Ω) : Prop :=
  compatible_level_coordinates ξ ∧ compatible_level_coordinates η ∧ power_series_evaluation_condition (padic_matrix_polynomial_condition P k) (Sum.elim ξ η)
def PeriodUniformization {Ω : Type} [Field Ω] [Algebra base_field Ω] (P : CanonicalAnticommutationRelations N) (k : ℕ) (η η' : Fin N → Ω) : Prop := ∃ ξ, maximal_valuation_difference P k ξ η ∧ maximal_valuation_difference P k ξ η'
theorem exists_uniform_auxiliary_parameters (int : valuation_field_condition_14) (hq : cubic_relation_height_bound) (differential_system_pairing : absolute_value_height_condition_6) (eventually_common_zero_condition : irreducibility_number_field_prime_condition) (analytic_bound_of_arithmetic_data : number_field_absolute_value_condition_17) (N n₀ ρ σ : ℕ) (h_loc_7310 : 1 ≤ ρ) : ∃ L k₁ k₂ : ℕ, n₀ ≤ L ∧
    ∀ W c₀ p₀ (w : NumberFieldApproximationData N L W c₀ p₀) (J : Type) [Fintype J] (relation_idempotent_presentation : J → w.μ.X → base_field) (ψ : J → _) (P₀ : CanonicalAnticommutationRelations N) (T k : ℕ)
    (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω], N ≤ W → HeightGrowthBounds w.f L W w.U → HeightGrowthBounds w.f' L W w.U → c₀ ≤ σ → T ≤ W ^ ρ →
    invariant_form_coordinates (padic_matrix_polynomial_condition P₀ T) N → Fintype.card J ≤ W ^ σ → (∀ j, ∃ B, bounded_correction_condition w.E (W ^ σ) (ψ j) B ∧ B ≠ 0) →
    (∀ a b, w.Dg a b → ∀ j, w.μ.loc_100 (relation_idempotent_presentation j) (ψ j) a b ≤ 0) → (∀ a b, (∃ b₀, w.Dg a b₀) → AffineRelationSystem w.f' 0 n₀ b →
      computable_triple_fst (mem_of_iterate_smul_relation w.f' 0 b n₀) ≤ w.U + w.U → (∀ j, w.μ.loc_100 (relation_idempotent_presentation j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ)) → P₀ a b) →
    (∀ q : scaled_corrections_mem_valuation_subring N, q ≠ 0 → q.totalDegree ≤ W ^ k₂ → ∃ a, (∃ b, w.Dg a b) ∧ eval a q ≠ 0) →
    (∀ ξ η : Fin N → Ω, maximal_valuation_difference w.Dg k ξ η → coordinate_pair_predicate_condition ξ η (W ^ k₁) w.Dg) → ∀ n ≤ W ^ ρ, ∀ ξ h_loc_230 η : Fin N → Ω, maximal_valuation_difference w.Dg k ξ h_loc_230 →
      GradedDomain (PeriodUniformization w.Dg k) n h_loc_230 η → compatible_level_coordinates η ∧ power_series_evaluation_condition (padic_matrix_polynomial_condition P₀ T) (Sum.elim ξ η) ∧ FilteredRationalSection ξ η (W ^ k₁) fun a b => (∃ b₀, w.Dg a b₀) →
        computable_triple_fst b ≤ w.U + w.U ∧ ∀ j, w.μ.loc_100 (relation_idempotent_presentation j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ) := by
  obtain ⟨c₃, eventually_common_zero_condition⟩ := exists_polynomial_controlling_local_statistics eventually_common_zero_condition N
  obtain ⟨h_loc_8047, analytic_bound_of_arithmetic_data⟩ := auxiliary_height_growth_comparison analytic_bound_of_arithmetic_data N
  obtain ⟨c₆, path⟩ := exists_uniform_polynomial_constant int N
  obtain ⟨n', en⟩ : ∃ a, a = (σ + ρ + 2) * c₃ + n₀ := ⟨_, rfl⟩
  obtain ⟨c', aeval_tower_eq_eval_map⟩ : ∃ a, a = ρ + 4 + (ρ * h_loc_8047 + 3) * 3 := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ a, a = n' + (c' + 1) := ⟨_, rfl⟩
  obtain ⟨k₁, prime_bound_of_valuation_reduction⟩ : ∃ a, a = 2 * L * h_loc_8047 + 3 * L + 2 * n' * c₃ + σ + 3 := ⟨_, rfl⟩
  refine ⟨L, k₁, (k₁ + 3) * c₆, by omega, fun W c₀ p₀ w J _ relation_idempotent_presentation ψ P₀ T k Ω _ _ _ hN s s' hσ hT wed_100 cd symplectic_pairing_from_rows symplectic_matrix_satisfies_system bas gen r1 => ?_⟩
  haveI := w.fin
  have h := s.two
  have dedekind_valuation_condition_1 := s.one
  have twm_100 : (2 : ℝ) ≤ W := by exact_mod_cast h
  have weighted_characteristic_integral : ∀ {t}, ρ ≤ t → PolynomialGrowthFiltration (padic_matrix_polynomial_condition P₀ T) (W ^ t) := fun l _ p => p.1.trans (hT.trans (ackermann_iterate_bound h l))
  have hx : ∀ (a : Fin N → base_field) (H : ℝ), w.U ≤ H → (∀ l, ad_action_eq_commutator (a l) ≤ H) → computable_triple_fst a ≤ W * H := fun a H u l =>
    ((hq.2.1 N a).2.2 H l).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (by linarith))
  have exi_145 : ∀ {f : ℕ → E291425.DifferentialLieComparison base_field N}, HeightGrowthBounds f L W w.U → ∀ a, AffineRelationSystem f 0 L a → computable_triple_fst (mem_of_iterate_smul_relation f 0 a L) ≤ W * (W ^ c' * w.U) →
      computable_triple_fst (mem_of_iterate_smul_relation f 0 a n') ≤ w.U + w.U := fun s a o e => s.exi_145 (c' + 1) (by omega) (o.le eL.ge) (by
        rw [← eL, pow_succ', mul_assoc]; linarith)
  have l' : 0 + n' ≤ L := by omega
  have cont_diff_at_smul_fderiv_apply : ∀ {f : ℕ → E291425.DifferentialLieComparison base_field N}, HeightGrowthBounds f L W w.U → ∀ a, AffineRelationSystem f 0 L a → computable_triple_fst (mem_of_iterate_smul_relation f 0 a L) ≤ W * (W ^ c' * w.U) →
      WeightedIrreducibilityBounds (valuation_le_aeval_pow f 0 n') (w.U + w.U) a := fun s a o e => s.cont_diff_at_smul_fderiv_apply l' (o.le (by omega)) (exi_145 s a o e)
  have dl : ∀ a, (∃ b, w.Dg a b) → AffineRelationSystem w.f 0 L a ∧ computable_triple_fst (mem_of_iterate_smul_relation w.f 0 a L) ≤ w.U := fun a ⟨b, d⟩ =>
    ⟨(w.dg a b d).1, ((w.dg a b d).2.2 L le_rfl).1⟩
  obtain ⟨x, ex⟩ : ∃ x : ℝ, x = 1 + 1 / (W ^ ρ : ℕ) := ⟨_, rfl⟩
  obtain ⟨δ, h_loc_8447⟩ : ∃ x : ℝ, x = 1 / (W ^ (σ + ρ + 2) : ℕ) := ⟨_, rfl⟩
  obtain ⟨G, h_loc_16674⟩ : ∃ x : ℝ, x = W ^ (ρ * h_loc_8047) := ⟨_, rfl⟩
  have extend_with_witnesses : 1 ≤ G := h_loc_16674 ▸ one_le_pow₀ (by linarith)
  have has_prescribed_valuation_weights_1 : (2 : ℝ) ≤ (W ^ ρ : ℕ) := by exact_mod_cast two_le_pow_of_pos h h_loc_7310
  have x1 : 1 ≤ x := ex ▸ le_add_of_nonneg_right (by positivity)
  have deformed_anticommutator : x ≤ 2 := by have := (div_le_one (by linarith)).2 (one_le_two.trans has_prescribed_valuation_weights_1); linarith
  have δ0 : 0 ≤ δ := by rw [h_loc_8447]; positivity
  have h_le_8259 : ∀ n ≤ W ^ ρ, 3 * n * δ + δ ≤ 1 / (W ^ σ : ℕ) := fun n hn => by
    have : 3 * n + 1 ≤ W ^ (ρ + 2) := by have := two_le_pow_of_pos h h_loc_7310; rw [pow_add]; nlinarith [Nat.mul_le_mul h h]
    rw [← add_one_mul, h_loc_8447, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast mul_le_pow_add h this le_rfl (by omega)
  have n1 := fun H u => sum_height_le (H := H) (u := u) twm_100 extend_with_witnesses dedekind_valuation_condition_1 (x := x)
  have has_maximal_galois_displacement : 1 ≤ G * W ^ 3 := one_le_mul_of_one_le_of_one_le extend_with_witnesses (one_le_pow₀ (by linarith))
  have power_growth_estimate_of_le_pow : ∀ n ≤ W ^ ρ + 1, x ^ n * (n + 1) * (G * W ^ 3 * (G * W ^ 3 * (G * W ^ 3 * w.U))) ≤ W ^ c' * w.U := fun n hn => by
    have : (2 : ℝ) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (by norm_num) twm_100 4
    refine (mul_le_mul_of_nonneg_right ((ex ▸ dyadic_degree_bounds (two_le_pow_of_pos h h_loc_7310) hn).trans (mul_le_mul_of_nonneg_right
      (show (16 : ℝ) ≤ W ^ 4 by linarith) (by positivity))) (by positivity)).trans_eq ?_
    rw [aeval_tower_eq_eval_map, h_loc_16674]; push_cast; ring
  generalize G * W ^ 3 = Q at n1 has_maximal_galois_displacement power_growth_estimate_of_le_pow
  have u1 : w.U ≤ Q * w.U := le_mul_of_one_le_left (by linarith) has_maximal_galois_displacement
  have mem_subfield_of_algebraic_sequence : Q * w.U ≤ Q * (Q * w.U) := le_mul_of_one_le_left (by linarith) has_maximal_galois_displacement
  have triple_sub_one_mul_eq_zero : Q * (Q * w.U) ≤ Q * (Q * (Q * w.U)) := le_mul_of_one_le_left (by linarith) has_maximal_galois_displacement
  have u4 : w.U ≤ W * w.U := le_mul_of_one_le_left (by linarith) (by linarith)
  have nilpotent_ad_exp : 0 ≤ x * w.U := by positivity
  have polynomial_bound_by_sixth_power := n1 _ _ (u1.trans mem_subfield_of_algebraic_sequence) (by linarith) deformed_anticommutator le_rfl
  obtain ⟨H, H0, H1, H2⟩ : ∃ H : ℕ → ℝ, (∀ n, Q * (Q * (Q * w.U)) ≤ H n) ∧ (∀ n ≤ W ^ ρ + 1, H n ≤ W ^ c' * w.U) ∧
      ∀ n, x * H n + Q * (Q * (Q * w.U)) ≤ H (n + 1) := ⟨_, fun n => le_mul_of_one_le_left (by linarith)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x1) (by simp)), power_growth_estimate_of_le_pow, fun n => by
      have := le_mul_of_one_le_left (show 0 ≤ Q * (Q * (Q * w.U)) by linarith) (one_le_pow₀ x1 (n := n + 1))
      push_cast; rw [pow_succ] at this ⊢; linarith⟩
  have h_loc_20248 := (H0 0).trans (H1 0 (by omega))
  clear power_growth_estimate_of_le_pow
  generalize (W : ℝ) ^ c' * w.U = M at exi_145 cont_diff_at_smul_fderiv_apply H1 h_loc_20248
  have h_loc_7277 : W * (Q * (Q * w.U)) ≤ W * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_le_7867 : W * w.U ≤ W * (Q * (Q * w.U)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have binary_cubic_covariant : ∀ n u, u ≤ W * (Q * (Q * w.U)) → x * H n + G * (w.U + u) ≤ H (n + 1) := fun n u hu => by
    linarith [H2 n, mul_le_mul_of_nonneg_left (add_le_add (le_refl w.U) hu) (zero_le_one.trans extend_with_witnesses)]
  let WittCoordinateLift : ℝ → ℝ → CanonicalAnticommutationRelations N := fun t β a b => (∃ b₀, w.Dg a b₀) ∧ AffineRelationSystem w.f' 0 L b ∧ (∀ l, ad_action_eq_commutator (mem_of_iterate_smul_relation w.f' 0 b L l) ≤ t) ∧
    ∀ j, w.μ.loc_100 (relation_idempotent_presentation j) (ψ j) a b ≤ β
  have d := s.degree_between_power_bounds l'
  have d' := transform_pow h d.2 (b := c₃) le_rfl
  have exs : ∀ (ξ η : Fin N → Ω) (t β : ℝ), w.U ≤ t → t ≤ M → β ≤ 1 / (W ^ σ : ℕ) → compatible_level_coordinates ξ → compatible_level_coordinates η → coordinate_pair_predicate_condition ξ η (W ^ k₁) (WittCoordinateLift t β) →
      power_series_evaluation_condition (padic_matrix_polynomial_condition P₀ T) (Sum.elim ξ η) ∧ FilteredRationalSection ξ η (W ^ k₁) fun a b => AffineRelationSystem w.f' 0 L b ∧
        (∀ l, ad_action_eq_commutator (mem_of_iterate_smul_relation w.f' 0 b L l) ≤ x * t + G * (w.U + computable_triple_fst (mem_of_iterate_smul_relation w.f 0 a L))) ∧ (computable_triple_fst (mem_of_iterate_smul_relation w.f 0 a L) ≤ W * M →
          (∀ l, ad_action_eq_commutator (mem_of_iterate_smul_relation w.f' 0 b L l) ≤ M) → ∀ j, w.μ.loc_100 (relation_idempotent_presentation j) (ψ j) a b ≤ β + δ) := fun ξ η t β t1 t2 evr_100 i i' g => by
    have exists_subst_hom_preserving_constant : ∀ a b, WittCoordinateLift t β a b → computable_triple_fst (mem_of_iterate_smul_relation w.f' 0 b L) ≤ W * M := fun a b p => hx _ M (t1.trans t2) fun l => (p.2.2.1 l).trans t2
    have o := (g.mono (fun a b p => bas a b p.1 (p.2.1.le (by omega)) (s'.dynamical_setting_of_local_bounds (by linarith) l' (p.2.1.le (by omega))
      (exi_145 s' b p.2.1 (exists_subst_hom_preserving_constant a b p)) (by omega)) fun j => (p.2.2.2 j).trans evr_100) (hT.trans (ackermann_iterate_bound h (by omega)))).on
    refine ⟨o, ((analytic_bound_of_arithmetic_data _ _ _ L W L ρ w.U t Ω ξ η s s' (w.valuation_power_degree_eq (by omega)) le_rfl h_loc_7310 (by omega) (by linarith) (weighted_characteristic_integral le_rfl)
      (wed_100.top_of_power_series_evaluation i o) i (wed_100.eq i i' o ▸ mem_period_sub_iff _) (g.mono (fun a b p => ⟨(dl a p.1).1, p.2.1, (dl a p.1).2, p.2.2.1⟩)
        (ackermann_iterate_bound h (by omega)))).eve_100 (eventually_common_zero_condition _ _ _ _ w.μ _ _ Ω ξ η (W ^ (σ + ρ + 2)) _ β J relation_idempotent_presentation ψ (two_le_pow_of_pos h (by omega))
      ((transform_pow h le_rfl (by omega)).trans d.1) (w.valuation_power_degree_eq l') (w.degree_and_square_le.1.trans (Nat.le_self_pow (by omega) W)) (by linarith)
      (w.double_le_scaled_pow h (by omega)) i (fun j => (symplectic_pairing_from_rows j).imp fun B ⟨⟨A, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩, n⟩ => ⟨⟨A, a1, a2,
        a3.trans (ackermann_iterate_bound h (by omega)), le_one_sub_inv_mul.trans (ackermann_iterate_bound h (by omega)), iterate_two_pow_le_ack⟩, mt (algebraicIndependent_iff.1 i' B) n⟩)
      (g.mono (fun a b p => ⟨cont_diff_at_smul_fderiv_apply s a (dl a p.1).1 (by linarith [(dl a p.1).2]), cont_diff_at_smul_fderiv_apply s' b p.2.1 (exists_subst_hom_preserving_constant a b p), p.2.2.2⟩)
        (d'.trans (ackermann_iterate_bound h (by omega)))))).mono (fun a b ⟨p, q⟩ => ⟨p.2.1, by rw [ex, h_loc_16674]; exact p.2.2, fun y z =>
          h_loc_8447 ▸ q (cont_diff_at_smul_fderiv_apply s a p.1 y) (cont_diff_at_smul_fderiv_apply s' b p.2.1 (hx _ M (t1.trans t2) z))⟩) (matrix_pow_prod_add_single h le_rfl (mul_le_pow_add h cd d' le_rfl) (by omega))⟩
  have symmetric_shear_conjugation : ∀ (ξ η : Fin N → Ω) t β, w.U ≤ t → 0 ≤ β → maximal_valuation_difference w.Dg k ξ η → coordinate_pair_predicate_condition ξ η (W ^ k₁) (WittCoordinateLift t β) := fun ξ η t β a b r =>
    (r1 ξ η r).mono (fun x y p => ⟨⟨y, p⟩, (w.dg _ _ p).2.1, fun l => ((hq.2.1 N _).2.1 l).trans
      (((w.dg _ _ p).2.2 L le_rfl).2.1.trans a), fun j => (symplectic_matrix_satisfies_system _ _ p j).trans b⟩) le_rfl
  have e0 := fun (ξ η : Fin N → Ω) (r : maximal_valuation_difference w.Dg k ξ η) => exs ξ η w.U 0 le_rfl (by linarith) (by positivity) r.1 r.2.1
    (symmetric_shear_conjugation ξ η _ _ le_rfl le_rfl r)
  have main : ∀ n ≤ W ^ ρ, ∀ ξ h_loc_230 η : Fin N → Ω, maximal_valuation_difference w.Dg k ξ h_loc_230 → GradedDomain (PeriodUniformization w.Dg k) n h_loc_230 η →
      compatible_level_coordinates η ∧ coordinate_pair_predicate_condition ξ η (W ^ k₁) (WittCoordinateLift (H n) (3 * n * δ)) := fun n => by
    have base : ∀ n (ξ η : Fin N → Ω), maximal_valuation_difference w.Dg k ξ η → compatible_level_coordinates η ∧ coordinate_pair_predicate_condition ξ η (W ^ k₁) (WittCoordinateLift (H n) (3 * n * δ)) := fun n ξ η r =>
      ⟨r.2.1, symmetric_shear_conjugation ξ η _ _ (by linarith [H0 n]) (by positivity) r⟩
    induction n with
    | zero => rintro - ξ η _ r rfl; exact base 0 ξ η r
    | succ n ih =>
      rintro hn ξ h_loc_230 η r (rfl | ⟨η₁, ⟨coordinate_values, r', r''⟩, p⟩)
      · exact base _ ξ h_loc_230 r
      obtain ⟨i, g⟩ := ih (by omega) coordinate_values η₁ η r'' p
      obtain ⟨def_101, s1⟩ := e0 ξ h_loc_230 r
      obtain ⟨ist_100, s2⟩ := e0 coordinate_values h_loc_230 r'
      obtain ⟨matrix_criterion_of_valuation_reduction, mul_vec_eq_zero_of_det_ne_zero⟩ := exs coordinate_values η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [h_le_8259 n (by omega)]) r'.1 i g
      have determinant_product_equations_of_pos := (analytic_bound_of_arithmetic_data _ _ _ L W L ρ w.U w.U Ω h_loc_230 coordinate_values s' s (w.valuation_power_degree_eq (by omega)).symm le_rfl h_loc_7310 (by omega) (by linarith)
        (by rintro _ ⟨q, hq, rfl⟩; exact (totalDegree_rename_le _ _).trans (weighted_characteristic_integral le_rfl q hq)) (wed_100.top_of_power_series_evaluation r'.1 ist_100).swap r.2.1
        (wed_100.eq r'.1 r.2.1 ist_100 ▸ mem_period_sub_iff _) ((r1 _ _ r').swap.mono (fun b a p => ⟨(w.dg _ _ p).2.1, (w.dg _ _ p).1,
          ((w.dg _ _ p).2.2 L le_rfl).2.1, fun l => ((hq.2.1 N _).2.1 l).trans (dl a ⟨b, p⟩).2⟩) (ackermann_iterate_bound h (by omega)))).swap
      rw [← ex, ← h_loc_16674] at determinant_product_equations_of_pos
      have transfer_of_algebraic_independent_images : W ^ k₁ ≤ W ^ (k₁ + 1) := ackermann_iterate_bound h (by omega)
      refine ⟨i, (path (W ^ (k₁ + 3)) (W ^ (k₁ + 1)) _ _ Ω ξ h_loc_230 coordinate_values η _ _ _ _ (two_le_pow_of_pos h (by omega)) (weighted_characteristic_integral (by omega))
        ((add_assoc _ _ _).trans_le (matrix_pow_prod_add_single h (matrix_pow_prod_add_single h le_rfl le_rfl (c := k₁ + 2) (by omega))
          (matrix_pow_prod_add_single h le_rfl le_rfl (c := k₁ + 2) (by omega)) (by omega))) wed_100 r.1 r.2.1 r'.1 i def_101 ist_100 matrix_criterion_of_valuation_reduction
        (s1.mono (fun _ _ p => p) transfer_of_algebraic_independent_images) ((s2.eve_100 determinant_product_equations_of_pos).mono (fun _ _ p => p) (matrix_pow_prod_add_single h le_rfl le_rfl (by omega)))
        (mul_vec_eq_zero_of_det_ne_zero.mono (fun _ _ p => p) transfer_of_algebraic_independent_images) fun q a b => gen q a (b.trans_eq (pow_mul _ _ _).symm)).mono
        (fun a b' ⟨D, b, a', p1, ⟨p2, transpose_mul_form_eq_form_mul⟩, projection_eq_of_bracket_eq_zero⟩ => ?_) le_rfl⟩
      have frame_residual := (dl a D).2
      have mixed_anticommutator_eq_scaled_delta := fun l => (p1.2.1 l).trans (n1 _ _ le_rfl (by linarith) deformed_anticommutator (frame_residual.trans u4))
      have y2 := hx _ _ (u1.trans mem_subfield_of_algebraic_sequence) fun l => (transpose_mul_form_eq_form_mul.2.2 l).trans (n1 _ _ u1 (by linarith) deformed_anticommutator (hx _ _ u1 mixed_anticommutator_eq_scaled_delta))
      have h_le_4472 := fun l => (projection_eq_of_bracket_eq_zero.2.1 l).trans (binary_cubic_covariant n _ y2)
      have distinguished_value_2 := fun l => (mixed_anticommutator_eq_scaled_delta l).trans (show _ ≤ M by linarith)
      refine ⟨D, projection_eq_of_bracket_eq_zero.1, h_le_4472, fun j => (local_evaluation_rectangle_identity differential_system_pairing _ _ _ a b a' b').trans ?_⟩
      have := p1.2.2 (by linarith) distinguished_value_2 j
      have := p2.2.2 (by linarith) distinguished_value_2 j
      have := projection_eq_of_bracket_eq_zero.2.2 (by linarith) (fun l => (h_le_4472 l).trans (H1 _ (by omega))) j
      push_cast; linarith
  intro n hn ξ h_loc_230 η r p
  obtain ⟨i, g⟩ := main n hn ξ h_loc_230 η r p
  obtain ⟨o, t⟩ := exs ξ η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [h_le_8259 n hn]) r.1 i g
  refine ⟨i, o, t.mono (fun a b p D => ?_) le_rfl⟩
  have frame_residual := (dl a D).2
  have h_le_4472 := fun l => (p.2.1 l).trans ((binary_cubic_covariant n _ (by linarith)).trans (H1 _ (by omega)))
  exact ⟨(cont_diff_at_smul_fderiv_apply s' b p.1 (hx _ M (by linarith) h_le_4472)).2.1, fun j => (p.2.2 (by linarith) h_le_4472 j).trans (h_le_8259 n hn)⟩

end AlgebraicCoordinates_1.K
