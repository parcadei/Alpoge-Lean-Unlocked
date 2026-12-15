import P.MatrixBoundsOfEntrywiseApprox_M31229
import P.OneMatrixAction_M00471
import P.ExistsIterateStablePrimeSubset_M57231

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Int_100
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100 exists_uniform_exponential_scale)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open SiegelGeometry.weighted_degree_sequence_condition.G (fraction_field_image_mono_2 two_le_exp_of_two_le)
variable {D : IsHypersurfacePresentation}

theorem representation_row_bound {n : ℕ} {A : transform_compatible n ℤ} {B B' : ℝ} (h : has_normalized_inverse_data B A) (l : B ≤ B') : has_normalized_inverse_data B' A := fun i j => (h i j).trans l
theorem translated_subobject_le {B : ℝ} (h : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (one_le_two.trans h) c.succ_ne_zero
theorem projective_point_field_condition_mono_1 {y : complex_coordinate_condition D.n ℝ} {Y Y' : ℝ} (h : Y ≤ Y') : projective_point_field_condition D y Y → projective_point_field_condition D y Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem reduce_matrix_mul_1 {n : ℕ} (l : ℕ) (a b : transform_compatible n ℤ) : pow_100 l (a * b) = pow_100 l a * pow_100 l b := Matrix.map_mul (f := Int.castRingHom (ZMod l))
theorem conjugate_power_bound (l : ℕ) (α δ x : D.norm_kronecker_eq_mul 3) {v : transform_compatible D.n ℤ} {w : transform_compatible D.n (ZMod l)} (h : pow_100 l x.1.1 * pow_100 l v = w * pow_100 l x.1.1) :
    pow_100 l (δ * x * α⁻¹).1.1 * pow_100 l (α.1.1 * v * α.1⁻¹.1) = pow_100 l δ.1.1 * w * pow_100 l δ.1⁻¹.1 * pow_100 l (δ * x * α⁻¹).1.1 := by
  have k : ∀ (γ : D.norm_kronecker_eq_mul 3) (z : transform_compatible D.n (ZMod l)), pow_100 l γ.1⁻¹.1 * (pow_100 l γ.1.1 * z) = z := fun γ z => by
    rw [← mul_assoc, show pow_100 l γ.1⁻¹.1 * pow_100 l γ.1.1 = 1 from (L.lift_mul_inv_and_inv_mul γ.1).2, one_mul]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, reduce_matrix_mul_1, mul_assoc, k]
  rw [← mul_assoc (pow_100 l x.1.1), h, mul_assoc]

theorem congruent_twisted_action_condition {G : Type} [Group G] (σ σ' : G →* D.norm_kronecker_eq_mul 3) (h : ∀ γ, ConjugatePeriodLattice 4 (σ γ).1.1 1) (h' : ∀ γ, ConjugatePeriodLattice 4 (σ' γ).1.1 1)
    (y : transform_compatible D.n ℤ) : group_map_condition fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 := fun γ => by
  obtain ⟨p, hp⟩ := exists_matrix_difference_multiple.1 (h γ)
  obtain ⟨q, hq⟩ := exists_matrix_difference_multiple.1 (h' γ⁻¹)
  rw [map_inv] at hq
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (frobenius_semilinear_generation : polynomial_relation_condition_16) (gp : prime_power_residue_ring) (D : IsHypersurfacePresentation) (c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.norm_kronecker_eq_mul 3) (A : Set G)
    (y : transform_compatible D.n ℤ) (o : G → transform_compatible D.n ℤ) (Y B : ℝ) (K m : ℕ), (∀ γ, o γ = (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) → B = Real.exp Y ^ c₁ →
    Submonoid.closure A = ⊤ → (∀ γ, ConjugatePeriodLattice 4 (σ γ).1.1 1) → (∀ γ, ConjugatePeriodLattice 4 (σ' γ).1.1 1) → 2 ≤ Y → 2 ≤ B → has_normalized_inverse_data B y → HomogeneousMonomialCircuit σ A B →
    HomogeneousMonomialCircuit σ' A B → 0 < m → (m : ℝ) ≤ B ^ c₂ → ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ ScaleDominates → ∀ v v' : transform_compatible D.n (ZMod l), ((∀ γ, pow_100 l (o γ) * v = v' * pow_100 l (o γ)) → l ∣ m) →
        IsFractionFieldImage K c fun γ => pow_100 l (o γ) * v = v' * pow_100 l (o γ) := by
  obtain ⟨c₃, frobenius_semilinear_generation⟩ := frobenius_semilinear_generation D
  obtain ⟨c₄, gp⟩ := gp D.n
  obtain ⟨c, hc⟩ := exists_uniform_valuation_bound_of_is_algebraic (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y o Y B K m ho e gen f f' hY hB hy s s' m1 dot_product_singleton_words => ?_⟩
  obtain rfl := funext ho
  subst e
  obtain ⟨b, -⟩ := frobenius_semilinear_generation G σ σ' A y _ hB hy s s'
  obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (congruent_twisted_action_condition σ σ' f f' y) (hB.trans (translated_subobject_le hB _))
    fun k γ hw => representation_row_bound (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * ScaleDominates, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul dot_product_singleton_words power_growth_estimate_of_le_pow (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · exact (polynomial_bound_by_sixth_power l hl (fun k => hd (k.mul_left _)) ((AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v').comp
      (Int.castRingHom (ZMod l)).mapMatrix.toAddMonoidHom)).elim (fun k => (hd ((h fun γ => sub_eq_zero.1 (k γ)).mul_right _)).elim)
      (fraction_field_image_mono_2 (fun _ k => sub_eq_zero.2 k) (by omega))

def uniform_polynomial_criterion (W : ℝ) (p : ℕ → Prop) : Prop := ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp W ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → p l
theorem uniform_polynomial_criterion.mono {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, p l → p' l) : uniform_polynomial_criterion W p → uniform_polynomial_criterion W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l (c l x y)⟩
theorem uniform_polynomial_criterion.projective_point_condition_mono {W : ℝ} {q : Prop} {p : ℕ → Prop} (l : 0 ≤ W) (h : q → uniform_polynomial_criterion W p) : uniform_polynomial_criterion W fun l => q → p l := by
  by_cases k : q
  exacts [(h k).mono le_rfl fun _ a _ => a, ⟨1, one_pos, Nat.cast_one.trans_le (Real.one_le_exp l), fun _ _ _ a => absurd a k⟩]

theorem tendsto_of_flat_valuation_transfer (valuation_aeval_eq_one_map : analytic_differential_hypothesis_2) (pro_100 : even_theta_parameter_criterion) (gp : prime_power_residue_ring) (frobenius_semilinear_generation : polynomial_relation_condition_16) (prime_condition_of_height_bounds : analytic_local_constraints) (en : number_field_polynomial_height_condition_6) (adjoin_image_eq_top_of_base_change : uniform_transform_bound_3) (D : IsHypersurfacePresentation) (c₀ : ℕ) : ∃ c : ℕ,
    ∀ (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (conjugate_point_condition g d e)) Γ A a Y, FermionicVacuumRelations c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), root_coordinate_condition D U (R.pt false s.2.1) → D.HomogeneousMetricData U N v →
    (N : ℝ) ≤ Real.exp Y → ¬ projective_point_field_condition D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ exists_prime_support_log_norm_le R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      uniform_polynomial_criterion ((Y + K) ^ c) fun l => ∀ v', IsFractionFieldImage K c fun γ : Γ =>
        pow_100 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * pow_100 l v = v' * pow_100 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (arithmeticAction_1 (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      uniform_polynomial_criterion ((Y + K) ^ c) fun l => IsFractionFieldImage K c fun γ : Γ => Commute (pow_100 l (R.ρ false (γ * T * γ⁻¹)).1.1) (pow_100 l v) := by
  obtain ⟨c₁, valuation_aeval_eq_one_map⟩ := valuation_aeval_eq_one_map D
  obtain ⟨c₂, prime_condition_of_height_bounds⟩ := prime_condition_of_height_bounds D
  obtain ⟨c₃, fin⟩ := fin frobenius_semilinear_generation gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := en D
  obtain ⟨h_loc_8047, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change D c₀
  refine ⟨c₃ + (h_loc_8047 + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp hN cont_diff_at_smul_fderiv_apply => ?_⟩
  have G := P.g_of_lefschetz_and_symmetric_operators pro_100
  have hY := P.two
  have ms := point_section_mem_span (R := R) P.local_orbit_comparison.1 hs
  have not_countable_image_ball : ¬ Core (commute_or_bounded_common_multiple R Γ false) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := adjoin_image_eq_top_of_base_change g R Γ _ A a Y G hb
    refine cont_diff_at_smul_fderiv_apply (projective_point_field_condition_mono_1 ?_ (en Γ _ _ A _ G.pro_100 G.gen (hY.trans (translated_subobject_le hY h_loc_8047)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) h_loc_8047.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := two_le_exp_of_two_le hY
  have l1 := translated_subobject_le e0 c₁
  have exists_square_decomposition_of_quartic := l1.trans (translated_subobject_le (e0.trans l1) c₁)
  have exi_119 := exists_square_decomposition_of_quartic.trans (translated_subobject_le (e0.trans exists_square_decomposition_of_quartic) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((valuation_aeval_eq_one_map y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have norm_sq_mul_pow_le_sum_of_squares := fun j (γ : D.norm_kronecker_eq_mul 3) q n => ((sz _ (m0 j) _ (matrix_action_mem_of_maps_le γ (m0 j)) q _ exists_square_decomposition_of_quartic n).2 _ γ.2 rfl).imp (representation_row_bound · (up exists_square_decomposition_of_quartic))
    (representation_row_bound · (up exists_square_decomposition_of_quartic))
  have s0 : HomogeneousMonomialCircuit (commute_or_bounded_common_multiple R Γ false) A _ := fun γ m => norm_sq_mul_pow_le_sum_of_squares false _ (P.eq γ m false) (hb.trans exists_square_decomposition_of_quartic)
  obtain ⟨r1, r2⟩ := prime_condition_of_height_bounds Γ _ _ A _ G.pro_100 G.gen (e0.trans exi_119) _ ms U N v (L.lie_compatible_of_small_range ha.1) hp (hN.trans exi_119) s0
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_loc_8047 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b combine_algebra_blocks q ne => ?_, fun T q ne => ?_⟩
  · have s1 : HomogeneousMonomialCircuit (commute_or_bounded_common_multiple R Γ true) A _ := fun γ m => norm_sq_mul_pow_le_sum_of_squares true _ (P.eq γ m true) ((sz _ (combine_algebra_blocks.2 true) _ (m0 true) (is_symm_smul_single_zero (q true)) _ l1
      ((sz _ (m0 false) _ (combine_algebra_blocks.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨m, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (r1 s1 ⟨b, combine_algebra_blocks⟩ ne).resolve_left not_countable_image_ball
    exact uniform_polynomial_criterion.mono w (fun l k v' => fraction_field_image_mono_2 (fun _ x => x) (Nat.le_add_right _ _) (k _ v' (ad_mul_vec_eq_inclusion_mul_ad_mul_projection l v')))
      (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.pro_100.four true) (G.pro_100.four false) hY (e0.trans exi_119) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans exi_119)) s1 s0 shifted_commutator_sandwich_eq_zero mul_106)
  · have derivation_pairing := (norm_sq_mul_pow_le_sum_of_squares false _ q (hb.trans exists_square_decomposition_of_quartic)).1
    obtain ⟨m, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (r2 T derivation_pairing ne).resolve_left not_countable_image_ball
    exact uniform_polynomial_criterion.mono w (fun l k => fraction_field_image_mono_2 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection l)))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.pro_100.four false) (G.pro_100.four false) hY (e0.trans exi_119) derivation_pairing s0 s0 shifted_commutator_sandwich_eq_zero mul_106)

theorem exists_cone_parameters : local_analytic_polynomial_condition := by
  intro _ _ _ differential_extension_condition_holds bp ind us polynomial_identity_holds_1 exists_integral_commutator_expansion valuation_aeval_eq_one_map constant_prod_pow_pred_eq_one pro_100 gp frobenius_semilinear_generation proj_comp_smul_add prime_condition_of_height_bounds en ch adjoin_image_eq_top_of_base_change D c₀ d _
  obtain ⟨c1, h1⟩ := polynomial_relation_of_analytic_bounds differential_extension_condition_holds bp ind us polynomial_identity_holds_1 exists_integral_commutator_expansion constant_prod_pow_pred_eq_one ch D c₀
  obtain ⟨c2, h2⟩ := tendsto_of_flat_valuation_transfer valuation_aeval_eq_one_map pro_100 gp frobenius_semilinear_generation prime_condition_of_height_bounds en adjoin_image_eq_top_of_base_change D c₀
  obtain ⟨_, proj_comp_smul_add⟩ := proj_comp_smul_add D
  refine ⟨(c1 + 2) * c2 + 2, fun g R e _ X h S Γ hX a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 => ?_⟩
  obtain ⟨r, y, n, β, eve_101, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7
  refine ⟨r, y, n, β, eve_101, T, hP, fun s hs U N v K κ evr_100 blm_100 def_100 => or_iff_not_imp_left.2 fun eval2_smul_of_is_homogeneous => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have polynomial_condition_6 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ polynomial_condition_6 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ polynomial_condition_6 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 2 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.aeval_preserves_congruence fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (arithmetic_image_analytic_locus α evr_100)
    ((proj_comp_smul_add U _ N v (L.lie_compatible_of_small_range evr_100.1) blm_100).2.2 _ α.2) (def_100.trans (Real.exp_le_exp.2 hXY)) fun k => eval2_smul_of_is_homogeneous (projective_point_field_condition_mono_1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (inverse_action_action α.1 (R.pt false s.2.1) ▸ projective_field_condition_action α⁻¹ k))
  have antilinear_part_eq : ∀ i z, arithmeticAction_1 (α * (κ i)⁻¹).1 (arithmeticAction_1 (κ i).1 z) = arithmeticAction_1 α.1 z := fun i z => (matrix_mul_action_eq_comp_apply _ _ _).trans (congrArg _ (inverse_action_action _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, uniform_polynomial_criterion ((X ^ c1 + K) ^ c2) fun l => (∃ b, TwoPointTestFunction D (fun u => R.pt false (β i u).1) b ∧
      TwoPointTestFunction D (fun u => R.pt true (β i u).1) (arithmeticAction_1 (κ i).1 b)) → R.pt true s.2.1 ≠ arithmeticAction_1 (κ i).1 (R.pt false s.2.1) →
      ∀ v', IsFractionFieldImage K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (pow_100 l v) v' (κ i) (T i) γ true := fun i => by
    refine uniform_polynomial_criterion.projective_point_condition_mono p0 fun ⟨b, l1, exists_square_decomposition_of_quartic⟩ => uniform_polynomial_criterion.projective_point_condition_mono p0 fun ne => uniform_polynomial_criterion.mono le_rfl (fun l k v' => ?_)
      ((H i).1 (arithmeticAction_1 α.1 b) ?_ ?_ fun z => ne ?_)
    · refine fraction_field_image_mono_2 (fun γ q => ?_) cc (k (pow_100 l (α * (κ i)⁻¹).1.1 * v' * pow_100 l (α * (κ i)⁻¹).1⁻¹.1))
      have := conjugate_power_bound l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have matrix_reduction_of_auxiliary_bounds : ∀ γ : D.norm_kronecker_eq_mul 3, Continuous (arithmeticAction_1 γ.1) := fun γ => (L.exists_congruent_lift_of_small_coordinates ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => arithmeticAction_1 (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.exists_integral_commutator_expansion i).2 (t * I) (by simpa [matrix_point_compatibility] using ht), rfl⟩), fun _ => matrix_action_mem_of_maps_le α l1.1⟩
      cases j
      · exact ((matrix_reduction_of_auxiliary_bounds α).tendsto _).comp l1.2
      · have := ((matrix_reduction_of_auxiliary_bounds (α * (κ i)⁻¹)).tendsto _).comp exists_square_decomposition_of_quartic.2
        rw [antilinear_part_eq] at this
        exact this
    · rintro (_ | _)
      · exact arithmetic_action_preserves_equiv_1 α ((hE i false).2 b l1)
      · have := arithmetic_action_preserves_equiv_1 (α * (κ i)⁻¹) ((hE i true).2 _ exists_square_decomposition_of_quartic)
        rw [antilinear_part_eq] at this
        exact this
    · exact (inverse_action_action (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (antilinear_part_eq i _).symm)).trans (inverse_action_action _ _))
  have A2 : ∀ i, uniform_polynomial_criterion ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 →
      ∀ v', IsFractionFieldImage K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (pow_100 l v) v' (κ i) (T i) γ false := fun i => by
    refine uniform_polynomial_criterion.projective_point_condition_mono p0 fun ne => uniform_polynomial_criterion.mono le_rfl (fun l k _ => fraction_field_image_mono_2 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (conjugate_action_intertwines α _ _)).mpr (arithmetic_action_preserves_equiv_1 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := conjugate_power_bound l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← reduce_matrix_mul_1 l α.1.1, ← reduce_matrix_mul_1 l (α.1.1 * v)] at this
    exact this
  refine uniform_polynomial_criterion.mono ?_ (fun l k i v' => ⟨fun x z => (k i).1 x z v', fun x => (k i).2 x v'⟩) (exists_uniform_exponential_scale _ _ A1 A2)
  have := hP.card
  calc (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr <;> linarith
    _ = _ := by rw [← pow_mul]; ring

end finite_scale_index.lie_matrix_subgroup.Int_100
