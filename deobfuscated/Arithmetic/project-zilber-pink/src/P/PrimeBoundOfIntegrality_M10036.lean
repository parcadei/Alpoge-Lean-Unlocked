import P.IsIntegralOfPrimeLocalTests_M51011

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.valuative_approximation
open Matrix NumberField
open polynomial_differentiation_condition_1 (com_124)

section
variable {n m : ℕ} {L : IntegralLieBracket n} {L₁ : IntegralLieBracket m}
theorem weight_projection_of_frobenius {l : ℕ} [Fact l.Prime] (v : PadicComplexValuation l) {g π : transform_compatible n ℚ_[l]} {h : complex_coordinate_condition n ℚ_[l]} {c N : ℕ} {ρ s : ℝ} (z : IntegralMatrixRealization L c h)
    (hπ : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ N) π) (p : ∀ i, ∀ y ∈ wt L h i, (i ∈ Set.Iic 0 → π *ᵥ y = y) ∧ (i ∉ Set.Iic 0 → π *ᵥ y = 0))
    (a : ∀ y ∈ lo L h 0, Ari_100 (exists_homogeneous_polynomial_over_algebra l) 1 y → ∃ y' ∈ lo L h 0, Ari_100 (exists_homogeneous_polynomial_over_algebra l) ρ (g *ᵥ y - y')) (family_projection_1 : 0 ≤ ρ) {y : complex_coordinate_condition n ℂ}
    (hy : y ∈ lo L (v.κ ∘ h) 0) (s0 : 0 ≤ s) (b : Ari_100 v.toVal s y) :
    ∃ y' ∈ lo L (v.κ ∘ h) 0, Ari_100 v.toVal (l ^ N * ρ * s) (g.map v.κ *ᵥ y - y') := by
  have analytic_at_of_local_condition : (0 : ℝ) < l ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) N
  have u0 : (l : ℚ_[l]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have u : ‖(l : ℚ_[l]) ^ N‖ = ((l : ℝ) ^ N)⁻¹ := by rw [norm_pow, Padic.norm_p, inv_pow]
  have r : ∀ y, π *ᵥ y ∈ lo L h 0 := mem_of_weight_spaces_subset z ((lo L h 0).comap π.mulVecLin) fun i y e => by
    show π *ᵥ y ∈ lo L h 0
    by_cases w : i ∈ Set.Iic 0
    exacts [((p i y e).1 w).symm ▸ mem_lo_of_mem_wt_of_le w e, ((p i y e).2 w).symm ▸ zero_mem _]
  have : ∀ k, ∃ y' ∈ lo L h 0, ∀ i, ‖(g * π) i k - y' i‖ ≤ l ^ N * ρ := fun k => by
    obtain ⟨y', e, w⟩ := a ((l : ℚ_[l]) ^ N • π *ᵥ Pi.single k 1) (Submodule.smul_mem _ _ (r _)) fun i => by
      show ‖(l : ℚ_[l]) ^ N * (π *ᵥ Pi.single k 1) i‖ ≤ 1
      rw [norm_mul, u, mulVec_single_one, inv_mul_le_iff₀ analytic_at_of_local_condition, mul_one]; exact hπ i k
    refine ⟨_, Submodule.smul_mem _ ((l : ℚ_[l]) ^ N)⁻¹ e, fun i => ?_⟩
    rw [← inv_mul_le_iff₀ analytic_at_of_local_condition, ← u, ← norm_mul]
    refine le_of_eq_of_le (congrArg norm ?_) (w i)
    rw [mulVec_smul, mulVec_mulVec, mulVec_single_one, mul_sub, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ u0]; rfl
  choose Y hY hb using this
  have f : (1 - π).map v.κ *ᵥ y = 0 := le_mul_of_difference_bound (LinearMap.ker ((1 - π).map v.κ).mulVecLin) (fun i w y e =>
    annihilator_condition_iff (A := ad L ℚ_[l] h - (i : ℚ_[l]) • 1) (C := 1 - π) (y := y) v.κ (fun x q => by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at q
      rw [sub_mulVec, one_mulVec, (p i x (fixed_or_fixed_iff_ad_eigenvalue.2 q)).1 w, sub_self]) (by
      rw [matrix_action_on_polynomial, map_matrix_ad, sub_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 e, sub_eq_zero, show ((i : ℚ_[l]) • (1 : transform_compatible n ℚ_[l])).map v.κ = (i : ℂ) • 1 from
        Matrix.ext fun a b => by simp [one_apply, apply_ite v.κ], smul_mulVec, one_mulVec])) hy
  rw [matrix_action_on_polynomial, matrix_map_one, sub_mulVec, one_mulVec, sub_eq_zero] at f
  refine ⟨(of Y)ᵀ.map v.κ *ᵥ y, ?_, ?_⟩
  · rw [show (of Y)ᵀ.map v.κ *ᵥ y = ∑ k, y k • v.κ ∘ Y k from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (map_mem_weight_space v.κ (hY k))
  · have := (separating_coordinates_map_residue v (A := g * π - (of Y)ᵀ) fun i k => hb k i).exi_110 b (by positivity) s0
    rwa [matrix_action_on_polynomial, valuation_matrix_mul, sub_mulVec, ← mulVec_mulVec, ← f] at this
theorem small {K : Type} [Field K] {v : Val K} {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {g : transform_compatible m K} {π : transform_compatible n K}
    {h hw y : complex_coordinate_condition n K} {h₁ : complex_coordinate_condition m K} {B r t : ℝ} (vector_submodule_of_matrix : 1 ≤ B) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (e : J * ad L K h = ad L₁ K h₁ * J) (e' : J' * ad L₁ K h₁ = ad L K h * J')
    (galois_valuation_estimate : SquareCornerBounds v r (lo L hw 0) (lo L h 0) ∧ SquareCornerBounds v r (lo L h 0) (lo L hw 0))
    (a : ∀ y ∈ lo L₁ h₁ 0, Ari_100 v (B * B) y → ∃ y' ∈ lo L₁ h₁ 0, Ari_100 v (B * t * (B * B)) (g *ᵥ y - y'))
    (upper_half_plane_value_1 : SeparatingLevelCoordinates v B J) (h_loc_19784 : SeparatingLevelCoordinates v B J') (auxiliary_coefficient_bound : SeparatingLevelCoordinates v B (J' * g)) (h_loc_22478 : SeparatingLevelCoordinates v B π) (k : ∀ y ∈ lo L hw 0, π *ᵥ y = 0)
    (hy : y ∈ lo L hw 0) (b : Ari_100 v B y) : Ari_100 v (B * (B ^ 4 * max r t)) ((π * J' * g * J) *ᵥ y) := by
  have constantZero_1 : 0 ≤ B := one_pos.le.trans vector_submodule_of_matrix
  have p : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ vector_submodule_of_matrix (by norm_num)
  obtain ⟨y₁, m₁, b₁, d₁⟩ := galois_valuation_estimate.1 y hy B constantZero_1 b
  have b₂ := upper_half_plane_value_1.exi_110 b₁ constantZero_1 constantZero_1
  obtain ⟨y₂, m₂, d₂⟩ := a _ (intertwiner_maps_lower_weight_space e m₁) b₂
  have d₃ := monomial_circuit_antitone (h_loc_19784.exi_110 d₂ constantZero_1 (by positivity)) (show _ ≤ B ^ 4 * t from le_of_eq (by ring))
  obtain ⟨y₃, m₃, -, h_le_4040⟩ := galois_valuation_estimate.2 _ (intertwiner_maps_lower_weight_space e' m₂) (B ^ 4) (by positivity) (by
    have := arithmetic_family_sub_2 (monomial_circuit_antitone (auxiliary_coefficient_bound.exi_110 b₂ constantZero_1 (by positivity)) (le_of_eq_of_le (by ring) p))
      (monomial_circuit_antitone d₃ (mul_le_of_le_one_right (by positivity) t1))
    rwa [mulVec_sub, ← mulVec_mulVec, sub_sub_cancel] at this)
  have := h_loc_22478.exi_110 (s := B ^ 4 * max r t) ((Ari_100.add (monomial_circuit_antitone (auxiliary_coefficient_bound.exi_110 (upper_half_plane_value_1.exi_110 d₁ constantZero_1 (by positivity)) constantZero_1 (by positivity))
    (le_of_eq_of_le (by ring) (mul_le_mul p (le_max_left r t) tendsto_inv_pow_at_top_zero (by positivity))))
    (monomial_circuit_antitone d₃ (by gcongr; exact le_max_right r t))).add (monomial_circuit_antitone h_le_4040 (by rw [mul_comm]; gcongr; exact le_max_left r t))) constantZero_1 (by positivity)
  simp only [mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel, k y₃ m₃, sub_zero] at this ⊢
  exact this
end

theorem prime_bound_of_integrality (valuation_condition_of_degree_bounds : kernel_generator_valuation_condition_1) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (parabolic_conjugation_integrality : exists_adjoint_weight_projector) : number_field_subextension_condition := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := weighted_monomial_mem c₁
  obtain ⟨C₃, h₃⟩ := parabolic_conjugation_integrality c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨C₂, h₂⟩ := h₀ C hC
  refine ⟨(C₂ + C₃ + 1) * 8, fun D D' i q s τ q₁ κ q₂ a a' ta h_loc_5229 j hj l hl σ => ?_⟩
  obtain ⟨-, eK, component_mul_projection_apply, -, -, -, transcendence_basis_specialization_step⟩ := κ.on l hl
  obtain ⟨k, hk, w⟩ := (ta.2.2 l).2 hl
  obtain ⟨k', hk', w'⟩ := (h_loc_5229.2.2 l).2 hl
  rw [component_mul_projection_apply] at hk hk'
  rw [eK] at w w'
  generalize κ.d l hl = d at hk hk' w w' transcendence_basis_specialization_step
  have S := (h₂ _ _ _ _ _ _ _ _ _ d k hk).1 k' hk' _ (mul_mem w (inv_mem w'))
  have S' := ((h₂ _ _ _ _ _ _ _ _ _ d k' hk').1 k hk _ (mul_mem w' (inv_mem w))).2.1
  have gp : ∀ k ∈ d.P C, k * κ.g.t l ∈ G κ.D₁.L ℚ_[l] := fun k m => (G _ _).mul_mem m.1.1.1.1.1 d.tt.1.1
  have hG := mul_mem ((G _ _).mul_mem (gp k hk) (mul_mem w (inv_mem w')).1.1) (inv_mem (gp k' hk'))
  obtain ⟨π, -, hπ, h_lt_448⟩ := h₃ _ _ _ (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1 d.h' d.ty.2 (d.norm_sq_mul_pow_le_sum_of_squares.1 _ (by simp)) (Set.Iic 0)
  clear h₀ h₂ h₃ gp eK component_mul_projection_apply
  have eg : ∀ (a a' : growth_subalgebra κ.D₁.n) x x', x * (x⁻¹ * admissible_polynomial_family_estimate l a * (x'⁻¹ * admissible_polynomial_family_estimate l a')⁻¹) * x'⁻¹ = admissible_polynomial_family_estimate l (a * a'⁻¹) := fun a a' x x' => by
    rw [map_mul, map_inv]; group
  simp only [eg] at S S' hG
  rw [show a' * a⁻¹ = (a * a'⁻¹)⁻¹ by group] at S'
  generalize a * a'⁻¹ = g at S S' hG ⊢
  obtain ⟨⟨S₁, S₂⟩, S₃, S₄⟩ := S
  have q0 := κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  have quadratic_forms_eq_sum_embeddings : ((τ.v l).ν q₁)⁻¹ = l.1 ^ q₁.factorization l := by rw [one_le_mul_frobenius_valuation, isi_100 l q0, inv_inv]
  have evr_100 : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ (exists_quartic_decomposition l)
  have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (exists_quartic_decomposition l)
  have nm := fun y hy s => weight_projection_of_frobenius (τ.v l) (y := y) (s := s) d.ty.2 (pow_mul (l.1 : ℝ) _ C₃ ▸ hπ) h_lt_448 S₄ (by positivity) hy
  have finite_type_countable_fibre_relations := fun {ι μ : Type} {q : ℕ} {A : Matrix ι μ ℂ} (a : inv_smul_labelled_row_array q A) (e : q ∣ q₁) => quadratic_forms_eq_sum_embeddings ▸ separating_coordinates_map σ valuation_condition_of_degree_bounds (τ.v l).toVal a e q0
  have h_loc_22478 := fun j => finite_type_countable_fibre_relations (s.definable_coordinate_bounds.2.1.pr j).2.1 κ.num.1
  have upper_half_plane_value_1 := finite_type_countable_fibre_relations κ.b.rat.2.2.1 dvd_rfl
  have h_loc_19784 := finite_type_countable_fibre_relations κ.b.rat.2.2.2.1 dvd_rfl
  have exi_122 := separating_one_sub_sum evr_100 h_loc_22478
  rw [← sum_root_multiplicity_eq_degree, ← matrix_map_one σ, ← matrix_action_on_polynomial, map_projector_complement σ s.definable_coordinate_bounds.2.1] at exi_122
  have G₁ := separating_coordinates_map_residue (τ.v l) S₁
  have G₂ := separating_coordinates_map_residue (τ.v l) S₂
  have W : ∀ g : growth_subalgebra κ.D₁.n, admissible_polynomial_family_estimate l g ∈ G κ.D₁.L ℚ_[l] → ∀ r, 0 ≤ r → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) r ((admissible_polynomial_family_estimate l g).1 * (1 - d.e₁)) →
      κ.b.J'.map σ * d.e₁.map (τ.v l).κ = 0 → SeparatingLevelCoordinates (τ.v l).toVal (l.1 ^ q₁.factorization l * r) (κ.b.J'.map σ * com_124 g.1) :=
    fun g m r tendsto_inv_pow_at_top_zero b e => by
      have := h_loc_19784.mul (separating_coordinates_map_residue (τ.v l) b) (by positivity) tendsto_inv_pow_at_top_zero
      rwa [mul_sub, mul_one, ← show d.e₁ * (admissible_polynomial_family_estimate l g).1 = (admissible_polynomial_family_estimate l g).1 * d.e₁ from m.2.1 _ d.cut.1, matrix_action_on_polynomial, valuation_matrix_mul, map_admissible_matrix, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.zero_mul,
        sub_zero] at this
  have W₁ := W g hG _ (by positivity) S₃
  have W₂ := W g⁻¹ (map_inv (admissible_polynomial_family_estimate l) g ▸ inv_mem hG) _ (by positivity) S'
  have jp := (lie_bracket_retract_conditions κ.b s.mul_ad_eq_zero_of_weights.1.fa.2.2.1).map σ
  rw [← map_inv] at G₂
  simp only [map_admissible_matrix, pow_add, pow_mul', mul_comm (q₁.factorization l)] at G₁ G₂ W₁ W₂ nm
  simp only [map_mul, map_pow, is_integral_trace, valuation_matrix_mul, complexify_map_aut, map_projector_complement σ s.definable_coordinate_bounds.2.1, inv_eq_iff_eq_inv.1 quadratic_forms_eq_sum_embeddings, pow_mul' _ 8 (τ.a l)]
  generalize (l.1 : ℝ) ^ q₁.factorization l = b at *
  generalize (l.1 : ℝ) ^ τ.a l = A at *
  have up : ∀ e ≤ C₂ + C₃ + 1, b ^ e ≤ b ^ (C₂ + C₃ + 1) := fun e => pow_le_pow_right₀ evr_100
  have u1 := (pow_one b).ge.trans (up 1 (by omega))
  have mem_subfield_of_algebraic_sequence := (pow_succ' b C₂).ge.trans (up _ (by omega))
  have triple_sub_one_mul_eq_zero : A ^ 4 * b ^ C₂ ≤ A ^ 4 * b ^ (C₂ + C₃ + 1) := by gcongr; omega
  have u4 : b ^ C₃ * (b ^ C₂ / A) ≤ b ^ (C₂ + C₃ + 1) * A⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_right (up _ (by omega)) (by positivity)
  rw [inv_pow, pow_mul]
  replace evr_100 := evr_100.trans u1
  generalize b ^ (C₂ + C₃ + 1) = B at *
  replace h_loc_22478 := log_sup_difference_estimate (h_loc_22478 j) u1
  replace upper_half_plane_value_1 := log_sup_difference_estimate upper_half_plane_value_1 u1
  replace h_loc_19784 := log_sup_difference_estimate h_loc_19784 u1
  replace exi_122 := log_sup_difference_estimate exi_122 u1
  have constantZero_1 : 0 < B := one_pos.trans_le evr_100
  have fin : ∀ {x y t : ℝ} {X : transform_compatible D.n ℂ} {Y : Matrix (Fin D.n) (Fin κ.D₁.n) ℂ} {Y' : transform_compatible κ.D₁.n ℂ}, SeparatingLevelCoordinates (τ.v l).toVal x X →
      SeparatingLevelCoordinates (τ.v l).toVal y (Y * Y') → 0 ≤ x → 0 ≤ y → x * y * B ≤ t * B ^ 8 →
      (τ.v l).ν (X * Y * Y' * κ.b.J.map σ).trace * (B ^ 8)⁻¹ ≤ t := fun a b p q w => by
    rw [mul_inv_le_iff₀ (by positivity), Matrix.mul_assoc _ _ (_ : transform_compatible κ.D₁.n ℂ)]
    exact (compare_approximate_root_translations ((a.mul b p q).mul upper_half_plane_value_1 (by positivity) constantZero_1.le) (by positivity)).trans w
  refine ⟨fin ((((h_loc_22478.mul h_loc_19784 constantZero_1.le constantZero_1.le).mul (log_sup_difference_estimate G₁ triple_sub_one_mul_eq_zero) (by positivity) (by positivity)).mul upper_half_plane_value_1 (by positivity) constantZero_1.le).mul exi_122
    (by positivity) constantZero_1.le) (h_loc_19784.mul (log_sup_difference_estimate G₂ triple_sub_one_mul_eq_zero) constantZero_1.le (by positivity)) (by positivity) (by positivity) (le_of_eq (by ring)),
    fun nb => ?_⟩
  obtain ⟨o₁, o₂, -⟩ := transcendence_basis_specialization_step.off σ nb
  replace W₁ := log_sup_difference_estimate (W₁ o₁) mem_subfield_of_algebraic_sequence
  replace W₂ := log_sup_difference_estimate (W₂ o₁) mem_subfield_of_algebraic_sequence
  have X := h_loc_22478.mul W₁ constantZero_1.le constantZero_1.le
  rw [← Matrix.mul_assoc] at X
  refine ⟨fin ((X.mul upper_half_plane_value_1 (by positivity) constantZero_1.le).mul exi_122 (by positivity) constantZero_1.le) W₂ (by positivity) constantZero_1.le
    (le_of_eq_of_le (by ring) ((pow_le_pow_right₀ evr_100 (show 6 ≤ 8 by norm_num)).trans_eq (one_mul _).symm)), fun integral_projection_criterion => ?_⟩
  have tendsto_inv_pow_at_top_zero := (τ.pl l hl).2.2.2.1.le
  replace o₂ := o₂ fun z m => integral_projection_criterion z (le_sup_left (a := s.L) m)
  rw [map_eq_self_of_character_agreement σ (s.definable_coordinate_bounds.2.1.pr j).2.2.1 fun z m => integral_projection_criterion z (le_sup_right (a := s.L) m)] at h_loc_22478 ⊢
  refine fin (x := B * (B ^ 4 * max (τ.r l) A⁻¹)) (fun p k => ?_) W₂ (by positivity) constantZero_1.le
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ evr_100 (show 7 ≤ 8 by norm_num)) (by positivity)))
  have hw := τ.sum_vanishes_iff_on_uniqueness_sets.w.1
  have := small evr_100 tendsto_inv_pow_at_top_zero (t := A⁻¹) (by positivity) (inv_le_one_of_one_le₀ A1) (o₂ ▸ jp.ad_map_eq_conjugate _) (o₂ ▸ jp.intertwines_adjoint_action _)
    ((τ.pl l hl).2.2.2.2.2.2.1 0) (fun y m b => (nm y m _ (by positivity) b).imp fun y' e => ⟨e.1, monomial_circuit_antitone e.2 (by gcongr)⟩) upper_half_plane_value_1 h_loc_19784 W₁ h_loc_22478
    (fun y => projection_eq_zero_of_opposite_weights s.R' j hw hj) (y := fun p => (1 - ∑ j, s.R'.π j) p k) (mem_lo_of_mem_wt_of_le le_rfl (fixed_or_fixed_iff_ad_eigenvalue.2 (by
      rw [Int.cast_zero, zero_smul]
      exact (s.R'.isolate_weight_component _ hw).1 _ (by have := complement_projection_mem s.R' (Pi.single k 1); rwa [mulVec_single_one] at this)))) (fun p => exi_122 p k) p
  exact this
end finite_scale_index.finitary_prime_condition.valuative_approximation
