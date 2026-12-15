import P.LocalModelCompatibility_M34731
import P.ExistsResidueSpecialization_M35742
import P.ExistsResidueSpecialization_M98585

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.spanning_family_vanishing_criterion
open Matrix finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization MvPolynomial finite_scale_index.dist_le_of_observable_family_close.T
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is SurjectiveParabolicLieEndomorphism)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ε : m.κ ≃ Fin (C.r 3)} {W : LocalEvaluationField D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {j M w p : ℕ} {f : T.R} {a : W.F} {x : T.X} {y : complex_coordinate_condition D.n ℝ} {B : Subgroup T.G} {v : PadicComplexValuation p}

theorem lie_action_mem (o : ProjectiveRealization T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem projection_smul_2 (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 x _).2 ⟨c, rfl⟩).symm
theorem exists_unit_smul_section (o : ProjectiveRealization T D) (x : T.X) : ∃ c : ℂˣ, x = c • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (lie_action_mem o x)).1
theorem exists_normalized_scalar (x : T.X) : admissible_weight.field_range_le_of_ratios_generate (D' := D) o 1 x = o.pr x := trace_one_ne_zero_of_finite_extension _
theorem power_mem_graded_piece (k : m.κ) (j : ℕ) : T.ideal_tuple_condition j (m.z k ^ j) := by simpa using total_degree_pow_le_of_mul_le (m.map_zeta_ratio_inv_action k) j
theorem eval_chart_coordinate (c : ℂˣ) (x : T.X) (k : m.κ) : T.ev (c • x) (m.z k) = c * T.ev x (m.z k) := (m.map_zeta_ratio_inv_action k c x).trans (by rw [pow_one])
theorem affine_coordinate_relation_1 (h : admissible_real_coordinates v C y) (n : C.θ 3 y i ≠ 0) (k : ∀ l, C.θ 3 y l / C.θ 3 y i ∈ v.V) : ScaledLaurentMonomialData v C i y := by
  obtain ⟨i', a, n', b, E, c, d⟩ := h
  refine ⟨a, n, k, E, c, fun l q => ?_⟩
  rw [← div_mul_div_cancel₀ n', map_mul, d l q, one_mul]
  exact (is_unit_at_iff_valuation_eq_one _ (k i')).2 fun r => ((norm_lt_one_iff_mem_of_fraction _).1 r).elim (div_ne_zero n' n) fun z => z (by rw [inv_div]; exact b i)
section
variable (L : admissible_weight.Sig_100 (D' := D) o 1 M B) (M0 : 0 < M) (wt : RationalBoxApproximation.DifferentialHeightData D M (C.θ M) w)
include L M0 wt
theorem exists_homogeneous_theta_representation (fx : f ∈ T.exists_base_coordinates_of_galois_stable_line B) (d : T.ideal_tuple_condition (w * j) f) : ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous (T.k * j) ∧
    ∀ y ∈ D.X, T.ev (o.sec y) f = eval (C.θ M y) P := (wt.2 _ _).1 (by
  rw [mul_left_comm]
  exact (o.exists_valuation_comparison_family M _ _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ h e => fx a ((L a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩)
theorem exists_weighted_evaluation_expansion {P : MvPolynomial _ ℂ} (h : P.IsHomogeneous T.k) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R),
    (∀ e, g e ∈ T.exists_base_coordinates_of_galois_stable_line B) ∧ ∀ y ∈ D.X, ∀ u : ℂˣ, ∑ e, c e * T.ev (u • o.sec y) (g e) = u ^ w * eval (C.θ M y) P := by
  obtain ⟨l, c, g, a, b⟩ := (o.exists_valuation_comparison_family M w _ M0).1 (mul_comm w _ ▸ (wt.2 _ fun y => eval (C.θ M y) P).2 ⟨P, h, fun _ _ => rfl⟩)
  refine ⟨l, c, g, fun e r k => ?_, fun y k u => ?_⟩
  · obtain ⟨γ, q, z⟩ := (L r).1 k
    exact (a e).2 r γ q (by simpa using z)
  · rw [b y k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => (congrArg _ ((a e).1 u _)).trans (mul_left_comm _ _ _)
end
theorem exists_lift_mul_coordinate_pow (ψ : W.F ≃+* T.F) {k : m.κ} (n : m.z k ≠ 0) (d : T.ideal_tuple_condition j f) : ∃ a, T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f := by
  obtain ⟨b, e⟩ := (T.mem_range_iff_exists_quotient _).2 ⟨j, f, _, d, power_mem_graded_piece k j, rfl⟩
  exact ⟨ψ.symm b, by rw [ψ.apply_symm_apply, e, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero_iff _ local_inclusion_injective).2 n))]⟩
theorem exists_nonzero_product_inv_mem {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} (A : W.LocalArithmeticCompatibility H N) (j : Fin W.n) : ∃ E ∈ C.𝒯 3,
    ∏ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (∏ l ∈ insert (W.i j) E, W.f (W.i j) l)⁻¹ ∈ W.S j := by
  obtain ⟨E, hE, exists_monic_division_degree_bound⟩ := A.exists_set_of_variable_factors j
  have group_action_of_lie_data : ∀ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (W.f (W.i j) l)⁻¹ ∈ W.S j := fun l h => by
    obtain ⟨P, z⟩ := exists_monic_division_degree_bound l (Finset.mem_insert.1 h)
    have z : W.h (W.i j) j 1 = W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P := by rw [LocalEvaluationField.h, z, eval₂_mul, eval₂_X]; rfl
    have n := mul_ne_zero_iff.1 (z.symm.trans_ne (A.gen j).2.1)
    have := mul_mem (A.generated_subring_le_iff.1 le_rfl).2.2 (eval_mem_of_sup_inf_closed A.residue_mem_subring (A.indexed_value_mem (j := j)) P)
    rw [z, mul_inv, inv_mul_cancel_right₀ n.2] at this
    exact ⟨n.1, this⟩
  exact ⟨E, hE, Finset.prod_ne_zero_iff.2 fun l h => (group_action_of_lie_data l h).1, by
    rw [← Finset.prod_inv_distrib]; exact prod_mem fun l h => (group_action_of_lie_data l h).2⟩
variable (t : LocalModelCompatibility o m ε W ψ)
include t
theorem polynomial_expression_bound_map_of_monomials (x : T.X) : ∃ c ≠ 0, ∀ k, T.ev x (m.z k) = c * C.θ 3 (o.pr x) (ε k) := by
  obtain ⟨a, h⟩ := t.is.2.1.2
  obtain ⟨c, e⟩ := exists_unit_smul_section o x
  have u : ∀ k, T.ev x (m.z k) = c * a * C.θ 3 (o.pr x) (ε k) := fun k => by rw [mul_assoc, ← h _ (lie_action_mem o x), ← eval_chart_coordinate, ← e]
  obtain ⟨q, k, b⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  obtain ⟨l, r⟩ := Finsupp.support_nonempty_iff.2 fun z : q = 0 => m.common_positive_degree.1.ne' (by rw [← m.common_positive_degree.2 q k, z, map_zero])
  exact ⟨_, left_ne_zero_of_mul (u l ▸ b l r), u⟩
theorem eval_ne_zero_iff_theta_ne_zero (x : T.X) : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := by
  obtain ⟨c, n, h⟩ := polynomial_expression_bound_map_of_monomials t x
  simp [h, n]
theorem transform_div_nat (x : T.X) (k : m.κ) : T.ev x (m.z k) / T.ev x (m.z (ε.symm i)) = C.θ 3 (o.pr x) (ε k) / C.θ 3 (o.pr x) i := by
  obtain ⟨c, n, h⟩ := polynomial_expression_bound_map_of_monomials t x
  rw [h, h, mul_div_mul_left _ _ n, ε.apply_symm_apply]
theorem theta_image_mul_scale (i : Fin (C.r 3)) : T.φ (ψ (W.ζ 1 i)) * T.ι T.ν = T.ι (m.z (ε.symm i)) := by simpa using t.symplectic_comparison_of_auxiliary_bounds 1 i
theorem exists_nonzero_projective_rank : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  rw [← map_ne_zero_iff _ (local_inclusion_injective (T := T)), ← theta_image_mul_scale t]
  simp [T.denominator_ne_zero_and_spec.1]
theorem valuation_eval_degree_bound (n : W.ζ 1 i ≠ 0) (g : T.G) (l : Fin (C.r 3)) :
    T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) * T.ι (m.z (ε.symm i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) := by
  rw [← t.symplectic_comparison_of_auxiliary_bounds, ← theta_image_mul_scale t, ← mul_assoc, ← map_mul, ← map_mul, div_mul_cancel₀ _ n]
theorem eval_polynomial_substitution {k : m.κ} (d : T.ideal_tuple_condition j f) (e : T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f) (n : T.ev x (m.z k) ≠ 0) :
    W.IntegralMatrixHypotheses (o.pr x) a (T.ev x f / T.ev x (m.z k) ^ j) :=
  have b : ∀ f, f ∈ T.exists_base_coordinates_of_galois_stable_line ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  (t.ev x a _).2 ⟨j, f, b _, _, b _, d, power_mem_graded_piece k j, by simp [n], by rwa [map_pow], by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)]⟩
theorem exists_veronese_factorization (S : Subring T.R) (z : ∀ k, m.z k ∈ S) {E} (h : E ∈ C.𝒯 3) : m.z (ε.symm i) ∈ Isr_100 S (∏ l ∈ insert i E, m.z (ε.symm l)) ∧
    ∃ c ∈ m.χ, m.compare_compatible_matrix_images c ∈ Isr_100 S (∏ l ∈ insert i E, m.z (ε.symm l)) := by
  obtain ⟨n, e, h1, h2, h3⟩ := t.is.1.exists_veronese_factorization
  have u : ∀ l ∈ insert i E, m.z (ε.symm l) ∈ Isr_100 S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q =>
    ⟨1, _, prod_mem fun _ _ => z _, (pow_one _).trans (Finset.mul_prod_erase _ _ q).symm⟩
  have u' : ∀ l ∈ insert i E, ∀ r, m.compare_compatible_matrix_images (.single (e.symm fun _ => l) r) ∈ Isr_100 S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q r => by
    obtain ⟨N, b, c, d⟩ := mul_mem (u i (E.mem_insert_self i)) (pow_mem (u l q) (n + 1))
    rw [show m.compare_compatible_matrix_images (.single _ r) = _ ^ r from Finsupp.prod_single_index (h := fun i j => m.z i ^ j) (pow_zero _)]
    refine (Isr_100 S _).pow_mem ⟨N, (∏ r, m.z (ε.symm (e (ε.symm i) r))) * b, mul_mem (prod_mem fun _ _ => z _) c, ?_⟩ r
    rw [d, ← mul_assoc]
    refine congrArg (· * b) (eq_of_agree_on_eigenvectors fun x => ?_)
    obtain ⟨c, -, k⟩ := polynomial_expression_bound_map_of_monomials t x
    obtain ⟨c', k'⟩ := h1 x
    rw [map_mul, map_mul, k', k' (e.symm _), map_pow, map_prod]
    simp only [k, trace_one_ne_zero_of_finite_extension, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have ad : ∀ a b, m.compare_compatible_matrix_images (a + b) = m.compare_compatible_matrix_images a * m.compare_compatible_matrix_images b := fun a b => Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _
  refine ⟨u i (E.mem_insert_self i), ∑ l ∈ E, .single (e.symm fun _ => l) 1 + .single (e.symm fun _ => i) (m.e - E.card),
    (h3 _).2 ⟨by simp [h2 E h, -Finsupp.single_tsub], E, h, fun l q => ⟨e.symm fun _ => l, ?_, 0, by simp⟩⟩, ad _ _ ▸ mul_mem (Finset.sum_induction _
      (m.compare_compatible_matrix_images · ∈ Isr_100 S _) (fun a b r r' => ad a b ▸ mul_mem r r') (one_mem _) fun l q => u' l (Finset.mem_insert_of_mem q) 1)
        (u' i (E.mem_insert_self i) _)⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.finset_sum_apply, ← Finset.add_sum_erase _ _ q]
  simp
theorem level_set_of_backward_orbit (lv : ThresholdIndexedPath M) (L : admissible_weight.Sig_100 (D' := D) o 1 M B) {g} (hg : has_normalized_inverse_data v C M i g) : ∃ (ι : Type) (_ : Finite ι) (u : ι → T.R),
    (∀ a, u a ∈ T.exists_base_coordinates_of_galois_stable_line B) ∧ ScaledAdjointPair_1 u (m.z (ε.symm i)) fun x => g (o.pr x) := by
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  choose r c u fx ev using fun a : Fin (C.r M) × Fin (C.r M) => exists_weighted_evaluation_expansion (P := X a.2 ^ (T.k - 1) * X a.1) L lv.1 wt (by
    simpa [Nat.sub_add_cancel T.kpos] using ((isHomogeneous_X ℂ a.2).pow (T.k - 1)).mul (isHomogeneous_X ℂ a.1))
  refine ⟨Σ a, Fin (r a), inferInstance, fun a => u a.1 a.2, fun a => fx a.1 a.2, fun x₀ k => ?_⟩
  obtain ⟨d, P, Q, a, a', b, b'⟩ := hg.2 _ (lie_action_mem o x₀) ((eval_ne_zero_iff_theta_ne_zero t _).1 k)
  obtain ⟨l₀, z⟩ := Function.ne_iff.1 ((C.base M lv.1 lv.2).1.model.ne _ (lie_action_mem o x₀))
  obtain ⟨Λ, h⟩ : ∃ Λ : _ → MvPolynomial (Σ a, Fin (r a)) ℂ, ∀ x, ∃ e : ℂˣ, ∀ l, aeval (fun a => T.ev x (u a.1 a.2)) (Λ l) =
      e ^ w * C.θ M (o.pr x) l₀ ^ (T.k - 1) * C.θ M (o.pr x) l := ⟨fun l => ∑ e, .C (c (l, l₀) e) * X ⟨(l, l₀), e⟩, fun x =>
    (exists_unit_smul_section o x).imp fun e k l => by simpa [← k, mul_assoc] using ev (l, l₀) _ (lie_action_mem o x) e⟩
  choose e h using h
  refine ⟨aeval Λ P, aeval Λ Q, ?_, fun x k => ?_⟩ <;> simp only [comp_aeval_apply, h]
  · rw [aeval_eq_eval, scalar_of_preserves_annihilator a']
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (e _).ne_zero) (pow_ne_zero _ z))) b
  · rw [aeval_eq_eval, scalar_of_preserves_annihilator a, scalar_of_preserves_annihilator a', ← b' _ (lie_action_mem o x) ((eval_ne_zero_iff_theta_ne_zero t _).1 k), mul_left_comm]
theorem is_algebraic_of_forall_valuation_subrings (exists_integral_commutator_expansion : admissible_weight.polynomial_valuation_principle_2) (h : m.WittCoordinateLift v.V x) : admissible_real_coordinates v C (o.pr x) := by
  simpa only [exists_normalized_scalar] using (((exists_integral_commutator_expansion T D D o 1 C m ⟨1, orbit_approximation_even_scale⟩ t.is.1).2.1 x).2.2.2 p v).1 ⟨1, by rwa [one_smul]⟩
variable (exists_integral_commutator_expansion : admissible_weight.polynomial_valuation_principle_2) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} (A : W.LocalArithmeticCompatibility H N)
include exists_integral_commutator_expansion polynomial_bound_of_canonical_heights A
theorem norm_correction_le_tenth (v : PadicComplexValuation p) : SelfAdjointLieProjection (GoodReductionPrime.norm_correction_le_tenth (W := W) (N := N) (v := v)) := fun M i lv b hb => by
  by_cases n : W.ζ 1 i = 0
  · exact ⟨0, ⟨fun _ _ => zero_mem _, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩
  obtain ⟨B, L, q, -⟩ := (exists_integral_commutator_expansion T D D o 1 C m ⟨1, orbit_approximation_even_scale⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨j, f, hf, d, e⟩ := ((polynomial_bound_of_canonical_heights D C s K T o m ε W ψ l H N t v.V i n b).2.2 M B lv L).1 hb
  have z : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → T.ev (o.sec y) (m.z (ε.symm i)) ≠ 0 := fun y h k => (eval_ne_zero_iff_theta_ne_zero t _).2 (by rwa [(o.sc y h).1])
  refine ⟨fun y => T.ev (o.sec y) f / T.ev (o.sec y) (m.z (ε.symm i)) ^ j, ⟨fun y c => ?_, fun y₀ h k => ?_⟩,
    fun y h k => by simpa only [(o.sc y h).1] using eval_polynomial_substitution t d e (z y h k)⟩
  · have := m.mem_valuation_subring_of_is_integral (T.ev ((Units.mk0 _ (z y c.1 c.2.1))⁻¹ • o.sec y) : T.R →+* ℂ) v.V (m.eval_mem_of_generators_mem_1 fun k => by
      rw [eval_chart_coordinate, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_inv_mul, transform_div_nat t, (o.sc y c.1).1]; exact c.2.2.1 _) (m.sum_smul_div_pow_mem.1 hf).2
    rwa [RingHom.coe_coe, show T.ev _ f = _ * T.ev _ f from d _ _, Units.val_inv_eq_inv_val, inv_pow, ← div_eq_inv_mul] at this
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have finite_of_separating_valuations : m.z (ε.symm i) ∈ ThetaLevelHypotheses B := fun g a => m.mem_subgroup_space_of_mem_top _ g (q.le a)
  obtain ⟨P, a, b⟩ := exists_homogeneous_theta_representation (j := j) L lv.1 wt (mul_mem (pow_mem finite_of_separating_valuations (w * j)) (m.sum_smul_div_pow_mem.1 hf).1) (add_one_mul w j ▸ total_degree_mul_le_of_add_le (power_mem_graded_piece _ _) d)
  obtain ⟨Q, a', b'⟩ := exists_homogeneous_theta_representation (j := j) L lv.1 wt (pow_mem finite_of_separating_valuations _) (power_mem_graded_piece _ _)
  refine ⟨_, P, Q, a, a', b' y₀ h ▸ by simp [z y₀ h k], fun y h k => ?_⟩
  have := z y h k
  rw [← b y h, ← b' y h, map_mul, map_pow, map_pow, add_one_mul, pow_add]
  field_simp
theorem norm_bound_high_imaginary (analytic_integral_condition_holds : integer_exponent_data.analytic_integral_condition_1) (g_of_lefschetz_and_symmetric_operators : IntegralValuations.PairedRepresentationBounds m v.V p) (up : bounded_lattice_pairs_of_mem m v.V)
    (exists_unique_adic_variable_lift : ∀ (M : ℕ) B, M.Coprime p → admissible_weight.Sig_100 (D' := D) o 1 M B → m.Ari_100 B → m.SplitInvariantFrame v.V B) :
    SelfAdjointLieProjection (GoodReductionPrime.norm_bound_high_imaginary (W := W) (N := N) (v := v)) := fun M j g lv eventually_distance_bound_of_rationality hg => by
  have n := A.ne_zero_of_order_eq_one j
  obtain ⟨B, L, q, -⟩ := (exists_integral_commutator_expansion T D D o 1 C m ⟨1, orbit_approximation_even_scale⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨ι, _, u, fx, lq⟩ := level_set_of_backward_orbit t lv L hg
  obtain ⟨E, hE, group_action_of_lie_data, h_loc_20384⟩ := exists_nonzero_product_inv_mem A j
  obtain ⟨d₀, c, hc, d₁⟩ := exists_veronese_factorization (i := W.i j) t (m.A v.V ⊤) (m.coordinate_mem_of_irreducible_chart _) hE
  have hermitian_coordinate_derivation : T.ideal_tuple_condition (insert (W.i j) E).card (∏ l ∈ insert (W.i j) E, m.z (ε.symm l)) := fun e x => by
    simp only [map_prod, eval_chart_coordinate, Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨k, r, a, b, hb, e⟩ := addition_formula_derivatives analytic_integral_condition_holds g_of_lefschetz_and_symmetric_operators q.op q.le (exists_unique_adic_variable_lift M B eventually_distance_bound_of_rationality L q) fx lq (fun e x => by simp [projection_smul_2])
    (up _ ((exists_nonzero_projective_rank t).1 n)) (fun x h z => hg.1 _ (affine_coordinate_relation_1 (is_algebraic_of_forall_valuation_subrings t exists_integral_commutator_expansion h)
      ((eval_ne_zero_iff_theta_ne_zero t _).1 fun k => by simp [k] at z) fun l => by
        rw [← ε.apply_symm_apply l, ← transform_div_nat t, div_eq_mul_inv]; exact mul_mem (h.1 _) (inv_mem' _ z.not_lt))) hc hermitian_coordinate_derivation d₀ d₁
  choose b' e' using fun l => exists_lift_mul_coordinate_pow ψ ((exists_nonzero_projective_rank t).1 n) (hb l).2
  refine ⟨r, a, fun l => ⟨b' l * _ ^ k, mul_mem (le_sup_right (a := W.S j) (((polynomial_bound_of_canonical_heights D C s K T o m ε W ψ _ H N t v.V _ n _).2.2 M B lv L).2
    ⟨_, _, (hb l).1, (hb l).2, e' l⟩)) (pow_mem (le_sup_left (a := W.S j) h_loc_20384) k)⟩, fun y η h => ?_⟩
  obtain ⟨x, rfl⟩ := o.im.1.ge h.pow_mul_mem_of_span_mul_le
  have le : W.S j ≤ W.L (o.pr x) := le_sup_left.trans h.le
  have z := (eval_ne_zero_iff_theta_ne_zero t x).2 (A.theta_coordinate_ne_zero h.pow_mul_mem_of_span_mul_le le)
  have u := eval_polynomial_substitution t (a := ∏ l ∈ insert (W.i j) E, W.f (W.i j) l) hermitian_coordinate_derivation (by
    rw [map_prod, map_prod, map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by simpa [LocalEvaluationField.f] using valuation_eval_degree_bound t n 1 l) z
  have z' := u.eval_ne_zero_iff_eventually group_action_of_lie_data (le h_loc_20384)
  have h_loc_21597 := (div_ne_zero_iff.1 z').1
  refine mul_left_cancel₀ (pow_ne_zero k h_loc_21597) ((e x).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(h _).lift_unique_of_jacobian ((eval_polynomial_substitution t (hb l).2 (e' l) z).mul ((A.exi_104 u z').pow k)), inv_div, div_pow, pow_mul]
  field_simp

end finite_scale_index.extended_lie_algebra.spanning_family_vanishing_criterion
