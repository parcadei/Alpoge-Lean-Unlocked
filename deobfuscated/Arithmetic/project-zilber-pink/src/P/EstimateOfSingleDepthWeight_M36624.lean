import P.GeneralTypeFiniteSupCondition_M36181
import P.StageBoundMono_M44305
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsExponentialCountingParameters_M18742
import P.NormKroneckerEqMul_M18682
import P.LieWeightGenerator_M65558

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArithmeticAlgebra.H.NumberFieldIntegers_3
open MvPolynomial PolynomialMethods.K PolynomialMethods.K.P PolynomialMethods.AckermannBounds_1
open PolynomialMethods (ContainsSpecialLinear_1 A bounded_automorphy_condition is_dependent_over_set ZeroFreePolydisc WeightedAutomorphyFactor smooth_transition_chain_rule period_point_functional)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
open Fintype (card)
attribute [local irreducible] PolynomialMatrix_4.E
variable {R : ℕ}
theorem weighted_polynomial_submodule_of_lattice_pairs (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ i j R).symm
theorem fin_100 (i : ℕ) : Monotone (A i) := (ack_mono_right 6).iterate i
attribute [local irreducible] PolynomialMethods.A
theorem dependent_exp_reciprocal {n : ℕ} (h : 0 < n) : is_dependent_over_set n (SiegelGeometry.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, SiegelGeometry.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem coordinate_dependence_of_integral_order (al : PolynomialMethods.PolynomialGrowth.intermediate_field_matrix_condition_5) (b : ContainsSpecialLinear_1 R) {ι : Type} [Fintype ι] {x : ι → ℂ} (h : differentiable_function_integral_estimate.ConjugateIntegralOrder x R R) (i : ι) : is_dependent_over_set (A 5 R) (x i) := by
  obtain ⟨k, _, y, d, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have t2 : Height.mulHeight₁ (y i) ≤ Real.exp (R * R : ℕ) := (Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).1
    ((Finset.single_le_sum (f := fun j => Height.logHeight₁ (y j)) (fun j _ => Height.zero_le_logHeight₁ (y j)) (Finset.mem_univ i)).trans
      (((div_le_iff₀ p).1 t).trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 d) R.cast_nonneg).trans (Nat.cast_mul R R).ge)))
  obtain ⟨s, s0, s1, s2⟩ := NumberField.exists_nat_le_mulHeight₁ (y i)
  have mul_vec_eq_zero_of_det_ne_zero : s ≤ 3 ^ (R * R) := by
    have : Real.exp (R * R : ℕ) ≤ 3 ^ (R * R) := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    exact_mod_cast s1.trans (t2.trans this)
  have l1 : R * R + R * R ≤ A 1 R := bound_of_contains_special_linear b _
  have exists_square_decomposition_of_quartic : 3 ^ (R * R) ≤ A 1 R := bound_of_contains_special_linear b _
  have a := al (A 1 R) k (s * x i) (b.trans (le_expanded_bound_of_level_le 1 R)) inferInstance (d.trans (le_expanded_bound_of_level_le 1 R)) (e i ▸ mul_mem (natCast_mem k s) (y i).2)
    ⟨by
      have := map_isIntegral_int (algebraMap k ℂ) s2
      rw [map_mul, map_natCast] at this
      exact e i ▸ this, fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← e i]
      refine (mul_le_mul (s1.trans t2) ((finite_scale_index.indexed_polynomial_row.EventuallyRingHom.norm_embedding_le_house_4 (σ.toRingHom.comp (algebraMap k ℂ)) (y i)).trans t2) (norm_nonneg _)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Nat.cast_add]
      exact Real.exp_le_exp.2 (Nat.cast_le.2 l1)⟩
  have b' : ContainsSpecialLinear_1 (A 3 (A 1 R)) := b.trans ((le_expanded_bound_of_level_le 1 R).trans (le_expanded_bound_of_level_le 3 _))
  have c : is_dependent_over_set (A 3 (A 1 R)) ((s : ℤ) : ℂ) := exists_int_eq_coordinate (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 (mul_vec_eq_zero_of_det_ne_zero.trans (exists_square_decomposition_of_quartic.trans (le_expanded_bound_of_level_le 3 _)))) (exists_rescaled_parameter_bounds b')
  have := is_dependent_over_set_mono_1 (dependent_mul (dependent_inv c) a (exists_rescaled_parameter_bounds b')) (special_linear_small_rank b')
  rwa [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 s0), weighted_polynomial_submodule_of_lattice_pairs, weighted_polynomial_submodule_of_lattice_pairs] at this
theorem projective_bound_of_coeff_le {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D : ℕ} (h : ClosedProjectiveEmbedding P D (2 ^ D)) : ZeroFreePolydisc (2 ^ D) (map (Int.castRingHom ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) ((SiegelGeometry.scalar_extension_condition_1.level_subgroup.analytic_composition_bound σ P D _ h).1.trans Nat.lt_two_pow_self.le), fun m => by
    rw [coeff_map]
    exact exists_int_eq_coordinate (c := P.coeff m) (by exact_mod_cast (SiegelGeometry.scalar_extension_condition_1.level_subgroup.analytic_composition_bound σ P D _ h).2 m) Nat.one_le_two_pow⟩
theorem bounded_complexity_polynomial_locus {s : PolynomialMethods.K.Sc} {α σ : Type} [WeightedAutomorphyFactor ℂ α] [Fintype σ] (f : α → σ → ℂ) {i j k D : ℕ} [h : MapComplexityBound ℂ s f i] [ScaleDominates s (card σ) k] [ScaleDominates s D j]
    {𝒢 : Set (MvPolynomial σ ℤ)} (g : ∀ P ∈ 𝒢, ClosedProjectiveEmbedding P D (2 ^ D)) :
    HasBoundedRelationComplexity period_point_functional s (fun _ a => ∀ P ∈ 𝒢, aeval (f a) P = 0) (max i (max j k) + 20) := by
  classical
  have : ScaleDominates s (smooth_transition_chain_rule ℂ α) i := ⟨h.p.c⟩
  refine ⟨o097893 s _ _, fun _ a _ a' e u P m => ?_⟩
  have q : HasBoundedRelationComplexity period_point_functional s _ (max i (max j k) + 20) := (HasBoundedRelationComplexity.rel (T := period_point_functional) (h := PadicComplexValuation.flat_step_of_bounded_projectors (s := s) (projective_bound_of_coeff_le (g P m)) α f i) (g := fun _ => 0)).up
  exact (differentiable_function_integral_estimate.P.eval_map_int_eq_aeval _ _).symm.trans (q.h _ _ _ _ e ((differentiable_function_integral_estimate.P.eval_map_int_eq_aeval _ _).trans (u P m)))
theorem bounded_polynomial_projection {κ μ : Type} [Fintype κ] [Fintype μ] (b : ContainsSpecialLinear_1 R) (n : card κ ≤ R) (m : card μ ≤ R) {ζ : ℂ} (a : is_dependent_over_set R ζ) {ρ : μ → ℂ}
    (a' : ∀ i, is_dependent_over_set R (ρ i)) {D D' : ℕ} (d : D ≤ R) (d' : D' ≤ R) {𝓔 : Set (MvPolynomial (Option κ) ℤ)} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}
    (e : ∀ f ∈ 𝓔, ClosedProjectiveEmbedding f D (2 ^ D)) (g : ∀ f ∈ 𝒢, ClosedProjectiveEmbedding f D' (2 ^ D')) (N : Set κ) : bounded_automorphy_condition (A 1 R) fun z : κ → ℂ => ∃ t : ℂ,
      (∀ f ∈ 𝓔, aeval (fun o : Option κ => o.elim ζ (t • z)) f = 0) ∧ (∀ f ∈ 𝒢, aeval (Sum.elim ρ z) f = 0) ∧ ∀ k ∈ N, t * z k ≠ 0 := by
  have : ScaleDominates (det_102 b) (card κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 b) (card μ) 0 := ⟨m⟩
  have : ScaleDominates (det_102 b) D 0 := ⟨d⟩
  have : ScaleDominates (det_102 b) D' 0 := ⟨d'⟩
  have : BoundedProjectionData ℂ (det_102 b) ζ 0 := ⟨fun _ => a⟩
  have : BoundedProjectionData ℂ (det_102 b) ρ 0 := ⟨fun x => a' x.1⟩
  have p : ∀ o : Option κ, MapComplexityBound ℂ (det_102 b) (fun p : (κ → ℂ) × ℂ => (o.elim ζ (p.2 • p.1) : ℂ)) 9 := fun o => by
    rcases o with _ | k
    exacts [⟨⟨o097893 _ _ _, exi_101 _ _ (f := fun _ : (κ → ℂ) × ℂ => ζ)⟩⟩, ⟨⟨o097893 _ _ _, exi_101 _ _ (f := fun p : (κ → ℂ) × ℂ => p.2 * p.1 k)⟩⟩]
  have h1 := bounded_complexity_polynomial_locus (s := det_102 b) (fun (p : (κ → ℂ) × ℂ) (o : Option κ) => o.elim ζ (p.2 • p.1)) (h := MapComplexityBound.wei_100 (h := p)) e
  have h2 := bounded_complexity_polynomial_locus (s := det_102 b) (fun p : (κ → ℂ) × ℂ => Sum.elim ρ p.1) g
  have h3 : HasBoundedRelationComplexity period_point_functional (det_102 b) (fun _ (p : (κ → ℂ) × ℂ) => ∀ k ∈ N, p.2 * p.1 k ≠ 0) 20 := ⟨o097893 _ _ _, quotient_mem_of_not_exceptional _ _⟩
  exact bounded_relation_estimate b (h := HasBoundedRelationComplexity.ex (h := HasBoundedRelationComplexity.eve_100 (h := h1) (h' := HasBoundedRelationComplexity.eve_100 (h := h2) (h' := h3))))
theorem uniform_polynomial_criterion_transfer_1 {g r M : ℕ} {𝒯} {x y : is_admissible_matrix.is_admissible_complex_matrix g r M → ℂ} (h : ∀ k, x k ≠ 0 → y k ≠ 0) (o : is_admissible_matrix.uniform_polynomial_criterion 𝒯 x) : is_admissible_matrix.uniform_polynomial_criterion 𝒯 y :=
  ⟨o.1.imp fun _ u => ⟨u.1, Finset.prod_ne_zero_iff.2 fun c m => h _ (Finset.prod_ne_zero_iff.1 u.2 c m)⟩, fun i => (o.2 i).imp fun _ => h _⟩
theorem estimate_of_single_depth_weight (combine_algebra_blocks : is_admissible_matrix.admissible_weight) (exists_congruent_lift_of_small_coordinates : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (eq : differentiable_function_integral_estimate.finite_polynomial_family_for_frames) (ht : differentiable_function_integral_estimate.bounded_equivariant_filtration_presentation) (al : PolynomialMethods.PolynomialGrowth.intermediate_field_matrix_condition_5) : period_tuple_condition := fun g M lv r R exists_common_period_mod_ideal 𝔥 T ad sz => by
  have height_succ_le_pow_two : differentiable_function_integral_estimate.Ari_100 6 g M := lv.mono (by norm_num) le_rfl
  have m1 : M ≤ R := (PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1
  have b : ContainsSpecialLinear_1 R := ((differentiable_function_integral_estimate.Ari_100.exi_138 g).E 8).mono (lv.le.trans m1)
  have exi_122 : 65536 ≤ R := b
  have e1 : ∀ k ≤ 999, PolynomialMatrix_4.E k R ≤ A 1 R := fun k l => (exponential_bound_le_ackermann (by omega) (by omega)).trans_eq (by unfold PolynomialMethods.A; rfl)
  have l1 : A 1 R ≤ A 6 R := stage_bound_mono_1 (by norm_num) R
  obtain ⟨μ, μ1, ρ, 𝒢, pr, ar, fb⟩ := ht g M lv r R exists_common_period_mod_ideal 𝔥 T ad sz
  rw [fb]
  rintro _ _ _ z' e ⟨T', ⟨t1, t2⟩, s, s0, rfl⟩
  have o := (combine_algebra_blocks g r M _ _ (exists_congruent_lift_of_small_coordinates g M height_succ_le_pow_two).good).off T' t1
  obtain ⟨c, c0⟩ := o.2 none
  obtain ⟨𝓔, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := eq g M height_succ_le_pow_two r R exists_common_period_mod_ideal (none, c)
  have : ScaleDominates (det_102 b) M 0 := ⟨m1⟩
  have : ScaleDominates (det_102 b) g 0 := ⟨le_of_add_le_left exists_common_period_mod_ideal.2⟩
  have : ScaleDominates (det_102 b) r 0 := ⟨le_of_add_le_right exists_common_period_mod_ideal.2⟩
  have n1 : card (is_admissible_matrix.is_admissible_complex_matrix g r M) ≤ A 1 R := bound_of_contains_special_linear b _
  have power_growth_estimate_of_le_pow : 8 * M ^ 2 ≤ A 1 R := bound_of_contains_special_linear b _
  have a : is_dependent_over_set (A 6 R) (is_admissible_matrix.galois_equivariant_correspondence_growth.dou_100 M) := by
    have := is_dependent_over_set_mono_1 (dependent_exp_reciprocal (n := 8 * M ^ 2) (by have := lv.1; positivity)) (power_growth_estimate_of_le_pow.trans l1)
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have w : (s * is_admissible_matrix.co M T' (none, c))⁻¹ • s • is_admissible_matrix.co M T' = SiegelGeometry.F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c) T' := funext fun k => by
    simp only [SiegelGeometry.F.exists_intermediate_field_with_indep_generators, Pi.smul_apply, smul_eq_mul]; field_simp
  obtain ⟨t, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := bounded_polynomial_projection (b.trans (le_expanded_bound_of_level_le 6 R)) (n1.trans l1) ((Fintype.card_fin μ).trans_le (μ1.trans ((e1 _ (by norm_num)).trans l1))) a
    (fun i => is_dependent_over_set_mono_1 (coordinate_dependence_of_integral_order al (b.trans (PolynomialMatrix_4.le_expansion 180 R)) ar i) ((fin_100 5 (e1 _ (by norm_num))).trans_eq (weighted_polynomial_submodule_of_lattice_pairs 5 1 R)))
    ((e1 9 (by norm_num)).trans l1) ((e1 180 (by norm_num)).trans l1) (𝓔 := 𝓔) (fun f m => (bracket_quadratic_form_le f m).1) (fun f m => (pr f m).1)
    {k | is_admissible_matrix.co M T' k ≠ 0} _ _ _ _ (eqv_mono e ((weighted_polynomial_submodule_of_lattice_pairs 1 6 R).trans_le (stage_bound_mono_1 (by norm_num) R)))
    ⟨(s * is_admissible_matrix.co M T' (none, c))⁻¹, fun f m => w ▸ (bracket_quadratic_form_le f m).2 T' t1 c0,
      fun f m => (pr f m).2.elim fun _ h => (differentiable_function_integral_estimate.P.weighted_homogeneous_eval_proportional ρ h ⟨s, s0, rfl⟩).2 (t2 f m),
      fun k u => mul_ne_zero (inv_ne_zero (mul_ne_zero s0 c0)) (mul_ne_zero s0 u)⟩
  obtain ⟨T'', v1, v2, v3⟩ := definable_formula_exists_arrays (t • z') u1 (uniform_polynomial_criterion_transfer_1 triple_sub_one_mul_eq_zero o)
  have t0 := left_ne_zero_of_mul (triple_sub_one_mul_eq_zero _ c0)
  have pa : HomogeneousEliminationData (is_admissible_matrix.co M T'') z' := ⟨t⁻¹ * (is_admissible_matrix.co M T'' (none, c))⁻¹, mul_ne_zero (inv_ne_zero t0) (inv_ne_zero v2), funext fun k => by
    have : _ / _ = t * z' k := congrFun v3 k
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← div_eq_inv_mul (is_admissible_matrix.co M T'' k), this, inv_mul_cancel_left₀ t0]⟩
  exact ⟨T'', ⟨v1, fun f m => (pr f m).2.elim fun _ h => (differentiable_function_integral_estimate.P.weighted_homogeneous_eval_proportional ρ h pa).1 (mem_subfield_of_algebraic_sequence f m)⟩, pa⟩
end ArithmeticAlgebra.H.NumberFieldIntegers_3
