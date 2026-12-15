import P.ExistsNonzeroMinorAndLargerVanish_M81994
import P.PolynomialExpressionBoundMapOfMonomial_M88561

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at
open Matrix finite_scale_index finite_scale_index.L ArithmeticMatrix.S
open SiegelGeometry (upper_half_plane_relation PlaceSpecialization)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound low block_coordinate_linearity_and_recovery is_projective_tensor_power IteratedIdealBounds)
variable {n g r : ℕ} {𝔲 : is_admissible_matrix.Sub r} {D : ApproximateRootTranslations n} {ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} {K K' : Type} [Field K] [CharZero K] [Field K']
  [CharZero K'] {c c' : K} {a a' : upper_half_plane_relation g K} {v v' : is_projective_tensor_power g r K} {S S' : IteratedIdealBounds r K} {x y : complex_coordinate_condition n K}

theorem span_image_injective_comp (x : complex_coordinate_condition n K) : exi_111 ρ K x = ∑ i, x i • minpoly_eq_of_monic_irreducible K (ρ (Pi.single i 1)) := rfl
theorem representation_extension_rat (x : complex_coordinate_condition n ℚ) : exi_111 ρ ℚ x = ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact (span_image_injective_comp x).trans (Finset.sum_congr rfl fun i _ => (ρ.map_smul _ _).symm)
theorem map_matrix_specialization (φ : K →ₗ[ℚ] ℚ) (x : complex_coordinate_condition n K) : (exi_111 ρ K x).map φ = ρ (φ ∘ x) := by
  rw [← representation_extension_rat, span_image_injective_comp, span_image_injective_comp]
  exact (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul_rat_matrix φ _ _)
theorem minor_rank_image_eq (f : K →+* K') (x : complex_coordinate_condition n K) : (exi_111 ρ K x).map f = exi_111 ρ K' (f ∘ x) := by ext; simp [span_image_injective_comp, minpoly_eq_of_monic_irreducible, Matrix.sum_apply]
theorem representation_rat_cast (x : complex_coordinate_condition n ℚ) : exi_111 ρ K (derivation_valuation_bound_mono K x) = minpoly_eq_of_monic_irreducible K (ρ x) := (minor_rank_image_eq (Rat.castHom K) x).symm.trans (by rw [representation_extension_rat]; rfl)
theorem specialization_iff_map_linear_forms {G : ℕ} {A : upper_half_plane_relation G K} : PlaceSpecialization A ↔ ∀ φ : K →ₗ[ℚ] ℚ, PlaceSpecialization (A.map φ) := by
  have e : ∀ φ : K →ₗ[ℚ] ℚ, (Aᵀ * J (Fin G) K + J (Fin G) K * A).map φ = (A.map φ)ᵀ * J (Fin G) ℚ + J (Fin G) ℚ * A.map φ := fun φ => by
    rw [Matrix.map_add _ φ.map_add, show J (Fin G) K = minpoly_eq_of_monic_irreducible K (J (Fin G) ℚ) from (map_symplectic_matrix_1 (Rat.castHom K)).symm, map_mul_rational, map_mul_algebra_map_matrix]; rfl
  exact ⟨fun h φ => (e φ).symm.trans (by rw [h, Matrix.map_zero _ φ.map_zero]),
    fun h => eq_of_rat_linear_forms fun φ => (e φ).trans ((h φ).trans (Matrix.map_zero _ φ.map_zero).symm)⟩
theorem span_products_eq_prod_span {G : ℕ} : PlaceSpecialization (0 : upper_half_plane_relation G K) := by simp [PlaceSpecialization]
theorem assembled_matrix_lower_block (i j) : bounded_aeval_of_common_denominator c a v S (is_admissible_matrix.spe_100 g r (.inr (.inl i))) (is_admissible_matrix.spe_100 g r (.inr (.inr j))) = S i j := by simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
variable (M : block_coordinate_linearity_and_recovery)
include M
theorem parameters_eq_of_evaluation_eq : bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.1
theorem descent_of_bounded_evaluation : is_admissible_matrix.algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator c a v S) = a := ((M g r).1 K c c 0 a a v v S S).2.2.1
theorem block_matrix_add : bounded_aeval_of_common_denominator c a v S + bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 K c c' 1 a a' v v' S S').1
theorem denominator_at_zero : bounded_aeval_of_common_denominator (0 : K) (0 : upper_half_plane_relation g K) (0 : is_projective_tensor_power g r K) 0 = 0 := by simpa using block_matrix_add (c := (0 : K)) (c' := 0) (a := (0 : upper_half_plane_relation g K)) (a' := 0) (v := (0 : is_projective_tensor_power g r K)) (v' := 0) (S := 0) (S' := 0) M
theorem smul_bounded_aeval (t : K) : t • bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (t * c) (t • a) (t • v) (t • S) := by
  simpa [denominator_at_zero M] using ((M g r).1 K 0 c t 0 a 0 v 0 S).1
theorem common_denominator_neg : -bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (-c) (-a) (-v) (-S) := by simpa using smul_bounded_aeval (c := c) (a := a) (v := v) (S := S) M (-1)
namespace Int_100
variable (P : Int_100 𝔲 D ρ)
include P
omit M in
theorem minor_rank_condition : Function.Injective (exi_111 ρ K) := (injective_iff_map_eq_zero _).2 fun x h => eq_zero_of_dual_vanishes fun φ =>
  P.inj (by rw [← map_matrix_specialization, h, Matrix.map_zero _ φ.map_zero, map_zero])
theorem ex (x : complex_coordinate_condition n K) : ∃ c a v S, PlaceSpecialization a ∧ S.IsSymm ∧ exi_111 ρ K x = bounded_aeval_of_common_denominator c a v S := by
  choose t ht using fun i => ((P.mem_adjoin_iff_exists_preimage _).2 ⟨Pi.single i 1, rfl⟩).2
  refine ⟨-∑ i, x i * t i, ((M g r).2.1 K _ _).1 ⟨specialization_iff_map_linear_forms.2 fun φ => map_matrix_specialization φ x ▸ ((P.mem_adjoin_iff_exists_preimage _).2 ⟨_, rfl⟩).1, fun j => ?_⟩⟩
  have : ∀ i, minpoly_eq_of_monic_irreducible K (ρ (Pi.single i 1)) *ᵥ low K g j = (t i : K) • low K g j := fun i => funext fun p => by
    have := congrArg (Rat.cast : ℚ → K) (congrFun (ht i j) p)
    by_cases e : p = .inl (Fin.natAdd g j) <;> simpa [low, minpoly_eq_of_monic_irreducible, e, -Rat.cast_inj] using this
  rw [span_image_injective_comp, sum_mulVec, neg_neg, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, this, smul_smul]
theorem exists_theta_mem_mul_with_smul_identity (c : K) (h : PlaceSpecialization a) (v : is_projective_tensor_power g r K) (h' : S.IsSymm) : ∃ x, exi_111 ρ K x = bounded_aeval_of_common_denominator c a v S := by
  obtain ⟨p, q⟩ := ((M g r).2.1 K _ c).2 ⟨a, v, S, h, h', rfl⟩
  generalize bounded_aeval_of_common_denominator c a v S = A at p q
  obtain ⟨Λ, l⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.inj)
  refine ⟨∑ i, ∑ j, A i j • derivation_valuation_bound_mono K (Λ (single i j 1)), eq_of_rat_linear_forms fun φ => ?_⟩
  obtain ⟨x, e⟩ := (P.mem_adjoin_iff_exists_preimage (A.map φ)).1 ⟨specialization_iff_map_linear_forms.1 p φ, φ (-c), fun j => funext fun i => by
    have := congrArg φ (congrFun (q j) i)
    by_cases e : i = .inl (Fin.natAdd g j) <;> simpa [low, e] using this⟩
  rw [map_matrix_specialization, ← e, ← show Λ (ρ x) = x from LinearMap.congr_fun l x, e, matrix_eq_sum_single (A.map φ)]
  refine congrArg ρ (funext fun k => ?_)
  simp only [map_sum, Function.comp, Finset.sum_apply, Pi.smul_apply, derivation_valuation_bound_mono, smul_eq_mul, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, ← mul_one (φ _), ← smul_eq_mul (φ _), ← smul_single, map_smul]; simp [mul_comm]
omit M in
theorem minor_transform_mul_reverse (x y : complex_coordinate_condition n K) : exi_111 ρ K (ad D.L K x *ᵥ y) = exi_111 ρ K x * exi_111 ρ K y - exi_111 ρ K y * exi_111 ρ K x := by
  have : ∀ u, exi_111 ρ K (ad D.L K (derivation_valuation_bound_mono K u) *ᵥ y) = exi_111 ρ K (derivation_valuation_bound_mono K u) * exi_111 ρ K y - exi_111 ρ K y * exi_111 ρ K (derivation_valuation_bound_mono K u) := fun u =>
    eq_of_rat_linear_forms fun φ => by
      rw [map_matrix_specialization, Matrix.map_sub _ φ.map_sub, representation_rat_cast, map_mul_rational, map_mul_algebra_map_matrix, map_matrix_specialization, ← P.exists_integral_commutator_expansion, ← map_sum_mul_of_mem_subfield]
      exact congrArg (fun A => ρ (φ ∘ (A *ᵥ y))) (map_matrix_ad (Rat.castHom K) u).symm
  rw [show x = ∑ i, x i • derivation_valuation_bound_mono K (Pi.single i 1) from funext fun j => by simp [derivation_valuation_bound_mono, Pi.single_apply, apply_ite (Rat.cast : ℚ → K)]]
  simp only [ad_sum_1, ad_smul_of_comm_ring, sum_mulVec, smul_mulVec, map_sum, map_smul, this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
theorem map_aeval_eq_zero_of_ker_le (e : exi_111 ρ K x = bounded_aeval_of_common_denominator c a v S) : PlaceSpecialization a ∧ S.IsSymm := by
  obtain ⟨_, _, _, _, p, q, e'⟩ := P.ex M x
  obtain ⟨-, rfl, -, rfl⟩ := (parameters_eq_of_evaluation_eq M).1 (e.symm.trans e')
  exact ⟨p, q⟩
theorem lie_bracket_block_formula (e : exi_111 ρ K x = bounded_aeval_of_common_denominator c a v S) (e' : exi_111 ρ K y = bounded_aeval_of_common_denominator c' a' v' S') : exi_111 ρ K (ad D.L K x *ᵥ y) =
    bounded_aeval_of_common_denominator 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bilinear_operation_bound v v' + (2 * c') • S - (2 * c) • S') := by
  rw [P.minor_transform_mul_reverse, e, e', ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.2.2.2 (P.map_aeval_eq_zero_of_ker_le M e).1 (P.map_aeval_eq_zero_of_ker_le M e').1]
theorem signed_coordinate_entry_1 : exi_111 ρ K (derivation_valuation_bound_mono K D.w) = bounded_aeval_of_common_denominator (-1) 0 0 0 := by
  rw [representation_rat_cast, P.w, is_admissible_matrix.quotient_curve_label, common_denominator_neg M]
  exact (map_block_construction_1 (Rat.castHom K) _ _ _ _).trans (by simp)
theorem pow_mul_mem_of_span_mul_le {k : ℕ} (e : exi_111 ρ K x = bounded_aeval_of_common_denominator c a v S) :
    x ∈ G D K k ↔ (r = 0 ∨ 0 = k * c) ∧ 0 = (k : K) • a ∧ v = (k : K) • v ∧ (2 : K) • S = (k : K) • S := by
  rw [mem_weight_space_iff, ← P.minor_rank_condition.eq_iff, W, P.lie_bracket_block_formula M (P.signed_coordinate_entry_1 M) e, map_smul, e, smul_bounded_aeval M, parameters_eq_of_evaluation_eq M]; simp [bilinear_operation_bound]
theorem symmetric_shear_conjugation : x ∈ G D K 0 ↔ ∃ c a, exi_111 ρ K x = bounded_aeval_of_common_denominator c a 0 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨rfl, rfl⟩ : v = 0 ∧ S = 0 := by simpa using (P.pow_mul_mem_of_span_mul_le M e).1 h
    exact ⟨c, a, e⟩,
  fun ⟨_, _, e⟩ => (P.pow_mul_mem_of_span_mul_le M e).2 (by simp)⟩
theorem pow_ratio_bounds_of_mul_eq : x ∈ G D K 1 ↔ ∃ v, exi_111 ρ K x = bounded_aeval_of_common_denominator 0 0 v 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    exact ⟨v, e.trans ((parameters_eq_of_evaluation_eq M).2 (by simpa [two_smul, eq_comm] using (P.pow_mul_mem_of_span_mul_le M e).1 h))⟩,
  fun ⟨_, e⟩ => (P.pow_mul_mem_of_span_mul_le M e).2 (by simp)⟩
theorem prod_ratio_le_of_pointwise_le : x ∈ G D K 2 ↔ ∃ S, exi_111 ρ K x = bounded_aeval_of_common_denominator 0 0 0 S := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨p, q, t, -⟩ := (P.pow_mul_mem_of_span_mul_le M e).1 h
    exact ⟨S, e.trans ((parameters_eq_of_evaluation_eq M).2 ⟨by simpa using p, by simpa using q.symm, by simpa [two_smul] using t, rfl⟩)⟩,
  fun ⟨_, e⟩ => (P.pow_mul_mem_of_span_mul_le M e).2 (by simp)⟩
end Int_100
theorem eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding := fun _ _ _ _ _ _ P _ _ _ => ⟨P.minor_rank_condition, fun _ => ⟨fun ⟨x, e⟩ => e ▸ P.ex M x, fun ⟨c, _, v, _, p, q, e⟩ => e ▸ P.exists_theta_mem_mul_with_smul_identity M c p v q⟩,
  P.minor_transform_mul_reverse, fun _ => P.symmetric_shear_conjugation M, fun _ => P.pow_ratio_bounds_of_mul_eq M, fun _ => P.prod_ratio_le_of_pointwise_le M⟩
end ArithmeticMatrix.matrix_analytic_at
