module

public import P.LocalPrimeConditionOfGluing_M26387
public import P.BoxZeroEqTop_M91774
public import P.IsAlgebraicOfPolynomialRelation_M18057
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.ExistsRootReflectionMatrix_M22305
public import P.MatrixFamilyPairingComm_M10674
public import P.ExistsUniformValuationBoundOfIsAlgebra_M30984
public import P.RecursiveWeightBoundZero_M39982
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.SquareCornerBounds_M94311
public import P.TendstoOfFlatValuationTransfer_M24690

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace local_prime_condition_of_gluing
variable {p m : ℕ}

theorem eq_zero_of_smul_eq_zero_2 {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) : c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • lie_preservation_equations 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem linearized_chart_inf_gluing_eq_bot {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : a 0 = 0) (j : ℕ) : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) ⊓ homogeneous_gluing_base_change a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem gluing_base_change_complement {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : a 0 = 0) (ha : matrix_absolute_value_condition_1 a) {j : ℕ} (hj : j ≤ m + 1) :
    map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) = homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, PrimeResidue_1.generator_pow_prime_pow_eq_zero le_rfl, zero_smul]
  rw [homogeneous_gluing_base_change, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) ⊓ homogeneous_gluing_base_change a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [linearized_chart_inf_gluing_eq_bot h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := eq_zero_of_smul_eq_zero_2 ha hcb
    rw [mul_comm, ← PrimeResidue_1.prime_pow_dvd_iff_zero, PrimeResidue_1.prime_pow_dvd_mul_iff le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j) (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem assembled_pow_smul_mem (a : weighted_polynomial_submodule_of_lattice_pairs p m) (k : ℕ) :
    (assemble_polynomial_family ((p : ZMod (p ^ (m + 1))) ^ k • a)).SubmodulePreorder (m + 1) ((p : witt_vector_ring p) ^ k • assemble_polynomial_family a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : witt_vector_ring p) = ((p ^ (m + 1) : ℕ) : witt_vector_ring p) * (n / p ^ (m + 1) : ℕ) + (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : witt_vector_ring p) ^ k * ((a l).val : witt_vector_ring p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : witt_vector_ring p), ?_⟩
  simp only [assemble_polynomial_family, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast, ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

theorem phase_action_on_generators {b : weighted_polynomial_submodule_of_lattice_pairs p m} (hb : b 0 = 0) (D : ℕ) :
    X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D [(b, 1)]) = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b)) := by
  have h1 : Units.mk0 (1 : padic_matrix_set_transform p) one_ne_zero = 1 := Units.ext rfl
  have hr : pam_100 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (padic_matrix_set_transform p) p D).symm
  simp only [transform_weighted_pairs, List.map_cons, List.map_nil, hr, EquivariantPrimeFamily.exists_uniform_valuation_bound_of_is_algebraic, EquivariantPrimeFamily.exists_simultaneous_valuation_decomposition, List.prod_cons, List.prod_nil, mul_one]
  rw [EquivariantPrimeFamily.recursive_weight_bound, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.smul_zeta_eq _ (Or.inl (Submodule.fg_span_singleton _)), linearized_chart_equivariant, transvection_apply_1, Finsupp.single_eq_same, one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem integral_generator_mod_prime (hL : prime_measure_square_corner_bounds) (O : PadicWordEvaluation X) {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : witt_vector_ring p) ^ k • assemble_polynomial_family a) = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with noe_100
  have hb : b 0 = 0 := by simp [noe_100, h0]
  have hw : (assemble_padic_terms [(b, (1 : padic_matrix_set_transform p))]).SubmodulePreorder (m + 1) ((p : witt_vector_ring p) ^ k • assemble_polynomial_family a) := by
    simpa [assemble_padic_terms] using assembled_pow_smul_mem a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : filtration_converges_at_prime p (fun D => X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D [(b, 1)])) (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [phase_action_on_generators hb]; exact SquareCornerBounds.exists_root_reflection_matrix _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end local_prime_condition_of_gluing

open local_prime_condition_of_gluing in
theorem finite_prime_bound_holds_1 : local_prime_condition_of_gluing := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with noe_100
  have fg : ∀ v : weighted_polynomial_submodule_of_lattice_pairs p m, weighted_bound_condition (map_aeval_eq_zero_of_ker_le v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j) ≤ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have disjoint_span_image_1 := linearized_chart_inf_gluing_eq_bot h0 j
  refine ⟨EquivariantPrimeFamily.Over.zeta (X := X) (show fiber_irreducibility_condition 1 0 (homogeneous_gluing_base_change a j) from Or.inl ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff_1.2 (by simp [h0]))
  have hLE : homogeneous_gluing_base_change a j ⊓ homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (disjoint_span_image_1 ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : homogeneous_gluing_base_change a j ⊔ homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j) ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) = map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b) ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (lie_preservation_equations 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) :
          (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b) ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (homogeneous_gluing_base_change a j ⊔ homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j)) ⊓ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) = homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, disjoint_span_image_1, sup_bot_eq]
  rw [X.exists_bihomogeneous_coordinates.mod (homogeneous_gluing_base_change a j) (homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j)) (fg _) (fg _), hLE, X.exists_bihomogeneous_coordinates.bot, box_zero_eq_top,
    X.exists_bihomogeneous_coordinates.mod (homogeneous_gluing_base_change a j ⊔ homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j)) (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    integral_generator_mod_prime hL O h0, X.exists_bihomogeneous_coordinates.mod (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + b)) (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) (fg _) (fg _), hsup, hinf, gluing_base_change_complement h0 ha hj]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
