import P.WeightedIrreducibilityBounds_M51725
import P.SubmoduleLimitModel_M50531
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.BoundedLieFiltration
open Matrix Set finite_scale_index.growth_subalgebra.coordinate_relation_set
open IsNilpotent (exp)
variable {n : ℕ} {K : Type} [Field K] [CharZero K] {A : OrbitChartFamily n K} {g g' ω ω' ε : transform_compatible n K} {h s x y : complex_coordinate_condition n K} {c d : Fin n → ℤ}
variable (A) in
def ChainMatrixConditions : Subalgebra K (transform_compatible n K) := .centralizer K (range A)
theorem chain_matrix_conditions_iff_descends : ω ∈ ChainMatrixConditions A ↔ ∀ x, A x * ω = ω * A x := forall_mem_range
theorem rat_matrix_mul_vec_cast (w : ω ∈ ChainMatrixConditions A) (x y) : A x *ᵥ ω *ᵥ y = ω *ᵥ A x *ᵥ y := by rw [mulVec_mulVec, chain_matrix_conditions_iff_descends.1 w, mulVec_mulVec]
theorem NondegenerateAdjointRepresentation.ad_rat_cast (l : NondegenerateAdjointRepresentation A) (w : ω ∈ ChainMatrixConditions A) (x) : A (ω *ᵥ x) = ω * A x := Matrix.ext_of_mulVec_single fun b => by
  rw [l.alt, rat_matrix_mul_vec_cast w, ← mulVec_neg, ← l.alt, mulVec_mulVec]
theorem NondegenerateAdjointRepresentation.mul_comm_of_special_dimension (l : NondegenerateAdjointRepresentation A) (w : ω ∈ ChainMatrixConditions A) (w' : ω' ∈ ChainMatrixConditions A) (x) : ω *ᵥ ω' *ᵥ x = ω' *ᵥ ω *ᵥ x := sub_eq_zero.1 (l.inj (by
  rw [map_sub, l.ad_rat_cast w, ← chain_matrix_conditions_iff_descends.1 w, l.ad_rat_cast w', l.ad_rat_cast w', l.ad_rat_cast w, mul_assoc, chain_matrix_conditions_iff_descends.1 w, sub_self]))
theorem mem_irreducibility_bounds_of_basis (e : derivation_eq_on_transcendence_basis K c * g = g * derivation_eq_on_transcendence_basis K c) : g ∈ WeightedIrreducibilityBounds K c {0} := fun a b f => by
  have := exists_uniform_residue_bound e a b
  rw [derivation_eq_on_transcendence_basis, diagonal_mul, mul_diagonal] at this
  exact (mul_eq_zero.1 (show ((c a - c b : ℤ) : K) * g a b = 0 by push_cast; linear_combination this)).resolve_left (Int.cast_ne_zero.2 f)
theorem mem_singleton_weight_iff {k : ℤ} : y ∈ valuation_tuple_equivalent K c {k} ↔ derivation_eq_on_transcendence_basis K c *ᵥ y = (k : K) • y := ⟨fun a => funext fun b => by
    rw [derivation_eq_on_transcendence_basis, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases f : c b = k
    · rw [f]
    · rw [a b f, mul_zero, mul_zero], fun e b f => by
  have := congrFun e b
  rw [derivation_eq_on_transcendence_basis, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left fun z => f (Int.cast_injective z)⟩
theorem nilpotent_of_nonzero_weight_1 (r : DualDerivationBasis A d) {k : ℤ} (a : y ∈ valuation_tuple_equivalent K d {k}) (e : k ≠ 0) : IsNilpotent (A y) :=
  e.lt_or_gt.elim (fun c => nilpotent_of_negative_weights (derivation_image_mem_weight_space r fun b f => a b fun z => f (lt_of_eq_of_lt z c))) fun c =>
    nilpotent_of_negative_weights (d := -d) (derivation_image_mem_weight_space (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) fun b f => a b fun z =>
      f (neg_neg_of_pos (lt_of_lt_of_eq c z.symm)))
theorem NondegenerateAdjointRepresentation.coefficient_bound_of_algebraic_independence (l : NondegenerateAdjointRepresentation A) (r : DualDerivationBasis A c) : ∃ s, A s = derivation_eq_on_transcendence_basis K c := (l.paired_bounds_of_parity_reduction fun x => by
  rw [map_eq_sum_single x, map_eq_sum_single, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Matrix.ext fun a b => ?_
  simp only [derivation_eq_on_transcendence_basis, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases z : A (Pi.single i 1) a b = 0
  · simp [z]
  · rw [r i a b z]; push_cast; ring).imp fun _ => Eq.symm
abbrev LocalConjugateCompatibility (B : transform_compatible n K) : Prop := ⨆ i : ℤ, Module.End.eigenspace B.mulVecLin i = ⊤
theorem local_conjugate_compatible {B : transform_compatible n K} (e : g * g' = 1) (f : g * derivation_eq_on_transcendence_basis K c = B * g) : LocalConjugateCompatibility B := eq_top_iff.2 fun v _ => by
  rw [← one_mulVec v, ← e, ← mulVec_mulVec, pi_eq_sum_univ' (g' *ᵥ v), mulVec_sum]
  refine sum_mem fun b _ => Submodule.mem_iSup_of_mem (c b) (Module.End.mem_eigenspace_iff.2 ?_)
  rw [mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, mulVec_smul, derivation_eq_on_transcendence_basis, diagonal_mul_vec_single, smul_comm, mulVec_smul]
theorem low {E X Y : transform_compatible n K} (z : IsNilpotent E) (r1 : E * X = X * E + Y) (r2 : E * Y = Y * E - (2 : K) • E) {v w : complex_coordinate_condition n K} (k i : ℕ)
    (p : 0 < k + i) (a : E *ᵥ v = 0) (b : Y *ᵥ v = -((k : K) • v)) (e : E ^ i *ᵥ w = v) : v = 0 := by
  have : ∀ j : ℕ, ∃ w, E ^ (i + j) *ᵥ w = v := fun j => by
    induction j with
    | zero => exact ⟨w, e⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      have := congrArg (· *ᵥ w) (pow_succ_mul_commutator r1 r2 (i + j))
      have a' : E ^ (i + j + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
      simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, b] at this
      have q : (i + j + 1 : K) ≠ 0 := by exact_mod_cast (i + j).succ_ne_zero
      have q' : (k + i + j : K) ≠ 0 := by exact_mod_cast (show k + i + j ≠ 0 by omega)
      refine ⟨(-((i + j + 1) * (k + i + j) : K)⁻¹) • X *ᵥ w, ?_⟩
      rw [mulVec_smul, ← add_assoc, this]
      match_scalars; field_simp; ring
  obtain ⟨j, hj⟩ := z
  obtain ⟨w, hw⟩ := this j
  rw [← hw, pow_add, hj, mul_zero, zero_mulVec]
variable (A d) in
def ideal_tuple_condition : AddSubgroup (Fin n → ℤ) where
  carrier := {c | DualDerivationBasis A c ∧ ∀ a, d a = 0 → c a = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun p q => ⟨fun i a b z => by simp only [Pi.add_apply, p.1 i a b z, q.1 i a b z]; ring, fun a z => by simp [p.2 a z, q.2 a z]⟩
  neg_mem' := fun p => ⟨fun i a b z => by simp only [Pi.neg_apply, p.1 i a b z, neg_add], fun a z => by simp [p.2 a z]⟩
variable (A h) in
def IndependentResidueFamily (s : complex_coordinate_condition n K) : Prop := LocalConjugateCompatibility (A s) ∧ ∀ b, A h *ᵥ b = 0 → A s *ᵥ b = 0
variable (A d) in
def DifferentialHeightData (χ : (Fin n → ℤ) → ℤ) : Submodule K (complex_coordinate_condition n K) := ⨅ c ∈ ideal_tuple_condition A d, valuation_tuple_equivalent K c {χ c}
variable {χ χ' h_arg_4769 : (Fin n → ℤ) → ℤ}
theorem fixed_or_fixed_iff_ad_eigenvalue : y ∈ DifferentialHeightData A d χ ↔ ∀ c ∈ ideal_tuple_condition A d, y ∈ valuation_tuple_equivalent K c {χ c} := by simp only [DifferentialHeightData, Submodule.mem_iInf]
theorem mul_vec_mem_of_weight_add (a : x ∈ DifferentialHeightData A d χ) (b : y ∈ DifferentialHeightData A d χ') (e : ∀ c ∈ ideal_tuple_condition A d, χ c + χ' c = h_arg_4769 c) : A x *ᵥ y ∈ DifferentialHeightData A d h_arg_4769 :=
  fixed_or_fixed_iff_ad_eigenvalue.2 fun c p => valuation_mul_vec_lt_one (derivation_image_mem_weight_space p.1 (fixed_or_fixed_iff_ad_eigenvalue.1 a c p)) (fixed_or_fixed_iff_ad_eigenvalue.1 b c p) (by rintro _ rfl _ rfl; exact e c p)
theorem single_mem_differential_height (a) : (Pi.single a 1 : complex_coordinate_condition n K) ∈ DifferentialHeightData A d (· a) := fixed_or_fixed_iff_ad_eigenvalue.2 fun _ _ => single_mem_of_index_mem rfl
theorem mul_vec_mem_differential_height (k : ∀ c ∈ ideal_tuple_condition A d, g ∈ WeightedIrreducibilityBounds K c {0}) (b : y ∈ DifferentialHeightData A d χ) : g *ᵥ y ∈ DifferentialHeightData A d χ :=
  fixed_or_fixed_iff_ad_eigenvalue.2 fun c p => valuation_mul_vec_lt_one (k c p) (fixed_or_fixed_iff_ad_eigenvalue.1 b c p) (by rintro _ rfl _ rfl; exact zero_add _)
theorem NondegenerateAdjointRepresentation.mem_weight_bounds_of_dual_basis (l : NondegenerateAdjointRepresentation A) (w : ω ∈ ChainMatrixConditions A) (r : DualDerivationBasis A c) : ω ∈ WeightedIrreducibilityBounds K c {0} := let ⟨s, e⟩ := l.coefficient_bound_of_algebraic_independence r; mem_irreducibility_bounds_of_basis (e ▸ chain_matrix_conditions_iff_descends.1 w s)
variable (A) in
def filtered_power_submodule : Submonoid (transform_compatible n K) := .closure {g | ∃ z, IsNilpotent (A z) ∧ g = exp (A z)}
theorem exp_smul_mem_filtration (z : IsNilpotent (A x)) (t : K) : exp (t • A x) ∈ filtered_power_submodule A := Submonoid.subset_closure ⟨t • x, by
  rw [map_smul]; exact ⟨z.smul t, rfl⟩⟩
theorem generated_exponential_group_induction {P : transform_compatible n K → Prop} (o : P 1) (r : ∀ z, IsNilpotent (A z) → P (exp (A z))) (m : ∀ a b, P a → P b → P (a * b)) (k : g ∈ filtered_power_submodule A) :
    P g := Submonoid.closure_induction (motive := fun g _ => P g) (by rintro _ ⟨z, a, rfl⟩; exact r z a) o (fun a b _ _ => m a b) k
theorem cocharacter_mul_inv_1 (k : g ∈ filtered_power_submodule A) : ∃ g' ∈ filtered_power_submodule A, g * g' = 1 := generated_exponential_group_induction (P := fun g => ∃ g' ∈ filtered_power_submodule A, g * g' = 1) ⟨1, one_mem _, one_mul _⟩
  (fun z a => ⟨_, exp_smul_mem_filtration a (-1), by rw [neg_one_smul, a.exp_mul_exp_neg_self]⟩)
  (fun a b ⟨_, p, q⟩ ⟨_, r, t⟩ => ⟨_, mul_mem r p, by rw [mul_assoc, ← mul_assoc b, t, one_mul, q]⟩) k
theorem chain_matrix_commutes_with_filtered_element (k : g ∈ filtered_power_submodule A) (w : ω ∈ ChainMatrixConditions A) : Commute ω g :=
  generated_exponential_group_induction (.one_right _) (fun z _ => exp_commutes_of_commutes (chain_matrix_conditions_iff_descends.1 w z).symm) (fun _ _ => .mul_right) k
theorem NondegenerateAdjointRepresentation.exists_bounded_conjugate_cocharacter (l : NondegenerateAdjointRepresentation A) (k : g ∈ filtered_power_submodule A) : SurjectiveParabolicLieEndomorphism A g := generated_exponential_group_induction (fun x => by simp) (fun _ => l.parabolic_lie_automorphism_exp_of_nilpotent_ad) (fun _ _ => SurjectiveParabolicLieEndomorphism.mul) k
theorem SurjectiveParabolicLieEndomorphism.exists_bounded_conjugate_cocharacter (a : SurjectiveParabolicLieEndomorphism A g) (e : g * g' = 1) {u} (k : u ∈ filtered_power_submodule A) : ∃ v ∈ filtered_power_submodule A, g * u = v * g :=
  generated_exponential_group_induction (P := fun u => ∃ v ∈ filtered_power_submodule A, g * u = v * g) ⟨1, one_mem _, by simp⟩
    (fun z b => ⟨_, Submonoid.subset_closure ⟨_, b.imp fun _ => a.aeval_zero_of_universal_vanishing e, rfl⟩, a.cexp e b⟩)
    (fun _ _ ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ => ⟨y * z, mul_mem mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action, by rw [← mul_assoc, y2, mul_assoc, determinant_product_equations_of_fintype, mul_assoc]⟩) k
def local_component_lifting (t : K) (c : Fin n → ℤ) : transform_compatible n K := diagonal fun a => t ^ c a
theorem local_lifting_add {t : K} (t0 : t ≠ 0) (c c' : Fin n → ℤ) : local_component_lifting t c * local_component_lifting t c' = local_component_lifting t (c + c') := by simp [local_component_lifting, zpow_add₀ t0]
theorem local_component_zero (t : K) : local_component_lifting t (0 : Fin n → ℤ) = 1 := by simp [local_component_lifting]
variable (A h d ε) in
structure GermExpressionBound : Prop extends NondegenerateAdjointRepresentation A where
  transfer_invariant_valuation_predicate : A h = derivation_eq_on_transcendence_basis K d
  exists_common_valuation_denominator : ε ∈ ChainMatrixConditions A
  idem : ε * ε = ε
  fix : ε *ᵥ h = h
  exists_bounded_conjugate_fields : ∀ ω ∈ ChainMatrixConditions A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0
  weighted_monomial_mem : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span K {v | ∃ ω ∈ ChainMatrixConditions A, ∃ s, IndependentResidueFamily A h s ∧ v = ω *ᵥ s}
  bracket_eq_zero_of_fixed_by_pow : ∀ s, IndependentResidueFamily A h s → ∃ c, A s = derivation_eq_on_transcendence_basis K c
variable (σ : GermExpressionBound A ε h d)
include σ
theorem GermExpressionBound.exists_continuous_polynomial_divided_difference : d ∈ ideal_tuple_condition A d := ⟨σ.toNondegenerateAdjointRepresentation.bounded_complexity_of_uniform_implication σ.transfer_invariant_valuation_predicate, fun _ => id⟩
theorem GermExpressionBound.exists_bounded_local_ideal_expansion : A h *ᵥ y = 0 ↔ y ∈ valuation_tuple_equivalent K d {0} := by rw [mem_singleton_weight_iff, σ.transfer_invariant_valuation_predicate, Int.cast_zero, zero_smul]
theorem GermExpressionBound.coefficient_bound_of_algebraic_independence (k : IndependentResidueFamily A h s) : ∃ c ∈ ideal_tuple_condition A d, A s = derivation_eq_on_transcendence_basis K c := by
  obtain ⟨c, e⟩ := σ.bracket_eq_zero_of_fixed_by_pow s k
  refine ⟨c, ⟨σ.toNondegenerateAdjointRepresentation.bounded_complexity_of_uniform_implication e, fun a z => ?_⟩, e⟩
  simpa [e, derivation_eq_on_transcendence_basis] using congrFun (k.2 (Pi.single a 1) (σ.exists_bounded_local_ideal_expansion.2 (single_mem_of_index_mem z))) a
theorem GermExpressionBound.integral_and_residue_independent (k : c ∈ ideal_tuple_condition A d) : ∃ s, IndependentResidueFamily A h s ∧ A s = derivation_eq_on_transcendence_basis K c := by
  obtain ⟨s, e⟩ := σ.toNondegenerateAdjointRepresentation.coefficient_bound_of_algebraic_independence k.1
  refine ⟨s, ⟨local_conjugate_compatible (one_mul 1) (by rw [e, one_mul, mul_one]), fun b z => ?_⟩, e⟩
  rw [e, mem_singleton_weight_iff.1 (show b ∈ valuation_tuple_equivalent K c {0} from fun a f => σ.exists_bounded_local_ideal_expansion.1 z a fun y => f (k.2 a y)), Int.cast_zero, zero_smul]
theorem GermExpressionBound.exi_112 (a : y ∈ DifferentialHeightData A d χ) (e : χ d ≠ 0) : ε *ᵥ y = y := smul_right_injective _ (Int.cast_ne_zero (α := K).2 e) (by
  have := mem_singleton_weight_iff.1 (fixed_or_fixed_iff_ad_eigenvalue.1 a d σ.exists_continuous_polynomial_divided_difference)
  show (χ d : K) • ε *ᵥ y = (χ d : K) • y
  rw [← mulVec_smul, ← this, mulVec_mulVec, ← σ.transfer_invariant_valuation_predicate, ← σ.toNondegenerateAdjointRepresentation.ad_rat_cast σ.exists_common_valuation_denominator, σ.fix])
theorem GermExpressionBound.arithmeticAction_1 (χ) (a : ε *ᵥ x = x) (b : x ∈ DifferentialHeightData A d 0) : (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ ChainMatrixConditions A, (∀ y ∈ DifferentialHeightData A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ DifferentialHeightData A d (-χ), A x *ᵥ y = -(φ *ᵥ y) := by
  refine Submodule.span_induction (p := fun x _ => (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ ChainMatrixConditions A, (∀ y ∈ DifferentialHeightData A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ DifferentialHeightData A d (-χ), A x *ᵥ y = -(φ *ᵥ y)) ?_ ⟨by simp, 0, zero_mem _, by simp⟩
    (fun x x' _ _ ⟨p, φ, p1, p2, projection_eq_of_bracket_eq_zero⟩ ⟨q, ψ, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ => ⟨fun y z => by rw [map_add, add_mulVec, p y z, q y z, add_zero], _, add_mem p1 bracket_quadratic_form_le,
      fun y z => by rw [map_add, add_mulVec, add_mulVec, p2 y z, definable_formula_exists_arrays y z], fun y z => by
        rw [map_add, add_mulVec, add_mulVec, projection_eq_of_bracket_eq_zero y z, eva_104 y z, neg_add]⟩)
    (fun t x _ ⟨p, φ, p1, p2, projection_eq_of_bracket_eq_zero⟩ => ⟨fun y z => by rw [map_smul, smul_mulVec, p y z, smul_zero], _, Subalgebra.smul_mem _ p1 t,
      fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, p2 y z], fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, projection_eq_of_bracket_eq_zero y z, smul_neg]⟩)
    (σ.weighted_monomial_mem x a (σ.exists_bounded_local_ideal_expansion.2 (fixed_or_fixed_iff_ad_eigenvalue.1 b d σ.exists_continuous_polynomial_divided_difference)))
  rintro _ ⟨ω, w, s, k, rfl⟩
  obtain ⟨c, p, e⟩ := σ.coefficient_bound_of_algebraic_independence k
  simp only [σ.toNondegenerateAdjointRepresentation.ad_rat_cast w, ← mulVec_mulVec]
  exact ⟨fun y z => by rw [k.2 y z, mulVec_zero], _, Subalgebra.smul_mem _ w (χ c), fun y z => by
    rw [e, mem_singleton_weight_iff.1 (fixed_or_fixed_iff_ad_eigenvalue.1 z c p), mulVec_smul, smul_mulVec], fun y z => by
    rw [e, mem_singleton_weight_iff.1 (fixed_or_fixed_iff_ad_eigenvalue.1 z c p), mulVec_smul, smul_mulVec, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem GermExpressionBound.coordinate_derivative_of_simple_root (ex : polynomial_differentiation_condition_1.torus_action_on_weight_vectors) {t : K} (t0 : t ≠ 0) {a} (f : d a ≠ 0) : (∀ x ∈ DifferentialHeightData A d (· a), ∃ φ ∈ ChainMatrixConditions A, x = φ *ᵥ Pi.single a 1) ∧
    ∃ η ∈ ideal_tuple_condition A d, η a = 2 ∧ local_component_lifting t η ∈ filtered_power_submodule A ∧ ∀ c ∈ ideal_tuple_condition A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b := by
  classical
  have l := σ.toNondegenerateAdjointRepresentation
  have x1 := single_mem_differential_height (A := A) (d := d) a
  have x0 : (Pi.single a 1 : complex_coordinate_condition n K) ≠ 0 := by simp
  have mem_succ_of_bounded_iteration := nilpotent_of_nonzero_weight σ.exists_continuous_polynomial_divided_difference.1 f
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ y ∈ DifferentialHeightData A d (-(· a)), A (Pi.single a 1) *ᵥ A (Pi.single a 1) *ᵥ y = -((2 : K) • (Pi.single a 1 : complex_coordinate_condition n K)) := by
    obtain ⟨z, hz⟩ := l.sq_le_sum_norm_pow_sq mem_succ_of_bounded_iteration
    refine ⟨-((2 : K) • (algebraic_independent_of_adjoin_eq_top K fun b => ∀ c ∈ ideal_tuple_condition A d, c b = -c a) *ᵥ z), neg_mem (Submodule.smul_mem _ _ (fixed_or_fixed_iff_ad_eigenvalue.2 fun c p b q => ?_)), ?_⟩
    · rw [algebraic_independent_of_adjoin_eq_top, mulVec_diagonal, if_neg fun r => q (r c p), zero_mul]
    have : A (Pi.single a 1) * A (Pi.single a 1) * (algebraic_independent_of_adjoin_eq_top K fun b => ∀ c ∈ ideal_tuple_condition A d, c b = -c a) = (algebraic_independent_of_adjoin_eq_top K fun b => ∀ c ∈ ideal_tuple_condition A d, c b = c a) * (A (Pi.single a 1) * A (Pi.single a 1)) :=
      Matrix.ext fun s r => by
        rw [algebraic_independent_of_adjoin_eq_top, algebraic_independent_of_adjoin_eq_top, mul_diagonal, diagonal_mul, mul_comm]
        by_cases z : (A (Pi.single a 1) * A (Pi.single a 1)) s r = 0
        · rw [z, mul_zero, mul_zero]
        refine congrArg (· * _) (if_congr (forall₂_congr fun c p => ?_) rfl rfl)
        have : c s - c r = c a + c a := by_contra fun q => z (weighted_bounds_mul (S'' := {c a + c a}) (derivation_image_mem_weight_space p.1 (single_mem_of_index_mem (S := {c a}) rfl))
          (derivation_image_mem_weight_space p.1 (single_mem_of_index_mem (S := {c a}) rfl)) (by rintro _ rfl _ rfl; rfl) s r q)
        omega
    rw [mulVec_neg, mulVec_neg, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, this, ← mulVec_mulVec, ← mulVec_mulVec, hz, algebraic_independent_of_adjoin_eq_top, diagonal_mul_vec_single,
      if_pos fun _ _ => rfl, one_smul]
  generalize (Pi.single a 1 : complex_coordinate_condition n K) = x at *
  have ny := nilpotent_of_nonzero_weight_1 σ.exists_continuous_polynomial_divided_difference.1 (fixed_or_fixed_iff_ad_eigenvalue.1 mixed_anticommutator_eq_scaled_delta d σ.exists_continuous_polynomial_divided_difference) (neg_ne_zero.2 f)
  have specialize_coefficients := σ.exi_112 mixed_anticommutator_eq_scaled_delta (neg_ne_zero.2 f)
  have tendsto_inv_pow_at_top_zero := l.exists_integral_commutator_expansion x y
  have r1 := l.alt y x
  obtain ⟨p0, φ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := σ.arithmeticAction_1 (· a) (x := A x *ᵥ y) (by rw [← rat_matrix_mul_vec_cast σ.exists_common_valuation_denominator, specialize_coefficients]) (mul_vec_mem_of_weight_add x1 mixed_anticommutator_eq_scaled_delta fun _ _ => add_neg_cancel _)
  have tr := l.exi_104 x y
  generalize A x *ᵥ y = H at *
  have hx : A H *ᵥ x = (2 : K) • x := by rw [l.alt, y2, neg_neg]
  have transpose_mul_form_eq_form_mul : ∀ v, ε *ᵥ v = v → φ *ᵥ v = (2 : K) • v := fun v e => by
    have := congrArg (· *ᵥ v) (σ.exists_bounded_conjugate_fields (φ - (2 : K) • 1) (sub_mem p1 (Subalgebra.smul_mem _ (one_mem _) _)) x (σ.exi_112 x1 f) x0 (by
      rw [sub_mulVec, ← p2 x x1, hx, smul_mulVec, one_mulVec, sub_self]))
    simpa only [← mulVec_mulVec, e, sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec, sub_eq_zero] using this
  have hy : A H *ᵥ y = -((2 : K) • y) := by rw [projection_eq_of_bracket_eq_zero y mixed_anticommutator_eq_scaled_delta, transpose_mul_form_eq_form_mul y specialize_coefficients]
  have r2 : A H * A y - A y * A H = -((2 : K) • A y) := by rw [← l.exists_integral_commutator_expansion, hy, map_neg, map_smul]
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (ex K n _ _ _ mem_succ_of_bounded_iteration ny tendsto_inv_pow_at_top_zero.symm).2 (by rw [← l.exists_integral_commutator_expansion, hx, map_smul]) r2
  obtain ⟨η, e1, e2⟩ := σ.coefficient_bound_of_algebraic_independence ⟨bracket_quadratic_form_le, p0⟩
  have has_deriv_at_linear_exp_action : ∀ c ∈ ideal_tuple_condition A d, derivation_eq_on_transcendence_basis K c *ᵥ x = (c a : K) • x := fun c p => mem_singleton_weight_iff.1 (fixed_or_fixed_iff_ad_eigenvalue.1 x1 c p)
  have spe_100 : η a = 2 := Int.cast_injective (α := K) (smul_left_injective K x0 (((has_deriv_at_linear_exp_action η e1).symm.trans (e2 ▸ hx)).trans (by simp)))
  refine ⟨fun x' tez_100 => ?_, η, e1, spe_100, ?_, ?_⟩
  · obtain ⟨-, ψ, s1, -, mul_vec_eq_zero_of_det_ne_zero⟩ := σ.arithmeticAction_1 (· a) (x := A y *ᵥ x') (by rw [← rat_matrix_mul_vec_cast σ.exists_common_valuation_denominator, σ.exi_112 tez_100 f]) (mul_vec_mem_of_weight_add mixed_anticommutator_eq_scaled_delta tez_100 fun _ _ => neg_add_cancel _)
    have twm_100 := add_mem tez_100 (Submodule.smul_mem _ (2 : K)⁻¹ (mul_vec_mem_differential_height (fun c p => l.mem_weight_bounds_of_dual_basis s1 p.1) x1))
    have lw := @low n K _ _ (A y) (A x) (-A H) ny (by rw [tendsto_inv_pow_at_top_zero]; abel) (by rw [mul_neg, neg_mul]; linear_combination (norm := abel1) r2)
    have z := lw (w := x' + (2 : K)⁻¹ • ψ *ᵥ x) 0 1 one_pos (by
      rw [l.alt, mulVec_add, mulVec_smul, rat_matrix_mul_vec_cast s1, r1, map_add, map_smul, l.ad_rat_cast s1, map_neg, add_mulVec, mul_vec_eq_zero_of_det_ne_zero y mixed_anticommutator_eq_scaled_delta, smul_mulVec,
        ← mulVec_mulVec, neg_mulVec, hy, neg_neg, mulVec_smul, inv_smul_smul₀ two_ne_zero, neg_add_cancel, neg_zero]) (by
      rw [neg_mulVec, p0 _ (σ.exists_bounded_local_ideal_expansion.2 (fixed_or_fixed_iff_ad_eigenvalue.1 (mul_vec_mem_of_weight_add (h_arg_4769 := 0) mixed_anticommutator_eq_scaled_delta twm_100 fun _ _ => neg_add_cancel _) d σ.exists_continuous_polynomial_divided_difference)), Nat.cast_zero, zero_smul])
      (congrArg (· *ᵥ _) (pow_one _))
    have := lw 2 0 two_pos z (by rw [neg_mulVec, p2 _ twm_100, transpose_mul_form_eq_form_mul _ (σ.exi_112 twm_100 f), Nat.cast_ofNat]) (by rw [pow_zero, one_mulVec])
    exact ⟨_, neg_mem (Subalgebra.smul_mem _ s1 (2 : K)⁻¹), by rw [neg_mulVec, smul_mulVec]; exact eq_neg_of_add_eq_zero_left this⟩
  · have m := exp_smul_mem_filtration mem_succ_of_bounded_iteration (-1)
    have m' := exp_smul_mem_filtration ny 1
    rw [neg_one_smul] at m
    rw [one_smul] at m'
    convert mul_mem (mul_mem (mul_mem (exp_smul_mem_filtration mem_succ_of_bounded_iteration t) (exp_smul_mem_filtration ny (-t⁻¹))) (exp_smul_mem_filtration mem_succ_of_bounded_iteration t)) (mul_mem (mul_mem m m') m) using 1
    exact Matrix.ext_of_mulVec_single fun b => (diagonal_mul_vec_single _ _).trans (definable_formula_exists_arrays t (η b) _ t0 (by rw [e2, derivation_eq_on_transcendence_basis, diagonal_mul_vec_single])).symm
  have k : ∀ c ∈ ideal_tuple_condition A d, ((∑ b, η b * c b : ℤ) : K) = c a * (A y * A x).trace := fun c p => by
    obtain ⟨s, -, e⟩ := σ.integral_and_residue_independent p
    have := tr s
    rw [l.alt x, e, e2, has_deriv_at_linear_exp_action c p, map_neg, map_smul, mul_neg, trace_neg, neg_neg, mul_smul_comm, trace_smul, derivation_eq_on_transcendence_basis, derivation_eq_on_transcendence_basis, diagonal_mul_diagonal,
      trace_diagonal] at this
    push_cast; exact this
  exact fun c p => Int.cast_injective (α := K) (by rw [Int.cast_mul, Int.cast_mul, k c p, k η e1, spe_100]; ring)
omit σ in
theorem modular_transition (D : AddSubgroup (Fin n → ℤ)) (η : Fin n → Fin n → ℤ) (m : ∀ a, η a ∈ D)
    (f : ∀ c ∈ D, ∀ a, 2 * ∑ b, η a b * c b = c a * ∑ b, η a b * η a b ∧ (∑ b, η a b * η a b = 0 → c a = 0)) (N : ℕ) :
    ∃ C : ℤ, ∀ c ∈ D, ∃ k : Fin n → ℤ, N ≠ 0 → ∀ b, -C ≤ c b - N * (2 * (∑ a, k a • η a) b) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun b => ∑ a, 2 * N * |η a b|
  refine ⟨C, fun c p => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℚ, ∀ a, r a * (∑ b, η a b * η a b : ℤ) = c a := ⟨fun a => c a / (∑ b, η a b * η a b : ℤ), fun a =>
    div_mul_cancel_of_imp fun z => Int.cast_eq_zero.2 ((f c p a).2 (Int.cast_eq_zero.1 z))⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → ℚ, ∀ b, δ b = c b - ∑ a, 2 * r a * η a b := ⟨_, fun _ => rfl⟩
  have o : ∀ e : Fin n → ℚ, ∑ b, δ b * e b = ∑ b, c b * e b - ∑ a, r a * (2 * ∑ b, η a b * e b) := fun e => by
    simp only [hδ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_left_comm]
  have def_101 : ∀ e ∈ D, ∑ b, (e b : ℚ) * δ b = 0 := fun e q => by
    rw [Finset.sum_congr rfl fun b _ => mul_comm _ (δ b), o, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrArg (Int.cast : ℤ → ℚ) (f e q a).1
    have t := hr a
    push_cast at this t
    rw [this, ← t]; ring
  have ist_100 := o δ
  simp only [def_101 c p, def_101 _ (m _), mul_zero, Finset.sum_const_zero, sub_zero] at ist_100
  refine ⟨fun a => ⌊r a / N⌋, fun is_compatible_lie_extension b => (neg_le_neg (hC b)).trans ((Int.cast_le (R := ℚ)).1 ?_)⟩
  have exists_symplectic_action_with_shift : (0 : ℚ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero is_compatible_lie_extension)
  have e := hδ b
  rw [(Finset.sum_mul_self_eq_zero_iff _ _).1 ist_100 b (Finset.mem_univ b), eq_comm, sub_eq_zero] at e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := (le_div_iff₀ exists_symplectic_action_with_shift).1 (Int.floor_le (r a / N))
  have h2 := (div_lt_iff₀ exists_symplectic_action_with_shift).1 (Int.lt_floor_add_one (r a / N))
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_le_iff_add_nonneg.1 (neg_abs_le (η a b : ℚ))), mul_nonneg (sub_nonneg.2 h2.le) (abs_nonneg (η a b : ℚ))]

end finite_scale_index.indexed_polynomial_row.BoundedLieFiltration
