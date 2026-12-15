import Mathlib
import P.ExistsBoundedRationalWitness_M26497

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.U.Pol_101
open finite_scale_index Matrix

section
variable {n : ℕ}

theorem rank_eq_neg_trace_sq_of_cube (A : Matrix (Fin n) (Fin n) ℝ) (h : A ^ 3 = -A) : (A.rank : ℝ) = -(A ^ 2).trace := by
  set E : Matrix (Fin n) (Fin n) ℝ := -(A ^ 2) with hE
  have h_loc_3274 : E * A = A := by
    rw [hE, neg_mul, ← pow_succ, h, neg_neg]
  have h_loc_18478 : A * -A = E := by rw [hE, mul_neg, ← sq]
  have local_valuation_transfer_of_variable_family : E * E = E := by
    calc E * E = -(A ^ 2) * E := rfl
      _ = -(A * (A * E)) := by rw [sq, neg_mul, mul_assoc]
      _ = -(A * A) := by
        rw [show A * E = -(A ^ 3) by rw [hE, mul_neg, ← pow_succ']]
        rw [h, neg_neg]
      _ = E := by rw [hE, sq]
  have hr : A.rank = E.rank := by
    apply le_antisymm
    · calc A.rank = (E * A).rank := by rw [h_loc_3274]
        _ ≤ E.rank := Matrix.rank_mul_le_left _ _
    · calc E.rank = (A * -A).rank := by rw [h_loc_18478]
        _ ≤ A.rank := Matrix.rank_mul_le_left _ _
  have hi : IsIdempotentElem E.mulVecLin := by
    show E.mulVecLin * E.mulVecLin = E.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, local_valuation_transfer_of_variable_family]
  have ht : LinearMap.trace ℝ _ E.mulVecLin = (E.rank : ℝ) := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  have height_pair_one : LinearMap.trace ℝ _ E.mulVecLin = E.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [hr, ← ht, height_pair_one, hE, Matrix.trace_neg]

variable (L : IntegralLieBracket n)

theorem continuous_neg_trace_ad_sq : Continuous fun J : Fin n → ℝ => -((ad L ℝ J) ^ 2).trace := by
  unfold ad
  fun_prop

theorem quotient_relations_eq {J J' : Fin n → ℝ} (h : J' ∈ prime_quotient_substitution_relations L J) : prime_quotient_substitution_relations L J' = prime_quotient_substitution_relations L J :=
  (connectedComponentIn_eq h).symm

theorem mollify_congr {J J' : Fin n → ℝ} (h : J' ∈ prime_quotient_substitution_relations L J) : mollify_support_and_fderiv L J' = mollify_support_and_fderiv L J := by
  have hs : IsPreconnected (prime_quotient_substitution_relations L J) := isPreconnected_connectedComponentIn
  have blo_104 : J ∈ prime_quotient_substitution_relations L J := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨J', h⟩)
  have key : ∀ a ∈ prime_quotient_substitution_relations L J, ∀ b ∈ prime_quotient_substitution_relations L J, (ad L ℝ a).rank ≤ (ad L ℝ b).rank := by
    intro a ha b hb
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hf := (continuous_neg_trace_ad_sq L).continuousOn (s := prime_quotient_substitution_relations L J)
    have wed_100 : ∀ p ∈ prime_quotient_substitution_relations L J, -((ad L ℝ p) ^ 2).trace = ((ad L ℝ p).rank : ℝ) := fun p hp =>
      (rank_eq_neg_trace_sq_of_cube _ (connectedComponentIn_subset _ _ hp).1).symm
    have hmem : ((ad L ℝ b).rank : ℝ) + 1 / 2 ∈ Set.Icc (-((ad L ℝ b) ^ 2).trace) (-((ad L ℝ a) ^ 2).trace) := by
      rw [wed_100 b hb, wed_100 a ha]
      constructor
      · linarith
      · have : ((ad L ℝ b).rank : ℝ) + 1 ≤ (ad L ℝ a).rank := by exact_mod_cast hlt
        linarith
    obtain ⟨p, hp, h_loc_17970⟩ := hs.intermediate_value hb ha hf hmem
    dsimp only at h_loc_17970
    rw [wed_100 p hp] at h_loc_17970
    have h2 : ((2 * (ad L ℝ p).rank : ℕ) : ℝ) = ((2 * (ad L ℝ b).rank + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 := Nat.cast_injective h2
    omega
  unfold mollify_support_and_fderiv
  rw [le_antisymm (key J' h J blo_104) (key J blo_104 J' h)]

end

section
variable {n : ℕ} (L : IntegralLieBracket n)

def mollified_coordinate_condition (auxiliary_matrix_minor : Set (Fin n → ℝ)) (d : ℕ) (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ auxiliary_matrix_minor ∧ (ad L ℝ J).map Complex.ofReal * Matrix.of B = Complex.I • Matrix.of B ∧ (Matrix.of B).rank = d

def automorphic_function_condition (auxiliary_matrix_minor : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop :=
  AnalyticOn ℂ f {B | ∃ J, mollified_coordinate_condition L auxiliary_matrix_minor d J B} ∧
  (∀ J B, mollified_coordinate_condition L auxiliary_matrix_minor d J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B) ∧
  (∀ γ ∈ Γ, ∀ J B, mollified_coordinate_condition L auxiliary_matrix_minor d J B → f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B) ∧
  ∃ C : ℝ, ∀ J B, mollified_coordinate_condition L auxiliary_matrix_minor d J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * scaled_mul_mem_filtration L ℂ * Matrix.of B).det‖ ^ k ≤ C

theorem prime_quotient_estimate {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ} {f : DifferentialGeneratingSystem L J₀ → ℂ} :
    IsForm_1 L J₀ Γ k f ↔ automorphic_function_condition L (prime_quotient_substitution_relations L J₀) (mollify_support_and_fderiv L J₀) Γ k f :=
  ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

def arithmetic_orbit_condition_2 (auxiliary_matrix_minor : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k, automorphic_function_condition L auxiliary_matrix_minor d Γ k f) ∧
    W = {J ∈ auxiliary_matrix_minor | ∀ f ∈ T, ∀ B, mollified_coordinate_condition L auxiliary_matrix_minor d J B → f B = 0}

theorem weight_condition_iff_substitution {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)} :
    Closed_1 L J₀ Γ W ↔ arithmetic_orbit_condition_2 L (prime_quotient_substitution_relations L J₀) (mollify_support_and_fderiv L J₀) Γ W :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (prime_quotient_estimate L).1 hk⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (prime_quotient_estimate L).2 hk⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : prime_quotient_substitution_relations L J' = prime_quotient_substitution_relations L J) (h2 : mollify_support_and_fderiv L J' = mollify_support_and_fderiv L J)
include h1 h2

theorem closed_invariant : Closed_1 L J' = Closed_1 L J := by
  funext Γ W
  apply propext
  rw [weight_condition_iff_substitution, weight_condition_iff_substitution, h1, h2]

theorem matrix_domain_eq : matrix_domain_condition L J' = matrix_domain_condition L J := by
  funext Γ W
  unfold matrix_domain_condition
  rw [closed_invariant h1 h2]

theorem interpolation_data_invariant : exists_convex_interpolation_data L J' = exists_convex_interpolation_data L J := by
  funext Γ W
  unfold exists_convex_interpolation_data
  rw [matrix_domain_eq h1 h2]

theorem dimension_invariant : finite_scale_index.dim L J' = finite_scale_index.dim L J := by
  funext Γ W
  unfold finite_scale_index.dim
  rw [interpolation_data_invariant h1 h2]

omit h2 in
theorem specialization_bounds_eq_1 : exists_uniform_specialization_bounds L J' = exists_uniform_specialization_bounds L J := by
  funext U
  unfold exists_uniform_specialization_bounds
  rw [h1]

omit h2 in
theorem dyadic_derivation_invariant : dyadic_derivation_condition L J' = dyadic_derivation_condition L J := by
  funext Γ S
  unfold dyadic_derivation_condition
  rw [specialization_bounds_eq_1 h1]

theorem derivation_defect_invariant : local_derivation_defect L J' = local_derivation_defect L J := by
  funext Γ W
  unfold local_derivation_defect
  rw [dyadic_derivation_invariant h1, dimension_invariant h1 h2]

theorem domain_pair_invariant : domain_pair_condition L J' = domain_pair_condition L J := by
  funext Γ V W
  unfold domain_pair_condition
  rw [matrix_domain_eq h1 h2, derivation_defect_invariant h1 h2]

omit h2 in
theorem real_matrix_condition_invariant : real_matrix_condition L J' = real_matrix_condition L J := by
  funext γ
  unfold real_matrix_condition
  rw [h1]

end

section
variable {n : ℕ} (L : IntegralLieBracket n)
open MvPolynomial

def evaluation_image (auxiliary_matrix_minor : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (W : Set (Fin n → ℝ)) :
    Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, mollified_coordinate_condition L auxiliary_matrix_minor d J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def level_set_condition (auxiliary_matrix_minor : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ)) {r : ℕ}
    (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M R : ℕ) (ζ : ℂ) : Prop :=
  r ≤ R ∧
  (∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, automorphic_function_condition L auxiliary_matrix_minor d (lv M) k (θ i)) ∧
    ∀ j f, automorphic_function_condition L auxiliary_matrix_minor d (lv M) (k * j) f → ∀ x ∈ evaluation_image L auxiliary_matrix_minor d θ auxiliary_matrix_minor, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, mollified_coordinate_condition L auxiliary_matrix_minor d J B → f B * eval (θ · B) Q = eval (θ · B) P) ∧
  0 ∉ evaluation_image L auxiliary_matrix_minor d θ auxiliary_matrix_minor ∧
  (∀ J ∈ auxiliary_matrix_minor, ∀ J' ∈ auxiliary_matrix_minor, evaluation_image L auxiliary_matrix_minor d θ {J} = evaluation_image L auxiliary_matrix_minor d θ {J'} → ∃ γ ∈ lv M, J' = arithmeticAction_1 γ J) ∧
  (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PolynomialMethods.PolynomialExpressionBound R P ∧ aeval (fun _ => ζ) P = 0) ∧
  ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, PolynomialMethods.PolynomialExpressionBound R P) ∧ evaluation_image L auxiliary_matrix_minor d θ auxiliary_matrix_minor =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

theorem projective_image_criterion_1 {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ} {M R : ℕ} {ζ : ℂ} :
    PolynomialMethods.ProjectiveImageCriterion L J₀ θ M R ζ ↔ level_set_condition L (prime_quotient_substitution_relations L J₀) (mollify_support_and_fderiv L J₀) (PolynomialMethods.norm_kronecker_eq_mul L J₀) θ M R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (prime_quotient_estimate L).1 (c i), fun j f hf => e j f ((prime_quotient_estimate L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
     ⟨a, ⟨k, b, c, fun i => (prime_quotient_estimate L).2 (e i), fun j f hf => g j f ((prime_quotient_estimate L).1 hf)⟩, p, q, s, t⟩⟩

def analytic_minor_approximation (auxiliary_matrix_minor : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (K : Set ℂ) (δ : ℝ)
    (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ auxiliary_matrix_minor | ∀ P ∈ 𝒢, ∀ x ∈ evaluation_image L auxiliary_matrix_minor d θ {J}, eval x P = 0}

def analytic_separation_condition (auxiliary_matrix_minor : Set (Fin n → ℝ)) (d : ℕ) (ideal_rank_relation separates_subsets : Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (is_subalgebra_orbit_image : Set (Fin n → ℝ) → Prop) (padic_valuation_condition_1 : ℝ → Set (Fin n → ℝ) → Prop) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ)
    (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | ideal_rank_relation V W}.Finite ∧ ({W | ideal_rank_relation V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, ideal_rank_relation V W → (∃ Z, analytic_minor_approximation L auxiliary_matrix_minor d θ K ω Z ∧ separates_subsets W Z) ∧
      ∃ S, IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} S ∧ padic_valuation_condition_1 ω' S

def level_subgroup_separation (auxiliary_matrix_minor : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ))
    (SubspaceDivisorData : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop)
    (ideal_rank_relation separates_subsets : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (is_subalgebra_orbit_image : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop) (padic_valuation_condition_1 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop)
    {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), lv M ≤ Γ → Γ ≤ lv 1 → ∀ V, SubspaceDivisorData Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), PolynomialMethods.complex_intermediate_field_bound D K ∧ ζ ∈ K ∧ analytic_minor_approximation L auxiliary_matrix_minor d θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → PolynomialMethods.complex_intermediate_field_bound D K → ζ ∈ K → analytic_minor_approximation L auxiliary_matrix_minor d θ K δ V →
      analytic_separation_condition L auxiliary_matrix_minor d (ideal_rank_relation Γ) (separates_subsets Γ) (is_subalgebra_orbit_image Γ) (padic_valuation_condition_1 Γ) θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

theorem differential_generator_estimate {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ} {M : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ} :
    PolynomialMethods.derivation_scalar_integrality L J₀ θ M ζ C κ ↔ level_subgroup_separation L (prime_quotient_substitution_relations L J₀) (mollify_support_and_fderiv L J₀) (PolynomialMethods.norm_kronecker_eq_mul L J₀) (Closed_1 L J₀) (domain_pair_condition L J₀)
      (PolynomialMethods.ValuationExtensionWithFrame L J₀) (dyadic_derivation_condition L J₀) (PolynomialMethods.subgroup_growth_condition_1 L J₀) θ M ζ C κ := Iff.rfl

theorem analytic_separation_transfer {auxiliary_matrix_minor h_arg_75 : Set (Fin n → ℝ)} {d d' : ℕ} {lv polynomial_model_element : ℕ → Subgroup (GL (Fin n) ℤ)}
    {SubspaceDivisorData h_arg_5772 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {ideal_rank_relation h_arg_436 separates_subsets h_arg_632 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop}
    {is_subalgebra_orbit_image h_arg_2979 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {padic_valuation_condition_1 h_arg_10595 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop}
    (e1 : h_arg_75 = auxiliary_matrix_minor) (e2 : d' = d) (spe_100 : polynomial_model_element = lv) (finite_prime_condition_of_max_valuation_diff : h_arg_5772 = SubspaceDivisorData) (integral_polynomial_hypothesis_of_aux_conditions : h_arg_436 = ideal_rank_relation) (eval_zero_combination_eq_sq : h_arg_632 = separates_subsets)
    (h_loc_14860 : h_arg_2979 = is_subalgebra_orbit_image) (differential_control_of_integrality : h_arg_10595 = padic_valuation_condition_1) {r M R : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ}
    (θ' : Fin r → (Fin n → Fin d' → ℂ) → ℂ) (hm : level_set_condition L h_arg_75 d' polynomial_model_element θ' M R ζ)
    (hb : level_subgroup_separation L h_arg_75 d' polynomial_model_element h_arg_5772 h_arg_436 h_arg_632 h_arg_2979 h_arg_10595 θ' M ζ C κ) :
    ∃ θ : Fin r → (Fin n → Fin d → ℂ) → ℂ, level_set_condition L auxiliary_matrix_minor d lv θ M R ζ ∧ level_subgroup_separation L auxiliary_matrix_minor d lv SubspaceDivisorData ideal_rank_relation separates_subsets is_subalgebra_orbit_image padic_valuation_condition_1 θ M ζ C κ := by
  subst e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq h_loc_14860 differential_control_of_integrality
  exact ⟨θ', hm, hb⟩

def bounded_degree_orbit_condition (auxiliary_matrix_minor : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k ≤ δ, automorphic_function_condition L auxiliary_matrix_minor d Γ k f) ∧
    V = {J ∈ auxiliary_matrix_minor | ∀ f ∈ T, ∀ B, mollified_coordinate_condition L auxiliary_matrix_minor d J B → f B = 0}

theorem cut_out_iff_substitution {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {δ : ℕ} {V : Set (Fin n → ℝ)} :
    PolynomialMethods.CutOutInWeight_1 L J₀ Γ δ V ↔ bounded_degree_orbit_condition L (prime_quotient_substitution_relations L J₀) (mollify_support_and_fderiv L J₀) Γ δ V :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (prime_quotient_estimate L).1 hk'⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (prime_quotient_estimate L).2 hk'⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : prime_quotient_substitution_relations L J' = prime_quotient_substitution_relations L J) (h2 : mollify_support_and_fderiv L J' = mollify_support_and_fderiv L J)
include h1 h2

theorem cut_out_in_weight_invariant : PolynomialMethods.CutOutInWeight_1 L J' = PolynomialMethods.CutOutInWeight_1 L J := by
  funext Γ δ V
  apply propext
  rw [cut_out_iff_substitution, cut_out_iff_substitution, h1, h2]

theorem valuation_extension_invariant : PolynomialMethods.ValuationExtensionWithFrame L J' = PolynomialMethods.ValuationExtensionWithFrame L J := by
  funext Γ W Z
  unfold PolynomialMethods.ValuationExtensionWithFrame
  rw [matrix_domain_eq h1 h2]

omit h2 in
theorem subgroup_growth_eq : PolynomialMethods.subgroup_growth_condition_1 L J' = PolynomialMethods.subgroup_growth_condition_1 L J := by
  funext Γ ω S
  unfold PolynomialMethods.subgroup_growth_condition_1
  rw [specialization_bounds_eq_1 h1]

omit h2 in
theorem kronecker_norm_invariant : PolynomialMethods.norm_kronecker_eq_mul L J' = PolynomialMethods.norm_kronecker_eq_mul L J := by
  funext M
  unfold PolynomialMethods.norm_kronecker_eq_mul
  rw [real_matrix_condition_invariant h1]

end

theorem field_matrix_condition_holds : intermediate_field_matrix_condition_2 := by
  intro n L J blo_104 J' hJ'
  have h1 := quotient_relations_eq L hJ'
  have h2 := mollify_congr L hJ'
  refine ⟨fun Γ s c => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · unfold PolynomialMethods.sta_100 at h ⊢
    rw [real_matrix_condition_invariant h1]
    exact h
  · unfold PolynomialMethods.uniform_genus_bound at h ⊢
    rw [closed_invariant h1 h2, cut_out_in_weight_invariant h1 h2, domain_pair_invariant h1 h2, valuation_extension_invariant h1 h2] at h
    exact h
  · intro M R r θ' ζ c k hm hb
    obtain ⟨θ, a, b⟩ := analytic_separation_transfer L h1 h2 (kronecker_norm_invariant h1) (closed_invariant h1 h2) (domain_pair_invariant h1 h2)
      (valuation_extension_invariant h1 h2) (dyadic_derivation_invariant h1) (subgroup_growth_eq h1) θ' ((projective_image_criterion_1 L).1 hm) hb
    exact ⟨θ, (projective_image_criterion_1 L).2 a, b⟩

end PolynomialMethods.U.Pol_101
