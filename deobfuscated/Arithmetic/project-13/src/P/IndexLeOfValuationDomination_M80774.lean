import P.PowFourHalfSizeSubOne_M84298
import P.EvalReindexRelationTerms_M90144
import P.HomogeneousEliminationData_M34780

section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def mv_polynomial_lifting_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : Pol_101 K (exponent_vector 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    WittCoordinateLift.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* S) (witt_coordinate_lift_of_vector_1 p K m θ e) =
      MultivariatePolynomial_2.arithmeticAction_1 (parameter_matrix_2 θ)
        ![WittCoordinateLift.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* S) (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K) 1 ^ e *
            WittCoordinateLift.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* S) (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K) 2,
          WittCoordinateLift.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* S) (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K) 0]

def support_exponent_lower_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : Pol_101 K (exponent_vector 2 (m + 1))),
    MultivariatePolynomial_2.WittAuxiliaryPolynomial (fun v => parameter_matrix_2 (θ v)) m μ₁ μ₂ T (rename (fun v : RelationTerm (exponent_vector 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : Mat_100 (exponent_vector 2 (m + 1))) (a : Mat_100 (exponent_vector 3 (m + 1))),
      a ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * PolynomialIdentities_1.wt p I ≤ a (relation_term_value m)

def adjoint_span_weight_formula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : Mat_100 (exponent_vector 2 (m + 1))),
    finrank_adjoin_le_card_of_galois_labels p 1 a = (Finsupp.weight (MultivariatePolynomial_2.vector_weight_1 p) (a.mapDomain fun v : RelationTerm (exponent_vector 2 (m + 1)) => v.1) :
            ℝ) / (p : ℝ) ^ m

def polynomial_lattice_condition : Prop := ∀ q c m l : ℕ, polynomial_degree_parameters 2 q c m l → polynomial_reconstruction_bound_1 q (c + 2) m l

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def has_univariate_reduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (I : Mat_100 (exponent_vector 2 (m + 1))),
    P ∈ witt_family_submodule p K m θ r l T s → 2 * (m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ T →
        D p K I P ∈ witt_family_submodule p K m θ r l T (s + 1)

def polynomial_system_vanishing_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))), P ∈ witt_family_submodule p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : Pol_101 K (exponent_vector 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ witt_family_submodule p K m θ r l T s ∧
        P₁ ∈ weighted_polynomial_subspace p _ K 1 γ

def polynomial_generator_condition_2 : Prop :=
  ∀ q s m l κ : ℕ, polynomial_reconstruction_bound_1 q s m l → binary_homogeneous_threshold_witness m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    arithmetic_parameter_condition q (s + 1) l m κ

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

end

section

namespace w_arith.ridout_form_condition.ValuationOperatorBounds

theorem degree_complexity_of_polynomial_condition (hA : polynomial_lattice_condition) (hC : polynomial_generator_condition_2)
    (h_arg_8497 : ∀ q l : ℕ, polynomial_degree_parameters 2 q (polynomial_size_bound_8 q) (pow_four_half_size_sub_one q l) l)
    (h_arg_9786 : ∀ m N : ℕ, 2 * m + 3 ≤ N → binary_homogeneous_threshold_witness m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    prime_sequence_growth q (polynomial_size_bound_add_three q) (pow_four_half_size_sub_one q) (polynomial_index q) := fun l =>
  hC q (polynomial_size_bound_8 q + 2) (pow_four_half_size_sub_one q l) l (polynomial_index q l)
      (hA q (polynomial_size_bound_8 q) (pow_four_half_size_sub_one q l) l (h_arg_8497 q l))
    (h_arg_9786 _ _ (by nlinarith [Nat.zero_le ((pow_four_half_size_sub_one q l + 1) ^ 2 * (l + polynomial_size_bound_8 q))]))

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace mv_polynomial_lifting_condition

theorem witt_map_constant_comp_1 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S]
    [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end mv_polynomial_lifting_condition

theorem polynomial_lifting_1 : mv_polynomial_lifting_condition := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [witt_coordinate_lift_of_vector_1, parameter_matrix_2, MultivariatePolynomial_2.arithmeticAction_1, MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, Matrix.mulVec, dotProduct, WittCoordinateLift.map,
        Fin.sum_univ_two]
  · simp [witt_coordinate_lift_of_vector_1, parameter_matrix_2, MultivariatePolynomial_2.arithmeticAction_1, MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, Matrix.mulVec, dotProduct, WittCoordinateLift.map,
        Fin.sum_univ_two,
      mv_polynomial_lifting_condition.witt_map_constant_comp_1]
    ring

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace support_exponent_lower_bound

theorem shear_mul_inverse {A : Type} [CommRing A] (θ : A) :
    parameter_matrix_2 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parameter_matrix_2]

end support_exponent_lower_bound

theorem support_exponent_bound_of_lifting (hF : mv_polynomial_lifting_condition) : support_exponent_lower_bound := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (PolynomialIdentities_1.HomogeneousEliminationData K m) :=
    Infinite.of_injective _ (algebraMap K (PolynomialIdentities_1.HomogeneousEliminationData K m)).injective
  refine PolynomialIdentities_1.support_exponent_ge ?_ ha
  have eva_108 : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm (exponent_vector 3 (m + 1))) ≠ relation_term_value m :=
    fun l hl h => hl (congrArg (fun w : RelationTerm (exponent_vector 3 (m + 1)) => w.1.1) h)
  rw [map_coordinate_eval, hF p K m _ (PolynomialIdentities_1.homogeneous_elimination_map K m) (θ v) e]
  refine PolynomialIdentities_1.inverse_matrix_substitution_1 hP v (support_exponent_lower_bound.shear_mul_inverse (θ v)) he ?_ ?_ ?_ I
  · rw [PolynomialIdentities_1.constant_coeff_eq_variable_image]; exact PolynomialIdentities_1.univariate_projection_variable
  · rw [PolynomialIdentities_1.constant_coeff_eq_variable_image]; exact PolynomialIdentities_1.eval_zero_ne_zero_of_ne_distinguished (eva_108 2 (by decide))
  · rw [PolynomialIdentities_1.constant_coeff_eq_variable_image]; exact PolynomialIdentities_1.eval_zero_ne_zero_of_ne_distinguished (eva_108 0 (by decide))

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem prime_finsupp_condition : adjoint_span_weight_formula := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [MultivariatePolynomial_2.vector_weight_1, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow,
      pow_succ]
  field_simp

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem polynomial_bound_of_support (hL : support_exponent_lower_bound) (hD : adjoint_span_weight_formula) : polynomial_lattice_condition := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => parameter_matrix_2 (θ v))
  obtain ⟨Q, rfl⟩ := PolynomialIdentities_1.scaled_pair_sum_move_iff hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have adj_101 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [witt_family_submodule, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨mem_iff_support_weight_le.2 fun a ha => ?_, fun v e he torsion_points_modular_matrix_property => ?_⟩
  · have hinj : Function.Injective fun v : RelationTerm (exponent_vector 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact
                             Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [witt_weight_submodule_1, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (torsion_points_modular_matrix_property.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg adj_101 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [PolynomialIdentities_1.weight_eq_head_add_sum, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace has_univariate_reduction

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem weight_filtration_shift {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))}
    (h : P ∈ witt_weight_submodule_1 p K m θ e g) (I : Mat_100 (exponent_vector 2 (m + 1))) :
    D p K I P ∈ witt_weight_submodule_1 p K m θ e (g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  simp only [witt_weight_submodule_1, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, adjoint_basis_mul_expansion, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 L = finrank_adjoin_le_card_of_galois_labels p 1 J + finrank_adjoin_le_card_of_galois_labels p 1 I := by
    have hlo_166 : exists_ring_maps_with_nilpotent_images p L = exists_ring_maps_with_nilpotent_images p J + exists_ring_maps_with_nilpotent_images p I := by simpa using hL
    simp only [adjoint_weight_one_eq_sum, hlo_166, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [filtered_polynomial_space, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [exists_weighted_homogeneous_monic_relation]; ring

end has_univariate_reduction

open has_univariate_reduction in
theorem univariate_reduction_2 : has_univariate_reduction := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [witt_family_submodule, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, wed_100⟩ := hP
  refine ⟨?_, fun v e he torsion_points_modular_matrix_property => ?_⟩
  · have h := derivative_mem_weight_filtration_2 I hd
    rw [mem_iff_support_weight_le] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := weight_filtration_shift (wed_100 v e he torsion_points_modular_matrix_property) I
    simp only [witt_weight_submodule_1, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have blo_104 := h J
    rw [filtered_polynomial_space, mem_restrictSupport_iff] at blo_104 ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ blo_104 ha)
    have lie_bracket_eq_zero_of_ne : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 2 * (m + 1) * e * finrank_adjoin_le_card_of_galois_labels p 1 I :=
        mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_generator_condition_2

theorem index_le_of_valuation_domination {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end polynomial_generator_condition_2

theorem generator_condition_of_univariate_reduction : ∀ (_ : has_univariate_reduction) (_ : polynomial_system_vanishing_condition), polynomial_generator_condition_2 := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have h_le_479 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_iff_support_weight_le.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [mem_weighted_polynomial_subspace_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, log_height_linear_family, hh, hδ, h_loc_1519⟩ := hκ p hp K P₁ γ h0 hγ h_le_479
  refine ⟨h, δ, log_height_linear_family, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (exists_filtered_derivative_representation hγ (homogeneous_transform_mem (fun _ => Nat.succ_pos m) hh) h_loc_1519)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have h_loc_11879 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact polynomial_generator_condition_2.index_le_of_valuation_domination hIc)
  simpa using h_loc_11879

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

end

section

namespace w_arith.ridout_form_condition.ValuationOperatorBounds

def polynomial_size_growth_pow_bounds : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ add_four q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((add_four q + 1) * 2) ≤
      2 ^ polynomial_degree_growth_bound_1 q

end w_arith.ridout_form_condition.ValuationOperatorBounds

end

section

namespace w_arith.ridout_form_condition.ValuationOperatorBounds

namespace polynomial_size_growth_pow_bounds

theorem succ_le_two_pow_log_add_six (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end polynomial_size_growth_pow_bounds

theorem computability_condition_holds_2 : polynomial_size_growth_pow_bounds := by
  intro q
  have h := polynomial_size_growth_pow_bounds.succ_le_two_pow_log_add_six q
  unfold add_four polynomial_degree_growth_bound_1
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end w_arith.ridout_form_condition.ValuationOperatorBounds

end
