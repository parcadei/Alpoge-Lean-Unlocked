import P.AuxiliaryPolynomialRelations_M69152
import P.ExistsHomogeneousExtension_M26543

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

abbrev block_index (r m : ℕ) : SevenIndexConstraint r → ℕ := fun _ => m + 1

def semilinear_degree_transfer (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def witt_lift_of_constraints (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) :
    WittCoordinateLift p (Fin 5) (Pol_101 K (block_index r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (exists_universal_support_polynomial p (block_index r m) K) (ρ j)

end

section DifferentialExactness
variable (K : Type) [Field K] (d r : ℕ)

def enlarged_index_coordinate_polynomial (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  aeval ![X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i), X (SevenIndexConstraint.exists_common_polynomial_denominator, i)] (h i)

def scalar_coordinate_polynomial (c : K) (i : Fin d) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  X (SevenIndexConstraint.left_index_constraint, i) * X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) + X (SevenIndexConstraint.right_index_constraint, i) * X (SevenIndexConstraint.exists_common_polynomial_denominator, i) - C c

end DifferentialExactness

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

def relation_term_weight_2 (p : ℕ) {ι : Type} (dep : ι → ℕ) : RelationTerm dep → ℕ := fun v => p ^ v.1.2

def eval_polynomial_on_witt_lifts (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (x e : WittCoordinateLift p (Fin 2) S) : S :=
  ∑ I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1),
    ev K (exponent_vector 2 (m + 1)) x (D p K I P) * ev K (exponent_vector 2 (m + 1)) e (monomial I 1)

def polynomial_system_vanishing_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ)
      (l T s : ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (N : ℕ), P ∈ witt_family_submodule p K m θ R l T s →
    weightedHomogeneousComponent (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N P ∈ witt_family_submodule p K m θ R l T s

def witt_homogeneous_scaling_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S]
      [Algebra K S]
    (x : WittCoordinateLift p ι S) (c : S) (N : ℕ) (P : Pol_101 K dep), P.IsWeightedHomogeneous (relation_term_weight_2 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def witt_atlas_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (Pol_101 K dep)), ∃ w : WittVector p (Pol_101 K dep),
    WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ weight_filtration_1 p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : RelationTerm dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def polynomial_relation_hypothesis_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ),
      (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (Pol_101 K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ weight_filtration_1 p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ weight_filtration_1 p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ weight_filtration_1 p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ weight_filtration_1 p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ weight_filtration_1 p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : Pol_101 K dep) (lam : ℝ), 0 ≤ lam → c ∈ weight_filtration_1 p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ weight_filtration_1 p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* Pol_101 K dep) c).coeff j ∈ weight_filtration_1 p dep
        K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (exists_universal_support_polynomial p dep K l).coeff j ∈ weight_filtration_1 p dep K ω (ω l * p ^ j / p ^ m)

def polynomial_substitution_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : WittCoordinateLift p (Fin n) (Pol_101 K dep)) (Λ D' : ℝ) (Q : Pol_101 K (exponent_vector n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ weight_filtration_1 p _ K 1 D' →
    ev K (exponent_vector n (m + 1)) x Q ∈ weight_filtration_1 p dep K ω (Λ * D')

def polynomial_expansion_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (x e : WittCoordinateLift p (Fin 2) (Pol_101 K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ weight_filtration_1 p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ weight_filtration_1 p _ K 1 D' → eval_polynomial_on_witt_lifts p K m P x e ∈ weight_filtration_1 p dep K ω (Λ * D')

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

def polynomial_factorization_condition : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ)
      (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (SevenIndexConstraint r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ δ i =
        enlarged_index_coordinate_polynomial K d r h i * Q₁ + X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ G * Q₂ + scalar_coordinate_polynomial K d r c i * Q₃

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

def polynomial_complexity_bound_1 (q r s l m κ : ℕ) : ℕ := theta_table_size 1 q r s l m κ / 16

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_substitution_condition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem mem_binary_padic_weight_filtration_of_le {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem prod_pow_mem_weight_filtration_1 {σ : Type} (s : Finset σ) (f : σ → Pol_101 K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ weight_filtration_1 p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ weight_filtration_1 p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_filtration_4 (p := p) (ω := ω) (γ := 0) (Q := (0 : Pol_101 K dep)) (zero_mem _) 0
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem relation_term_weight_eq {n m : ℕ} (v : RelationTerm (exponent_vector n (m + 1))) : exists_monic_division_degree_bound p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [exists_monic_division_degree_bound]
  simp only [exponent_vector]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem exponent_weight_eq_support_sum {n m : ℕ} (a : Mat_100 (exponent_vector n (m + 1))) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, relation_term_weight_eq]

end polynomial_substitution_condition

open polynomial_substitution_condition in
theorem polynomial_substitution_law : polynomial_substitution_condition := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le ?_ (prod_pow_mem_weight_filtration_1 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * finrank_adjoin_le_card_of_galois_labels p 1 a := by
        rw [exponent_weight_eq_support_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hQ a ha) hΛ

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_expansion_condition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem meb_100 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans hγ

theorem weight_single_galois_label (m : ℕ) (v : RelationTerm (exponent_vector 2 (m + 1))) (k : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, exists_monic_division_degree_bound]
  congr 1
  simp only [exponent_vector, pow_succ]
  field_simp

theorem eval_monomial_mem_weight_filtration (m : ℕ) (x : WittCoordinateLift p (Fin 2) (Pol_101 K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p dep K ω (Λ * p ^ j / p ^ m))
    (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 2 (m + 1)) x (monomial a 1) ∈ weight_filtration_1 p dep K ω (Λ * finrank_adjoin_le_card_of_galois_labels p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, finrank_adjoin_le_card_of_galois_labels, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have wed_100 : ev K (exponent_vector 2 (m + 1)) x (X v) ∈ weight_filtration_1 p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 wed_100 k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [support_partial_degree_add, weight_single_galois_label]
    refine meb_100 (le_of_eq ?_) h
    ring

theorem eval_mem_weight_filtration (m : ℕ) (x : WittCoordinateLift p (Fin 2) (Pol_101 K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p dep K ω (Λ * p ^ j / p ^ m))
    (Q : Pol_101 K (exponent_vector 2 (m + 1)))
    (hQ : Q ∈ weight_filtration_1 p _ K 1 δ) : ev K (exponent_vector 2 (m + 1)) x Q ∈ weight_filtration_1 p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (meb_100 (mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hQ a ha) hΛ) (eval_monomial_mem_weight_filtration m x Λ hx a))

end polynomial_expansion_condition

open polynomial_expansion_condition in
theorem polynomial_expansion_condition_holds_1 : polynomial_expansion_condition := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := mul_mem_weight_filtration_add_2
    (eval_mem_weight_filtration m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (derivative_mem_weight_filtration_2 I hP))
    (eval_mem_weight_filtration m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (mem_iff_support_weight_le.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace witt_homogeneous_scaling_1

variable (p : ℕ) [Fact p.Prime]

theorem universal_teichmuller_mul :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have combine_arithmetic_bounds : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' combine_arithmetic_bounds]
  ring

theorem teichmuller_mul_indeterminates :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ,
      WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i =>
          MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using universal_teichmuller_mul p

theorem teichmuller_mul_coeff_1 {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (teichmuller_mul_indeterminates p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h

theorem aeval_weighted_homogeneous_smul_1 {σ K S : Type} [CommRing K] [CommRing S]
    [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring

end witt_homogeneous_scaling_1

open witt_homogeneous_scaling_1 in
theorem witt_homogeneous_scaling : witt_homogeneous_scaling_1 := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := aeval_weighted_homogeneous_smul_1 (relation_term_weight_2 p dep)
      (fun v : RelationTerm dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, relation_term_weight_2] at h ⊢
  have hf : (fun v : RelationTerm dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => teichmuller_mul_coeff_1 p c (x v.1.1) v.1.2
  rw [hf]
  exact h

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

namespace is_polynomial_map_1

theorem mem_weight_filtration_of_degree_le {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ}
    (hf : f.totalDegree ≤ n) :
    disjoint_average_norm_dist_bounds p dep K f ∈ weight_filtration_1 p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  rw [mem_weighted_polynomial_subspace_iff.1 (homogeneous_transform_mem (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

end is_polynomial_map_1

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end
