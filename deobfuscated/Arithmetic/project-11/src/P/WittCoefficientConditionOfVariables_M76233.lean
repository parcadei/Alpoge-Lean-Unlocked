import P.SatisfiesPresentation_M26491
import P.DisjointAverageNormDistBounds_M58801
import P.BoxParametrizationBot_M08473
import P.ExistsUniformTraceBound_M44118
import P.MemIffSupportWeightLe_M28137
import Q.ArithmeticAction_M31110

noncomputable section

namespace ExplicitBounds_1.PolynomialDifferential_3
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section relation_term_weight_2

def relation_term_weight_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : RelationTerm dep) : ℤ := (p : ℤ) ^ v.1.2

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem multi_index_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) :
    0 ≤ Finsupp.weight (relation_term_weight_2 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [relation_term_weight_2, nsmul_eq_mul]; positivity

theorem one_le_weight_of_ne_zero {ι : Type} {dep : ι → ℕ} {a : Mat_100 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (relation_term_weight_2 p) a := by
  obtain ⟨v, wed_100⟩ := Finsupp.support_nonempty_iff.2 ha
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) wed_100)
  · simp only [relation_term_weight_2, nsmul_eq_mul]
    have h1 : (1 : ℤ) ≤ a v :=
      mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 wed_100)
    have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (mod_cast (Fact.out : p.Prime).one_lt.le)
    nlinarith
  · simp only [relation_term_weight_2, nsmul_eq_mul]; positivity

omit [Fact p.Prime] in
theorem weight_eq_sum_partial_degrees {κ : Type} [Fintype κ] [DecidableEq κ] {dep : κ → ℕ}
    (J : Mat_100 dep) : Finsupp.weight (relation_term_weight_2 p) J = ∑ l, (exists_ring_maps_with_nilpotent_images p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [exists_ring_maps_with_nilpotent_images]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [exists_ring_maps_with_nilpotent_images, map_add, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [exists_ring_maps_with_nilpotent_images, relation_term_weight_2, Finsupp.weight_single]
    · intro l _ hl
      simp [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem scaled_weight_eq_weights {ι : Type} (n : ℕ) (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ n = p * (Finsupp.weight (relation_term_weight_2 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, exists_monic_division_degree_bound]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem normalized_weight_le_iff {ι : Type} {n : ℕ} (hn : 0 < n) (a : Mat_100 fun _ : ι => n) (k : ℝ) :
    finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k ↔ (Finsupp.weight (relation_term_weight_2 p) a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (Finsupp.weight (relation_term_weight_2 p) a : ℝ) = finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← scaled_weight_eq_weights, pow_succ]; ring)
  rw [Nat.add_sub_cancel, e]
  exact (mul_le_mul_iff_of_pos_right (pow_pos hp m)).symm

theorem mem_weight_filtration_of_le_1 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : IntegralPolynomialModel.polynomial_coordinate_index K n ι} {x : ℤ} {c : ℕ} (hf : f ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (relation_term_weight_2 p)).F x)
    (hx : x ≤ c * (p : ℤ) ^ (n - 1)) : f ∈ weight_filtration_1 p _ K 1 c := by
  refine mem_iff_support_weight_le.2 fun a ha => (normalized_weight_le_iff hn a c).2 ?_
  exact_mod_cast (MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 hf a ha).trans hx

end relation_term_weight_2

section ring_filtration_of_submodules
variable {σ S : Type} [CommRing S]

def ring_filtration_of_submodules (Φ : MultivariatePolynomial_2.Mri_100 S) (w : (σ →₀ ℕ) →+ ℤ) : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    change (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    change (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem mem_weighted_polynomials_iff {Φ : MultivariatePolynomial_2.Mri_100 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (ring_filtration_of_submodules Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem weighted_filtration_monotone_1 {Φ : MultivariatePolynomial_2.Mri_100 S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (ring_filtration_of_submodules Φ w).F := fun _ _ h _ hP J =>
  hΦ (by linarith) ((mem_weighted_polynomials_iff.1 hP) J)

theorem constant_mem_filtration {Φ : MultivariatePolynomial_2.Mri_100 S} (w : (σ →₀ ℕ) →+ ℤ) {z : S} {x : ℤ} (hz : z ∈ Φ.F x) :
    (C z : MvPolynomial σ S) ∈ (ring_filtration_of_submodules Φ w).F x := by
  classical
  intro J
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem variable_mem_weight_filtration_of_add_eq_zero {Φ : MultivariatePolynomial_2.Mri_100 S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (ring_filtration_of_submodules Φ w).F x := by
  classical
  intro J
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [h1]; exact Φ.one
  · exact zero_mem _

end ring_filtration_of_submodules

section evaluation
variable {p : ℕ} [Fact p.Prime]

theorem plane_model_iff_truncate_eq {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    IntegralPolynomialModel.witt_congruent n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  refine ⟨fun h => TruncatedWittVector.ext fun i => ?_, fun h i hi => ?_⟩
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · simpa only [WittVector.coeff_truncate] using
      congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) h

theorem eval_map_const {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : WittCoordinateLift p ι S) (Q : Pol_101 K dep) :
    ev K dep (WittCoordinateLift.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (map_coordinate_eval (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable {K : Type} [Field K]

theorem monomial_fixed_by_truncation {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : Mat_100 dep) : ev K dep (exists_universal_support_polynomial p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := eval_elimination_coordinate (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem universal_polynomial_coeff {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : WittCoordinateLift p ι B) (R : Pol_101 K dep) (I : Mat_100 dep) :
    (ev K dep (WittCoordinateLift.map (C : B →+* Pol_101 B dep) x + exists_universal_support_polynomial p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [exists_eval_sub_eq_sum (WittCoordinateLift.map C x) (exists_universal_support_polynomial p dep B) R (s := insert I (eventually_distance_bound_of_rationality p dep K R).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single I]
  · simp [eval_map_const, monomial_fixed_by_truncation, coeff_C_mul]
  · intro J _ blo_104
    simp [eval_map_const, monomial_fixed_by_truncation, coeff_C_mul, coeff_monomial, blo_104]
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

omit [Fact p.Prime] in
theorem witt_coefficient_condition_of_variables {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 R dep)) {γ : ℤ}
    (l : ι) (m : ℕ) (h : ∀ v : RelationTerm dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (exists_universal_support_polynomial p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · simpa [exists_universal_support_polynomial, hj] using h ⟨(l, j), hj⟩ rfl
  · simp [exists_universal_support_polynomial, hj]

omit [Fact p.Prime] in
theorem eval_monomial_mem_weight_filtration {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : MultivariatePolynomial_2.Mri_100 S)
    (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : WittCoordinateLift p ι S} {γ : ℤ}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition Φ γ (n - 1) (z l)) (a : Mat_100 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (relation_term_weight_2 p) a) := by
  refine Φ.aeval_mem_complexity_filtration hm hK (fun v => γ * relation_term_weight_2 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact (Finset.sum_congr rfl fun _ _ => by ring).le

end evaluation

end ExplicitBounds_1.PolynomialDifferential_3
