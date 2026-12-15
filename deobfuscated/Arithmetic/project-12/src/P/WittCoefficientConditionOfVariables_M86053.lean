module
public import P.DifferentialGenericPoint_M06456
public import P.DisjointAverageNormDistBounds_M58801
public import P.BoxParametrizationBot_M08473
public import P.ExistsUniformTraceBound_M44118
public import P.MemIffSupportWeightLe_M28137
public import Q.ArithmeticAction_M31110

@[expose] public section

noncomputable section
namespace w_arith.V.local_taylor_congruence.PolynomialWeights
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

section weights

def relation_term_weight_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : RelationTerm dep) : ℤ := (p : ℤ) ^ v.1.2

theorem weight_const_mul_2 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem multi_index_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) :
    0 ≤ Finsupp.weight (relation_term_weight_2 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [relation_term_weight_2, nsmul_eq_mul]; positivity

theorem one_le_weight_of_ne_zero {ι : Type} {dep : ι → ℕ} {a : Mat_100 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (relation_term_weight_2 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have wed_100 := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • relation_term_weight_2 p w := fun w _ => by
    simp only [relation_term_weight_2, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [relation_term_weight_2, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 wed_100
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem scaled_weight_eq_weights {ι : Type} {n : ℕ} (hn : 0 < n) (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (relation_term_weight_2 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb => rw [support_partial_degree_add, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, exists_monic_division_degree_bound, relation_term_weight_2, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem multi_index_weight_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : Mat_100 fun _ : ι => n} {c : ℕ}
    (h : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ c) : Finsupp.weight (relation_term_weight_2 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := scaled_weight_eq_weights (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (relation_term_weight_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem rank_le_of_weight_bound {ι : Type} {n : ℕ} (hn : 0 < n) {a : Mat_100 fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (relation_term_weight_2 p) a ≤ c * (p : ℤ) ^ (n - 1)) : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ c := by
  have h1 := scaled_weight_eq_weights (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (relation_term_weight_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem mem_weight_filtration_of_le_1 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n) {f : AnalyticCoordinateData K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (relation_term_weight_2 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ weight_filtration_1 p _ K 1 c :=
  mem_iff_support_weight_le.2 fun a ha => rank_le_of_weight_bound hn ((MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 hf a ha).trans hx)

end weights

section ring_filtration_of_submodules
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def ring_filtration_of_submodules : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b = (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem weighted_filtration_monotone_1 : Monotone (ring_filtration_of_submodules K wz ws).F := by
  intro x y hxy f hf b
  exact MultivariatePolynomial_2.monotone_weight_filtration wz (sub_le_sub_right hxy _) (hf b)

theorem constant_mem_filtration {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (ring_filtration_of_submodules K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem variable_mem_weight_filtration_of_add_eq_zero (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (ring_filtration_of_submodules K wz ws).F (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K wz).one
  · exact zero_mem _

end ring_filtration_of_submodules

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem eval_map_const {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : WittCoordinateLift p ι B)
    (R : Pol_101 K dep) : ev K dep (WittCoordinateLift.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := map_coordinate_eval (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem monomial_fixed_by_truncation {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (I : Mat_100 dep) :
    ev K dep (exists_universal_support_polynomial p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := eval_elimination_coordinate (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem universal_polynomial_coeff {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : WittCoordinateLift p ι B)
    (R : Pol_101 K dep) (I : Mat_100 dep) :
    (ev K dep (WittCoordinateLift.map (C : B →+* Pol_101 B dep) x + exists_universal_support_polynomial p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [exists_eval_sub_eq_sum (WittCoordinateLift.map C x) (exists_universal_support_polynomial p dep B) R (s := insert I (eventually_distance_bound_of_rationality p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [eval_map_const, monomial_fixed_by_truncation, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ blo_104
    rw [eval_map_const, monomial_fixed_by_truncation, coeff_C_mul, coeff_monomial, if_neg blo_104, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem witt_coefficient_condition_of_variables {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : MultivariatePolynomial_2.Mri_100 (Pol_101 R dep)) {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : RelationTerm dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (exists_universal_support_polynomial p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (exists_universal_support_polynomial p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [exists_universal_support_polynomial, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (exists_universal_support_polynomial p dep R l).coeff j = 0 := by simp [exists_universal_support_polynomial, hj]
    rw [hc]
    exact zero_mem _

theorem eval_monomial_mem_weight_filtration {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : MultivariatePolynomial_2.Mri_100 S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : WittCoordinateLift p ι S} {γ : ℤ} (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition Φ γ (n - 1) (z l))
    (a : Mat_100 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (relation_term_weight_2 p) a) := by
  unfold ev
  refine Φ.aeval_mem_complexity_filtration hm hK (fun v => γ * relation_term_weight_2 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), weight_const_mul_2]

end taylor

end w_arith.V.local_taylor_congruence.PolynomialWeights
