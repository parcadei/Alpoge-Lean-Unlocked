module
public import P.MemBinaryWeightFiltrationOfLe_M67784

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.Alg_101
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem seven_component_weight_bound (l : Fin 7) : seven_component_weight (m + 1) l ≤ m + 1 := by unfold seven_component_weight; split_ifs <;> omega

theorem seven_component_weight_pos (l : Fin 7) : 0 < seven_component_weight (m + 1) l := by unfold seven_component_weight; split_ifs <;> omega

def complex_period_components (m : ℕ) (l : Fin 7) : RelationTerm (seven_component_weight (m + 1)) := ⟨(l, 0), seven_component_weight_pos l⟩

omit [Fact p.Prime] in
theorem universal_polynomial_coeff_zero (l : Fin 7) : (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K l).coeff 0 = X (complex_period_components m l) := by
  simp [exists_universal_support_polynomial, complex_period_components, seven_component_weight_pos l]

omit [Fact p.Prime] in
theorem initial_term_of_variable (i : Fin 2) : exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K (X i)) = X (complex_period_components m (i.castLE (by norm_num))) ^ p ^ m := by
  have hb : disjoint_average_norm_dist_bounds p (exponent_vector 2 (m + 1)) K (X i) = X ⟨(i, 0), Nat.succ_pos m⟩ ^ p ^ m := by
    simp [disjoint_average_norm_dist_bounds, exists_universal_support_polynomial]
  rw [hb, map_pow]
  congr 1
  rw [exists_map_of_aeval_eq_zero_iff, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  fin_cases i <;> exact universal_polynomial_coeff_zero _

theorem period_polynomial_recursion (z : Fin 7 → ℤ) (l : Fin 7) :
    trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K z) (X (complex_period_components m l)) = (z l : Pol_101 K (seven_component_weight (m + 1))) + X (complex_period_components m l) := by
  rw [trdeg_of_independent_coordinate_polynomials, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  show ((WittCoordinateLift.map (C : K →+* Pol_101 K (seven_component_weight (m + 1))) (integer_witt_lift p K z) + exists_universal_support_polynomial p (seven_component_weight (m + 1)) K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, universal_polynomial_coeff_zero]
  congr 1
  show C (WittVector.constantCoeff (z l : WittVector p K)) = _
  rw [map_intCast, map_intCast]

theorem weight_polynomial_succ [CharP K p] (z : Fin 7 → ℤ) (l : Fin 7) :
    trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K z) (X (complex_period_components m l) ^ p ^ m) = (z l : Pol_101 K (seven_component_weight (m + 1))) + X (complex_period_components m l) ^ p ^ m := by
  rw [map_pow, period_polynomial_recursion, add_pow_char_pow]
  congr 1
  have h := congrArg (ZMod.castHom (dvd_refl p) (Pol_101 K (seven_component_weight (m + 1))))
    (ZMod.pow_card_pow (p := p) (n := m) (z l : ZMod p))
  simpa only [map_pow, map_intCast] using h

private theorem var_pow_mem_weight_filtration {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : RelationTerm dep) (k : ℕ) :
    (X v ^ k : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω (k * (ω v.1.1 * exists_monic_division_degree_bound p v)) := by
  rw [X_pow_eq_monomial, mem_weighted_polynomial_subspace_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem weighted_subspace_mem_of_lt {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ θ : ℝ} {Q : Pol_101 K dep}
    (h : Q ∈ weighted_polynomial_subspace p dep K ω γ) (ht : θ < γ) : Q ∈ weighted_polynomial_space p dep K ω θ :=
  mem_weight_submodule_iff.2 fun a ha => by rw [mem_weighted_polynomial_subspace_iff.1 h a ha]; exact ht

private theorem mem_weight_filtration_of_le {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ δ : ℝ} {Q : Pol_101 K dep}
    (h : Q ∈ weighted_polynomial_subspace p dep K ω γ) (hγ : γ ≤ δ) : Q ∈ weight_filtration_1 p dep K ω δ :=
  mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h a ha).le.trans hγ

private theorem aeval_of_weighted_degree_le {σ ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} (g : σ → Pol_101 K dep) (w : σ → ℝ)
    (hg : ∀ s, g s ∈ weight_filtration_1 p dep K ω (w s)) {P : MvPolynomial σ K} {γ : ℝ}
    (hP : ∀ a ∈ P.support, (a.sum fun s c => (c : ℝ) * w s) ≤ γ) : aeval g P ∈ weight_filtration_1 p dep K ω γ := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ (mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 ?_ b hb).trans (hP a ha))
  simp only [Finsupp.prod, Finsupp.sum]
  induction a.support using Finset.induction_on with
  | empty => simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0
  | insert s t hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hg s) _) ih

private theorem period_polynomial_mem_weighted_subspace (ω : Fin 7 → ℝ) {l : Fin 7} (hl : l ≠ 6) :
    (X (complex_period_components m l) ^ p ^ m : Pol_101 K (seven_component_weight (m + 1))) ∈ weighted_polynomial_subspace p _ K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := var_pow_mem_weight_filtration (p := p) (K := K) ω (complex_period_components m l) (p ^ m)
  have key : ((p ^ m : ℕ) : ℝ) * (ω (complex_period_components m l).1.1 * exists_monic_division_degree_bound p (complex_period_components m l)) = ω l := by
    simp only [complex_period_components, exists_monic_division_degree_bound, seven_component_weight, hl, ↓reduceIte, zero_add, Nat.cast_pow]
    field_simp
    ring
  rwa [key] at h

theorem frobenius_pow_mem_weighted_subspace {l : Fin 7} (hl : l ≠ 6) : (X (complex_period_components m l) ^ p ^ m : Pol_101 K (seven_component_weight (m + 1))) ∈ weighted_polynomial_subspace p _ K 1 1 :=
  period_polynomial_mem_weighted_subspace 1 hl

theorem adjoint_average_mem_weight_filtration {f : MvPolynomial (Fin 2) K} {δ : ℕ} (hf : f.IsHomogeneous δ) {ω : Fin 7 → ℝ} {τ : ℝ}
    (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) : exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K f) ∈ weight_filtration_1 p _ K ω (τ * δ) := by
  have e := congrArg (· f) (aeval_unique ((exists_map_of_aeval_eq_zero_iff p K m).comp (disjoint_average_norm_dist_bounds p (exponent_vector 2 (m + 1)) K)))
  simp only [AlgHom.comp_apply] at e
  rw [e]
  refine aeval_of_weighted_degree_le _ (fun _ => τ) (fun i => ?_) fun a ha => ?_
  · show exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K (X i)) ∈ _
    rw [initial_term_of_variable]
    have hl : i.castLE (by norm_num : 2 ≤ 7) ≠ 6 := by fin_cases i <;> decide
    refine mem_weight_filtration_of_le (period_polynomial_mem_weighted_subspace ω hl) ?_
    fin_cases i
    · exact h0
    · exact h1
  · have hd := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hd
    rw [← hd, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem initial_term_mem_weight_filtration_1 {γ : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))} (h : P ∈ weight_filtration_1 p _ K 1 γ) : exists_map_of_aeval_eq_zero_iff p K m P ∈ weight_filtration_1 p _ K 1 γ := by
  rw [exists_map_of_aeval_eq_zero_iff, ev]
  refine aeval_of_weighted_degree_le _ (fun v => exists_monic_division_degree_bound p v) (fun v => ?_) fun a ha => ?_
  · obtain ⟨⟨i, j⟩, hj⟩ := v
    have hd : seven_component_weight (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) = m + 1 := by fin_cases i <;> rfl
    have hj' : j < seven_component_weight (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) := by rw [hd]; exact hj
    have hu : ![exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 0, exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 1] i =
        exists_universal_support_polynomial p (seven_component_weight (m + 1)) K (i.castLE (by norm_num)) := by fin_cases i <;> rfl
    have h := var_pow_mem_weight_filtration (p := p) (K := K) (1 : Fin 7 → ℝ) ⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ 1
    rw [pow_one, Nat.cast_one, Pi.one_apply, one_mul, one_mul] at h
    refine mem_weight_filtration_of_le (γ := exists_monic_division_degree_bound p (⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ : RelationTerm (seven_component_weight (m + 1)))) ?_ (le_of_eq ?_)
    · show (![exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 0, exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 1] i).coeff j ∈ _
      rw [hu]
      simpa only [exists_universal_support_polynomial, WittVector.coeff_mk, hj', ↓reduceDIte] using h
    · simp only [exists_monic_division_degree_bound, hd, exponent_vector]
  · simpa [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply] using mem_iff_support_weight_le.1 h a ha

theorem successor_weight_mem_polynomial_subspace {ω : Fin 7 → ℝ} (h : ω 6 = 1) : (X (complex_period_components m 6) : Pol_101 K (seven_component_weight (m + 1))) ∈ weighted_polynomial_subspace p _ K ω 1 := by
  have hx := var_pow_mem_weight_filtration (p := p) (K := K) ω (complex_period_components m 6) 1
  have key : ((1 : ℕ) : ℝ) * (ω (complex_period_components m 6).1.1 * exists_monic_division_degree_bound p (complex_period_components m 6)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp only [complex_period_components, exists_monic_division_degree_bound, seven_component_weight, ↓reduceIte, h, zero_add, pow_one, Nat.cast_one, one_mul]
    exact div_self hp
  rwa [key, pow_one] at hx

variable (p K m) in
def lie_representation_of_adjoint_generation (v : Fin 3) : Pol_101 K (seven_component_weight (m + 1)) := exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K (![X 0, X 1, X 0 + X 1] v)) - X (complex_period_components m 6)

theorem rho_mem_of_compatible_derivations (v : Fin 3) : lie_representation_of_adjoint_generation p K m v ∈ weighted_polynomial_subspace p _ K 1 1 := by
  have abv_100 : (X (complex_period_components m 6) : Pol_101 K (seven_component_weight (m + 1))) ∈ weighted_polynomial_subspace p _ K 1 1 := successor_weight_mem_polynomial_subspace rfl
  have hx : ∀ i : Fin 2, exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K (X i)) ∈ weighted_polynomial_subspace p _ K 1 1 := fun i => by
    rw [initial_term_of_variable]
    exact frobenius_pow_mem_weighted_subspace (by fin_cases i <;> decide)
  fin_cases v
  · exact Submodule.sub_mem _ (hx 0) abv_100
  · exact Submodule.sub_mem _ (hx 1) abv_100
  · refine Submodule.sub_mem _ ?_ abv_100
    show exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K (X 0 + X 1)) ∈ _
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx 0) (hx 1)

theorem witt_lift_action [CharP K p] (v : Fin 3) (z : Fin 2 → ℤ) :
    trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (pair_coordinate_lift v z)) (lie_representation_of_adjoint_generation p K m v) = lie_representation_of_adjoint_generation p K m v := by
  have hx : ∀ i : Fin 2, trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (pair_coordinate_lift v z)) (exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K (X i))) =
      ((z i : ℤ) : Pol_101 K (seven_component_weight (m + 1))) + exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K (X i)) := fun i => by
    rw [initial_term_of_variable, weight_polynomial_succ]
    congr 2
    fin_cases i <;> fin_cases v <;> rfl
  have abv_100 : trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (pair_coordinate_lift v z)) (X (complex_period_components m 6)) =
      ((![z 0, z 1, z 0 + z 1] v : ℤ) : Pol_101 K (seven_component_weight (m + 1))) + X (complex_period_components m 6) := period_polynomial_recursion _ 6
  unfold lie_representation_of_adjoint_generation
  rw [map_sub, abv_100]
  fin_cases v <;> simp at hx ⊢
  all_goals simp [hx]
  all_goals ring

theorem pow_mem_submodule_of_lt [CharP K p] (v : Fin 3) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    lie_representation_of_adjoint_generation p K m v ^ i ∈ weighted_component_submodule p K m v θ := by
  have h1 : (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (Fin 7)) : Fin 7 → ℝ) = 1 := funext fun l => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
  rw [weighted_component_submodule]
  refine (Submodule.mem_iInf _).2 fun z => ?_
  show trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (pair_coordinate_lift v z)) (lie_representation_of_adjoint_generation p K m v ^ i) ∈ weighted_polynomial_space p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) θ
  rw [map_pow, witt_lift_action, h1]
  exact weighted_subspace_mem_of_lt (by simpa using pow_mem_weighted_polynomial_subspace (rho_mem_of_compatible_derivations (p := p) (K := K) (m := m) v) i) hi

theorem mul_mem_weighted_piece {v : Fin 3} {θ : ℝ} {Q : Pol_101 K (seven_component_weight (m + 1))} (h : Q ∈ weighted_component_submodule p K m v θ)
    (R : Pol_101 K (seven_component_weight (m + 1))) : Q * R ∈ weighted_component_submodule p K m v θ := by
  rw [weighted_component_submodule] at h ⊢
  exact (Submodule.mem_iInf _).2 fun z =>
    mul_mem_weight_filtration_of_left_mem (coefficient_bound_nonneg _) ((Submodule.mem_iInf _).1 h z) R

theorem weighted_power_mul_mem [CharP K p] (v : Fin 3) {G : ℕ} {θ g σ N : ℝ} (hg : g + θ < G) (hN : G + σ ≤ N)
    {W : Pol_101 K (seven_component_weight (m + 1))} (hW : W ∈ weight_filtration p _ K 1 σ) :
    exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K (![X 0, X 1, X 0 + X 1] v)) ^ G * W ∈
      (weighted_component_submodule p K m v θ ⊓ uniform_projective_property p _ K N) ⊔ (weighted_polynomial_space p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {6}) g ⊓ uniform_projective_property p _ K N) := by
  have hL : exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K (![X 0, X 1, X 0 + X 1] v)) = lie_representation_of_adjoint_generation p K m v + X (complex_period_components m 6) := by
    rw [lie_representation_of_adjoint_generation, sub_add_cancel]
  have abv_100 : (X (complex_period_components m 6) : Pol_101 K (seven_component_weight (m + 1))) ∈ weighted_polynomial_subspace p _ K 1 1 := successor_weight_mem_polynomial_subspace rfl
  have h_ne_zero_575 : (X (complex_period_components m 6) : Pol_101 K (seven_component_weight (m + 1))) ∈ weighted_polynomial_subspace p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {6}) 1 := successor_weight_mem_polynomial_subspace (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero])
  rw [hL, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have h_le_2694 : i ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show lie_representation_of_adjoint_generation p K m v ^ i * X (complex_period_components m 6) ^ (G - i) * (G.choose i : Pol_101 K (seven_component_weight (m + 1))) * W =
    G.choose i • (lie_representation_of_adjoint_generation p K m v ^ i * (X (complex_period_components m 6) ^ (G - i) * W)) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : lie_representation_of_adjoint_generation p K m v ^ i * (X (complex_period_components m 6) ^ (G - i) * W) ∈ uniform_projective_property p _ K N := by
    have h1 := mul_mem_weight_filtration_of_mixed_mem (mem_weight_filtration_of_le (pow_mem_weighted_polynomial_subspace (rho_mem_of_compatible_derivations (p := p) (K := K) (m := m) v) i) le_rfl)
      (mul_mem_weight_filtration_of_mixed_mem (mem_weight_filtration_of_le (pow_mem_weighted_polynomial_subspace abv_100 (G - i)) le_rfl) hW)
    refine mem_weighted_submodule_iff_support.2 fun a ha => (mem_weighted_submodule_iff_support.1 h1 a ha).trans_le ?_
    rw [Nat.cast_sub h_le_2694]
    linarith
  by_cases hθ : θ < i
  · exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨mul_mem_weighted_piece (pow_mem_submodule_of_lt v hθ) _, hT⟩)
  ·
    replace hθ := not_lt.1 hθ
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨?_, hT⟩)
    rw [mul_left_comm]
    have hg' : g < ((G - i : ℕ) : ℝ) * 1 := by
      rw [Nat.cast_sub h_le_2694]
      linarith
    have hR : lie_representation_of_adjoint_generation p K m v ^ i * W ∈ weighted_polynomial_submodule_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {6}) 0 :=
      mem_filtration_iff_support.2 fun a _ => degree_nonneg_of_effective (coefficient_bound_nonneg _) a
    have h := mul_mem_weighted_polynomial_space (weighted_subspace_mem_of_lt (pow_mem_weighted_polynomial_subspace h_ne_zero_575 (G - i)) hg') hR
    rwa [add_zero] at h

end Ari_102.Pri_101.PolynomialElimination_2.Alg_101
