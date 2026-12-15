import P.PolynomialExpressionBoundMapOfMonomial_M31974
import P.TotalDegreePderivLeOfLeSucc_M28462
import P.ExistsBoundedCounterexampleCondition_M97001
import P.TruncateKerAntitone_M05823

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints.MultivariatePolynomials

open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 NumberFieldPolynomials_7.number_field_absolute_bound
  NumberFieldPolynomials_7.number_field_absolute_bound.polynomial_degree_condition_3

section NormalizedMomentBounds

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

def valuation_reduction_of_ideal_tuple (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]

def integral_coordinate_polynomial (m k : ℕ) (l : Fin s) : IntegralPolynomialModel.polynomial_coordinate_ring F s m := if h : k < m then X (l, ⟨k, h⟩)
    else 0

def witt_vector_of_coordinate_family (m : ℕ) (e : ℕ → Fin s → IntegralPolynomialModel.polynomial_coordinate_ring F s m) (l : Fin s) : WittVector p
    (IntegralPolynomialModel.polynomial_coordinate_ring F s m) :=
  IntegralPolynomialModel.witt_of_head_tail p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K)))
      fun k : Fin m => e k l

def witt_jacobian_entry (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (valuation_reduction_of_ideal_tuple p f).det)⁻¹ * algebraMap _ F ((valuation_reduction_of_ideal_tuple p f).adjugate i l)) ^ p ^ (k + 1)

def coordinate_ring_component (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → IntegralPolynomialModel.polynomial_coordinate_ring F s m) (k : ℕ) (i : Fin s) : IntegralPolynomialModel.polynomial_coordinate_ring F
        s m :=
  ∑ l, C (witt_jacobian_entry p f k i l) * (integral_coordinate_polynomial m k l -
    (eval₂ (algebraic_relation_of_cofinite_specializations p K (IntegralPolynomialModel.polynomial_coordinate_ring F s m))
        (fun l' => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (witt_vector_of_coordinate_family (K := K) p m e l')) (f l)).coeff (k + 1))

def witt_polynomial_approximants (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s →
    IntegralPolynomialModel.polynomial_coordinate_ring F s m :=
  number_field_absolute_bound.polynomial_degree_condition_3.recursive_sequence (coordinate_ring_component p f m)

omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem witt_family_truncation (m : ℕ) {e e' : ℕ → Fin s → IntegralPolynomialModel.polynomial_coordinate_ring F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (witt_vector_of_coordinate_family (K := K) p m e l) = OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (witt_vector_of_coordinate_family (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [number_field_absolute_bound.polynomial_degree_condition_3.truncated_witt_coeff, number_field_absolute_bound.polynomial_degree_condition_3.truncated_witt_coeff]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem witt_polynomial_approximation (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    witt_polynomial_approximants (F := F) p f m k = coordinate_ring_component p f m (witt_polynomial_approximants p f m) k := by
  unfold witt_polynomial_approximants
  refine number_field_absolute_bound.polynomial_degree_condition_3.recursive_sequence_eq_step _ (fun e e' k h => ?_) k
  unfold coordinate_ring_component
  have ht : (fun l' => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (witt_vector_of_coordinate_family (K := K) p m e l')) =
      fun l' => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (witt_vector_of_coordinate_family (K := K) p m e' l') :=
    funext (witt_family_truncation p m h)
  rw [ht]

omit [CharP K p] in
theorem filtration_from_generators {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : Mri_100 S)
    (h_mono_7 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (analytic_polynomial_condition_of_special_linear : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (algebraic_relation_of_cofinite_specializations p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  have ball : ∀ a : ℕ, ∃ Φ : Mri_100 (WittVector p S), Monotone Φ.F ∧
      ∀ γ w, w ∈ Φ.F γ ↔ filtered_witt_bound p Ψ a γ (j + 1) w := fun a =>
    ⟨scaled_witt_filtration p h_mono_7 a (j + 1), witt_filtration_monotone_1 h_mono_7, fun _ _ => mem_witt_filtration_iff h_mono_7⟩
  obtain ⟨Ψ₁, h_arg_9162, h_loc_21656⟩ := ball α
  obtain ⟨h_loc_7115, h_monic_41, h_arg_5062⟩ := ball 0
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have h_loc_21811 : ∀ (γ : ℤ) w, witt_coefficient_condition Ψ γ (j + 1) w → w ∈ Ψ₁.F γ :=
    fun γ w h => (h_loc_21656 γ w).2 (filtered_witt_bound.filtered_witt_bound_of_monotone h_mono_7 h)
  have h_loc_18150 : ∀ (γ : ℤ) w, witt_coefficient_condition Ψ γ (j + 1) w → w ∈ h_loc_7115.F γ :=
    fun γ w h => (h_arg_5062 γ w).2 (filtered_witt_bound.filtered_witt_bound_of_monotone h_mono_7 h)
  have shift : ∀ (γ : ℤ) w, witt_coefficient_condition Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (h_loc_21656 _ w).2 (filtered_witt_bound.filtered_witt_bound_of_constant_zero h_mono_7 h h0)
  have h_loc_1561 : ∀ (γ : ℤ) w, w ∈ h_loc_7115.F γ → witt_coefficient_condition Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (h_arg_5062 γ w).1 h k hk
  have h_loc_19259 : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → witt_coefficient_condition Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, witt_coefficient_condition Ψ 0 (j + 1) (algebraic_relation_of_cofinite_specializations p K S r) := by
    intro r k _
    rw [zero_mul, algebraic_relation_of_cofinite_specializations, WittVector.map_coeff]
    exact hc _
  set c := algebraic_relation_of_cofinite_specializations p K S with h_arg_3144
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => h_loc_21811 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ h_loc_7115.F 0 := fun r => h_loc_18150 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have h_loc_13200 : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_loc_21811 _ _ (h_loc_19259 _ _ (analytic_polynomial_condition_of_special_linear o))
  have ha₀ : ∀ o, a o ∈ h_loc_7115.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_loc_18150 _ _ (h_loc_19259 _ _ (analytic_polynomial_condition_of_special_linear o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (h_loc_21656 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with matrix_comparison_of_local_data
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, h_loc_874⟩ := filtered_polynomial_evaluation_bound c Ψ₁ κ β g a h P h_arg_9162 hc₁
    (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have h_loc_23568 : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ h_loc_7115.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (filtered_polynomial_evaluation_bound c h_loc_7115 κ 0 g a 0 Q
      h_monic_41 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, h_loc_16547⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have h_loc_10913 : ∀ o, (pderiv o P).totalDegree ≤ g :=
      fun o => (number_field_absolute_bound.polynomial_degree_condition_3.total_degree_pderiv_le_of_le_succ o P).trans hP
  have h_loc_8756 : ∀ o, witt_coefficient_condition Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [h_loc_16547]; exact h_loc_19259 _ _ (by simpa using h_loc_1561 _ _ (h_loc_23568 _ (h_loc_10913 o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (h_loc_1561 _ _ (sub_mem (h_loc_23568 _ (h_loc_10913 o)) (h_loc_18150 _ _ (h_loc_8756 o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, h_loc_16547]
    exact sub_eq_zero.2 rfl
  obtain ⟨local_sq_error_cutoff_estimate, hp1, hp2, hp3, h_le_3848⟩ : ∃ local_sq_error_cutoff_estimate : Bool × Option (Fin s) → WittVector p S,
      local_sq_error_cutoff_estimate (false, none) = eval₂ c a P ∧
      local_sq_error_cutoff_estimate (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, local_sq_error_cutoff_estimate (false, some o) = tt o * h o) ∧
      (∀ o, local_sq_error_cutoff_estimate (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, local_sq_error_cutoff_estimate x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun mul_vec_mem_valuation_ring => local_sq_error_cutoff_estimate (true, mul_vec_mem_valuation_ring)),
      Fintype.sum_option (fun mul_vec_mem_valuation_ring => local_sq_error_cutoff_estimate (false, mul_vec_mem_valuation_ring)), hp1, hp2]
    simp only [hp3, h_le_3848]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have h_loc_9537 : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have h_ne_zero_1056 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      ExplicitBounds_1.filtered_witt_bound p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (local_sq_error_cutoff_estimate x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (h_loc_21656 _ _).1 hPa
    · rw [hp3]
      exact (h_loc_21656 _ _).1 (h_arg_9162 (by linarith) (Ψ₁.mul (h_loc_21811 _ _ (h_loc_8756 o)) (hh₁ o)))
    · rw [hp2]; exact (h_loc_21656 _ _).1 (h_arg_9162 (by linarith) h_loc_874)
    · rw [h_le_3848]; exact (h_loc_21656 _ _).1 (h_arg_9162 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have h_loc_3012 := filtered_witt_bound.coeff_sum_sub_sum_coeff_mem h_mono_7 Finset.univ local_sq_error_cutoff_estimate hball le_rfl
  have norm_kronecker_eq_mul : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact h_mono_7 (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((h_loc_21656 γ w).1 hw (j + 1) le_rfl)
  have h_loc_16179 : ∀ x, (local_sq_error_cutoff_estimate x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := h_loc_1561 _ _ (h_loc_23568 P hP) (j + 1) le_rfl
      exact h_mono_7 (mul_le_mul_of_nonneg_right (by rw [h_loc_9537]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, h_loc_16547, MultivariatePolynomial_2.teichmuller_mul_coeff_2, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact norm_kronecker_eq_mul _ _ h_loc_874 (by push_cast at h3 ⊢; linarith)
    · rw [h_le_3848]; exact norm_kronecker_eq_mul _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have h_le_6154 : (∑ x, local_sq_error_cutoff_estimate x).coeff (j + 1) - ∑ x, (local_sq_error_cutoff_estimate x).coeff (j + 1) +
      ∑ x, (local_sq_error_cutoff_estimate x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    add_mem (h_mono_7 hle h_loc_3012) (sum_mem fun x _ => h_loc_16179 x)
  rw [sub_add_cancel] at h_le_6154
  rw [show b = a + h from funext h_loc_13200, hsum]
  exact h_le_6154

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem witt_polynomial_degree_estimate_1 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (IntegralPolynomialModel.polynomial_coordinate_ring F s m) p] (Ψ : Mri_100
        (IntegralPolynomialModel.polynomial_coordinate_ring F s m))
    (h_mono_7 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (IntegralPolynomialModel.polynomial_coordinate_ring F s m) r ∈ Ψ.F 0) (κ α
        β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (witt_jacobian_entry p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → integral_coordinate_polynomial m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, witt_polynomial_approximants p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have h_loc_5970 : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have h_loc_1851 : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have matrix_comparison_of_local_data : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [witt_polynomial_approximation, coordinate_ring_component]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine filtration_from_generators p Ψ h_mono_7 hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [number_field_absolute_bound.polynomial_degree_condition_3.truncated_witt_coeff, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [number_field_absolute_bound.polynomial_degree_condition_3.truncated_witt_coeff, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h_lt_1122 : n' < m := by omega
    have e : (witt_vector_of_coordinate_family (K := K) p m (witt_polynomial_approximants (F := F) p f m) l').coeff (n' + 1) =
        witt_polynomial_approximants (F := F) p f m n' l' := by
      change (if h : n' < m then witt_polynomial_approximants p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [h_lt_1122, dite_true]
    rw [e]
    convert ih n' (by omega) h_lt_1122 l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [number_field_absolute_bound.polynomial_degree_condition_3.truncated_witt_coeff, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith

end NormalizedMomentBounds

section Universal

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

omit [CharP K p] in
theorem witt_eval_coeff_zero {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

omit [CharP K p] in
theorem map_witt_polynomial_eval_1 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x P) =
      IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]

theorem frobenius_matrix_inverse {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (h_loc_16765 : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, h_loc_16765, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]

theorem specialize_fraction_field (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (h_loc_16651 : F →+* L) (x : Fin s → WittVector p L)
    (h_loc_4991 : ∀ a : MvPolynomial (Fin s) K, h_loc_16651 (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (valuation_reduction_of_ideal_tuple p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ h_loc_16651
        (fun v : Fin s × Fin m => (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (f v.1)).coeff (v.2 + 1))
      (witt_polynomial_approximants (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : IntegralPolynomialModel.polynomial_coordinate_ring F s m →+* L := eval₂Hom h_loc_16651 y with hφ
  have h_loc_1601 : ∀ Q, eval₂ h_loc_16651 y Q = φ Q := fun Q => rfl
  have h_loc_18825 : ∀ r, φ (C r) = h_loc_16651 r := fun r => eval₂_C _ _ _
  have h_loc_6306 : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have h_loc_7227 : ∀ r : K, h_loc_16651 (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, h_loc_4991,
      MvPolynomial.algebraMap_eq, aeval_C]
  have is_unit_of_matrix_base_change : ∀ w : WittVector p K, WittVector.map φ (algebraic_relation_of_cofinite_specializations p K (IntegralPolynomialModel.polynomial_coordinate_ring F s m) w) =
      algebraic_relation_of_cofinite_specializations p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [algebraic_relation_of_cofinite_specializations, algebraic_relation_of_cofinite_specializations, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, h_loc_18825, h_loc_7227]
  set psi_cast_add : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with h_ne_zero_999
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [h_loc_1601]
  have h_loc_19329 : ∀ l', OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (x l') =
      WittVector.map φ (OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (witt_vector_of_coordinate_family (K := K) p m (witt_polynomial_approximants (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, number_field_absolute_bound.polynomial_degree_condition_3.truncated_witt_coeff, number_field_absolute_bound.polynomial_degree_condition_3.truncated_witt_coeff]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [h_loc_18825, h_loc_4991, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then witt_polynomial_approximants (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← h_loc_1601, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := eval_witt_coeff_succ p (algebraic_relation_of_cofinite_specializations p K L) x
  have h_mem_588 : ∀ l, φ ((eval₂ (algebraic_relation_of_cofinite_specializations p K (IntegralPolynomialModel.polynomial_coordinate_ring F s m))
      (fun l' => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (witt_vector_of_coordinate_family (K := K) p m (witt_polynomial_approximants (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (algebraic_relation_of_cofinite_specializations p K L) (fun l' => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext is_unit_of_matrix_base_change
    · funext l'
      exact (h_loc_19329 l').symm
  have blo_104 : ∀ l l', (eval₂ (algebraic_relation_of_cofinite_specializations p K L) x (pderiv l' (f l))).coeff 0 = psi_cast_add (valuation_reduction_of_ideal_tuple p f l l') :=
    fun l l' => witt_eval_coeff_zero p x _
  have uniform_points_of_field_descent : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (algebraic_relation_of_cofinite_specializations p K L) (fun l' => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (x l')) (f l)).coeff (k + 1) =
      ∑ l', psi_cast_add (valuation_reduction_of_ideal_tuple p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [blo_104] at h
    change (eval₂ (algebraic_relation_of_cofinite_specializations p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have h_loc_16765 : ((valuation_reduction_of_ideal_tuple p f).adjugate.map psi_cast_add) * ((valuation_reduction_of_ideal_tuple p f).map psi_cast_add) = psi_cast_add (valuation_reduction_of_ideal_tuple p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix psi_cast_add) (Matrix.adjugate_mul (valuation_reduction_of_ideal_tuple p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [witt_polynomial_approximation, coordinate_ring_component, map_sum]
  have h_loc_5629 : ∀ l, φ (C (witt_jacobian_entry p f k i l) * (integral_coordinate_polynomial m k l -
      (eval₂ (algebraic_relation_of_cofinite_specializations p K (IntegralPolynomialModel.polynomial_coordinate_ring F s m))
        (fun l' => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k (witt_vector_of_coordinate_family (K := K) p m (witt_polynomial_approximants (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((psi_cast_add (valuation_reduction_of_ideal_tuple p f).det)⁻¹ * ((valuation_reduction_of_ideal_tuple p f).adjugate.map psi_cast_add) i l) ^ p ^ (k + 1) *
        ∑ l', ((valuation_reduction_of_ideal_tuple p f).map psi_cast_add) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, h_mem_588, h_loc_18825, integral_coordinate_polynomial]
    simp only [hk, ↓reduceDIte]
    rw [h_loc_6306, uniform_points_of_field_descent, witt_jacobian_entry, map_pow, map_mul, map_inv₀, h_loc_4991, h_loc_4991]
    rfl
  simp only [h_loc_5629]
  exact frobenius_matrix_inverse p (k + 1) _ hΔ _ _ h_loc_16765 _ i

def universal_witt_vectors (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)

theorem jacobian_truncated_lift (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (valuation_reduction_of_ideal_tuple p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (universal_witt_vectors p s) (f v.1)).coeff (v.2 + 1)))
        (witt_polynomial_approximants (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have h_loc_25116 : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp h_loc_25116
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let shifted_weierstrass_value : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (universal_witt_vectors p s l)
  have hx0 : ∀ l, (shifted_weierstrass_value l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [shifted_weierstrass_value, universal_witt_vectors, WittVector.map_coeff]
  have exi_115 : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (shifted_weierstrass_value l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have h_loc_4991 : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (shifted_weierstrass_value l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, exi_115]
    rfl
  have h_loc_21985 : aeval (fun l => (shifted_weierstrass_value l).coeff 0) (valuation_reduction_of_ideal_tuple p f).det ≠ 0 := by
    rw [← h_loc_4991]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (universal_witt_vectors p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K shifted_weierstrass_value (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K
        (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (universal_witt_vectors p s l)) (f v.1)).coeff _
    rw [← map_witt_polynomial_eval_1, WittVector.map_coeff]
    rfl
  rw [hy, specialize_fraction_field p f _ shifted_weierstrass_value h_loc_4991 h_loc_21985 m k hk i]
  change (WittVector.map (algebraMap U L) (universal_witt_vectors p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl

end Universal

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints.MultivariatePolynomials
