import P.TotalDegreePderivLeOfLeSucc_M72315
import P.MemCoordinateFiberIff_M28350
import P.ExistsBoundedCounterexampleCondition_M97001
import P.ExistsBoundedLocalIdealExpansion_M08072

noncomputable section

namespace ExplicitBounds_1.multivariate_polynomial_hypothesis_3

open MvPolynomial MultivariatePolynomial_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

section Ball

variable {S : Type} [CommRing S] {Φ : Mri_100 S} {α m : ℕ}

private theorem teichmuller_add_tail (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + witt_vector_from_coordinates p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [constant_coeff_eq_initial_value]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos, coeff_succ_cons, zero_add]
  · rintro (_ | n)
    · exact Or.inr (constant_coeff_eq_initial_value _ _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos)

private theorem filtered_witt_sum_bound (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι)
    (c : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj : j ≤ m)
    (h : ∀ i ∈ t, filtered_witt_bound p Φ α γ m (c i)) (hc : ∀ i ∈ t, (c i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, c i).coeff j ∈ Φ.F τ := by
  simpa using add_mem (hΦ hτ (filtered_witt_bound.coeff_sum_sub_sum_coeff_mem hΦ t c h hj)) (sum_mem hc)

private theorem filtered_witt_polynomial_bound [CharP S p] (hΦ : Monotone Φ.F) {Λ σ : Type} [CommRing Λ]
    [Fintype σ] (c : Λ →+* WittVector p S) (hc : ∀ x, filtered_witt_bound p Φ α 0 m (c x)) {κ δ g : ℕ}
    {a h : σ → WittVector p S} (ha : ∀ i, filtered_witt_bound p Φ α κ m (a i))
    (hh : ∀ i, filtered_witt_bound p Φ α (-(δ : ℤ)) m (h i)) (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    filtered_witt_bound p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      filtered_witt_bound p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  simp only [← mem_witt_filtration_iff (p := p) hΦ] at *
  exact filtered_polynomial_evaluation_bound c _ κ δ g a h P (witt_filtration_monotone_1 hΦ) hc
    (fun i => ⟨ha i, hh i⟩) hP

end Ball

section linear_form_valuation_bound

variable {R : Type} [CommRing R] [Algebra K R] {s H m g : ℕ} {Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s
    H} {y : R}
  {ξ : Fin s → R}

private theorem witt_filtration_bound_of_monotone [CharP (IntegralPolynomialModel.polynomial_coordinate_ring R s m) p] (E :
    IntegralPolynomialModel.WittPolynomialWitness_1 p K Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : Mri_100 (IntegralPolynomialModel.polynomial_coordinate_ring R s m)} (hΨ : Monotone Ψ.F)
    (h_loc_20219 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (h_loc_14330 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - relative_degree_index g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, model_coefficient p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (IntegralPolynomialModel.eval_witt_polynomial_1 p K (witt_coordinate_family p m y ξ j (model_coefficient p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := witt_coordinate_family p m y ξ j (model_coefficient p m E)
  set a : Option (Fin s) → WittVector p (IntegralPolynomialModel.polynomial_coordinate_ring R s m) :=
    fun o => WittVector.teichmuller p ((z o).coeff 0) with h_arg_1638
  set h : Option (Fin s) → WittVector p (IntegralPolynomialModel.polynomial_coordinate_ring R s m) :=
    fun o => witt_vector_from_coordinates p 0 (fun k => (z o).coeff (k + 1)) with h_loc_9194
  have hz : z = a + h := funext fun o => (teichmuller_add_tail (z o)).symm
  have h_loc_8439 : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)
  have hle : ∀ x : ℤ, x ≤ α * (j + 1) - 5 * g → x * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun x hx => mul_le_mul_of_nonneg_right hx (by positivity)
  have hjm : j + 1 ≤ m := hj
  have hc : ∀ α' x, filtered_witt_bound p Ψ α' 0 m (algebraic_relation_of_cofinite_specializations p K (IntegralPolynomialModel.polynomial_coordinate_ring R s m) x) := by
    intro α' x k _
    rw [algebraic_relation_of_cofinite_specializations, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    exact hΨ (by positivity) (h_loc_20219 0 _ (scalar_mem_space_zero Φ _))
  have ha : ∀ α' o, filtered_witt_bound p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    rintro α' o (_ | k) _
    · simp only [h_arg_1638, WittVector.teichmuller_coeff_zero, h_loc_8439]
      have : o.elim y ξ ∈ Φ.space 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using h_loc_20219 1 _ this
    · rw [h_arg_1638, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hh : ∀ o, filtered_witt_bound p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    rintro o (_ | k) hk
    · exact zero_mem _
    rw [h_loc_9194, coeff_succ_cons]
    rcases o with _ | i
    · change truncate_sequence j (model_coefficient p m E) k ∈ _
      by_cases hkj : k < j
      · rw [truncate_sequence, ite_eq_left hkj]; exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · rw [truncate_sequence, ite_eq_right hkj]; exact zero_mem _
    · change truncate_sequence j (integral_coordinate_element m R i) k ∈ _
      by_cases hkj : k < j
      · rw [truncate_sequence, ite_eq_left hkj, integral_coordinate_element, dite_eq_left (by omega)]
        refine hΨ ?_ (h_loc_14330 (i, ⟨k, by omega⟩))
        have : (3 * g : ℤ) ≤ relative_degree_index g E.i₀ i := by
          unfold relative_degree_index; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [truncate_sequence, ite_eq_right hkj]; exact zero_mem _
  have h_loc_4860 : ∀ o, (h o).coeff (j + 1) = 0 := by
    rintro (_ | i) <;> simp [h_loc_9194, coeff_succ_cons, z, witt_coordinate_family, truncate_sequence]
  have h_le_6047 : E.P.totalDegree ≤ g := E.total_degree_lt.le
  have exists_weighted_homogeneous_monic_relation : ∀ o, (pderiv o E.P).totalDegree ≤ g :=
    fun o => (total_degree_pderiv_le_of_le_succ o E.P).trans h_le_6047
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      witt_coefficient_condition Ψ (g : ℤ) m (IntegralPolynomialModel.eval_witt_polynomial_1 p K a Q) := by
    intro Q hQ k hk
    have := (filtered_witt_polynomial_bound hΨ (α := 0) (algebraic_relation_of_cofinite_specializations p K (IntegralPolynomialModel.polynomial_coordinate_ring R s m)) (hc 0) (κ := 1)
        (δ := 0)
      (h := 0) (ha 0) (fun _ => filtered_witt_bound.exists_bounded_local_ideal_expansion) Q hQ).1 k hk
    simpa [IntegralPolynomialModel.eval_witt_polynomial_1] using this
  have h_loc_4697 : (IntegralPolynomialModel.eval_witt_polynomial_1 p K a E.P).coeff 0 = 0 := by
    rw [witt_eval_constant_coeff_1 (IsScalarTower.toAlgHom K R (IntegralPolynomialModel.polynomial_coordinate_ring R s m)) a
        (fun o => o.elim y ξ)
      (fun o => by simp [h_arg_1638, h_loc_8439, MvPolynomial.algebraMap_eq]) E.P, E.hom_103, map_zero]
  have hPa : filtered_witt_bound p Ψ α ((g : ℤ) - α) m (IntegralPolynomialModel.eval_witt_polynomial_1 p K a E.P) :=
    filtered_witt_bound.filtered_witt_bound_of_constant_zero hΨ (hI _ h_le_6047) h_loc_4697
  set b : Option (Fin s) → WittVector p (IntegralPolynomialModel.polynomial_coordinate_ring R s m) :=
      fun o => IntegralPolynomialModel.eval_witt_polynomial_1 p K a (pderiv o E.P)
  set tb : Option (Fin s) → WittVector p (IntegralPolynomialModel.polynomial_coordinate_ring R s m) :=
    fun o => WittVector.teichmuller p ((b o).coeff 0) with h_arg_12673
  set vb : Option (Fin s) → WittVector p (IntegralPolynomialModel.polynomial_coordinate_ring R s m) :=
    fun o => witt_vector_from_coordinates p 0 (fun k => (b o).coeff (k + 1)) with h_arg_9282
  have denominator_mul_height_le_prod : ∀ o, filtered_witt_bound p Ψ α (g : ℤ) m (tb o) := by
    refine fun o => filtered_witt_bound.filtered_witt_bound_of_monotone hΨ ?_
    rintro (_ | k) hk
    · simpa [h_arg_12673] using hI _ (exists_weighted_homogeneous_monic_relation o) 0 (Nat.zero_le _)
    · rw [h_arg_12673, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hvb : ∀ o, filtered_witt_bound p Ψ α ((g : ℤ) - α) m (vb o) := by
    refine fun o => filtered_witt_bound.filtered_witt_bound_of_constant_zero hΨ ?_ (constant_coeff_eq_initial_value _ _)
    rintro (_ | k) hk
    · rw [h_arg_9282, constant_coeff_eq_initial_value]; exact zero_mem _
    · rw [h_arg_9282, coeff_succ_cons]; exact hI _ (exists_weighted_homogeneous_monic_relation o) (k + 1) hk
  set rem := eval₂ (algebraic_relation_of_cofinite_specializations p K (IntegralPolynomialModel.polynomial_coordinate_ring R s m)) (a + h) E.P - eval₂ (algebraic_relation_of_cofinite_specializations p K
      (IntegralPolynomialModel.polynomial_coordinate_ring R s m)) a E.P -
    ∑ o, eval₂ (algebraic_relation_of_cofinite_specializations p K (IntegralPolynomialModel.polynomial_coordinate_ring R s m)) a (pderiv o E.P) * h o
  have hR : filtered_witt_bound p Ψ α ((1 * g : ℕ) - 2 * ((3 * g : ℕ) : ℤ)) m rem :=
    (filtered_witt_polynomial_bound hΨ (algebraic_relation_of_cofinite_specializations p K (IntegralPolynomialModel.polynomial_coordinate_ring R s m)) (hc α) (ha α) hh E.P h_le_6047).2
  have hsplit : IntegralPolynomialModel.eval_witt_polynomial_1 p K z E.P = IntegralPolynomialModel.eval_witt_polynomial_1 p K a E.P + ∑ o, tb o * h o + ∑ o,
      vb o * h o + rem := by
    have e : ∀ o, eval₂ (algebraic_relation_of_cofinite_specializations p K (IntegralPolynomialModel.polynomial_coordinate_ring R s m)) a (pderiv o E.P) * h o = tb o * h
        o + vb o * h o :=
      fun o => by rw [← add_mul]; exact congrArg (· * h o) (teichmuller_add_tail (b o)).symm
    simp only [rem, e, Finset.sum_add_distrib, hz, IntegralPolynomialModel.eval_witt_polynomial_1]
    abel
  have h2 : filtered_witt_bound p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    filtered_witt_bound.pol_100 hΨ fun o _ => (denominator_mul_height_le_prod o).mul hΨ (hh o)
  have h3 : filtered_witt_bound p Ψ α ((g : ℤ) - α + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    filtered_witt_bound.pol_100 hΨ fun o _ => (hvb o).mul hΨ (hh o)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine filtered_witt_sum_bound hΨ _ _ hjm (fun o _ => (denominator_mul_height_le_prod o).mul hΨ (hh o)) (fun o _ => ?_)
      (hle _ (by push_cast; linarith))
    rw [h_arg_12673, teichmuller_mul_coeff_2, h_loc_4860, mul_zero]; exact zero_mem _
  have curve_point_vanishing_of_fiber_hypotheses : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (h3 (j + 1) hjm)
  rw [hsplit]
  have := filtered_witt_sum_bound hΨ (Finset.univ : Finset (Fin 4))
    ![IntegralPolynomialModel.eval_witt_polynomial_1 p K a E.P, ∑ o, tb o * h o, ∑ o, vb o * h o, rem] (γ := (g : ℤ)) hjm
    (by
      intro i _
      fin_cases i
      · exact hPa.mono hΨ (by linarith)
      · exact h2.mono hΨ (by push_cast; linarith)
      · exact h3.mono hΨ (by push_cast; linarith)
      · exact hR.mono hΨ (by push_cast; linarith))
    (by
      intro i _
      fin_cases i
      · exact hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
      · exact c2
      · exact curve_point_vanishing_of_fiber_hypotheses
      · exact hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm))
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

private theorem graded_witt_evaluation_bound [CharP (IntegralPolynomialModel.polynomial_coordinate_ring R s m) p] (E : IntegralPolynomialModel.WittPolynomialWitness_1 p K
    Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : Mri_100 (IntegralPolynomialModel.polynomial_coordinate_ring R s m)} (hΨ : Monotone Ψ.F)
    (h_loc_20219 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (h_loc_14330 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - relative_degree_index g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.witt_witness_value_1 ^ p ^ (j + 1)) * model_coefficient p m E j ∈
        Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      model_coefficient p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := witt_filtration_bound_of_monotone E hα hΨ h_loc_20219 h_loc_14330 hj fun k hk => (IH k hk (by omega)).2
  have exists_bounded_automorphy_factor_1 : ∀ o, eval_polynomial_at_coordinate p E o ∈ Φ.space (g - 1) := fun o =>
    Φ.mono (by have := total_degree_pderiv_le_of_le_succ o E.P; have := E.total_degree_lt; omega)
      (polynomial_eval_mem_degree_space Φ p (by rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]) _)
  have hw : -E.u' ∈ Φ.space 1 := neg_mem E.mem.2.2.2
  have h_loc_8730 : E.witt_witness_value_1 * E.u = -E.u' := by
    have := E.mul_eval_pderiv_eq_one
    simp only [IntegralPolynomialModel.WittPolynomialWitness_1.witt_witness_value_1]
    linear_combination (-E.u') * this
  set q := p ^ (j + 1) with h_arg_8980
  set S := ∑ i, C (eval_polynomial_at_coordinate p E (some i) ^ q) * integral_coordinate_element m R i j
  set T := (IntegralPolynomialModel.eval_witt_polynomial_1 p K (witt_coordinate_family p m y ξ j (model_coefficient p m E)) E.P).coeff (j + 1)
  have key : C (E.witt_witness_value_1 ^ q) * model_coefficient p m E j = -(C ((-E.u') ^ q) * S + C ((-E.u') ^
      q) * T) := by
    rw [model_coefficient_recursion, coordinate_ring_transform, ← h_loc_8730, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow, integral_coordinate_element, dite_eq_left hj]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * eval_polynomial_at_coordinate p E (some E.i₀) = -1 := by
        have := E.mul_eval_pderiv_eq_one_1; simp only [eval_polynomial_at_coordinate]; linear_combination -this
      rw [h1]
      refine hΨ (le_of_eq ?_) (Ψ.mul (h_loc_20219 _ _ (pow_mem_growth_filtration Φ (neg_mem Φ.one_mem) q)) (h_loc_14330 _))
      simp [relative_degree_index]
    · have hC := h_loc_20219 _ _ (pow_mem_growth_filtration Φ
        (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul_mem hw (exists_bounded_automorphy_factor_1 (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC (h_loc_14330 _))
      simp only [relative_degree_index, ite_eq_right hi, h_arg_8980]; push_cast; ring
  have h_loc_23 : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    refine hΨ ?_ (Ψ.mul (h_loc_20219 _ _ (pow_mem_growth_filtration Φ hw q)) hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    rw [h_arg_8980]; push_cast; nlinarith
  have h1 : C (E.witt_witness_value_1 ^ q) * model_coefficient p m E j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [key]; exact neg_mem (add_mem hS h_loc_23)
  refine ⟨h1, ?_⟩
  have e : model_coefficient p m E j = C (E.witt_witness_value ^ q) * (C (E.witt_witness_value_1 ^ q) * model_coefficient p
      m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, witt_witness_mul_inverse, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (h_loc_20219 _ _ (pow_mem_growth_filtration Φ (witness_mem_filtration E hg) q)) h1)
  rw [h_arg_8980]; push_cast; ring

end linear_form_valuation_bound

theorem exists_coordinate_ring_approximation {s g H m : ℕ} {R : Type} [CommRing R] [Algebra K R] {Φ :
    IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H}
    {y : R} {ξ : Fin s → R} (E : IntegralPolynomialModel.WittPolynomialWitness_1 p K Φ g y ξ) (hg : 0 < g) :
    ∃ η : Fin m → IntegralPolynomialModel.polynomial_coordinate_ring R s m,
      (∀ α ≥ 8 * g, ∀ j : Fin m, filtered_coordinate_coefficients p K Φ g α E.i₀
        ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
        (C (E.witt_witness_value_1 ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
        (x : Fin s → WittVector p A), Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
        (∀ j ≤ m, (IntegralPolynomialModel.eval_witt_polynomial_1 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
        ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
          eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j) := by
  refine ⟨fun j => model_coefficient p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    witt_witness_of_initial_coefficients E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  rw [← mem_coordinate_fiber_iff]
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (IntegralPolynomialModel.polynomial_coordinate_ring R s m) :=
      ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (C _ * _) 0]
    exact zero_mem _
  have : CharP (IntegralPolynomialModel.polynomial_coordinate_ring R s m) p := charP_of_injective_algebraMap' K p
  exact (graded_witt_evaluation_bound E hα (relative_degree_filtration_monotone Φ m g α E.i₀) (coordinate_mem_filtration Φ m g α E.i₀)
    (relative_generator_mem_filtration Φ m g α E.i₀) hg j j.isLt).1

end ExplicitBounds_1.multivariate_polynomial_hypothesis_3
