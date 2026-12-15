import P.NumberFieldCoordinateConditions_M85346

noncomputable section

namespace w_arith.BaseValGeom

open Classical w_arith.PolyValuations Polynomial IntermediateField Module

namespace padic_log_estimate

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]

structure ApproximateDerivation (K : Type) [NormedField K] [Algebra K F] (w : Valuation F Γ) (π : Γ) (e : F → F) :
    Prop where
  add : ∀ g h, w (e (g + h) - e g - e h) ≤ π * max (w g) (w h)
  mul : ∀ g h, w (e (g * h) - g * e h - h * e g) ≤ π * (w g * w h)
  algebraic_relation_of_cofinite_specializations : ∀ t : K, e (algebraMap K F t) = 0

variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem ApproximateDerivation.exists_bounded_local_ideal_expansion (h : ApproximateDerivation K w π e) : e 0 = 0 := by
  have h0 := h.add 0 0
  rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
    mul_zero] at h0
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

theorem ApproximateDerivation.pol_100 (h : ApproximateDerivation K w π e) {ι : Type} (s : Finset ι) (f : ι → F) (r : Γ)
    (h1 : ∀ i ∈ s, w (f i) ≤ r) (h2 : ∀ i ∈ s, w (e (f i)) ≤ π * r) :
    w (e (∑ i ∈ s, f i)) ≤ π * r := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.exists_bounded_local_ideal_expansion, Valuation.map_zero]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : w (∑ i ∈ s, f i) ≤ r :=
      w.map_sum_le (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have e1 := h.add (f a) (∑ i ∈ s, f i)
    have local_valuation_transfer_of_variable_family : e (f a + ∑ i ∈ s, f i) = (e (f a + ∑ i ∈ s, f i) - e (f a) - e (∑ i ∈ s, f i))
        + e (f a) + e (∑ i ∈ s, f i) := by ring
    rw [local_valuation_transfer_of_variable_family]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) (h2 a (Finset.mem_insert_self a s)))
      (ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h2 i (Finset.mem_insert_of_mem hi)))
    exact mul_le_mul_right (max_le (h1 a (Finset.mem_insert_self a s)) hs) π

theorem ApproximateDerivation.pow (h : ApproximateDerivation K w π e) {z : F} (hz : w z ≤ 1) (h_lt_176 : e z = 0) (n : ℕ) :
    w (e (z ^ n)) ≤ π := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap K F), h.algebraic_relation_of_cofinite_specializations, Valuation.map_zero]; exact zero_le
  | succ n ih =>
    have e1 := h.mul (z ^ n) z
    rw [h_lt_176, mul_zero, sub_zero] at e1
    have local_valuation_transfer_of_variable_family : e (z ^ (n + 1)) = (e (z ^ n * z) - z * e (z ^ n)) + z * e (z ^ n) := by
      rw [pow_succ]; ring
    rw [local_valuation_transfer_of_variable_family]
    refine w.map_add_le (e1.trans ?_) ?_
    · calc π * (w (z ^ n) * w z) ≤ π * 1 :=
            mul_le_mul_right (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz n) hz) π
        _ = π := mul_one π
    · rw [map_mul]
      calc w z * w (e (z ^ n)) ≤ 1 * π := mul_le_mul' hz ih
        _ = π := one_mul π

theorem ApproximateDerivation.map_pow_and_aeval_of_map_mul_right (h : ApproximateDerivation K w π e) {z : F} (hz : w z ≤ 1) (h_lt_176 : e z = 0) (P : K[X]) :
    w (e (aeval z P)) ≤ π * P.support.sup fun n => w (algebraMap K F (P.coeff n)) := by
  set r := P.support.sup fun n => w (algebraMap K F (P.coeff n)) with hr
  have hle : ∀ i ∈ P.support, w (algebraMap K F (P.coeff i)) ≤ r := fun i hi =>
    Finset.le_sup (f := fun n => w (algebraMap K F (P.coeff n))) hi
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  refine h.pol_100 _ _ r (fun i hi => ?_) (fun i hi => ?_)
  · rw [map_mul, map_pow]
    calc w (algebraMap K F (P.coeff i)) * w z ^ i ≤ r * 1 :=
          mul_le_mul' (hle i hi) (pow_le_one' hz i)
      _ = r := mul_one r
  · have e1 := h.mul (algebraMap K F (P.coeff i)) (z ^ i)
    rw [h.algebraic_relation_of_cofinite_specializations, mul_zero, sub_zero] at e1
    have local_valuation_transfer_of_variable_family : e (algebraMap K F (P.coeff i) * z ^ i) =
        (e (algebraMap K F (P.coeff i) * z ^ i) - algebraMap K F (P.coeff i) * e (z ^ i)) +
          algebraMap K F (P.coeff i) * e (z ^ i) := by ring
    rw [local_valuation_transfer_of_variable_family]
    refine w.map_add_le (e1.trans ?_) ?_
    · refine mul_le_mul_right ?_ π
      calc w (algebraMap K F (P.coeff i)) * w (z ^ i) ≤ r * 1 :=
            mul_le_mul' (hle i hi) (by rw [map_pow]; exact pow_le_one' hz i)
        _ = r := mul_one r
    · rw [map_mul, mul_comm]
      exact mul_le_mul' (h.pow hz h_lt_176 i) (hle i hi)

theorem ApproximateDerivation.hol_100 (h : ApproximateDerivation K w π e) {g k : F} (hk : k ≠ 0) (hg : w (e g) ≤ π * w g)
    (hk' : w (e k) ≤ π * w k) : w (e (g / k)) ≤ π * w (g / k) := by
  have hgq : g = k * (g / k) := (mul_div_cancel₀ g hk).symm
  have e1 := h.mul k (g / k)
  rw [← hgq] at e1
  have hwk : w k ≠ 0 := (Valuation.ne_zero_iff w).2 hk
  have key : w (k * e (g / k)) ≤ w k * (π * w (g / k)) := by
    have local_valuation_transfer_of_variable_family : k * e (g / k) = e g - g / k * e k - (e g - k * e (g / k) - g / k * e k) := by ring
    rw [local_valuation_transfer_of_variable_family]
    refine w.map_sub_le (w.map_sub_le ?_ ?_) ?_
    · calc w (e g) ≤ π * w g := hg
        _ = w k * (π * w (g / k)) := by rw [hgq, map_mul, mul_left_comm, ← hgq]
    · rw [map_mul]
      calc w (g / k) * w (e k) ≤ w (g / k) * (π * w k) := mul_le_mul_right hk' _
        _ = w k * (π * w (g / k)) := by ac_rfl
    · calc _ ≤ π * (w k * w (g / k)) := e1
        _ = w k * (π * w (g / k)) := mul_left_comm _ _ _
  rw [map_mul] at key
  calc w (e (g / k)) = (w k)⁻¹ * (w k * w (e (g / k))) := (inv_mul_cancel_left₀ hwk _).symm
    _ ≤ (w k)⁻¹ * (w k * (π * w (g / k))) := mul_le_mul_right key _
    _ = π * w (g / k) := inv_mul_cancel_left₀ hwk _

end padic_log_estimate

namespace padic_log_estimate

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem ApproximateDerivation.value_direct_sum_ge_log_card (h : ApproximateDerivation K w π e) (x : Fin 3 → F)
    (hI : ∀ A : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) → w (MvPolynomial.aeval x A) ≤ 1)
    (hx : ∀ n, e (x n) = MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K)) * e (x 2))
    (hx1 : ∀ n, w (MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K))) ≤ 1)
    (hxw : ∀ n, w (x n) ≤ 1) (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (e (MvPolynomial.aeval x A) - MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2)) ≤ π ∧
      w (MvPolynomial.aeval x (MvPolynomial.pderiv 2 A)) ≤ 1 := by
  induction A using MvPolynomial.induction_on'' with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul, sub_zero, h.algebraic_relation_of_cofinite_specializations]
    exact ⟨zero_le, zero_le⟩
  | monomial_add a b f ha hb hf hm =>
    have period_pairing_add_left_1 : f.coeff a = 0 := by simpa using ha
    have h_finite_2 : ∀ m, ‖f.coeff m‖ ≤ 1 := by
      intro m
      by_cases parabolic_automorphism_of_scale : m = a
      · subst parabolic_automorphism_of_scale; simp [period_pairing_add_left_1]
      · have := hA m
        rwa [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_neg (Ne.symm parabolic_automorphism_of_scale),
          zero_add] at this
    have h_measurable_7 : ∀ m, ‖(MvPolynomial.monomial a b).coeff m‖ ≤ 1 := by
      intro m
      rw [MvPolynomial.coeff_monomial]
      split_ifs with parabolic_automorphism_of_scale
      · subst parabolic_automorphism_of_scale
        have := hA a
        rwa [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, period_pairing_add_left_1,
          add_zero] at this
      · simp
    obtain ⟨hm1, par_101⟩ := hm h_measurable_7
    obtain ⟨hf1, hf2⟩ := hf h_finite_2
    set M := MvPolynomial.aeval x (MvPolynomial.monomial a b)
    set f' := MvPolynomial.aeval x f
    set matrix_directional_derivative := MvPolynomial.aeval x (MvPolynomial.pderiv 2 (MvPolynomial.monomial a b))
    set transfer_definable_iff_from_distinguished_model := MvPolynomial.aeval x (MvPolynomial.pderiv 2 f)
    have hsum : MvPolynomial.aeval x (MvPolynomial.monomial a b + f) = M + f' := map_add _ _ _
    have h_loc_1273 : MvPolynomial.aeval x (MvPolynomial.pderiv 2 (MvPolynomial.monomial a b + f)) =
        matrix_directional_derivative + transfer_definable_iff_from_distinguished_model := by rw [map_add, map_add]
    rw [hsum, h_loc_1273]
    refine ⟨?_, w.map_add_le par_101 hf2⟩
    have e1 := h.add M f'
    have local_valuation_transfer_of_variable_family : e (M + f') - (matrix_directional_derivative + transfer_definable_iff_from_distinguished_model) * e (x 2) =
        (e (M + f') - e M - e f') + (e M - matrix_directional_derivative * e (x 2)) + (e f' - transfer_definable_iff_from_distinguished_model * e (x 2)) := by ring
    rw [local_valuation_transfer_of_variable_family]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) hm1) hf1
    calc π * max (w M) (w f') ≤ π * 1 := mul_le_mul_right (max_le (hI _ h_measurable_7) (hI _ h_finite_2)) π
      _ = π := mul_one π
  | mul_X q n hq =>
    have h_le_5948 : ∀ m, ‖q.coeff m‖ ≤ 1 := by
      intro m
      have := hA (m + Finsupp.single n 1)
      rwa [MvPolynomial.coeff_mul_X] at this
    obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := hq h_le_5948
    have hqw := hI q h_le_5948
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      MvPolynomial.aeval_X]
    set Q := MvPolynomial.aeval x q
    set theta_relation_value := MvPolynomial.aeval x (MvPolynomial.pderiv 2 q)
    set dX := MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) K))
    refine ⟨?_, w.map_add_le ?_ ?_⟩
    · have e1 := h.mul Q (x n)
      rw [hx n] at e1
      have local_valuation_transfer_of_variable_family : e (Q * x n) - (Q * dX + x n * theta_relation_value) * e (x 2) =
          (e (Q * x n) - Q * (dX * e (x 2)) - x n * e Q) + x n * (e Q - theta_relation_value * e (x 2)) := by ring
      rw [local_valuation_transfer_of_variable_family]
      refine w.map_add_le (e1.trans ?_) ?_
      · calc π * (w Q * w (x n)) ≤ π * 1 := mul_le_mul_right (mul_le_one' hqw (hxw n)) π
          _ = π := mul_one π
      · rw [map_mul]
        calc w (x n) * w (e Q - theta_relation_value * e (x 2)) ≤ 1 * π := mul_le_mul' (hxw n) tangent_size_one_of_height_axioms
          _ = π := one_mul π
    · rw [map_mul]; exact mul_le_one' hqw (hx1 n)
    · rw [map_mul]; exact mul_le_one' (hxw n) rat_norm_inv_two_le_one

theorem derivation_aeval_option {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a b : L)
    (A : MvPolynomial (Fin 3) R) :
    derivative (MvPolynomial.aeval ![C a, C b, (X : L[X])] A) =
      MvPolynomial.aeval ![C a, C b, (X : L[X])] (MvPolynomial.pderiv 2 A) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, map_add,
      derivative_mul, hA]
    fin_cases n <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem aeval_ternary_specialization {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [Algebra L F] [IsScalarTower K L F] (a b : L) (t : F) (A : MvPolynomial (Fin 3) K) :
    aeval t (MvPolynomial.aeval ![C a, C b, (X : L[X])] A) =
      MvPolynomial.aeval ![algebraMap L F a, algebraMap L F b, t] A := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, hA]
    fin_cases n <;> simp

theorem derivation_aeval_eq_sum {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [Algebra L F] [IsScalarTower K L F] (a b : L) (A : MvPolynomial (Fin 3) K) :
    (MvPolynomial.aeval ![C a, C b, (X : L[X])] A).map (algebraMap L F) =
      MvPolynomial.aeval ![C (algebraMap L F a), C (algebraMap L F b), (X : F[X])] A := by
  induction A using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  | add A B hA hB => simp [hA, hB]
  | mul_X A n hA =>
    simp only [map_mul, MvPolynomial.aeval_X, hA, Polynomial.map_mul]
    fin_cases n <;> simp

end padic_log_estimate

namespace padic_log_estimate

theorem gauss_valuation_aeval {K F : Type} [NormedField K] [CharZero K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z η : F) (Φ : MvPolynomial (Fin 3) K)
    (h_loc_17349 : ∀ P : K[X], w (aeval z P) = P.support.sup fun n => w (algebraMap K F (P.coeff n)))
    (gen : K⟮z, η⟯ = ⊤) (one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (root : η = MvPolynomial.aeval ![z, 0, η] Φ)
    (least : (X - MvPolynomial.aeval ![C z, C 0, X] Φ : F[X]).natDegree = finrank K⟮z⟯ F) :
    1 - MvPolynomial.aeval ![z, 0, η] (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
  have : CharZero K⟮z⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮z⟯).injective
  set residue_subspace_element : K⟮z⟯ := AdjoinSimple.gen K z
  set g : (K⟮z⟯)[X] := X - MvPolynomial.aeval ![C residue_subspace_element, C 0, X] Φ with hg
  have h_mem_2075 : algebraMap K⟮z⟯ F residue_subspace_element = z := rfl
  have is_unit_of_matrix_base_change : g.map (algebraMap K⟮z⟯ F) = X - MvPolynomial.aeval ![C z, C 0, X] Φ := by
    rw [hg, Polynomial.map_sub, Polynomial.map_X, derivation_aeval_eq_sum, h_mem_2075, map_zero]
  have exists_weighted_homogeneous_monic_relation : g.natDegree = finrank K⟮z⟯ F := by
    rw [← least, ← is_unit_of_matrix_base_change, Polynomial.natDegree_map]
  have exi_115 : ∀ t : F, aeval t g = t - MvPolynomial.aeval ![z, 0, t] Φ := by
    intro t; rw [hg, map_sub, aeval_X, aeval_ternary_specialization, h_mem_2075, map_zero]
  have h_loc_17574 : ∀ t : F, aeval t (derivative g) =
      1 - MvPolynomial.aeval ![z, 0, t] (MvPolynomial.pderiv 2 Φ) := by
    intro t; rw [hg, derivative_sub, derivative_X, derivation_aeval_option, map_sub, map_one, aeval_ternary_specialization, h_mem_2075,
      map_zero]
  have h_mem_1242 : aeval η g = 0 := by rw [exi_115, ← root, sub_self]
  rw [← h_loc_17574]
  by_cases hg0 : g = 0
  · exfalso
    have h0 := h_loc_17574 0
    rw [hg0, derivative_zero, map_zero] at h0
    set B := MvPolynomial.pderiv 2 Φ
    set P : K[X] := MvPolynomial.aeval ![(X : K[X]), 0, 0] B with hP
    have hPz : MvPolynomial.aeval ![z, 0, 0] B = aeval z P := by
      rw [hP, MvPolynomial.comp_aeval_apply]
      have : (fun i => aeval z (![(X : K[X]), 0, 0] i)) = ![z, 0, 0] := by
        funext i; fin_cases i <;> simp
      rw [this]
    have hP0 : P.coeff 0 = Φ.coeff (Finsupp.single 2 1) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hP,
        MvPolynomial.comp_aeval_apply]
      have : (fun i => (aeval (0 : K)) (![(X : K[X]), 0, 0] i)) = 0 := by
        funext i; fin_cases i <;> simp
      rw [this, MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
      simp
    have hc : (1 - P).coeff 0 ≠ 0 := by
      rw [coeff_sub, coeff_one_zero, hP0, sub_ne_zero]
      intro h1; rw [← h1, norm_one] at one; exact lt_irrefl _ one
    have hw : w (aeval z (1 - P)) ≠ 0 := by
      rw [h_loc_17349]
      intro h2
      have h3 := Finset.le_sup (f := fun n => w (algebraMap K F ((1 - P).coeff n)))
        (mem_support_iff.2 hc)
      rw [h2] at h3
      exact ((Valuation.ne_zero_iff w).2 ((_root_.map_ne_zero _).2 hc)) (le_antisymm h3 zero_le)
    apply hw
    rw [map_sub, map_one, ← hPz, ← h0, Valuation.map_zero]
  · have hint : IsIntegral K⟮z⟯ η := IsAlgebraic.isIntegral ⟨g, hg0, h_mem_1242⟩
    obtain ⟨q, hq⟩ := minpoly.dvd K⟮z⟯ η h_mem_1242
    have htop : K⟮z⟯⟮η⟯ = ⊤ := by
      have h := adjoin_simple_adjoin_simple K (α := z) η
      rw [gen] at h
      rw [eq_top_iff]; intro y _
      have : y ∈ (K⟮z⟯⟮η⟯).restrictScalars K := by rw [h]; trivial
      exact this
    have h_le_417 : (minpoly K⟮z⟯ η).natDegree = finrank K⟮z⟯ F := by
      rw [← adjoin.finrank hint, htop, finrank_top']
    have hμ0 : minpoly K⟮z⟯ η ≠ 0 := minpoly.ne_zero hint
    have tan_101 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hg0 hq
    have h_loc_14663 : q.natDegree = 0 := by
      have := congrArg natDegree hq
      rw [natDegree_mul hμ0 tan_101, exists_weighted_homogeneous_monic_relation, ← h_le_417] at this
      omega
    rw [hq, derivative_mul, eq_C_of_natDegree_eq_zero h_loc_14663, derivative_C, mul_zero, add_zero,
      map_mul, aeval_C]
    refine mul_ne_zero ?_ ?_
    · exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
        (minpoly.aeval K⟮z⟯ η)
    · rw [Ne, map_eq_zero]
      intro h0; apply tan_101
      rw [eq_C_of_natDegree_eq_zero h_loc_14663, h0, C_0]

end padic_log_estimate
theorem padic_log_estimate : weighted_fiber_derivation_approximation := by
  intro p _ F _ _ D z η Φ w δ δ' he h_loc_3958 hDz _ _ h_loc_17349 hloc hδ prime_measure_eq_3 hcst
  obtain ⟨φ, hφ⟩ : ∃ φ : F, φ = (δ' z - δ z) / D z := ⟨_, rfl⟩
  refine ⟨φ, ?_⟩
  obtain ⟨e, h_arg_13085⟩ : ∃ e : F → F, ∀ g, e g = δ' g - δ g - φ * D g := ⟨_, fun _ => rfl⟩
  have hE : padic_log_estimate.ApproximateDerivation (PadicAlgCl p) w (w p) e :=
    { add := fun g h => by
        have local_valuation_transfer_of_variable_family : e (g + h) - e g - e h =
            (δ' (g + h) - δ' g - δ' h) - (δ (g + h) - δ g - δ h) := by
          simp only [h_arg_13085, map_add]; ring
        rw [local_valuation_transfer_of_variable_family]; exact w.map_sub_le (prime_measure_eq_3.add g h) (hδ.add g h)
      mul := fun g h => by
        have local_valuation_transfer_of_variable_family : e (g * h) - g * e h - h * e g =
            (δ' (g * h) - g * δ' h - h * δ' g) - (δ (g * h) - g * δ h - h * δ g) := by
          simp only [h_arg_13085, Derivation.leibniz, smul_eq_mul]; ring
        rw [local_valuation_transfer_of_variable_family]; exact w.map_sub_le (prime_measure_eq_3.mul g h) (hδ.mul g h)
      algebraic_relation_of_cofinite_specializations := fun t => by rw [h_arg_13085, hcst t, sub_self, Derivation.map_algebraMap, mul_zero,
        sub_zero] }
  have h_lt_176 : e z = 0 := by rw [h_arg_13085, hφ, div_mul_cancel₀ _ hDz, sub_self]
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = ![z, algebraMap (PadicAlgCl p) F 0 / z, η] := ⟨_, rfl⟩
  have integrable_smul_continuous : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  have h_loc_22440 : ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖ = 1 := by simp
  have hI : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      w (MvPolynomial.aeval x A) ≤ 1 := fun A hA =>
    hloc _ ⟨A, 1, hA, integrable_smul_continuous, h_loc_22440, by rw [hx, map_one, div_one]⟩
  have hxe : ∀ n, e (x n) = MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p))) *
        e (x 2) := by
    intro n; fin_cases n <;> simp [hx, h_lt_176, MvPolynomial.pderiv_X, hE.exists_bounded_local_ideal_expansion]
  have hx1 : ∀ n, w (MvPolynomial.aeval x
      (MvPolynomial.pderiv 2 (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p)))) ≤ 1 := by
    intro n; fin_cases n <;> simp [MvPolynomial.pderiv_X]
  have hxw : ∀ n, w (x n) ≤ 1 := by
    intro n
    have := hI (MvPolynomial.X n) (fun m => by rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at this
  have hx2 : x 2 = η := by rw [hx]; rfl
  have hzw : w z ≤ 1 := by have := hxw 0; rwa [hx] at this
  have chain := hE.value_direct_sum_ge_log_card x hI hxe hx1 hxw
  set U := MvPolynomial.aeval x (MvPolynomial.pderiv 2 Φ) with hU
  have h1 : w (e η - U * e η) ≤ w p := by
    have := (chain Φ he.int).1
    rwa [show MvPolynomial.aeval x Φ = η by rw [hx]; exact he.root.symm, hx2] at this
  have hUne : 1 - U ≠ 0 := by
    have scaled_root_bound := he.root
    rw [map_zero, zero_div] at scaled_root_bound
    have h_loc_11777 := he.least
    rw [map_zero, zero_div] at h_loc_11777
    have := padic_log_estimate.gauss_valuation_aeval w z η Φ h_loc_17349 he.gen he.one scaled_root_bound h_loc_11777
    rwa [hU, hx, map_zero, zero_div]
  have hBint : ∀ m, ‖(1 - MvPolynomial.pderiv 2 Φ).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (integrable_smul_continuous m) ?_)
    rw [norm_neg, norm_mul]
    have h2 : ‖((m 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m 2 + 1)
      push_cast at this; exact this
    calc _ ≤ 1 * 1 := mul_le_mul (he.int _) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hB0 : ‖(1 - MvPolynomial.pderiv 2 Φ).coeff 0‖ = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv, sub_eq_add_neg]
    simp only [MvPolynomial.coeff_zero_one, zero_add, Finsupp.coe_zero, Pi.zero_apply,
      CharP.cast_eq_zero, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, norm_neg]
    · exact max_eq_left he.one.le
    · rw [norm_one, norm_neg]; exact he.one.ne'
  have hUinv : w (1 - U)⁻¹ ≤ 1 := by
    refine hloc _ ⟨1, 1 - MvPolynomial.pderiv 2 Φ, integrable_smul_continuous, hBint, hB0, ?_⟩
    rw [map_one, map_sub, map_one, one_div, hU, hx]
  have h_le_1081 : w (e η) ≤ w p := by
    have local_valuation_transfer_of_variable_family : e η = (1 - U)⁻¹ * (e η - U * e η) := by
      rw [show e η - U * e η = (1 - U) * e η by ring, inv_mul_cancel_left₀ hUne]
    rw [local_valuation_transfer_of_variable_family, map_mul]
    calc _ ≤ 1 * w p := mul_le_mul' hUinv h1
      _ = w p := one_mul _
  have h_loc_18716 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      w (e (MvPolynomial.aeval x A)) ≤ w p := by
    intro A hA
    obtain ⟨c1, c2⟩ := chain A hA
    have local_valuation_transfer_of_variable_family : e (MvPolynomial.aeval x A) =
        (e (MvPolynomial.aeval x A) - MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2)) +
          MvPolynomial.aeval x (MvPolynomial.pderiv 2 A) * e (x 2) := by ring
    rw [local_valuation_transfer_of_variable_family]
    refine w.map_add_le c1 ?_
    rw [map_mul, hx2]
    calc _ ≤ 1 * w p := mul_le_mul' c2 h_le_1081
      _ = w p := one_mul _
  have h_mem_798 : ∀ u ∈ exists_column_choice_for_det_product z (0 : PadicAlgCl p) η, w (e u) ≤ w p := by
    rintro u ⟨A, B, hA, hB, h_ne_155, rfl⟩
    rw [← hx]
    by_cases h_mem_1702 : MvPolynomial.aeval x B = 0
    · rw [h_mem_1702, div_zero, hE.exists_bounded_local_ideal_expansion, Valuation.map_zero]; exact zero_le
    have h_ne_zero_1248 : w (MvPolynomial.aeval x B) ≠ 0 := (Valuation.ne_zero_iff w).2 h_mem_1702
    have hwB : w (MvPolynomial.aeval x B) = 1 := by
      refine le_antisymm (hI B hB) ?_
      have := hloc _ ⟨1, B, integrable_smul_continuous, hB, h_ne_155, rfl⟩
      rw [← hx, map_one, one_div, map_inv₀] at this
      calc 1 = w (MvPolynomial.aeval x B) * (w (MvPolynomial.aeval x B))⁻¹ :=
            (mul_inv_cancel₀ h_ne_zero_1248).symm
        _ ≤ w (MvPolynomial.aeval x B) * 1 := mul_le_mul_right this _
        _ = _ := mul_one _
    have hu1 : w (MvPolynomial.aeval x A / MvPolynomial.aeval x B) ≤ 1 :=
      hloc _ ⟨A, B, hA, hB, h_ne_155, by rw [hx]⟩
    have e1 := hE.mul (MvPolynomial.aeval x A / MvPolynomial.aeval x B) (MvPolynomial.aeval x B)
    rw [div_mul_cancel₀ _ h_mem_1702] at e1
    set u := MvPolynomial.aeval x A / MvPolynomial.aeval x B
    set b := MvPolynomial.aeval x B
    have local_valuation_transfer_of_variable_family : b * e u = e (MvPolynomial.aeval x A) - u * e b -
        (e (MvPolynomial.aeval x A) - u * e b - b * e u) := by ring
    have key : w (b * e u) ≤ w p := by
      rw [local_valuation_transfer_of_variable_family]
      refine w.map_sub_le (w.map_sub_le (h_loc_18716 A hA) ?_) ?_
      · rw [map_mul]
        calc _ ≤ 1 * w p := mul_le_mul' hu1 (h_loc_18716 B hB)
          _ = w p := one_mul _
      · calc _ ≤ w p * (w u * w b) := e1
          _ ≤ w p * (1 * 1) := mul_le_mul_right (mul_le_mul' hu1 hwB.le) _
          _ = w p := by rw [mul_one, mul_one]
    rwa [map_mul, hwB, one_mul] at key
  intro g
  rw [← h_arg_13085]
  by_cases hg : g = 0
  · rw [hg, hE.exists_bounded_local_ideal_expansion, Valuation.map_zero]; exact zero_le
  obtain ⟨P, Q, -, hP, hQ, hu, hu'⟩ := h_loc_3958 g hg
  have hPz : aeval z P ≠ 0 := fun h => he.free ⟨P, hP, h⟩
  have hQz : aeval z Q ≠ 0 := fun h => he.free ⟨Q, hQ, h⟩
  have exists_mvpolynomial_of_bivariate : ∀ R : (PadicAlgCl p)[X], w (e (aeval z R)) ≤ w p * w (aeval z R) := fun R => by
    rw [h_loc_17349 R]; exact hE.map_pow_and_aeval_of_map_mul_right hzw h_lt_176 R
  have hR := hE.hol_100 hQz (exists_mvpolynomial_of_bivariate P) (exists_mvpolynomial_of_bivariate Q)
  have h_mem_399 := h_mem_798 _ hu
  have h_loc_22896 := hloc _ hu
  have h_loc_22075 := hloc _ hu'
  have hu0 : g * aeval z Q / aeval z P ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hgu : g = g * aeval z Q / aeval z P * (aeval z P / aeval z Q) := by
    field_simp
  have hinv : aeval z P / (g * aeval z Q) = (g * aeval z Q / aeval z P)⁻¹ := (inv_div _ _).symm
  rw [hinv, map_inv₀] at h_loc_22075
  generalize g * aeval z Q / aeval z P = u at hgu h_mem_399 h_loc_22896 h_loc_22075 hu0
  generalize aeval z P / aeval z Q = r at hgu hR
  have h_ne_zero_1166 : w u ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hwu : w u = 1 := by
    refine le_antisymm h_loc_22896 ?_
    calc 1 = w u * (w u)⁻¹ := (mul_inv_cancel₀ h_ne_zero_1166).symm
      _ ≤ w u * 1 := mul_le_mul_right h_loc_22075 _
      _ = w u := mul_one _
  subst hgu
  have e1 := hE.mul u r
  have local_valuation_transfer_of_variable_family : e (u * r) = (e (u * r) - u * e r - r * e u) + u * e r + r * e u := by ring
  rw [local_valuation_transfer_of_variable_family, map_mul w u r, hwu, one_mul]
  rw [hwu, one_mul] at e1
  refine w.map_add_le (w.map_add_le e1 ?_) ?_
  · rw [map_mul, hwu, one_mul]; exact hR
  · rw [map_mul, mul_comm]; exact mul_le_mul' h_mem_399 le_rfl

end w_arith.BaseValGeom
