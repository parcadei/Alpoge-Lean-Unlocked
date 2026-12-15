import P.PointTransferHypotheses_M36082
import P.ResidueCongrMul_M63986
import P.ExistsPrimitivePolynomialPresentation_M29982
import P.DetUpdateColEqDetMulSolution_M62079
import P.AbsEvalLeOfCoeffBound_M27501
import P.GeneratorBasisHeightBound_M34972

noncomputable section

open MvPolynomial w_arith.V NumberField Module Height

namespace w_arith.dyadic_derivation_condition.IntegralPolynomialBounds

open w_arith.dyadic_derivation_condition w_arith.dyadic_derivation_condition.ArithmeticPolynomial_3

section MarkedSubalgebraFamily

variable {F E : Type} [Field F] [Field E]

theorem point_val_zero (z : FieldValuedPoint F E) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

theorem inv_mem_and_val_inv_1 {π : FieldValuedPoint F E} (hπ : LocallyScaledValuation π) {a : F} (ha : a ∈ π.A) (h0 : π.val a ≠ 0) :
    a⁻¹ ∈ π.A ∧ π.val a⁻¹ = (π.val a)⁻¹ := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (point_val_zero π)
  rcases hπ a⁻¹ with h | ⟨h1, h2⟩
  · refine ⟨h, ?_⟩
    have hm := residue_congr_mul π ha h
    rw [mul_inv_cancel₀ ha0, val_100] at hm
    exact (eq_inv_of_mul_eq_one_right hm.symm)
  · rw [inv_inv] at h2
    exact absurd h2 h0

theorem place_val_linear_combination {α : Type} (z : FieldValuedPoint F E) (s : Finset α) (c : α → F) (hc : ∀ x ∈ s, c x ∈ z.A) :
    (∑ x ∈ s, c x) ∈ z.A ∧ z.val (∑ x ∈ s, c x) = ∑ x ∈ s, z.val (c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z.A.zero_mem, point_val_zero]
  | insert x s hx ih =>
    have hcx : c x ∈ z.A := hc x (Finset.mem_insert_self x s)
    have ih' := ih fun y hy => hc y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ⟨z.A.add_mem hcx ih'.1, by rw [has_value_at_add z hcx ih'.1, ih'.2]⟩

variable [CharZero E]

theorem rat_mem_and_val_eq [CharZero F] {π : FieldValuedPoint F E} (hπ : LocallyScaledValuation π) (q : ℚ) : (q : F) ∈ π.A ∧ π.val q = q := by
  have hint : ∀ m : ℤ, (m : F) ∈ π.A ∧ π.val m = m := fun m => by
    have hm : (m : F) ∈ π.A := intCast_mem π.A m
    refine ⟨hm, ?_⟩
    rw [val_eq_hom_of_mem π hm]
    have : (⟨(m : F), hm⟩ : π.A) = (m : π.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  obtain ⟨hd, h_loc_17015⟩ := hint q.den
  have has_matrix_derivative_at_ratio : π.val ((q.den : ℤ) : F) ≠ 0 := by
    rw [h_loc_17015]
    exact_mod_cast q.den_nz
  obtain ⟨hdi, height_ratio_le⟩ := inv_mem_and_val_inv_1 hπ hd has_matrix_derivative_at_ratio
  obtain ⟨hn, h_loc_21909⟩ := hint q.num
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.cast_def]
    push_cast
    rfl
  rw [hq]
  refine ⟨π.A.mul_mem hn hdi, ?_⟩
  rw [residue_congr_mul π hn hdi, h_loc_21909, height_ratio_le, h_loc_17015, ← div_eq_mul_inv]
  push_cast
  exact_mod_cast (Rat.num_div_den q)

end MarkedSubalgebraFamily

section adjoin_specialization_height_bound

theorem rat_den_le_mul_height {E : Type} [Field E] [NumberField E] (q : ℚ) : (q.den : ℝ) ≤ mulHeight₁ (q : E) := by
  obtain ⟨m, hm, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ (q : E)
  have h1 : IsIntegral ℤ ((m : ℚ) * q) := by
    have : IsIntegral ℤ (algebraMap ℚ E ((m : ℚ) * q)) := by simpa using hint
    exact isIntegral_algebraMap_iff.mp this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hq : q = Rat.divInt z m := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [eq_intCast] at hz
    rw [hz]
    field_simp
  have hd : (q.den : ℤ) ∣ m := hq ▸ Rat.den_dvd z m
  have : q.den ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by exact_mod_cast hd)
  calc (q.den : ℝ) ≤ m := by exact_mod_cast this
    _ ≤ _ := hle

theorem log_height_rat_le_map {E : Type} [Field E] [NumberField E] (q : ℚ) :
    logHeight₁ q ≤ logHeight₁ (algebraMap ℚ E q) := by
  have h1 := rat_den_le_mul_height (E := E) q
  have h2 : (q.num.natAbs : ℝ) ≤ mulHeight₁ (q : E) := by
    rcases eq_or_ne q 0 with rfl | tan_101
    · simp
    · have := rat_den_le_mul_height (E := E) q⁻¹
      rwa [Rat.cast_inv, mulHeight₁_inv, Rat.den_inv_of_ne_zero tan_101] at this
  rw [logHeight₁, logHeight₁, Rat.mulHeight₁_eq_max, eq_ratCast]
  apply Real.log_le_log
  · have : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    exact lt_of_lt_of_le this (by push_cast; exact le_max_right _ _)
  · push_cast
    exact max_le (by exact_mod_cast h2) (by exact_mod_cast h1)

end adjoin_specialization_height_bound

section Values

variable {F E : Type} [Field F] [Field E]

theorem val_pow_of_mem (z : FieldValuedPoint F E) {a : F} (ha : a ∈ z.A) (j : ℕ) : a ^ j ∈ z.A ∧ z.val (a ^ j) = z.val a ^ j := by
  induction j with
  | zero => exact ⟨by rw [pow_zero]; exact z.A.one_mem, by simp [val_100]⟩
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact ⟨z.A.mul_mem ih.1 ha, by rw [residue_congr_mul z ih.1 ha, ih.2]⟩

variable [CharZero F] [CharZero E]

theorem aeval_mem_and_val_aeval {π : FieldValuedPoint F E} (hπ : LocallyScaledValuation π) {r : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) (R : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval t R ∈ π.A ∧ π.val (MvPolynomial.aeval t R) = (MvPolynomial.eval t₀ R : E) := by
  obtain ⟨h1, h2⟩ := specialize_mv_polynomial π (rat_mem_and_val_eq hπ) t (fun j => (ht j).1) R
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [fun j => (ht j).2]
  clear h1 h2
  induction R using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem specialize_rational_coordinates {π : FieldValuedPoint F E} (hπ : LocallyScaledValuation π) {r n : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) {θ : F} (hθ : θ ∈ π.A) (a : Fin n → MvPolynomial (Fin r) ℚ)
    (b : MvPolynomial (Fin r) ℚ) (hb : MvPolynomial.eval t₀ b ≠ 0) :
    (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) ∈ π.A ∧
      π.val (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ∑ j, ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := by
  obtain ⟨hb1, hb2⟩ := aeval_mem_and_val_aeval (E := E) hπ ht b
  have analytic_polynomial_condition_of_special_linear : π.val (MvPolynomial.aeval t b) ≠ 0 := by
    rw [hb2]
    exact_mod_cast hb
  obtain ⟨hi1, norm_inv_two_mul_i_le_one⟩ := inv_mem_and_val_inv_1 hπ hb1 analytic_polynomial_condition_of_special_linear
  have h_loc_5629 : ∀ j : Fin n, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ) ∈ π.A ∧
      π.val (MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := fun j => by
    obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := aeval_mem_and_val_aeval (E := E) hπ ht (a j)
    obtain ⟨hp1, hp2⟩ := val_pow_of_mem π hθ j
    rw [div_eq_mul_inv]
    have hq : MvPolynomial.aeval t (a j) * (MvPolynomial.aeval t b)⁻¹ ∈ π.A := π.A.mul_mem harnack_imaginary_part hi1
    refine ⟨π.A.mul_mem hq hp1, ?_⟩
    rw [residue_congr_mul π hq hp1, residue_congr_mul π harnack_imaginary_part hi1, polynomial_differentiation, norm_inv_two_mul_i_le_one, hb2, hp2]
    push_cast
    rw [div_eq_mul_inv]
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := place_val_linear_combination π Finset.univ _ fun j _ => (h_loc_5629 j).1
  exact ⟨hs1, by rw [det_eq_weight_two_minor]; exact Finset.sum_congr rfl fun j _ => (h_loc_5629 j).2⟩

end Values

end w_arith.dyadic_derivation_condition.IntegralPolynomialBounds

namespace w_arith.dyadic_derivation_condition

open IntegralPolynomialBounds ArithmeticPolynomial_3 Polynomial

theorem number_field_valuation_condition_holds : point_transfer_local_height_condition := by
  intro h_loc_11310 h_mem_710 F ι _ _ _ r t C hFG hT
  classical
  obtain ⟨θ, P, u, v, ρ, h_monic_17, hirr, exists_weighted_homogeneous_monic_relation, scaled_root_bound, hadj, hρ, huv, hrep⟩ := exists_primitive_polynomial_presentation hFG hT
  obtain ⟨A1, vector_submodule_of_matrix, hB1, h_loc_13575⟩ := log_height_le_of_vandermonde P.natDegree
  obtain ⟨A2, differential_field_condition_11, submodule_independence, exists_log_height_bound_of_monic⟩ := specialized_polynomial_eval P h_monic_17 exists_weighted_homogeneous_monic_relation
  obtain ⟨D, K, hD, h_loc_3054⟩ := exists_monic_same_degree P h_monic_17
  choose a b hb hx using hrep
  have h_loc_21108 : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 → MvPolynomial.aeval t c ≠ 0 := fun c hc h0 =>
    hc (hT.1 (by rw [h0, map_zero]))
  have h_loc_13819 : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 →
      algebraMap (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ)) c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
  let coord : (ι → F) → (ι × Fin P.natDegree → FractionRing (MvPolynomial (Fin r) ℚ)) := fun σ p =>
    algebraMap _ _ (a (σ p.1) p.2) / algebraMap _ _ (b (σ p.1))
  have h_loc_19963 : ∀ (x : F) (a' : Fin P.natDegree → MvPolynomial (Fin r) ℚ) (b' : MvPolynomial (Fin r) ℚ), b' ≠ 0 →
      (∀ j, algebraMap _ (FractionRing (MvPolynomial (Fin r) ℚ)) (a x j) / algebraMap _ _ (b x) *
        algebraMap _ _ b' = algebraMap _ _ (a' j)) →
      x = ∑ j, MvPolynomial.aeval t (a' j) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) := by
    intro x a' b' hb' h
    rw [hx x]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 := h j
    rw [div_mul_eq_mul_div, div_eq_iff (h_loc_13819 _ (hb x)), ← map_mul, ← map_mul] at h1
    have h2 := congrArg (MvPolynomial.aeval t) (IsFractionRing.injective _ _ h1)
    simp only [map_mul] at h2
    rw [div_eq_div_iff (h_loc_21108 _ (hb x)) (h_loc_21108 _ hb')]
    exact h2
  have hinj : Function.Injective coord := by
    intro σ σ' h
    funext i
    refine (h_loc_19963 (σ i) (a (σ' i)) (b (σ' i)) (hb _) fun j => ?_).trans (hx (σ' i)).symm
    have hij := congrFun h (i, j)
    simp only [coord] at hij
    rw [hij, div_mul_cancel₀ _ (h_loc_13819 _ (hb _))]
  let n := P.natDegree
  let N : ℕ := n ^ n
  let FilteredCoefficientConditions : ℝ := ∑ e ∈ Finset.range (N + 1), |C e|
  let CompatibleTorsionAction : ℝ := 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K|
  let subgroup_set_condition : ℝ := N * |A1| + vector_submodule_of_matrix * n * (N * |A2| + differential_field_condition_11 * N + FilteredCoefficientConditions * (1 + CompatibleTorsionAction + N))
  refine ((h_mem_710 r (ι × Fin P.natDegree) ρ subgroup_set_condition hρ).preimage hinj.injOn).subset ?_
  intro σ hσ
  rw [Set.mem_ofPred_eq] at hσ
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  intro a' b' t0 hab eva_108 p
  obtain ⟨i0, eventually_eq_of_equal_invariants⟩ := p
  let h_loc_22254 : Fin r → ℚ := fun j => (t0 j : ℚ)
  have h_lt_505 : MvPolynomial.eval h_loc_22254 ρ ≠ 0 := fun h0 => eva_108 (by rw [map_mul]; exact mul_eq_zero_of_left h0 _)
  have analytic_polynomial_condition_of_special_linear : MvPolynomial.eval h_loc_22254 b' ≠ 0 := fun h0 => eva_108 (by rw [map_mul]; exact mul_eq_zero_of_right _ h0)
  have h_ne_zero_1146 : b' ≠ 0 := fun h0 => analytic_polynomial_condition_of_special_linear (by rw [h0, map_zero])
  have h_loc_15924 : ∀ i, σ i = ∑ j, MvPolynomial.aeval t (a' (i, j)) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) :=
    fun i => h_loc_19963 (σ i) (fun j => a' (i, j)) b' h_ne_zero_1146 fun j => hab (i, j)

  let f : Polynomial ℚ := P.map (MvPolynomial.eval h_loc_22254)
  have h_monic_48 : f.Monic := h_monic_17.map _
  have h_loc_13924 : f.natDegree = n := h_monic_17.natDegree_map _
  have h_loc_11607 : f.Separable := by
    have h := congrArg (Polynomial.map (MvPolynomial.eval h_loc_22254)) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h
    refine ⟨Polynomial.C (MvPolynomial.eval h_loc_22254 ρ)⁻¹ * u.map (MvPolynomial.eval h_loc_22254),
      Polynomial.C (MvPolynomial.eval h_loc_22254 ρ)⁻¹ * v.map (MvPolynomial.eval h_loc_22254), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← Polynomial.C_mul, inv_mul_cancel₀ h_lt_505, Polynomial.C_1]
  let E := f.SplittingField
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have : NumberField E := ⟨⟩
  have hcard : Fintype.card (f.rootSet E) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree h_loc_11607 (Polynomial.SplittingField.splits f), h_loc_13924]
  let e : Fin n ≃ f.rootSet E := (Fintype.equivFinOfCardEq hcard).symm
  let rk : Fin n → E := fun k => (e k : E)
  have index_eq_of_minor_eq : Function.Injective rk := Subtype.val_injective.comp e.injective
  have adjoin_bound_of_root : ∀ k, Polynomial.aeval (rk k) f = 0 := fun k => (Polynomial.mem_rootSet.mp (e k).2).2
  have h_loc_5752 : ∀ k, ∃ π : FieldValuedPoint F E, LocallyScaledValuation π ∧ θ ∈ π.A ∧ π.val θ = rk k ∧
      ∀ i, t i ∈ π.A ∧ π.val (t i) = h_loc_22254 i := fun k =>
    h_loc_11310 F E r t θ P h_loc_22254 (rk k) hT.1 hadj h_monic_17 hirr scaled_root_bound (adjoin_bound_of_root k)
      (h_loc_11607.aeval_derivative_ne_zero (adjoin_bound_of_root k))
  choose π hπ h_loc_5377 h_loc_5400 ht using h_loc_5752
  have com_102 : ∀ k i, σ i ∈ (π k).A ∧ (π k).val (σ i) =
      ∑ j, ((MvPolynomial.eval h_loc_22254 (a' (i, j)) / MvPolynomial.eval h_loc_22254 b' : ℚ) : E) * rk k ^ (j : ℕ) := by
    intro k i
    rw [h_loc_15924 i, ← h_loc_5400 k]
    exact specialize_rational_coordinates (hπ k) (ht k) (h_loc_5377 k) (fun j => a' (i, j)) b' analytic_polynomial_condition_of_special_linear

  obtain ⟨g, h_arg_297, h_le_1675, h_loc_178, h_arg_9172⟩ := h_loc_3054 t0
  let HomogeneousMonomialCircuit : ℝ := ∑ j, logHeight₁ ((t0 j : ℚ))
  let complex_vector_action : ℝ := 1 + HomogeneousMonomialCircuit
  have h_le_2015 : 0 ≤ HomogeneousMonomialCircuit := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hX1 : 1 ≤ complex_vector_action := by simp only [complex_vector_action]; linarith
  have h_loc_24386 : 0 ≤ complex_vector_action := by linarith
  have hgen : Algebra.adjoin ℚ (Set.range fun k => (D : E) * rk k) = ⊤ := by
    rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet f]
    refine Algebra.adjoin_le fun x hx => ?_
    have hD0 : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
    have hx' : x = algebraMap ℚ E (D : ℚ)⁻¹ * ((D : E) * rk (e.symm ⟨x, hx⟩)) := by
      simp only [rk, Equiv.apply_symm_apply, map_inv₀, map_natCast]
      field_simp
    rw [hx']
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hdisc := generator_basis_height_bound (E := E) (n := n) (m := n) (g := g) (x := fun k => (D : E) * rk k)
    (B := Real.exp (K * complex_vector_action)) h_arg_297 h_le_1675 (fun k => h_loc_178 E (rk k) (adjoin_bound_of_root k)) hgen (Real.exp_pos _).le
    (fun i _ => h_arg_9172 i)
  let d := finrank ℚ E
  have exists_normalized_moment_derivative : 1 ≤ d := Module.finrank_pos
  have h_le_4383 : d ≤ N := hdisc.1
  have h_loc_4072 : (d : ℝ) ≤ N := by exact_mod_cast h_le_4383
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast exists_normalized_moment_derivative.trans h_le_4383
  have hlo_166 : (totalWeight E : ℝ) = d := by exact_mod_cast NumberField.totalWeight_eq_finrank E
  let L : ℝ := Real.log |(discr E : ℝ)|
  have h_lt_325 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have h_loc_12726 : Real.log (1 + n * Real.exp (K * complex_vector_action)) ≤ Real.log (1 + n) + |K| * complex_vector_action := by
    have he1 : 1 ≤ Real.exp (|K| * complex_vector_action) := Real.one_le_exp (by positivity)
    have intertwine_transformed_operator : Real.exp (K * complex_vector_action) ≤ Real.exp (|K| * complex_vector_action) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self K) h_loc_24386)
    have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc Real.log (1 + n * Real.exp (K * complex_vector_action)) ≤ Real.log ((1 + n) * Real.exp (|K| * complex_vector_action)) := by
          apply Real.log_le_log (by positivity)
          nlinarith
      _ = Real.log (1 + n) + |K| * complex_vector_action := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h_le_5738 : L ≤ CompatibleTorsionAction * complex_vector_action := by
    have h := hdisc.2
    have h_le_5243 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have h_le_4945 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h_le_7275 : (0 : ℝ) ≤ 2 * N * (n * n) := by positivity
    have hcast : ((n ^ n : ℕ) : ℝ) = (n : ℝ) ^ n := by push_cast; rfl
    calc L ≤ 2 * (n : ℝ) ^ n * (Real.log ((n : ℝ) ^ n) + n * n * Real.log (1 + n * Real.exp (K * complex_vector_action))) := h
      _ = 2 * N * (Real.log N + n * n * Real.log (1 + n * Real.exp (K * complex_vector_action))) := by
          simp only [N]; push_cast; ring
      _ ≤ 2 * N * (Real.log N + n * n * (Real.log (1 + n) + |K| * complex_vector_action)) := by gcongr
      _ = 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K| * complex_vector_action := by ring
      _ ≤ 2 * N * Real.log N * complex_vector_action + 2 * N * (n * n) * Real.log (1 + n) * complex_vector_action + 2 * N * (n * n) * |K| * complex_vector_action := by
          have h1 : 0 ≤ 2 * N * Real.log N := by positivity
          have h2 : 0 ≤ 2 * N * (n * n) * Real.log (1 + n) := by positivity
          nlinarith
      _ = CompatibleTorsionAction * complex_vector_action := by simp only [CompatibleTorsionAction]; ring
  have h_loc_7308 : ∀ j, logHeight₁ ((h_loc_22254 j : ℚ) : E) ≤ d * logHeight₁ ((t0 j : ℚ)) := by
    intro j
    have h1 := log_height_int_le_of_abs_le (F := E) (t0 j)
    rw [hlo_166] at h1
    have h2 : Real.log (t0 j).natAbs ≤ logHeight₁ ((t0 j : ℚ)) := by
      rw [Rat.logHeight₁_eq_log_max]
      rcases Nat.eq_zero_or_pos (t0 j).natAbs with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
      · apply Real.log_le_log (by exact_mod_cast h0)
        simp
    calc logHeight₁ ((h_loc_22254 j : ℚ) : E) = logHeight₁ ((t0 j : ℤ) : E) := by simp [h_loc_22254]
      _ ≤ d * Real.log (t0 j).natAbs := h1
      _ ≤ d * logHeight₁ ((t0 j : ℚ)) := by gcongr
  have hSE : ∑ j, logHeight₁ ((h_loc_22254 j : ℚ) : E) ≤ N * HomogeneousMonomialCircuit := by
    calc ∑ j, logHeight₁ ((h_loc_22254 j : ℚ) : E) ≤ ∑ j, (d : ℝ) * logHeight₁ ((t0 j : ℚ)) :=
          Finset.sum_le_sum fun j _ => h_loc_7308 j
      _ = d * HomogeneousMonomialCircuit := by rw [← Finset.mul_sum]
      _ ≤ N * HomogeneousMonomialCircuit := by gcongr

  have hr : ∀ k, logHeight₁ (rk k) ≤ N * |A2| + differential_field_condition_11 * (N * HomogeneousMonomialCircuit) := by
    intro k
    have h := exists_log_height_bound_of_monic E h_loc_22254 (rk k) (adjoin_bound_of_root k)
    rw [hlo_166] at h
    have h1 : (d : ℝ) * A2 ≤ N * |A2| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A2) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right h_loc_4072 (abs_nonneg A2))
    have h2 : differential_field_condition_11 * ∑ j, logHeight₁ ((h_loc_22254 j : ℚ) : E) ≤ differential_field_condition_11 * (N * HomogeneousMonomialCircuit) := mul_le_mul_of_nonneg_left hSE submodule_independence
    linarith
  let ConvexCoordinateChart := C d
  have h_loc_18780 : |ConvexCoordinateChart| ≤ FilteredCoefficientConditions :=
    Finset.single_le_sum (f := fun e => |C e|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h_le_4383))
  have h_loc_14170 : 0 ≤ FilteredCoefficientConditions := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : ∀ k, logHeight₁ ((π k).val (σ i0)) ≤ FilteredCoefficientConditions * (1 + CompatibleTorsionAction * complex_vector_action + N * HomogeneousMonomialCircuit) := by
    intro k
    have h := hσ E (π k) (hπ k) (fun j => (ht k j).1) (fun i => (com_102 k i).1) i0
    simp only [fun j => (ht k j).2] at h
    have hY : 0 ≤ 1 + L + ∑ j, logHeight₁ ((h_loc_22254 j : ℚ) : E) :=
      add_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)
    calc logHeight₁ ((π k).val (σ i0)) ≤ ConvexCoordinateChart * (1 + L + ∑ j, logHeight₁ ((h_loc_22254 j : ℚ) : E)) := h
      _ ≤ |ConvexCoordinateChart| * (1 + L + ∑ j, logHeight₁ ((h_loc_22254 j : ℚ) : E)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hY
      _ ≤ FilteredCoefficientConditions * (1 + L + ∑ j, logHeight₁ ((h_loc_22254 j : ℚ) : E)) := mul_le_mul_of_nonneg_right h_loc_18780 hY
      _ ≤ FilteredCoefficientConditions * (1 + CompatibleTorsionAction * complex_vector_action + N * HomogeneousMonomialCircuit) := by gcongr
  let γ : Fin n → ℚ := fun j => MvPolynomial.eval h_loc_22254 (a' (i0, j)) / MvPolynomial.eval h_loc_22254 b'
  have h_loc_11785 := h_loc_13575 E rk (fun k => (π k).val (σ i0)) (fun j => (γ j : E)) index_eq_of_minor_eq (fun k => (com_102 k i0).2) eventually_eq_of_equal_invariants
  rw [hlo_166] at h_loc_11785
  have hsum : ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
      n * (N * |A2| + differential_field_condition_11 * (N * HomogeneousMonomialCircuit) + FilteredCoefficientConditions * (1 + CompatibleTorsionAction * complex_vector_action + N * HomogeneousMonomialCircuit)) := by
    calc ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
          ∑ _k : Fin n, (N * |A2| + differential_field_condition_11 * (N * HomogeneousMonomialCircuit) + FilteredCoefficientConditions * (1 + CompatibleTorsionAction * complex_vector_action + N * HomogeneousMonomialCircuit)) :=
          Finset.sum_le_sum fun k _ => add_le_add (hr k) (hs k)
      _ = n * (N * |A2| + differential_field_condition_11 * (N * HomogeneousMonomialCircuit) + FilteredCoefficientConditions * (1 + CompatibleTorsionAction * complex_vector_action + N * HomogeneousMonomialCircuit)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA1 : (d : ℝ) * A1 ≤ N * |A1| * complex_vector_action := by
    have h1 : (d : ℝ) * A1 ≤ N * |A1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A1) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right h_loc_4072 (abs_nonneg A1))
    have h2 : (N : ℝ) * |A1| ≤ N * |A1| * complex_vector_action := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have h_le_5310 : 0 ≤ CompatibleTorsionAction := by
    have h_le_5243 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have h_le_4945 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [CompatibleTorsionAction]
    positivity
  have hinner : N * |A2| + differential_field_condition_11 * (N * HomogeneousMonomialCircuit) + FilteredCoefficientConditions * (1 + CompatibleTorsionAction * complex_vector_action + N * HomogeneousMonomialCircuit) ≤
      (N * |A2| + differential_field_condition_11 * N + FilteredCoefficientConditions * (1 + CompatibleTorsionAction + N)) * complex_vector_action := by
    have h_le_6962 : HomogeneousMonomialCircuit ≤ complex_vector_action := by simp only [complex_vector_action]; linarith
    have e1 : (N : ℝ) * |A2| ≤ N * |A2| * complex_vector_action := le_mul_of_one_le_right (by positivity) hX1
    have e2 : differential_field_condition_11 * (N * HomogeneousMonomialCircuit) ≤ differential_field_condition_11 * N * complex_vector_action := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_6962 (Nat.cast_nonneg N)) submodule_independence
    have spe_100 : 1 + CompatibleTorsionAction * complex_vector_action + N * HomogeneousMonomialCircuit ≤ (1 + CompatibleTorsionAction + N) * complex_vector_action := by
      have : (N : ℝ) * HomogeneousMonomialCircuit ≤ N * complex_vector_action := mul_le_mul_of_nonneg_left h_le_6962 (Nat.cast_nonneg N)
      have h' : (1 + CompatibleTorsionAction + N) * complex_vector_action = complex_vector_action + CompatibleTorsionAction * complex_vector_action + N * complex_vector_action := by ring
      rw [h']
      linarith
    have finite_prime_condition_of_max_valuation_diff : FilteredCoefficientConditions * (1 + CompatibleTorsionAction * complex_vector_action + N * HomogeneousMonomialCircuit) ≤ FilteredCoefficientConditions * ((1 + CompatibleTorsionAction + N) * complex_vector_action) := mul_le_mul_of_nonneg_left spe_100 h_loc_14170
    calc N * |A2| + differential_field_condition_11 * (N * HomogeneousMonomialCircuit) + FilteredCoefficientConditions * (1 + CompatibleTorsionAction * complex_vector_action + N * HomogeneousMonomialCircuit) ≤
          N * |A2| * complex_vector_action + differential_field_condition_11 * N * complex_vector_action + FilteredCoefficientConditions * ((1 + CompatibleTorsionAction + N) * complex_vector_action) := add_le_add (add_le_add e1 e2) finite_prime_condition_of_max_valuation_diff
      _ = (N * |A2| + differential_field_condition_11 * N + FilteredCoefficientConditions * (1 + CompatibleTorsionAction + N)) * complex_vector_action := by ring
  calc logHeight₁ (MvPolynomial.eval (fun j => (t0 j : ℚ)) (a' (i0, eventually_eq_of_equal_invariants)) /
        MvPolynomial.eval (fun j => (t0 j : ℚ)) b') = logHeight₁ (γ eventually_eq_of_equal_invariants) := rfl
    _ ≤ logHeight₁ (algebraMap ℚ E (γ eventually_eq_of_equal_invariants)) := log_height_rat_le_map _
    _ = logHeight₁ ((γ eventually_eq_of_equal_invariants : ℚ) : E) := by rw [eq_ratCast]
    _ ≤ d * A1 + vector_submodule_of_matrix * ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) := h_loc_11785
    _ ≤ N * |A1| * complex_vector_action + vector_submodule_of_matrix * (n * ((N * |A2| + differential_field_condition_11 * N + FilteredCoefficientConditions * (1 + CompatibleTorsionAction + N)) * complex_vector_action)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n))
    _ = subgroup_set_condition * (1 + ∑ j, logHeight₁ ((t0 j : ℚ))) := by simp only [subgroup_set_condition, complex_vector_action, HomogeneousMonomialCircuit]; ring

end w_arith.dyadic_derivation_condition
