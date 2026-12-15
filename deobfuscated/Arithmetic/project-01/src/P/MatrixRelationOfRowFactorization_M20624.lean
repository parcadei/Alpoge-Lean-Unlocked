module
public import P.RowExponent_M23174
public import P.LogHeightBaseChange_M06849
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.skolem_bound_condition

open Height MvPolynomial Module Matrix NumberField

section number_field_zeta_condition

variable {K : Type} [Field K] [NumberField K]

theorem log_height_eq_of_proportional {ι : Type} [Finite ι] (j : K →+* ℂ) {u v : ι → K} (hu : u ≠ 0) {l : ℂ}
    (h : ∀ a, j (u a) = l * j (v a)) : logHeight u = logHeight v := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  have hva : v a ≠ 0 := by
    intro h0
    apply ha
    apply j.injective
    rw [h a, h0]
    simp
  have h_ne_28 : j (v a) ≠ 0 := (map_ne_zero j).mpr hva
  have hc : u a / v a ≠ 0 := div_ne_zero ha hva
  have hu' : u = (u a / v a) • v := by
    funext b
    apply j.injective
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, h]
    field_simp
  rw [hu', logHeight_smul_eq_logHeight v hc]

theorem log_height_zero_one {ι : Type} [Finite ι] {A : ι → K} (hA : ∀ a, A a = 0 ∨ A a = 1) :
    logHeight A = 0 := by
  rw [logHeight_eq_logHeight_restrict_support]
  have h1 : (fun a : A.support => A a.val) = 1 := by
    funext a
    exact (hA a.val).resolve_left a.prop
  rw [h1, logHeight_one]

theorem log_height_pairwise_mul_le {ι ι' : Type} [Finite ι] [Finite ι'] (x : ι → K) (y : ι' → K) :
    logHeight (fun p : ι × ι' => x p.1 * y p.2) ≤ logHeight x + logHeight y := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun p : ι × ι' => (0 : ι → K) p.1 * y p.2) = 0 := by funext p; simp
    rw [h0, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (logHeight_nonneg _)
  by_cases hy : y = 0
  · subst hy
    have h0 : (fun p : ι × ι' => x p.1 * (0 : ι' → K) p.2) = 0 := by funext p; simp
    rw [h0, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (logHeight_nonneg _)
  exact (logHeight_fun_mul_eq hx hy).le

theorem log_height_products_le {ι : Type} [Finite ι] (x : ι → K) (m : ℕ) :
    logHeight (fun μ : Fin m → ι => ∏ r, x (μ r)) ≤ m * logHeight x := by
  by_cases hx : x = 0
  · subst hx
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [logHeight_eq_zero_of_subsingleton]
      simp
    · have h0 : (fun μ : Fin m → ι => ∏ r, (0 : ι → K) (μ r)) = 0 := by
        funext μ
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) rfl
      rw [h0, logHeight_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  · have h := logHeight_fun_prod_eq (K := K) (α := Fin m) (ι := fun _ => ι) (x := fun _ => x) (fun _ => hx)
    rw [h]
    simp

end number_field_zeta_condition

section Algebra

theorem exists_sum_single_eq_finsupp {σ : Type} (μ : σ →₀ ℕ) :
    ∃ v : Fin (Finsupp.weight 1 μ) → σ, ∑ t, Finsupp.single (v t) 1 = μ := by
  classical
  refine Finsupp.induction
    (motive := fun μ => ∃ v : Fin (Finsupp.weight 1 μ) → σ, ∑ t, Finsupp.single (v t) 1 = μ)
    μ ?_ ?_
  · have : IsEmpty (Fin (Finsupp.weight 1 (0 : σ →₀ ℕ))) := by rw [map_zero]; infer_instance
    exact ⟨isEmptyElim, by simp⟩
  · rintro a k μ - - ⟨v, wed_100⟩
    have exists_weighted_homogeneous_monic_relation : Finsupp.weight 1 (Finsupp.single a k + μ) = k + Finsupp.weight 1 μ := by
      rw [map_add]
      simp [Finsupp.weight_apply]
    refine ⟨Fin.append (fun _ : Fin k => a) v ∘ Fin.cast exists_weighted_homogeneous_monic_relation, ?_⟩
    rw [show (∑ t, Finsupp.single ((Fin.append (fun _ : Fin k => a) v ∘ Fin.cast exists_weighted_homogeneous_monic_relation) t) 1) =
        ∑ t, Finsupp.single (Fin.append (fun _ : Fin k => a) v t) 1 from
      Fintype.sum_equiv (finCongr exists_weighted_homogeneous_monic_relation) _ _ (fun _ => rfl), Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, wed_100]

theorem prod_prod_ite_zero {α β R : Type} [Fintype α] [Fintype β] [CommMonoidWithZero R] (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (f : α → β → R) :
    ∏ a, ∏ b, (if p a b then f a b else 0) = if ∀ a b, p a b then ∏ a, ∏ b, f a b else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨a, b, hab⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hab))

theorem exists_words_of_homogeneous_support {σ R : Type} [CommSemiring R] {ψ : MvPolynomial σ R} {D : ℕ}
    (hψ : ψ.IsHomogeneous D) :
    ∃ v : ψ.support → Fin D → σ, ∀ μ, ∑ t, Finsupp.single (v μ t) 1 = μ.val := by
  choose w hw using fun μ : ψ.support => exists_sum_single_eq_finsupp μ.val
  have hd : ∀ μ : ψ.support, Finsupp.weight 1 μ.val = D := fun μ => hψ (mem_support_iff.mp μ.prop)
  refine ⟨fun μ t => w μ (t.cast (hd μ).symm), fun μ => ?_⟩
  rw [← hw μ]
  exact Fintype.sum_equiv (finCongr (hd μ).symm) _ _ (fun _ => rfl)

theorem map_aeval_linear_substitution {σ τ ε L K : Type} [Fintype ε] [CommRing L] [CommRing K] (i : L →+* K)
    (H : ε → σ → L)
    (Ψ : MvPolynomial (τ × σ) L) :
    map i (aeval (fun q : τ × σ => ∑ e, C (H e q.2) * X (q.1, e)) Ψ) =
      aeval (fun q : τ × σ => ∑ e, C (i (H e q.2)) * X (q.1, e)) (map i Ψ) := by
  have h : (map i).comp (aeval fun q : τ × σ => ∑ e, C (H e q.2) * X (q.1, e)).toRingHom =
      (aeval fun q : τ × σ => ∑ e, C (i (H e q.2)) * X (q.1, e)).toRingHom.comp (map i) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro q
      simp
  exact DFunLike.congr_fun h Ψ

theorem homogeneous_aeval_linear_forms {σ τ ε R : Type} [Fintype ε] [CommRing R] (H : ε → σ → R)
    {Ψ : MvPolynomial (τ × σ) R} {D : ℕ} (hΨ : Ψ.IsHomogeneous D) :
    (aeval (fun q : τ × σ => ∑ e, C (H e q.2) * X (q.1, e)) Ψ).IsHomogeneous D := by
  have h1 := hΨ.eval₂ (C : R →+* MvPolynomial (τ × ε) R) (fun q : τ × σ => ∑ e, C (H e q.2) * X (q.1, e))
    (fun r => isHomogeneous_C _ r)
    (fun q => IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_C_mul_X _ _)
  rw [one_mul] at h1
  rwa [aeval_def, algebraMap_eq]

theorem inverse_linear_substitution_ne_zero {τ : Type} {g : ℕ} {Λ : Matrix (Fin g) (Fin g) ℂ} (hΛ : IsUnit Λ.det)
    {Ψ : MvPolynomial (τ × Fin g) ℂ} (hΨ : Ψ ≠ 0) :
    aeval (fun q : τ × Fin g => ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l)) Ψ ≠ 0 := by
  intro h0
  apply hΨ
  have hcomp : (aeval fun q : τ × Fin g => ∑ l, C (Λ l q.2) * X (q.1, l)).comp
      (aeval fun q : τ × Fin g => ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l)) = AlgHom.id ℂ _ := by
    ext q
    simp only [AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, AlgHom.id_apply, algebraMap_eq]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have h1 : ∀ l', ∑ l, Λ⁻¹ l q.2 * Λ l' l = (Λ * Λ⁻¹) l' q.2 := fun l' => by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    simp_rw [h1, Matrix.mul_nonsing_inv _ hΛ, Matrix.one_apply]
    simp
  have := congrArg (fun p => (aeval fun q : τ × Fin g => ∑ l, C (Λ l q.2) * X (q.1, l)) p) h0
  simp only [map_zero] at this
  rw [← AlgHom.comp_apply, hcomp, AlgHom.id_apply] at this
  exact this

end Algebra

variable {g M : ℕ}

theorem matrix_relation_of_row_factorization {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] (i : L →+* ℂ)
    {H : rank_condition_space g M → Fin g → L} {Λ : Matrix (Fin g) (Fin g) ℂ}
    (h_loc_14348 : ∀ e, period_polynomial_coordinate τ e = (i ∘ H e) ᵥ* Λ) (E : Fin g → rank_condition_space g M) :
    theta_matrix_value M τ (Subtype.val ∘ E) = Λ.det * i (Matrix.of fun a l => H (E a) l).det := by
  have h1 : (Matrix.of fun a j => theta_partial_derivative {j} M τ 0 ((Subtype.val ∘ E) a)) =
      (i.mapMatrix (Matrix.of fun a l => H (E a) l)) * Λ := by
    ext a l
    have h2 := congrFun (h_loc_14348 (E a)) l
    simp only [period_polynomial_coordinate] at h2
    simp [Matrix.mul_apply, h2, Matrix.vecMul, dotProduct]
  rw [theta_matrix_value, h1, Matrix.det_mul, ← RingHom.map_det, mul_comm]

def theta_table_size (g M D m : ℕ) : ℕ :=
  Nat.card ((Fin m → Fin (4 * g ^ 4) × rank_condition_space g M → Fin (D + 1)) ×
    ((Fin (4 * g ^ 4) → Der_100 g M × Der_100 g M) ×
      (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → rank_condition_space g M) × Fin g)))

theorem le_add_mul_of_coeff_le {σ : Type} (d : σ →₀ ℕ) (p : σ) : d p ≤ Finsupp.weight 1 d := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases hp : p ∈ d.support
  · exact le_trans (by simp) (Finset.single_le_sum (f := fun i => d i • (1 : σ → ℕ) i)
      (fun _ _ => Nat.zero_le _) hp)
  · have h0 : d p = 0 := by simpa using hp
    simp [h0]

def rank_condition_polynomial {s : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → rank_condition_space g M)
    (p : Fin s × rank_condition_space g M) : MvPolynomial (Fin s × Fin g) ℂ :=
  ∑ j, if E j = p.2 then rename (fun l => (p.1, l)) (theta_coordinate_polynomial τ (E, j)) else 0

def rank_condition_index_1 {s m D : ℕ} {S : Type} (v : S → Fin D → Fin s × rank_condition_space g M) (μs : Fin m → S)
    (F : Fin m → Fin D → Fin g) (E : Fin g → rank_condition_space g M) (u : Fin (m * D)) :
    Fin s × (Fin g → rank_condition_space g M) × Fin g :=
  ((v (μs (finProdFinEquiv.symm u).1) (finProdFinEquiv.symm u).2).1, E,
    F (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2)

theorem theta_value_polynomial_relations (hP : tensor_evaluation_renamed_product) {s m D : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (hh : Der_100 g M × Der_100 g M → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ)
    (h_loc_12741 : ∀ c P, hh c P = theta_polynomial_value τ c P) (c : Fin s → Der_100 g M × Der_100 g M)
    {S : Type} [Fintype S] (a : S → ℂ) (v : S → Fin D → Fin s × rank_condition_space g M)
    (E : Fin g → rank_condition_space g M) :
    tensor_evaluation_functional hh c (aeval (rank_condition_polynomial τ E) ((∑ μ, C (a μ) * ∏ t, X (v μ t)) ^ m)) =
      ∑ μs : Fin m → S, ∑ F : Fin m → Fin D → Fin g, (∏ r, a (μs r)) *
        if ∀ r t, E (F r t) = (v (μs r) t).2 then theta_derivative_coefficient τ (c, rank_condition_index_1 v μs F E) else 0 := by
  classical
  rw [← Fin.prod_const, Fintype.prod_sum]
  simp only [map_sum, map_prod, map_mul, aeval_C, aeval_X, algebraMap_eq, rank_condition_polynomial]
  refine Finset.sum_congr rfl fun μs _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  simp_rw [Fintype.prod_sum, prod_prod_ite_zero]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [C_mul', map_smul, smul_eq_mul]
  by_cases hF : ∀ r t, E (F r t) = (v (μs r) t).2
  · rw [ite_eq_left hF, ite_eq_left hF]
    congr 1
    rw [← Fintype.prod_prod_type']
    rw [show (∏ x : Fin m × Fin D, rename (fun l => ((v (μs x.1) x.2).1, l)) (theta_coordinate_polynomial τ (E, F x.1 x.2))) =
        ∏ u : Fin (m * D), rename (fun l => ((rank_condition_index_1 v μs F E u).1, l))
          (theta_coordinate_polynomial τ (rank_condition_index_1 v μs F E u).2) from
      (Equiv.prod_comp finProdFinEquiv.symm
        (fun x : Fin m × Fin D => rename (fun l => ((v (μs x.1) x.2).1, l)) (theta_coordinate_polynomial τ (E, F x.1 x.2)))).symm]
    rw [hP]
    simp only [theta_derivative_coefficient, h_loc_12741]
  · rw [ite_eq_right hF, ite_eq_right hF, map_zero]

theorem siegel_period_matrix_substitution (hL : polynomial_degree_constraint) (hS : nonvanishing_on_product_of_separating_family) (hP : tensor_evaluation_renamed_product)
    (hC : determinant_twisted_substitution_identity)
    {n' D m : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {L : Type} [Field L] [NumberField L]
    (i : L →+* ℂ) (H : rank_condition_space g M → Fin g → L) (Λ : Matrix (Fin g) (Fin g) ℂ)
    (h_loc_14348 : ∀ e, period_polynomial_coordinate τ e = (i ∘ H e) ᵥ* Λ)
    (hD0 : (fun E : Fin g → rank_condition_space g M => theta_matrix_value M τ (Subtype.val ∘ E)) ≠ 0)
    (Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) L) (hΨ : Ψ ≠ 0) (hhom : Ψ.IsHomogeneous D)
    (exists_weighted_homogeneous_monic_relation : m * D ≤ n')
    (hsep : ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 → P.totalDegree ≤ n' →
      ∃ c : Der_100 g M × Der_100 g M, theta_polynomial_value τ c P ≠ 0) {h_loc_6597 : ℝ}
    (h_loc_19600 : ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : _ → L'),
      i'.comp (algebraMap L L') = i ∧
        embedded_coordinate_condition i' (theta_derivative_coefficient (M := M) (s := 4 * g ^ 4) (D := m * D) τ) w ∧ relative_height L w ≤ h_loc_6597) :
    (m * D : ℝ) * logHeight (fun E : Fin g → rank_condition_space g M => (Matrix.of fun a l => H (E a) l).det) ≤
      finrank ℚ L * Real.log (theta_table_size g M D m) +
        m * coeffHeight_1 (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
          MvPolynomial (Fin (4 * g ^ 4) × rank_condition_space g M) L) + h_loc_6597 := by
  classical
  obtain ⟨L', _, _, _, i', W, hi', ⟨κ', hκ'⟩, hW⟩ := h_loc_19600
  set w : (Fin g → rank_condition_space g M) → L := fun E => (Matrix.of fun a l => H (E a) l).det with hw
  set ψ : MvPolynomial (Fin (4 * g ^ 4) × rank_condition_space g M) L :=
    aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ with hψ
  have hgd : ∀ E, theta_matrix_value M τ (Subtype.val ∘ E) = Λ.det * i (w E) := matrix_relation_of_row_factorization i h_loc_14348
  obtain ⟨E₀, h_loc_16118⟩ := Function.ne_iff.mp hD0
  have h_ne_zero_84 : Λ.det * i (w E₀) ≠ 0 := by rw [← hgd]; exact h_loc_16118
  have h_le_3902 : Λ.det ≠ 0 := left_ne_zero_of_mul h_ne_zero_84
  have hΛ : IsUnit Λ.det := isUnit_iff_ne_zero.mpr h_le_3902
  have hw0 : w E₀ ≠ 0 := fun h => h_ne_zero_84 (by rw [h, map_zero, mul_zero])
  let hh : Der_100 g M × Der_100 g M → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ :=
    fun c => IsLinearMap.mk' (theta_polynomial_value τ c) (hL g M τ c hτ)
  have h_loc_12741 : ∀ c P, hh c P = theta_polynomial_value τ c P := fun _ _ => rfl
  set h_loc_7724 := aeval (fun q : Fin (4 * g ^ 4) × Fin g => ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l)) (map i Ψ) with h_loc_20096
  have h_ne_zero_908 : h_loc_7724 ≠ 0 := inverse_linear_substitution_ne_zero hΛ ((map_ne_zero_iff _ (map_injective i i.injective)).mpr hΨ)
  have h_loc_15502 : h_loc_7724.IsHomogeneous D := homogeneous_aeval_linear_forms (fun l j => Λ⁻¹ l j) (hhom.map i)
  obtain ⟨c, hc⟩ := hS g (4 * g ^ 4) n' _ hh (fun P hP0 h_loc_13041 => by simpa [h_loc_12741] using hsep P hP0 h_loc_13041) (h_loc_7724 ^ m)
    (pow_ne_zero _ h_ne_zero_908) (by
      have h1 := (h_loc_15502.pow m).totalDegree_le
      have h2 : D * m = m * D := mul_comm _ _
      omega)
  set σ := tensor_evaluation_functional hh c (h_loc_7724 ^ m) with hσ
  have h_integrable_56 : ψ.IsHomogeneous D := homogeneous_aeval_linear_forms H hhom
  obtain ⟨v, wed_100⟩ := exists_words_of_homogeneous_support h_integrable_56
  have hX : ∀ μ : ψ.support,
      ∏ t, (X (v μ t) : MvPolynomial (Fin (4 * g ^ 4) × rank_condition_space g M) ℂ) = monomial μ.val 1 := by
    intro μ
    rw [← wed_100 μ, monomial_sum_one]
    rfl
  have h_loc_9247 : map i ψ = ∑ μ : ψ.support, C (i (ψ.coeff μ)) * ∏ t, X (v μ t) := by
    conv_lhs => rw [ψ.as_sum]
    rw [map_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_monomial, hX, C_mul_monomial, mul_one]
  have hsub : ∀ E : Fin g → rank_condition_space g M,
      aeval (rank_condition_polynomial τ E) (map i ψ) = C (theta_matrix_value M τ (Subtype.val ∘ E) ^ D) * h_loc_7724 := by
    intro E
    have h1 := hC g (4 * g ^ 4) D (rank_condition_space g M) (fun e => i ∘ H e) Λ E (map i Ψ) hΛ (hhom.map i)
    have h2 : (Matrix.of fun a => (i ∘ H (E a)) ᵥ* Λ) = Matrix.of fun a => period_polynomial_coordinate τ (E a) := by
      ext a l
      simp [h_loc_14348]
    rw [h2] at h1
    rw [hψ, map_aeval_linear_substitution]
    exact h1
  have local_valuation_transfer_of_variable_family : ∀ E, theta_matrix_value M τ (Subtype.val ∘ E) ^ (D * m) * σ =
      ∑ μs : Fin m → ψ.support, ∑ F : Fin m → Fin D → Fin g, (∏ r, i (ψ.coeff (μs r))) *
        if ∀ r t, E (F r t) = (v (μs r) t).2 then theta_derivative_coefficient τ (c, rank_condition_index_1 v μs F E) else 0 := by
    intro E
    have h1 : tensor_evaluation_functional hh c (aeval (rank_condition_polynomial τ E) ((map i ψ) ^ m)) =
        theta_matrix_value M τ (Subtype.val ∘ E) ^ (D * m) * σ := by
      rw [map_pow, hsub E, mul_pow, ← map_pow, ← pow_mul, C_mul', map_smul, smul_eq_mul]
    rw [← h1, h_loc_9247]
    exact theta_value_polynomial_relations hP τ hh h_loc_12741 c (fun μ : ψ.support => i (ψ.coeff μ)) v E
  let B : (Fin g → rank_condition_space g M) → L' := fun E =>
    ∑ μs : Fin m → ψ.support, ∑ F : Fin m → Fin D → Fin g,
    if ∀ r t, E (F r t) = (v (μs r) t).2 then
      (∏ r, algebraMap L L' (ψ.coeff (μs r))) * W (c, rank_condition_index_1 v μs F E) else 0
  have h_loc_1265 : ∀ a : L, i' (algebraMap L L' a) = i a := fun a => by rw [← hi']; rfl
  have hB : ∀ E, theta_matrix_value M τ (Subtype.val ∘ E) ^ (D * m) * σ = κ' * i' (B E) := by
    intro E
    rw [local_valuation_transfer_of_variable_family E, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μs _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : ∀ r t, E (F r t) = (v (μs r) t).2
    · rw [ite_eq_left hF, ite_eq_left hF, map_mul, map_prod, hκ']
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, h_loc_1265]
      ring
    · rw [ite_eq_right hF, ite_eq_right hF, map_zero, mul_zero, mul_zero]
  let u : (Fin g → rank_condition_space g M) → L' := fun E => algebraMap L L' (w E) ^ (D * m)
  have h_le_6533 : σ ≠ 0 := hc
  have hu : ∀ E, i' (u E) = (κ' / (Λ.det ^ (D * m) * σ)) * i' (B E) := by
    intro E
    have h1 := hB E
    rw [hgd E, mul_pow] at h1
    simp only [u, map_pow, h_loc_1265]
    field_simp
    linear_combination h1
  have hu0 : u ≠ 0 := fun h => pow_ne_zero _ ((map_ne_zero _).mpr hw0) (congrFun h E₀)
  have h_loc_16671 := log_height_eq_of_proportional i' hu0 hu
  have hu' : logHeight u = ((D * m : ℕ) : ℝ) * (finrank L L' * logHeight w) := by
    have h1 : u = (algebraMap L L' ∘ w) ^ (D * m) := by
      funext E
      rfl
    rw [h1, logHeight_pow, w_arith.AnalyticHypotheses.log_height_base_change_1]
  let A : (Fin g → rank_condition_space g M) × ((Fin m → ψ.support) × ((Fin (4 * g ^ 4) →
      Der_100 g M × Der_100 g M) ×
      (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → rank_condition_space g M) ×
        Fin g))) → L' := fun p =>
    if p.2.2 ∈ (Finset.univ.filter fun F : Fin m → Fin D → Fin g =>
        ∀ r t, p.1 (F r t) = (v (p.2.1 r) t).2).image
      (fun F => (c, rank_condition_index_1 v p.2.1 F p.1)) then 1 else 0
  let x : (Fin m → ψ.support) × ((Fin (4 * g ^ 4) → Der_100 g M × Der_100 g M) ×
      (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → rank_condition_space g M) × Fin g)) → L' :=
    fun z => (∏ r, algebraMap L L' (ψ.coeff (z.1 r))) * W z.2
  have hBA : B = fun E => ∑ z, A (E, z) * x z := by
    funext E
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μs _ => ?_
    simp only [A, x, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image ?_, Finset.sum_filter]
    intro F₁ _ F₂ _ h
    funext r t
    have h1 := congrFun (congrArg Prod.snd h) (finProdFinEquiv (r, t))
    simpa [rank_condition_index_1] using h1
  have h_loc_7099 : logHeight A = 0 := log_height_zero_one fun p => by
    simp only [A]
    split_ifs <;> simp
  have coefficient_linear_map_3 := logHeight_linearMap_apply_le A x
  rw [← hBA, h_loc_7099, add_zero] at coefficient_linear_map_3
  have hx : logHeight x ≤ m * (finrank L L' * coeffHeight_1 ψ) + logHeight W := by
    have h1 : logHeight x ≤ _ := log_height_pairwise_mul_le (fun μs : Fin m → ψ.support =>
      ∏ r, algebraMap L L' (ψ.coeff (μs r))) W
    have h2 : logHeight (fun μs : Fin m → ψ.support => ∏ r, algebraMap L L' (ψ.coeff (μs r))) ≤
        m * logHeight (algebraMap L L' ∘ fun μ : ψ.support => ψ.coeff μ) :=
      log_height_products_le (algebraMap L L' ∘ fun μ : ψ.support => ψ.coeff μ) m
    have h3 := w_arith.AnalyticHypotheses.log_height_base_change_1 (L' := L') (fun μ : ψ.support => ψ.coeff μ)
    have h4 : coeffHeight_1 ψ = logHeight fun μ : ψ.support => ψ.coeff μ := rfl
    rw [h3, ← h4] at h2
    linarith
  have hcard : Nat.card ((Fin m → ψ.support) × ((Fin (4 * g ^ 4) → Der_100 g M × Der_100 g M) ×
      (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → rank_condition_space g M) × Fin g))) ≤ theta_table_size g M D m := by
    let enc : ψ.support → Fin (4 * g ^ 4) × rank_condition_space g M → Fin (D + 1) := fun μ p =>
      ⟨μ.val p, Nat.lt_succ_of_le ((le_add_mul_of_coeff_le μ.val p).trans (h_integrable_56 (mem_support_iff.mp μ.prop)).le)⟩
    have h_le_2274 : Function.Injective enc := by
      intro μ₁ μ₂ h
      apply Subtype.ext
      ext p
      exact congrArg Fin.val (congrFun h p)
    refine Nat.card_le_card_of_injective (fun z => (fun r => enc (z.1 r), z.2)) ?_
    intro z₁ z₂ h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext (funext fun r => h_le_2274 (congrFun h.1 r)) h.2
  have h_loc_24420 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have hlo_166 : (totalWeight L' : ℝ) = finrank ℚ L * finrank L L' := by
    rw [totalWeight_eq_finrank, ← Module.finrank_mul_finrank ℚ L L']
    push_cast
    ring
  have h_loc_21374 : Real.log (Nat.card ((Fin m → ψ.support) × ((Fin (4 * g ^ 4) → Der_100 g M ×
      Der_100 g M) × (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → rank_condition_space g M) × Fin g)))) ≤
        Real.log (theta_table_size g M D m) := by
    rcases Nat.eq_zero_or_pos (Nat.card ((Fin m → ψ.support) × ((Fin (4 * g ^ 4) → Der_100 g M ×
        Der_100 g M) × (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → rank_condition_space g M) × Fin g))))
      with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcard)
  have hWr : logHeight W = finrank L L' * relative_height L W := by
    unfold relative_height
    field_simp
  have h5 : (finrank L L' : ℝ) * ((m * D : ℝ) * logHeight w) ≤ finrank L L' * (finrank ℚ L *
      Real.log (Nat.card ((Fin m → ψ.support) × ((Fin (4 * g ^ 4) → Der_100 g M × Der_100 g M) ×
        (Fin (m * D) → Fin (4 * g ^ 4) × (Fin g → rank_condition_space g M) × Fin g)))) +
        m * coeffHeight_1 ψ + relative_height L W) := by
    have h1 := coefficient_linear_map_3.trans (add_le_add le_rfl hx)
    rw [← h_loc_16671, hu', hlo_166, hWr] at h1
    push_cast at h1
    linarith
  have abv_100 := le_of_mul_le_mul_left h5 h_loc_24420
  have h7 := mul_le_mul_of_nonneg_left h_loc_21374 (Nat.cast_nonneg (finrank ℚ L))
  linarith


end w_arith.AbelianHeights_1.GradedOperatorExpansion.skolem_bound_condition
