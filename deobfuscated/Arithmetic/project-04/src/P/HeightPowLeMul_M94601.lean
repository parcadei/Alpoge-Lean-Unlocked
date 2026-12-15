module
public import P.PolynomialBoundOfParts_M94020

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open MvPolynomial NumberField Module w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open w_arith.V (eval_nested_mv_polynomial)

namespace ArithmeticPolynomials_11

variable {F : Type} [Field F] [NumberField F]

theorem commutator_map_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  simp [lie_hom_of_commutator, NumberField.house]

theorem lie_hom_nat_cast (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (n : ℕ) : lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n := by
  simpa using ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem commutator_height_one (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  simpa [derivation_finset_prod] using lie_hom_nat_cast (F := F) exists_bihomogeneous_coordinates 1

theorem lie_hom_sum (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    lie_hom_of_commutator (∏ i ∈ s, g i) ≤ ∑ i ∈ s, lie_hom_of_commutator (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commutator_height_one exists_bihomogeneous_coordinates]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((exists_bihomogeneous_coordinates F).2 (g a) (∏ i ∈ s, g i)).1]

theorem height_pow_le_mul (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x : 𝓞 F) (n : ℕ) : lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x := by
  simpa using lie_hom_sum exists_bihomogeneous_coordinates (Finset.range n) (fun _ => x)

theorem monomial_bound_of_degree (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, lie_hom_of_commutator (y j) ≤ B) : lie_hom_of_commutator (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (lie_hom_sum exists_bihomogeneous_coordinates _ _).trans (Finset.sum_le_sum fun j _ =>
    (height_pow_le_mul exists_bihomogeneous_coordinates _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem height_sum_le_add_card (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, lie_hom_of_commutator (g i) ≤ B) : lie_hom_of_commutator (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commutator_map_zero, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((exists_bihomogeneous_coordinates F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (lie_hom_of_commutator (g a)) (lie_hom_of_commutator (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem integral_matrix_estimate_1 (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, lie_hom_of_commutator (A i j) ≤ B) :
    lie_hom_of_commutator A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have h_loc_5629 : ∀ π : Equiv.Perm μ, lie_hom_of_commutator (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hp : lie_hom_of_commutator (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (lie_hom_sum exists_bihomogeneous_coordinates _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((exists_bihomogeneous_coordinates F).2 _ 0).2.2.1]
  refine (height_sum_le_add_card exists_bihomogeneous_coordinates _ _ (by positivity) fun π _ => h_loc_5629 π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

theorem coeff_sub_bound (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, lie_hom_of_commutator (P.coeff m) ≤ A) (hQ : ∀ m, lie_hom_of_commutator (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    lie_hom_of_commutator ((P - Q).coeff m) ≤ max A B + 1 := by
  rw [coeff_sub, sub_eq_add_neg]
  have h := ((exists_bihomogeneous_coordinates F).2 (P.coeff m) (-Q.coeff m)).2.1
  rw [((exists_bihomogeneous_coordinates F).2 (Q.coeff m) 0).2.2.1] at h
  linarith [max_le_max (hP m) (hQ m)]

theorem coeff_height_add_le (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, lie_hom_of_commutator (P.coeff m) ≤ A) (hQ : ∀ m, lie_hom_of_commutator (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    lie_hom_of_commutator ((P + Q).coeff m) ≤ max A B + 1 := by
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
  linarith [((exists_bihomogeneous_coordinates F).2 (P.coeff m) (Q.coeff m)).2.1, max_le_max (hP m) (hQ m)]

theorem coeff_variable_mul_bound {ι : Type} {P : MvPolynomial ι (𝓞 F)} {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ m, lie_hom_of_commutator (P.coeff m) ≤ A) (s : ι) (m : ι →₀ ℕ) : lie_hom_of_commutator ((X s * P).coeff m) ≤ A := by
  classical
  rw [coeff_X_mul']
  split_ifs
  · exact hP _
  · rwa [commutator_map_zero]

theorem rename_coeff_le {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) {P : MvPolynomial ι (𝓞 F)} {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ m, lie_hom_of_commutator (P.coeff m) ≤ A) (m : κ →₀ ℕ) : lie_hom_of_commutator ((rename f P).coeff m) ≤ A := by
  by_cases h : ∃ u, Finsupp.mapDomain f u = m
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · rw [coeff_rename_eq_zero f P m fun u hu => (h ⟨u, hu⟩).elim, commutator_map_zero]
    exact hA

theorem monomial_one_coeff_nonpos (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {ι : Type} (s m : ι →₀ ℕ) :
    lie_hom_of_commutator ((monomial s (1 : 𝓞 F)).coeff m) ≤ 0 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · rw [commutator_height_one exists_bihomogeneous_coordinates]
  · rw [commutator_map_zero]

theorem variable_coeff_height_nonpos (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {ι : Type} (s : ι) (m : ι →₀ ℕ) : lie_hom_of_commutator ((X s : MvPolynomial ι (𝓞 F)).coeff m) ≤ 0 := by
  have h := X_pow_eq_monomial (R := 𝓞 F) (n := s) (e := 1)
  rw [pow_one] at h
  rw [h]
  exact monomial_one_coeff_nonpos exists_bihomogeneous_coordinates _ m


theorem coeff_height_substitution_le (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {α β σ μ : Type} (den : MvPolynomial α (𝓞 F))
    (num : β → MvPolynomial α (𝓞 F)) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hden : ∀ m, lie_hom_of_commutator (den.coeff m) ≤ B) (hnum : ∀ l m, lie_hom_of_commutator ((num l).coeff m) ≤ B) (q : β ⊕ Bool ⊕ μ × μ)
    (m : parameter_index_type α β μ →₀ ℕ) : lie_hom_of_commutator ((auxiliary_relation_polynomial den num e u a E mon q).coeff m) ≤ B + 2 := by
  have hinj : Function.Injective (Sum.inl ∘ Sum.inl : α → parameter_index_type α β μ) :=
    Sum.inl_injective.comp Sum.inl_injective
  rcases q with l | s | ⟨b, i⟩
  · have h := coeff_sub_bound exists_bihomogeneous_coordinates (P := rename (Sum.inl ∘ Sum.inl) den * X (Sum.inl (Sum.inr l)))
      (fun m => by rw [mul_comm]; exact coeff_variable_mul_bound hB (rename_coeff_le hinj hB hden) _ m)
      (rename_coeff_le hinj hB (hnum l)) m
    rw [max_self] at h
    simp only [auxiliary_relation_polynomial]
    linarith
  · cases s
    · have h := coeff_sub_bound exists_bihomogeneous_coordinates (variable_coeff_height_nonpos (F := F) exists_bihomogeneous_coordinates (Sum.inr (Sum.inl 1)))
        (coeff_variable_mul_bound hB (rename_coeff_le hinj hB hden) (Sum.inr (Sum.inl 0))) m
      rw [max_eq_right hB] at h
      simp only [auxiliary_relation_polynomial]
      linarith
    · have h := coeff_sub_bound exists_bihomogeneous_coordinates (variable_coeff_height_nonpos (F := F) exists_bihomogeneous_coordinates (Sum.inr (Sum.inl 2)))
        (monomial_one_coeff_nonpos (F := F) exists_bihomogeneous_coordinates
          ((Finsupp.single (Sum.inl (Sum.inl u)) a) + Finsupp.single (Sum.inr (Sum.inl 1)) E)) m
      rw [max_self] at h
      simp only [auxiliary_relation_polynomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      linarith
  · have h := coeff_sub_bound exists_bihomogeneous_coordinates (variable_coeff_height_nonpos (F := F) exists_bihomogeneous_coordinates (Sum.inr (Sum.inr (Sum.inr (b, i, true)))))
      (coeff_height_add_le exists_bihomogeneous_coordinates (coeff_variable_mul_bound le_rfl (monomial_one_coeff_nonpos (F := F) exists_bihomogeneous_coordinates
          (Finsupp.mapDomain (Sum.inl ∘ Sum.inl ∘ e) (mon i))) (Sum.inr (Sum.inr (Sum.inl b))))
        (coeff_variable_mul_bound le_rfl (variable_coeff_height_nonpos (F := F) exists_bihomogeneous_coordinates (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))
          (Sum.inr (Sum.inl 3)))) m
    simp only [auxiliary_relation_polynomial, rename_monomial]
    refine h.trans ?_
    have : max (0 : ℝ) (max 0 0 + 1) + 1 = 2 := by norm_num
    linarith

theorem total_degree_substitution_le {α β σ μ R : Type} [CommRing R] [Nontrivial R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {N D : ℕ}
    (hden : den.totalDegree ≤ N) (hnum : ∀ l, (num l).totalDegree ≤ N) (h_monic_17 : ∀ i, Finsupp.degree (mon i) ≤ D)
    (q : β ⊕ Bool ⊕ μ × μ) : (auxiliary_relation_polynomial den num e u a E mon q).totalDegree ≤ N + a + E + D + 2 := by
  rcases q with l | s | ⟨b, i⟩
  · simp only [auxiliary_relation_polynomial]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → parameter_index_type α β μ) den).trans hden
      omega
    · have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → parameter_index_type α β μ) (num l)).trans (hnum l)
      omega
  · cases s
    · simp only [auxiliary_relation_polynomial]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → parameter_index_type α β μ) den).trans hden
      omega
    · simp only [auxiliary_relation_polynomial]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X_pow, totalDegree_X_pow]
      omega
  · simp only [auxiliary_relation_polynomial]
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))
    · rw [totalDegree_X]
      have h1 := (totalDegree_rename_le (Sum.inl ∘ Sum.inl ∘ e : σ → parameter_index_type α β μ) (monomial (mon i) (1 : R))).trans
        (totalDegree_monomial_le (mon i) 1)
      have h2 : ((mon i).sum fun _ => id) = Finsupp.degree (mon i) := by
        rw [Finsupp.degree_apply]
        rfl
      have := h_monic_17 i
      omega
    · rw [totalDegree_X, totalDegree_X]
      omega

end ArithmeticPolynomials_11

open ArithmeticPolynomials_11 in
theorem number_field_polynomial_criterion_18 : auxiliary_coefficient_bound_of_parts := by
  intro exists_bihomogeneous_coordinates short bound finite_embedding_card_bound h_arg_1878 γ α β σ _ _ _ den num e u k d a E μ _ _ mon r hr
  obtain ⟨BoundedProjectionData, hCs⟩ := short d μ
  obtain ⟨finite_size_condition_1, hCB⟩ := finite_embedding_card_bound d
  obtain ⟨Non_101, h_loc_1758⟩ := bound γ α den
  choose bounded_range_condition h_le_7275 using fun l => bound γ α (num l)
  set N : ℕ := Non_101 + ∑ l, bounded_range_condition l
  have h_le_3746 : Non_101 ≤ N := Nat.le_add_right _ _
  have h_le_1025 : ∀ l, bounded_range_condition l ≤ N := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
  set auxiliary_matrix_minor : ℕ := ∑ i, Finsupp.degree (mon i)
  have h_le_7519 : ∀ i, Finsupp.degree (mon i) ≤ auxiliary_matrix_minor := fun i =>
    Finset.single_le_sum (f := fun i => Finsupp.degree (mon i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set K : ℝ := k + 1 with hK
  set W : ℝ := r + auxiliary_matrix_minor * k + |BoundedProjectionData| + 1 with hW
  set cG : ℝ := N * K + |finite_size_condition_1| with combine_polynomial_atlases
  set cm : ℝ := W + |BoundedProjectionData| with commute_adjoin_of_commute_pow
  set continuous_at_det_real : ℝ := Fintype.card μ * cm + (Fintype.card μ).factorial with h_loc_16047
  set C : ℝ := k + N * K + (d * (N * K) + |finite_size_condition_1|) + cG + (a * k + E * cG) + 2 * W + cm + continuous_at_det_real + (d + 1) * |finite_size_condition_1| +
    (N + 2) + ((N + a + E + auxiliary_matrix_minor + 2 : ℕ) : ℝ) + |BoundedProjectionData| with hC
  have h_loc_19225 := abs_nonneg finite_size_condition_1
  have h_le_5865 := abs_nonneg BoundedProjectionData
  have n1 : 0 ≤ (k : ℝ) := by positivity
  have power_growth_estimate_of_le_pow : 0 ≤ (N : ℝ) * K := by positivity
  have polynomial_bound_by_sixth_power : 0 ≤ (d : ℝ) * (N * K) := by positivity
  have eight_mul_sq_le_add_three_cube : 0 ≤ cG := by rw [combine_polynomial_atlases]; positivity
  have mixed_sum_le_cube : 0 ≤ (a : ℝ) * k + E * cG := by positivity
  have triple_mul_le_cube : 0 ≤ W := by
    have : 0 ≤ (auxiliary_matrix_minor : ℝ) * k := by positivity
    linarith
  have continuity_condition_9 : 0 ≤ cm := by linarith
  have h_ne_zero_678 : 0 ≤ continuous_at_det_real := by rw [h_loc_16047]; positivity
  have h_le_1824 : 0 ≤ ((d : ℝ) + 1) * |finite_size_condition_1| := by positivity
  have h_le_14 : 0 ≤ ((N + a + E + auxiliary_matrix_minor + 2 : ℕ) : ℝ) := by positivity
  have analytic_geometry : 0 ≤ C := by linarith
  refine ⟨C, analytic_geometry, ?_⟩
  intro F _ _ hd ρ J c z τ M hρ h_le_5827 hP hrel
  have h_le_1291 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have h_loc_7538 : 1 ≤ ρ * J := h_le_1291.trans hP.discr
  have h_loc_16021 : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have h_le_3078 : ρ * J ≤ J := mul_le_of_le_one_left h_loc_16021.le h_le_5827
  have hJ1 : 1 ≤ J := by linarith
  have h_le_323 : number_field_log_bound F ≤ J := hP.discr.trans h_le_3078
  have h_le_3681 : ∀ c' : ℝ, c' ≤ C → c' * J ≤ C * J := fun c' h => mul_le_mul_of_nonneg_right h h_loc_16021.le
  have h_loc_12468 : 0 ≤ (k : ℝ) * J := by positivity
  have h_loc_11169 : K * J = k * J + J := by rw [hK]; ring
  have hz : ∀ l, lie_hom_of_commutator (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 h_loc_16021.le)
  have h_le_8713 : ∀ g, lie_hom_of_commutator (c g) ≤ K * J := fun g => by linarith [hP.small g]
  have hlo_158 : ∀ l, lie_hom_of_commutator (z l) ≤ K * J := fun l => by linarith [hz l]
  have h_le_3088 : finite_size_condition_1 * number_field_log_bound F ≤ |finite_size_condition_1| * J :=
    (mul_le_mul_of_nonneg_right (le_abs_self finite_size_condition_1) (by linarith)).trans (mul_le_mul_of_nonneg_left h_le_323 h_loc_19225)
  have h_le_5154 : BoundedProjectionData * number_field_log_bound F ≤ |BoundedProjectionData| * number_field_log_bound F := mul_le_mul_of_nonneg_right (le_abs_self BoundedProjectionData) (by linarith)
  have h_le_1484 : |BoundedProjectionData| * number_field_log_bound F ≤ |BoundedProjectionData| * J := mul_le_mul_of_nonneg_left h_le_323 h_le_5865
  set D := eval_nested_mv_polynomial c (z ∘ Sum.inl) den with h_arg_1973
  have h_le_3096 : lie_hom_of_commutator D ≤ N * K * J := by
    have h := (h_loc_1758.2 F c (K * J) (by linarith) h_le_8713).2 (z ∘ Sum.inl) fun l => hlo_158 _
    have : (Non_101 : ℝ) * (K * J) ≤ N * (K * J) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_3746) (by linarith)
    linarith
  obtain ⟨ζ, prime_measure_eq_1, hζ, hG, hnorm⟩ := hCB F hd D (lie_hom_of_commutator D) hP.det_den_ne_zero le_rfl
  have hlo_167 : lie_hom_of_commutator (ζ * D) ≤ cG * J := by rw [combine_polynomial_atlases]; linarith
  have h_loc_1129 : lie_hom_of_commutator ζ ≤ (d * (N * K) + |finite_size_condition_1|) * J := by
    have := mul_le_mul_of_nonneg_left h_le_3096 (Nat.cast_nonneg d)
    linarith
  set y : μ → 𝓞 F := fun i => (mon i).prod fun j m => z (.inl (e j)) ^ m
  have hy : ∀ i, lie_hom_of_commutator (y i) ≤ auxiliary_matrix_minor * k * J := fun i =>
    (monomial_bound_of_degree exists_bihomogeneous_coordinates (mon i) (fun j => z (.inl (e j))) fun j => hz _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_7519 i) (by positivity))
  set h_loc_21284 : ℝ := r * J + auxiliary_matrix_minor * k * J + |BoundedProjectionData| * number_field_log_bound F with h_loc_6197
  have h_mem_1104 : 0 < r * J := mul_pos hr h_loc_16021
  have h_le_5547 : 0 ≤ h_loc_21284 := by
    have : 0 ≤ (auxiliary_matrix_minor : ℝ) * k * J := by positivity
    have : 0 ≤ |BoundedProjectionData| * number_field_log_bound F := mul_nonneg h_le_5865 (by linarith)
    linarith
  set w : ℕ := ⌈Real.exp h_loc_21284⌉₊
  have h_le_5400 : 1 ≤ Real.exp h_loc_21284 := Real.one_le_exp h_le_5547
  have h_le_3704 : Real.exp h_loc_21284 ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast h_le_5400.trans h_le_3704
  have hw0 : 0 < w := hw1
  have h_loc_10126 : (0 : ℝ) < w := by exact_mod_cast hw0
  have h_le_692 : h_loc_21284 ≤ Real.log w := (Real.log_exp h_loc_21284).symm.le.trans (Real.log_le_log (Real.exp_pos _) h_le_3704)
  have h_le_6711 : Real.log w ≤ h_loc_21284 + 1 := by
    have h_loc_20890 : (w : ℝ) < Real.exp h_loc_21284 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (h_loc_21284 + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos h_loc_21284).le
      linarith
    exact (Real.log_le_log h_loc_10126 h2).trans (Real.log_exp _).le
  have h_le_1078 : Real.log w ≤ W * J := by
    rw [hW]
    linarith
  have h_loc_6227 : lie_hom_of_commutator (w : 𝓞 F) = Real.log w := by
    rw [lie_hom_nat_cast exists_bihomogeneous_coordinates]
    unfold derivation_finset_prod
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, dif_105, noe_100⟩ := hCs F hd y w (r * J) (auxiliary_matrix_minor * k * J) h_mem_1104.le hy (by linarith) hrel
  have h_le_4818 : ∀ b i, lie_hom_of_commutator (t b * y i + (w : 𝓞 F) * v b i) ≤ cm * J := fun b i => by
    rw [commute_adjoin_of_commute_pow]
    linarith [(noe_100 b i).1]
  have h_le_5982 : ∀ b, lie_hom_of_commutator (t b) ≤ 2 * W * J := fun b => by linarith [(noe_100 b b).2.1]
  have h_le_1850 : ∀ b i, lie_hom_of_commutator (v b i) ≤ 2 * W * J := fun b i => by linarith [(noe_100 b i).2.2]
  set x : parameter_index_type α β μ → 𝓞 F := Sum.elim z (Sum.elim ![ζ, ζ * D, z (.inl u) ^ a * (ζ * D) ^ E, (w : 𝓞 F)]
    (Sum.elim t fun p => if p.2.2 then t p.1 * y p.2.1 + (w : 𝓞 F) * v p.1 p.2.1 else v p.1 p.2.1))
  have exi_115 : ∀ g, eval (z ∘ Sum.inl) (specialize c g) = eval_nested_mv_polynomial c (z ∘ Sum.inl) g := fun g =>
    h_arg_1878 γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) g
  have hden : ∀ m, lie_hom_of_commutator ((specialize c den).coeff m) ≤ N * (ρ * J) := fun m =>
    ((h_loc_1758.2 F c (ρ * J) h_loc_7538 hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_3746) (by linarith))
  have hnum : ∀ l m, lie_hom_of_commutator ((specialize c (num l)).coeff m) ≤ N * (ρ * J) := fun l m =>
    (((h_le_7275 l).2 F c (ρ * J) h_loc_7538 hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_1025 l) (by linarith))
  refine ⟨x, w, fun l => rfl, ?_, rfl, rfl, rfl, hw0, prime_measure_eq_1, dif_105, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rintro (l | s | ⟨b, i⟩)
    · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
        rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
      show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl) (specialize c (num l)) = 0
      rw [exi_115, exi_115, hP.rel l, sub_self]
    · cases s
      · show eval x (X (Sum.inr (Sum.inl 1)) - X (Sum.inr (Sum.inl 0)) * rename (Sum.inl ∘ Sum.inl)
          (specialize c den)) = 0
        rw [map_sub, map_mul, eval_X, eval_X, eval_rename]
        show ζ * D - ζ * eval (z ∘ Sum.inl) (specialize c den) = 0
        rw [exi_115, ← h_arg_1973, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 2)) - X (Sum.inl (Sum.inl u)) ^ a * X (Sum.inr (Sum.inl 1)) ^ E) = 0
        rw [map_sub, map_mul, map_pow, map_pow, eval_X, eval_X, eval_X]
        exact sub_self _
    · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X (Sum.inr (Sum.inr (Sum.inl b))) *
        rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) + X (Sum.inr (Sum.inl 3)) *
          X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
      rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename, eval_monomial, one_mul]
      exact sub_self (t b * y i + (w : 𝓞 F) * v b i)
  ·
    rintro (l | i | b | ⟨b, i, s⟩)
    · exact (hz l).trans (h_le_3681 _ (by linarith))
    · fin_cases i
      · exact h_loc_1129.trans (h_le_3681 _ (by linarith))
      · exact hlo_167.trans (h_le_3681 _ (by linarith))
      · show lie_hom_of_commutator (z (.inl u) ^ a * (ζ * D) ^ E) ≤ C * J
        have h1 := ((exists_bihomogeneous_coordinates F).2 (z (.inl u) ^ a) ((ζ * D) ^ E)).1
        have h2 := (height_pow_le_mul exists_bihomogeneous_coordinates (z (.inl u)) a).trans (mul_le_mul_of_nonneg_left (hz (.inl u)) (Nat.cast_nonneg a))
        have h3 := (height_pow_le_mul exists_bihomogeneous_coordinates (ζ * D) E).trans (mul_le_mul_of_nonneg_left hlo_167 (Nat.cast_nonneg E))
        have h4 := h_le_3681 (a * k + E * cG) (by linarith)
        linarith
      · show lie_hom_of_commutator (w : 𝓞 F) ≤ C * J
        have := h_le_3681 (2 * W) (by linarith)
        linarith
    · show lie_hom_of_commutator (t b) ≤ C * J
      have := h_le_3681 (2 * W) (by linarith)
      linarith [h_le_5982 b]
    · cases s
      · show lie_hom_of_commutator (v b i) ≤ C * J
        have := h_le_3681 (2 * W) (by linarith)
        linarith [h_le_1850 b i]
      · exact (h_le_4818 b i).trans (h_le_3681 _ (by linarith))
  ·
    have := h_le_3681 W (by linarith)
    linarith
  ·
    intro b j
    show lie_hom_of_commutator (t b * y j + (w : 𝓞 F) * v b j) ≤ Real.log w - r * J / 2 + C * number_field_log_bound F
    have := mul_le_mul_of_nonneg_right (show |BoundedProjectionData| ≤ C by linarith) (show 0 ≤ number_field_log_bound F by linarith)
    linarith [(noe_100 b j).1]
  ·
    show (d : ℝ) * lie_hom_of_commutator (ζ * D) ≤ derivation_finset_prod (Algebra.norm ℤ (ζ * D)) + C * number_field_log_bound F
    have h1 := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg d)
    have h2 : ((d : ℝ) + 1) * finite_size_condition_1 * number_field_log_bound F ≤ ((d : ℝ) + 1) * |finite_size_condition_1| * number_field_log_bound F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self finite_size_condition_1) (by positivity)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (show ((d : ℝ) + 1) * |finite_size_condition_1| ≤ C by linarith) (show 0 ≤ number_field_log_bound F by linarith)
    linarith
  ·
    show lie_hom_of_commutator (ζ * D * D * (w : 𝓞 F) * (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det) ≤ C * J
    have h1 := ((exists_bihomogeneous_coordinates F).2 (ζ * D * D * (w : 𝓞 F)) (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det).1
    have h2 := ((exists_bihomogeneous_coordinates F).2 (ζ * D * D) (w : 𝓞 F)).1
    have h3 := ((exists_bihomogeneous_coordinates F).2 (ζ * D) D).1
    have h4 := integral_matrix_estimate_1 exists_bihomogeneous_coordinates (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j)
      (mul_nonneg continuity_condition_9 h_loc_16021.le) fun b j => h_le_4818 b j
    have h5 : (Fintype.card μ : ℝ) * (cm * J) + (Fintype.card μ).factorial ≤ continuous_at_det_real * J := by
      have : ((Fintype.card μ).factorial : ℝ) * 1 ≤ (Fintype.card μ).factorial * J :=
        mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg _)
      rw [h_loc_16047]
      linarith
    have abv_100 := h_le_3681 (cG + N * K + W + continuous_at_det_real) (by linarith)
    linarith
  ·
    intro q
    refine ⟨?_, fun m => ?_⟩
    · have h := total_degree_substitution_le (specialize c den) (fun l => specialize c (num l)) e u a E mon
        ((h_loc_1758.1 _ c).trans h_le_3746) (fun l => ((h_le_7275 l).1 _ c).trans (h_le_1025 l)) h_le_7519 q
      have h' : ((auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤
          ((N + a + E + auxiliary_matrix_minor + 2 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · have h := coeff_height_substitution_le exists_bihomogeneous_coordinates (specialize c den) (fun l => specialize c (num l)) e u a E mon
        (by positivity) hden hnum q m
      have h2 := mul_le_mul_of_nonneg_right (show (N : ℝ) + 2 ≤ C by linarith) (show 0 ≤ ρ * J by linarith)
      linarith

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
