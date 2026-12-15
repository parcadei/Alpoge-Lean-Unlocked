module
public import P.ExistsAlgClosedValuationExtension_M28047
public import P.ConstantDepthWeightFiltrationMono_M29971
public import P.UpInjective_M21827

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

namespace is_univariate_restriction

section prime_measure_data_1
variable {p : ℕ} {K : Type} [Field K] {ι : Type}

theorem universal_witt_coeff_zero (m : ℕ) (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : ι => m + 1) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
  try rfl

theorem lift_variable_eq_prime_power (m : ℕ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : ι => m + 1) ^ p ^ m := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, universal_witt_coeff_zero, Nat.add_sub_cancel]
  try rfl

variable [Fact p.Prime]

theorem prime_pow_mul_coordinate_weight (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * exists_monic_division_degree_bound (dep := fun _ : ι => m + 1) p (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : ι => m + 1)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, Nat.cast_pow, zero_add]
  rw [pow_succ]
  field_simp
  ring

theorem mem_weight_filtration_of_total_degree (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K F ∈ weight_filtration_1 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := MultivariatePolynomialCoefficients.exists_support_preimage_of_power_substitution
    (f := fun l => (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : ι => m + 1)) (e := fun _ => p ^ m)
    (fun l => lift_variable_eq_prime_power m l) hb
  have hw : finrank_adjoin_le_card_of_galois_labels (dep := fun _ : ι => m + 1) p τ (MultivariatePolynomialCoefficients.up (fun l => (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : ι => m + 1))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    MultivariatePolynomialCoefficients.weight_up_eq (fun l => prime_pow_mul_coordinate_weight m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht

theorem lifted_variable_mem_weight_filtration_one (m : ℕ) (ω : ι → ℝ) {t₀ : ℝ} (l : ι) (h0 : 0 ≤ ω l) (hl : ω l ≤ t₀) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) ∈ weight_filtration_1 p _ K ω t₀ := by
  have h := mem_weight_filtration_of_total_degree (p := p) (K := K) m (X l) ω (ω l) h0 (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rw [totalDegree_X, Nat.cast_one, mul_one] at h
  exact constant_depth_weight_filtration_mono_1 hl h
end prime_measure_data_1

section complex_base_fiber_tuple_term
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem fin_prod_mem_weight_filtration_mul {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → Pol_101 K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (b i)) : ∏ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weight_filtration_zero_1 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weight_filtration_add_2 (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem weight_filtration_span_mul_le {M : Submodule K (Pol_101 K dep)} {y : Pol_101 K dep} {s t : ℝ} (hy : y ∈ M * weight_filtration_1 p dep K 1 s) :
    Submodule.span K {y} * weight_filtration_1 p dep K 1 t ≤ M * weight_filtration_1 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mul_mem_mul_weight_filtration hy hb)

theorem mem_sup_mul_weight_filtration {A I S : Submodule K (Pol_101 K dep)} {x y : Pol_101 K dep} {k c₁ k' : ℕ} (hk : k + c₁ ≤ k')
    (hy : y ∈ (A ⊔ I ⊔ Submodule.span K {x}) * weight_filtration_1 p dep K 1 k) (hx : x ∈ (S ⊔ I) * weight_filtration_1 p dep K 1 c₁) :
    y ∈ (A ⊔ I ⊔ S) * weight_filtration_1 p dep K 1 k' := by
  rw [Submodule.sup_mul] at hy
  refine (show _ ≤ (A ⊔ I ⊔ S) * weight_filtration_1 p dep K 1 k' from sup_le ?_ ?_) hy
  · exact mul_le_mul' le_sup_left (constant_depth_weight_filtration_mono_1 (by exact_mod_cast (by omega : k ≤ k')))
  · refine (weight_filtration_span_mul_le hx).trans (mul_le_mul' (sup_le le_sup_right
      ((le_sup_right : I ≤ A ⊔ I).trans le_sup_left)) (constant_depth_weight_filtration_mono_1 ?_))
    exact_mod_cast (by omega : c₁ + k ≤ k')

theorem constant_coeff_eq_zero_of_weight {ω : ι → ℝ} {γ : ℝ} (hγ : γ < 0) {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q.coeff 0 = 0 := by
  by_contra h
  have h' := (mem_iff_support_weight_le.1 hQ) 0 (mem_support_iff.2 h)
  rw [finrank_adjoin_le_card_of_galois_labels, map_zero] at h'
  linarith

theorem eq_zero_of_weight_one [IsEmpty (RelationTerm dep)] {ω : ι → ℝ} {P : Pol_101 K dep} (hP : P ∈ weighted_polynomial_submodule_1 p dep K ω 1) : P = 0 := by
  rw [eq_C_of_isEmpty P]
  by_cases h : P.coeff 0 = 0
  · rw [h, map_zero]
  · have h' := (mem_filtration_iff_support.1 hP) 0 (mem_support_iff.2 h)
    rw [finrank_adjoin_le_card_of_galois_labels, map_zero] at h'
    linarith
end complex_base_fiber_tuple_term

section sums_1

theorem sum_piecewise_le_range_add {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i : Fin d, (if (i : ℕ) < j then f i else x) ≤ ∑ i ∈ Finset.range j, f i + d * x := by
  calc ∑ i : Fin d, (if (i : ℕ) < j then f i else x) = ∑ i ∈ Finset.range d, (if i < j then f i else x) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else x) d
    _ = ∑ i ∈ (Finset.range d).filter (· < j), f i + ∑ i ∈ (Finset.range d).filter (fun i => ¬ i < j), x :=
        Finset.sum_ite _ _
    _ ≤ ∑ i ∈ Finset.range j, f i + d * x := by
        have h1 : (Finset.range d).filter (· < j) = Finset.range j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range d).le
end sums_1


section frobenius
variable {p : ℕ} [Fact p.Prime]

def witt_frobenius_residue (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem witt_ghost_eq_first_coeff_pow (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    witt_frobenius_residue R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem evaluation_commutes_with_truncation {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    witt_frobenius_residue (Pol_101 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y l)) P) =
      disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (rename y (map (witt_frobenius_residue K m) P)) := by
  have h : (witt_frobenius_residue (Pol_101 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y l)) =
      (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (witt_frobenius_residue K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, witt_ghost_eq_first_coeff_pow, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, disjoint_average_norm_dist_bounds, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', witt_ghost_eq_first_coeff_pow, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, disjoint_average_norm_dist_bounds, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem mv_polynomial_total_degree_map_le {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)
end frobenius

section filtered_piece_le_homogeneous_image
variable {K σ μ : Type} [Field K]

theorem homogeneous_eq_sum_monomials_1 [Fintype μ] {κ : ℕ} (mon : μ → σ →₀ ℕ) (h_monic_17 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) :
    f = ∑ j, f.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  conv_lhs => rw [as_sum f]
  rw [Finset.sum_subset (s₂ := Finset.univ.image mon) ?_ ?_, Finset.sum_image (fun x _ y _ h => h_monic_17 h)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  · intro x hx
    obtain ⟨j, rfl⟩ := hsurj x (by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.1 hx))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · intro x _ hx
    rw [notMem_support_iff.1 hx, monomial_zero]
end filtered_piece_le_homogeneous_image

def polynomial_parameter_coordinate (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ} [Fintype μ]
    (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) : AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • disjoint_average_norm_dist_bounds p _ K (X ((.inr (.inr (.inr (b, j, false))) : parameter_index_type α β μ), i))

def analytic_coordinate_iteration {K : Type} [Field K] {n d : ℕ} {ι : Type} (g : AnalyticCoordinateData K n ι) (h ℓ w : Fin d → AnalyticCoordinateData K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) : AnalyticCoordinateData K n ι :=
  g * ∏ i : Fin d, if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

theorem weight_filtration_composition {ι : Type} {n : ℕ} (ω : ι → ℝ) (g : AnalyticCoordinateData K n ι) (h ℓ w : Fin d → AnalyticCoordinateData K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) {cg ch h_arg_431 bounded_weighted_family_estimate : ℝ} (hg : g ∈ weight_filtration_1 p _ K ω cg) (hh : ∀ i, h i ∈ weight_filtration_1 p _ K ω ch)
    (hℓ : ∀ i, ℓ i ∈ weight_filtration_1 p _ K ω h_arg_431) (hw : ∀ i, w i ∈ weight_filtration_1 p _ K ω bounded_weighted_family_estimate) :
    analytic_coordinate_iteration g h ℓ w a G j ∈ weight_filtration_1 p _ K ω (cg + ∑ i : Fin d,
      if (i : ℕ) < j then ((a + G i) * h_arg_431 + G i * (d - 1) * bounded_weighted_family_estimate) else a * ch) := by
  unfold analytic_coordinate_iteration
  refine mul_mem_weight_filtration_add_2 hg (fin_prod_mem_weight_filtration_mul _ _ _ fun i _ => ?_)
  split_ifs
  · refine mul_mem_weight_filtration_add_2 ?_ ?_
    · have h1 := pow_mem_weight_filtration_4 (hℓ i) (a + G i)
      push_cast at h1
      exact h1
    · have h1 := fin_prod_mem_weight_filtration_mul (Finset.univ.erase i) (fun i' => w i' ^ G i) (fun _ => (G i : ℝ) * bounded_weighted_family_estimate)
        fun i' _ => pow_mem_weight_filtration_4 (hw i') (G i)
      refine constant_depth_weight_filtration_mono_1 (le_of_eq ?_) h1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Fin.pos i)]
      push_cast
      ring
  · exact pow_mem_weight_filtration_4 (hh i) a
end degrees

section weighted_product_bound_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α β σ μ : Type} {d m : ℕ}

theorem coordinate_weight_bound (ω : parameter_index_type α β μ × Fin d → ℝ) {t₀ : ℝ} (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (j : Fin 4)
    (i : Fin d) : integral_model_variable (α := α) (β := β) (μ := μ) p K (m + 1) j i ∈ weight_filtration_1 p _ K ω t₀ :=
  lifted_variable_mem_weight_filtration_one m ω _ (hω _).1 (hω _).2

theorem denominator_product_degree_bound [CharP K p] (ω : parameter_index_type α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ} (hN : ∀ i, (den i).totalDegree ≤ N) (i : Fin d) :
    denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i ∈ weight_filtration_1 p _ K ω (t₀ * N) := by
  have h := evaluation_commutes_with_truncation (K := K) m (fun l => (((.inl (.inl l)) : parameter_index_type α β μ), i)) (den i)
  rw [witt_ghost_eq_first_coeff_pow] at h
  rw [denominator_coordinate, Nat.add_sub_cancel, h]
  refine constant_depth_weight_filtration_mono_1 (mul_le_mul_of_nonneg_left ?_ ht) (mem_weight_filtration_of_total_degree m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans ((mv_polynomial_total_degree_map_le _ _).trans (hN i))

theorem witt_denominator_degree_bound [CharP K p] (ω : parameter_index_type α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀)
    (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ}
    (hN : ∀ i, (den i).totalDegree ≤ N) (E : ℕ) :
    witt_coordinate_data (β := β) (μ := μ) p K (m + 1) den E ∈ weight_filtration_1 p _ K ω (d * (E * (t₀ + t₀ * N))) := by
  have h := fin_prod_mem_weight_filtration_mul Finset.univ
    (fun i => (integral_model_variable (α := α) (β := β) (μ := μ) p K (m + 1) 1 i * denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i) ^ E)
    (fun _ => E * (t₀ + t₀ * N))
    fun i _ => pow_mem_weight_filtration_4 (mul_mem_weight_filtration_add_2 (coordinate_weight_bound ω hω 1 i) (denominator_product_degree_bound ω ht (fun q => (hω q).2) den hN i)) E
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem homogeneous_coordinate_transform (ω : parameter_index_type α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (e : σ → α) {κ : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) (i : Fin d) :
    renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e f i ∈ weight_filtration_1 p _ K ω (t₀ * κ) := by
  unfold renamed_polynomial_coordinate
  refine constant_depth_weight_filtration_mono_1 (mul_le_mul_of_nonneg_left ?_ ht) (mem_weight_filtration_of_total_degree m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans hf.totalDegree_le

theorem weighted_coordinate_sum_bound [Fintype μ] (ω : parameter_index_type α β μ × Fin d → ℝ) {s' : ℝ} (c : μ → K)
    (y : μ → parameter_index_type α β μ) (i : Fin d) (h : ∀ j, 0 ≤ ω (y j, i) ∧ ω (y j, i) ≤ s') :
    ∑ j, c j • disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ × Fin d => m + 1) K (X (y j, i)) ∈ weight_filtration_1 p _ K ω s' :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (lifted_variable_mem_weight_filtration_one m ω _ (h j).1 (h j).2)

theorem cleared_substitution_degree_bound [CharP K p] (prime_measure_data_1 : witt_relation_pullback_inclusion) [Fintype α] [Fintype β] [Fintype μ] {k a E κ : ℕ} (hk : 1 ≤ k)
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (h_monic_17 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ)
    (b : μ) (i : Fin d) :
    parameter_coordinate_1 (α := α) (β := β) p K (m + 1) mon f b i -
        (disjoint_average_norm_dist_bounds p _ K (X ((.inr (.inr (.inl b)) : parameter_index_type α β μ), i)) * renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e f i +
          integral_model_variable (α := α) (β := β) (μ := μ) p K (m + 1) 3 i * polynomial_parameter_coordinate p K (m + 1) mon f b i) ∈
      associated_submodule_2 p K (m + 1) k (witt_coordinate_system p K (m + 1) den num e u a E mon) := by
  have hrel := (prime_measure_data_1 p K α β σ μ (m + 1) d k a E den num e u mon (Nat.succ_pos m) hk i).2.2.1 b
  have complex_function_pairing : renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e f i =
      ∑ j, f.coeff (mon j) • renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e (monomial (mon j) (1 : K)) i := by
    conv_lhs => rw [homogeneous_eq_sum_monomials_1 mon h_monic_17 hsurj hf]
    simp only [renamed_polynomial_coordinate, map_sum, map_smul]
  rw [complex_function_pairing]
  simp only [parameter_coordinate_1, polynomial_parameter_coordinate, Finset.mul_sum, mul_smul_comm, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hrel j)
end weighted_product_bound_2

section model_lifting_principles_1
variable {p : ℕ} {K : Type} [Field K] {n : ℕ}

theorem null_le_weight_filtration_1 {ι κ φ : Type} {k : ℕ} (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → Pol_101 K fun _ : ι => n) : null p K n k r τ γ U 1 ≤ weight_filtration_1 p _ K τ (γ 0) := by
  show null p K n k r τ γ U (0 + 1) ≤ _
  rw [null, null, bot_sup_eq]
  exact inf_le_left.trans inf_le_right

variable {α β σ μ : Type} {d : ℕ}

theorem valuation_extension_at_index (G : ℕ → ℕ) (j : ℕ) :
    exists_alg_closed_valuation_extension (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) () =
      (∏ i, integral_model_variable (α := α) (β := β) (μ := μ) p K n 3 i) ^ G j := by
  simp [exists_alg_closed_valuation_extension, integral_model_variable]

variable [Fact p.Prime]

theorem weighted_substitution_estimate [Fintype μ] {k' a E : ℕ} {den : Fin d → MvPolynomial α (WittVector p K)}
    {num : Fin d → β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α} {mon : μ → σ →₀ ℕ}
    {τ : parameter_index_type α β μ → ℝ} {γ : ℕ → ℝ} {G : ℕ → ℕ} {j : ℕ} {y : AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d)}
    (h1 : y ∈ weight_filtration_1 p _ K 1 k') (h2 : y ∈ weight_filtration_1 p _ K (fun q : parameter_index_type α β μ × Fin d => τ q.1) (γ (j + 1)))
    (h3 : y ∈ (Submodule.span K {exists_alg_closed_valuation_extension (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) ()} ⊔
      associated_submodule_2 p K n k' (witt_coordinate_system p K n den num e u a E mon) ⊔ exp_bound_of_based_comparison p K n k' den num e u a E mon τ γ G (j + 1)) *
        weight_filtration_1 p _ K 1 k') :
    y ∈ exp_bound_of_based_comparison p K n k' den num e u a E mon τ γ G (j + 1 + 1) := by
  unfold exp_bound_of_based_comparison
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
    Submodule.mem_iInf _ |>.2 fun _ => h3⟩)
end model_lifting_principles_1

end is_univariate_restriction

open is_univariate_restriction in
theorem polynomial_descent : univariate_restriction_of_faltings_and_subst := by
  intro exists_supported_symplectic_reduction prime_measure_data_1 d N n a' κ E c₁ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (E * (N + 1) + a' * κ), fun G => ?_⟩
  obtain ⟨k, hk⟩ := exists_supported_symplectic_reduction d a' (d * (E * (N + 1)) + κ + 1) (fun i => G i)
  refine ⟨k + c₁ + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u a mon h τ t s γ hden h_monic_17 hsurj hhom hτ hs hγ
    hstart b => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e0 : indexed_analytic_coordinates (β := β) p K (m + 1) den mon h a' E G b = 1 := by simp [indexed_analytic_coordinates, witt_coordinate_data]
    have e1 : witt_coordinate_data (β := β) (μ := μ) p K (m + 1) den E *
        ∏ i, renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' = 1 := by simp [witt_coordinate_data]
    rw [e0]
    by_cases h_ne_zero_669 : 0 ≤ γ 0
    · unfold exp_bound_of_based_comparison
      rw [null, null, bot_sup_eq]
      refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨one_mem_weight_filtration_zero_1 (Nat.cast_nonneg _), one_mem_weight_filtration_zero_1 h_ne_zero_669⟩,
        Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
      have hp : exists_alg_closed_valuation_extension (α := α) (β := β) (μ := μ) (d := 0) p K (m + 1) G 0 () = 1 := by simp [exists_alg_closed_valuation_extension]
      rw [hp]
      exact mem_mul_weight_filtration_2 (Nat.cast_nonneg _)
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    · exfalso
      rw [e1] at hstart
      have hS : ∀ y ∈ exp_bound_of_based_comparison p K (m + 1) k' den num e u a E mon τ γ G 1 ⊔
          associated_submodule_2 p K (m + 1) k' (witt_coordinate_system p K (m + 1) den num e u a E mon), constantCoeff y = 0 := by
        intro y hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy₂
        have : IsEmpty (RelationTerm fun _ : (β ⊕ Bool ⊕ μ × μ) × Fin 0 => m + 1) := ⟨fun v => v.1.1.2.elim0⟩
        rw [eq_zero_of_weight_one (Submodule.mem_inf.1 hP).1, map_zero, add_zero, constantCoeff_eq]
        exact constant_coeff_eq_zero_of_weight (lt_of_not_ge h_ne_zero_669) (null_le_weight_filtration_1 _ _ _ _ hy₁)
      have h1 : constantCoeff (1 : AnalyticCoordinateData K (m + 1) (parameter_index_type α β μ × Fin 0)) = 0 :=
        Submodule.mul_induction_on hstart (fun y hy z _ => by rw [map_mul, hS y hy, zero_mul])
          (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
      simp at h1
  · have ht : 0 ≤ t := (hτ (.inr (.inl 0))).1.trans (hτ _).2
    have val_151 : 1 ≤ k' := by omega
    have bounded_field_representation_one : ∀ q : parameter_index_type α β μ × Fin d,
        0 ≤ (1 : parameter_index_type α β μ × Fin d → ℝ) q ∧ (1 : parameter_index_type α β μ × Fin d → ℝ) q ≤ 1 := fun q => by simp
    have hc : (1 : ℝ) ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ d * (E * (N + 1)) + κ + 1)
    have h_loc_5636 : ∀ q : parameter_index_type α β μ × Fin d, 0 ≤ (1 : parameter_index_type α β μ × Fin d → ℝ) q ∧
        (1 : parameter_index_type α β μ × Fin d → ℝ) q ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) :=
      fun q => ⟨(bounded_field_representation_one q).1, (bounded_field_representation_one q).2.trans hc⟩
    let g := witt_coordinate_data (β := β) (μ := μ) p K (m + 1) den E
    let hb : Fin d → AnalyticCoordinateData K (m + 1) (parameter_index_type α β μ × Fin d) :=
      fun i => renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e (h i) i
    let ℓ : Fin d → AnalyticCoordinateData K (m + 1) (parameter_index_type α β μ × Fin d) :=
      fun i => parameter_coordinate_1 (β := β) p K (m + 1) mon (h i) (b i) i
    let tb : Fin d → AnalyticCoordinateData K (m + 1) (parameter_index_type α β μ × Fin d) :=
      fun i => disjoint_average_norm_dist_bounds p _ K (X ((.inr (.inr (.inl (b i))) : parameter_index_type α β μ), i))
    let exists_diagonalizing_matrix : Fin d → AnalyticCoordinateData K (m + 1) (parameter_index_type α β μ × Fin d) :=
      fun i => integral_model_variable (α := α) (β := β) (μ := μ) p K (m + 1) 3 i
    let vb : Fin d → AnalyticCoordinateData K (m + 1) (parameter_index_type α β μ × Fin d) :=
      fun i => polynomial_parameter_coordinate p K (m + 1) mon (h i) (b i) i
    have hg : g ∈ weight_filtration_1 p _ K 1 ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      refine constant_depth_weight_filtration_mono_1 ?_ (witt_denominator_degree_bound 1 zero_le_one bounded_field_representation_one den hden E)
      push_cast
      nlinarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    have exists_square_parameter_configuration : ∀ j : Fin d, analytic_coordinate_iteration g hb ℓ exists_diagonalizing_matrix a' G (j + 1) ∈ weight_filtration_1 p _ K 1 k ∧
        analytic_coordinate_iteration g hb ℓ exists_diagonalizing_matrix a' G (j + 1) ∈ (Submodule.span K {(∏ i, exists_diagonalizing_matrix i) ^ G j} ⊔
          associated_submodule_2 p K (m + 1) k' (witt_coordinate_system p K (m + 1) den num e u a E mon) ⊔
            Submodule.span K {analytic_coordinate_iteration g hb ℓ exists_diagonalizing_matrix a' G j}) * weight_filtration_1 p _ K 1 k :=
      hk p K _ (m + 1) (associated_submodule_2 p K (m + 1) k' (witt_coordinate_system p K (m + 1) den num e u a E mon)) g hb ℓ tb exists_diagonalizing_matrix vb hg
        fun i => ⟨constant_depth_weight_filtration_mono_1 (by
            push_cast
            have : (0 : ℝ) ≤ d * (E * (N + 1)) := by positivity
            linarith)
            (homogeneous_coordinate_transform 1 zero_le_one (fun q => (bounded_field_representation_one q).2) e (hhom i) i),
          weighted_coordinate_sum_bound 1 _ _ i fun _ => h_loc_5636 _,
          lifted_variable_mem_weight_filtration_one m 1 _ (h_loc_5636 _).1 (h_loc_5636 _).2,
          coordinate_weight_bound 1 h_loc_5636 3 i,
          weighted_coordinate_sum_bound 1 _ _ i fun _ => h_loc_5636 _,
          cleared_substitution_degree_bound prime_measure_data_1 val_151 den num e u mon h_monic_17 hsurj (hhom i) (b i) i⟩
    have h_mem_1151 : ∀ j, j < d → analytic_coordinate_iteration g hb ℓ exists_diagonalizing_matrix a' G j ∈
        (exp_bound_of_based_comparison p K (m + 1) k' den num e u a E mon τ γ G (j + 1) ⊔
          associated_submodule_2 p K (m + 1) k' (witt_coordinate_system p K (m + 1) den num e u a E mon)) * weight_filtration_1 p _ K 1 c₁ →
        analytic_coordinate_iteration g hb ℓ exists_diagonalizing_matrix a' G (j + 1) ∈ exp_bound_of_based_comparison p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j hj hx
      obtain ⟨h1, h2⟩ := exists_square_parameter_configuration ⟨j, hj⟩
      refine weighted_substitution_estimate (constant_depth_weight_filtration_mono_1 (by exact_mod_cast (by omega : k ≤ k')) h1) ?_ ?_
      · have hF := weight_filtration_composition (fun q : parameter_index_type α β μ × Fin d => τ q.1) g hb ℓ exists_diagonalizing_matrix a' G (j + 1)
          (cg := d * (E * (t + t * N))) (ch := t * κ) (h_arg_431 := s) (bounded_weighted_family_estimate := τ (.inr (.inl 3)))
          (witt_denominator_degree_bound _ ht (fun q => hτ q.1) den hden E)
          (fun i => homogeneous_coordinate_transform _ ht (fun q => (hτ q.1).2) e (hhom i) i)
          (fun i => weighted_coordinate_sum_bound _ _ _ i fun j => ⟨(hτ _).1, hs (b i) j⟩)
          (fun i => lifted_variable_mem_weight_filtration_one m _ _ (hτ _).1 le_rfl)
        refine constant_depth_weight_filtration_mono_1 ?_ hF
        have hsum := sum_piecewise_le_range_add (d := d) (j := j + 1) hj
          (fun i => ((a' : ℝ) + G i) * s + G i * ((d : ℝ) - 1) * τ (.inr (.inl 3))) (x := a' * (t * κ))
          (by positivity)
        have h_loc_13702 := hγ j hj
        have hc₀ : ((d * (E * (N + 1) + a' * κ) : ℕ) : ℝ) * t = d * (E * (t + t * N)) + d * (a' * (t * κ)) := by
          push_cast
          ring
        linarith
      · rw [valuation_extension_at_index]
        exact mem_sup_mul_weight_filtration (by omega) h2 hx
    have szp_100 : ∀ j, j < d → analytic_coordinate_iteration g hb ℓ exists_diagonalizing_matrix a' G (j + 1) ∈
        exp_bound_of_based_comparison p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j
      induction j with
      | zero =>
        intro hj
        refine h_mem_1151 0 hj ?_
        have e0 : analytic_coordinate_iteration g hb ℓ exists_diagonalizing_matrix a' G 0 = g * ∏ i, hb i ^ a' := by simp [analytic_coordinate_iteration]
        rw [e0]
        exact hstart
      | succ j ih =>
        intro hj
        exact h_mem_1151 (j + 1) hj (mem_mul_weight_filtration_2 (Nat.cast_nonneg _) (Submodule.mem_sup_left (ih (by omega))))
    have hlast : analytic_coordinate_iteration g hb ℓ exists_diagonalizing_matrix a' G d = indexed_analytic_coordinates (β := β) p K (m + 1) den mon h a' E G b := by
      unfold analytic_coordinate_iteration indexed_analytic_coordinates
      exact congrArg (fun x => g * x) (Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true i.isLt))
    have := szp_100 (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, hlast] at this
    exact this

end w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
