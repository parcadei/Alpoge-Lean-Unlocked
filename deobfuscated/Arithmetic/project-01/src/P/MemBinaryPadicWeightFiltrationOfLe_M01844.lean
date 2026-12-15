module
public import P.PlacePolynomialVanishingCondition_M46287
public import P.WeightSingle_M81211

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

namespace place_polynomial_vanishing_condition

section projective_valuation_criterion
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem mem_binary_padic_weight_filtration_of_le {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x ≤ y) : Q ∈ weight_filtration_1 p dep K ω y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem one_mem_weight_filtration_zero_1 : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

theorem weight_mul_le (x y : ℝ) : weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y ≤ weight_filtration_1 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weight_filtration_add_2 ha hb

theorem mem_mul_of_le_of_le {M M' N N' : Submodule K (Pol_101 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : Pol_101 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mem_weight_filtration_mono_2 {x y : ℝ} (h : x ≤ y) : weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω y := fun _ hQ => mem_binary_padic_weight_filtration_of_le hQ h

theorem mul_mem_mul_weight_filtration_1 (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ M * weight_filtration_1 p dep K ω x) (hQ : Q ∈ weight_filtration_1 p dep K ω y) : P * Q ∈ M * weight_filtration_1 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_mul_of_le_of_le le_rfl (weight_mul_le x y) h1

theorem mul_mem_weight_filtration_product (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ weight_filtration_1 p dep K ω x) (hQ : Q ∈ M * weight_filtration_1 p dep K ω y) : P * Q ∈ M * weight_filtration_1 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_weight_filtration_1 M hQ hP

theorem weight_filtration_mul (A B : Submodule K (Pol_101 K dep)) {x y : ℝ} {P Q : Pol_101 K dep}
    (hP : P ∈ A * weight_filtration_1 p dep K ω x) (hQ : Q ∈ B * weight_filtration_1 p dep K ω y) : P * Q ∈ (A * B) * weight_filtration_1 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weight_filtration_1 p dep K ω x * (B * weight_filtration_1 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_mul_of_le_of_le le_rfl (weight_mul_le x y) h1

theorem mem_mul_weight_filtration_mono (M : Submodule K (Pol_101 K dep)) {x y : ℝ} {P : Pol_101 K dep} (hP : P ∈ M * weight_filtration_1 p dep K ω x)
    (h : x ≤ y) : P ∈ M * weight_filtration_1 p dep K ω y :=
  mem_mul_of_le_of_le le_rfl (mem_weight_filtration_mono_2 h) hP

theorem fin_prod_mem_weight_filtration_mul {α : Type} (S : Finset α) (f : α → Pol_101 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weight_filtration_add_2 (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem uniform_bound_of_component_bounds {α : Type} [DecidableEq α] (M : Submodule K (Pol_101 K dep)) (A : α → Submodule K (Pol_101 K dep))
    (y : α → Pol_101 K dep) {a b c e β : ℝ} (h_le_1699 : e + a ≤ β) (h_loc_2926 : b ≤ β) (h_le_7790 : c ≤ β)
    (hA : ∀ i, A i ≤ weight_filtration_1 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weight_filtration_1 p dep K ω a ⊔ M * weight_filtration_1 p dep K ω b) (hc : ∀ i, y i ∈ weight_filtration_1 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weight_filtration_1 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weight_filtration_1 p dep K ω (S.card * a) ⊔ M * weight_filtration_1 p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_weight_filtration_zero_1
    · have h1 : (1 : Pol_101 K dep) ∈ (1 : Submodule K (Pol_101 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_mem_weight_filtration_zero_1 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨h_arg_9163, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (hA j hx) (h_arg_9163 hz)) (by push_cast; linarith),
      ?_⟩
    obtain ⟨x1, hx1, deformed_anticommutator, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, y2, hy2, h_loc_7969⟩ := Submodule.mem_sup.1 (hy j)
    have h_mem_1148 : x1 ∈ weight_filtration_1 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v wed_100 => mul_mem_weight_filtration_add_2 (h_arg_9163 hu) wed_100) hx1
    have e1 : y j * (x1 + deformed_anticommutator) = mixed_anticommutator_eq_scaled_delta * x1 + y2 * x1 + y j * deformed_anticommutator := by rw [← h_loc_7969]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_mul_weight_filtration_mono _ (weight_filtration_mul _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weight_filtration_mono _ (mul_mem_mul_weight_filtration_1 M hy2 h_mem_1148)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h_le_1699 hn])
    · exact mem_mul_weight_filtration_mono _ (mul_mem_weight_filtration_product M (hc j) hx2) (by push_cast; nlinarith)

theorem aeval_binary_monomial (U : Fin 2 → Pol_101 K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem support_degree_le_product {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem aeval_mem_weight_filtration_1 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → Pol_101 K dep) (hU : ∀ i, U i ∈ weight_filtration_1 p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ weight_filtration_1 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_binary_monomial]
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hU 0) _) (pow_mem_weight_filtration_4 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast support_degree_le_product hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

end projective_valuation_criterion

theorem pointed_extension_power_series_relation {K σ τ B : Type} [Field K] [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem map_mem_submodule_mul {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

section weighted_product_bound_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem lifted_variable_mem_weight_filtration_one {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X y) ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 1 := by
  simpa using MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (homogeneous_transform_mem (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

variable (p K) in
def bounded_presentation_atlas (r m k G : ℕ) (c γ : ℝ) (τ : SevenIndexConstraint r → ℝ) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) :
    Set (Pol_101 K (block_index r m)) :=
  {Q | Q ∈ (Submodule.span K {idempotent_block_polynomial p K r m SevenIndexConstraint.lead ^ G} ⊔ witt_relation_span p K r m k ρ) *
      weight_filtration_1 p (block_index r m) K 1 c ∧ Q ∈ weight_filtration_1 p (block_index r m) K 1 c ∧ Q ∈ weight_filtration_1 p (block_index r m) K τ γ}

theorem witt_block_filtration_bound {r m k G g : ℕ} {c γ κ : ℝ} {τ : SevenIndexConstraint r → ℝ}
    {ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)} {y β : Pol_101 K (block_index r m)}
    (hβ : β ∈ weight_filtration_1 p (block_index r m) K 1 1) {n : ℕ} (WittCoordinateLift A : Fin n → Pol_101 K (block_index r m))
    (h1 : y - ∑ j, β ^ g * WittCoordinateLift j * A j ∈ witt_relation_span p K r m k ρ * weight_filtration_1 p (block_index r m) K 1 c)
    (h2 : ∀ j, A j ∈ weight_filtration_1 p (block_index r m) K 1 κ ∧ WittCoordinateLift j ∈ bounded_presentation_atlas p K r m k G c γ τ ρ) :
    y ∈ Submodule.span K (bounded_presentation_atlas p K r m k G c γ τ ρ) * weight_filtration_1 p (block_index r m) K 1 (g + κ) ⊔
      witt_relation_span p K r m k ρ * weight_filtration_1 p (block_index r m) K 1 c := by
  rw [← sub_add_cancel y (∑ j, β ^ g * WittCoordinateLift j * A j)]
  refine add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => ?_))
  rw [show β ^ g * WittCoordinateLift j * A j = WittCoordinateLift j * (β ^ g * A j) by ring]
  exact Submodule.mul_mem_mul (Submodule.subset_span (h2 j).2)
    (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hβ g) (h2 j).1) (by simp))

theorem transform_mem_weight_filtration {r m δ : ℕ} (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ δ) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] f) ∈ weight_filtration_1 p (block_index r m) K 1 ((δ : ℝ) * 1) := by
  rw [pointed_extension_power_series_relation]
  refine aeval_mem_weight_filtration_1 zero_le_one _ (fun j => ?_) f δ hf
  fin_cases j
  · exact lifted_variable_mem_weight_filtration_one m SevenIndexConstraint.auxiliary_variable_polynomial_transform
  · exact lifted_variable_mem_weight_filtration_one m SevenIndexConstraint.exists_common_polynomial_denominator

theorem block_transform_relation (h_arg_13439 : mv_polynomial_expansion) (d r m A : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    box_slices p K d r m i (idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ A *
        disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (h i))) =
      disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (indexed_bivariate_polynomial_1 K d r A h i) := by
  have e1 : idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ A * disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (h i)) =
      disjoint_average_norm_dist_bounds p (block_index r m) K (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ A * aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (h i)) := by
    rw [map_mul, map_pow]; rfl
  rw [e1, (h_arg_13439 p K d r m 0 (fun _ _ => 0) i).2.1, indexed_bivariate_polynomial_1, enlarged_index_coordinate_polynomial, map_mul, map_pow, rename_X,
    pointed_extension_power_series_relation]
  congr 3
  congr 1
  funext j
  fin_cases j <;> simp

end weighted_product_bound_2

section exists_block_diagonal_embedding
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem linear_map_le_weight_filtration (h_arg_13439 : mv_polynomial_expansion) (d r m : ℕ) (i : Fin d) (x : ℝ) :
    (weight_filtration_1 p (block_index r m) K 1 x).map (box_slices p K d r m i).toLinearMap ≤ weight_filtration_1 p (polynomial_multi_index d r m) K 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (h_arg_13439 p K d r m 0 (fun _ _ => 0) i).2.2 1 x Q hQ

theorem mem_span_mul_block (h_arg_13439 : mv_polynomial_expansion) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K))
    (i : Fin d) (S : Set (Pol_101 K (block_index r m))) (a b : ℝ) {x : Pol_101 K (block_index r m)}
    (hx : x ∈ Submodule.span K S * weight_filtration_1 p (block_index r m) K 1 a ⊔ witt_relation_span p K r m k (ρ i) * weight_filtration_1 p (block_index r m) K 1 b) :
    box_slices p K d r m i x ∈ Submodule.span K ((box_slices p K d r m i).toLinearMap '' S) * weight_filtration_1 p (polynomial_multi_index d r m) K 1 a ⊔
      witt_polynomial_span p K d r m k ρ * weight_filtration_1 p (polynomial_multi_index d r m) K 1 b := by
  obtain ⟨u, hu, v, wed_100, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := map_mem_submodule_mul (box_slices p K d r m i) hu
    rw [Submodule.map_span] at this
    exact mem_mul_of_le_of_le le_rfl (linear_map_le_weight_filtration h_arg_13439 d r m i a) this
  · exact mem_mul_of_le_of_le (h_arg_13439 p K d r m k ρ i).1 (linear_map_le_weight_filtration h_arg_13439 d r m i b) (map_mem_submodule_mul _ wed_100)

theorem block_span_decomposition (h_arg_13439 : mv_polynomial_expansion) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K))
    (i : Fin d) (G : ℕ) (x : ℝ) {Q : Pol_101 K (block_index r m)}
    (hQ : Q ∈ (Submodule.span K {idempotent_block_polynomial p K r m SevenIndexConstraint.lead ^ G} ⊔ witt_relation_span p K r m k (ρ i)) *
      weight_filtration_1 p (block_index r m) K 1 x) :
    box_slices p K d r m i Q ∈ (Submodule.span K {disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (X (SevenIndexConstraint.lead, i)) ^ G} ⊔
      witt_polynomial_span p K d r m k ρ) * weight_filtration_1 p (polynomial_multi_index d r m) K 1 x := by
  refine mem_mul_of_le_of_le ?_ (linear_map_le_weight_filtration h_arg_13439 d r m i x) (map_mem_submodule_mul (box_slices p K d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (h_arg_13439 p K d r m k ρ i).1
  rw [AlgHom.toLinearMap_apply, map_pow, idempotent_block_polynomial, (h_arg_13439 p K d r m k ρ i).2.1, rename_X]

omit [Fact p.Prime] in
theorem weight_filtration_estimate_1 {ι κ φ : Type} {n k : ℕ} {rr : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Pol_101 K fun _ : ι => n} {j : ℕ} {x : Pol_101 K fun _ : ι => n}
    (h1 : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 k) (h2 : x ∈ weight_filtration_1 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U j) *
      weight_filtration_1 p (fun _ : ι => n) K 1 k) :
    x ∈ w_arith.null p K n k rr τ γ U (j + 1) := by
  rw [w_arith.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem multi_index_filtration_bound {d r m k : ℕ} (ρ : Fin d → Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K))
    (τ : SevenIndexConstraint r → ℝ) (γ : ℕ → ℝ) (E : ℕ → ℕ) {c γ₀ : ℝ} (hk : d * (E 0 + c) ≤ (k : ℝ))
    (hγ : d * γ₀ ≤ γ 0) (g : Fin d → Pol_101 K (polynomial_multi_index d r m))
    (hg : ∀ i, g i ∈ weight_filtration_1 p (polynomial_multi_index d r m) K 1 c ∧ g i ∈ weight_filtration_1 p (polynomial_multi_index d r m) K (fun x => τ x.1) γ₀ ∧
      g i ∈ (Submodule.span K {disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (X (SevenIndexConstraint.lead, i)) ^ E 0} ⊔ witt_polynomial_span p K d r m k ρ) *
        weight_filtration_1 p (polynomial_multi_index d r m) K 1 c) :
    ∏ i, g i ∈ weighted_polynomial_subspaces p K d r m k ρ τ γ E 1 := by
  classical
  have hG : (0 : ℝ) ≤ E 0 := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span K {disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (X (SevenIndexConstraint.lead, i)) ^ E 0} ≤
      weight_filtration_1 p (polynomial_multi_index d r m) K 1 (E 0 : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one m (SevenIndexConstraint.lead, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span K {disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (X (SevenIndexConstraint.lead, i)) ^ E 0} *
        weight_filtration_1 p (polynomial_multi_index d r m) K 1 c ⊔ witt_polynomial_span p K d r m k ρ * weight_filtration_1 p (polynomial_multi_index d r m) K 1 c := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (uniform_bound_of_component_bounds (witt_polynomial_span p K d r m k ρ) _ g (β := (E 0 : ℝ) + c)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (X (SevenIndexConstraint.lead, i)) ^ E 0 =
      (∏ i, disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (X (exists_alg_closed_valuation_extension r 0, i))) ^ E 0 := by
    rw [Finset.prod_pow]; rfl
  refine weight_filtration_estimate_1 (j := 0) ?_ ?_ fun f => ?_
  · refine mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg has_matrix_derivative_at_ratio hG]
  · refine mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul _ g _ fun i _ => (hg i).2.1) ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hγ
  · obtain ⟨u, hu, v, wed_100, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_mul_of_le_of_le ?_ (mem_weight_filtration_mono_2 (by nlinarith [mul_nonneg has_matrix_derivative_at_ratio hG])) hu)
      (mem_mul_of_le_of_le (le_sup_right.trans le_sup_left) (mem_weight_filtration_mono_2 (by linarith)) wed_100)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end exists_block_diagonal_embedding

theorem degree_bound_lower_estimates {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * theta_table_size 1 q r s l m κ ≤ theta_table_size d q r s l m κ ∧
    2 * polynomial_complexity_bound_1 q r s l m κ + scaled_arithmetic_degree_difference r s l m + κ + lifting_degree_bound q s l m ≤ theta_table_size 1 q r s l m κ / 2 ∧
    number_field_size_bound_1 s l m + 2 * polynomial_complexity_bound_1 q r s l m κ ≤ theta_table_size 1 q r s l m κ := by
  have hB : geometric_stage_bound 1 q s l m κ (1 + 1) ≤ geometric_stage_bound d q s l m κ (d + 1) := by
    simp only [geometric_stage_bound]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ geometric_stage_bound 1 q s l m κ (1 + 1) := by
    simp only [geometric_stage_bound, arithmetic_growth_bound_1]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : number_field_size_bound_1 s l m ≤ lifting_degree_bound q s l m := by
    unfold lifting_degree_bound arithmetic_growth_bound; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_le_4699 : scaled_arithmetic_degree_difference r s l m ≤ r * arithmetic_degree_bound_4 s l m := by
    have h1 : scaled_arithmetic_degree_difference r s l m ≤ r * (cross_ratios_in_subfield m * l) := by
      unfold scaled_arithmetic_degree_difference
      calc cross_ratios_in_subfield m * ((r - 1) * l - (s + 1) * r) ≤ cross_ratios_in_subfield m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (cross_ratios_in_subfield m * l) := by ring
    have h2 : cross_ratios_in_subfield m * l ≤ arithmetic_degree_bound_4 s l m := by
      unfold arithmetic_degree_bound_4 polynomial_index_count
      have e : 2 * cross_ratios_in_subfield m * (l + s) = cross_ratios_in_subfield m * l + (cross_ratios_in_subfield m * l + 2 * cross_ratios_in_subfield m * s) := by ring
      calc cross_ratios_in_subfield m * l ≤ 2 * cross_ratios_in_subfield m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * cross_ratios_in_subfield m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ (1 + 1) with hX₁
  have h_loc_20398 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_le_4639 : scaled_arithmetic_degree_difference r s l m ≤ r ^ 4 * X₁ := h_le_4699.trans (Nat.mul_le_mul h_loc_20398 (by omega))
  have h_le_8345 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have h_loc_3991 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : theta_table_size 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [theta_table_size, hX₁]; ring
  have hSd : theta_table_size d q r s l m κ = 100 * d * q * r ^ 4 *
      (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold polynomial_complexity_bound_1; rw [hS1]; omega
  · unfold polynomial_complexity_bound_1; rw [hS1]; omega

end place_polynomial_vanishing_condition

open place_polynomial_vanishing_condition in
theorem polynomial_vanishing_condition_holds : place_polynomial_vanishing_condition := by
  intro _ _ _ _ _ _ _ _ h_ne_79 h_loc_16911 h_arg_10534 h_loc_15041 h_arg_5862 h_arg_13439 q s l m κ d r k hd hq hr hl hk p _ _ L h δ hh τ hτ
  classical
  obtain ⟨hS, hS2, root_relations⟩ := degree_bound_lower_estimates (s := s) (l := l) (m := m) (κ := κ) hd hq hr
  have val_151 : theta_table_size 1 q r s l m κ ≤ k := (Nat.le_mul_of_pos_left _ hd).trans (hS.trans hk)
  set ρ := L.witt_constraint_polynomials r (arithmetic_growth_bound q m)
  set c : ℝ := 2 * (polynomial_complexity_bound_1 q r s l m κ : ℝ) with hc
  set γ₀ : ℝ := (lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta
  let y : Fin d → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m) := fun i => idempotent_block_polynomial p _ r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m *
    disjoint_average_norm_dist_bounds p (block_index r m) _ (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] (h i))
  let S : Fin d → Set (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)) := fun i =>
    bounded_presentation_atlas p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m k (number_field_size_bound_1 s l m) c γ₀ τ (ρ i)
  have bounded_field_representation_one : ∀ i, y i ∈ Submodule.span _ (S i) * weight_filtration_1 p (block_index r m) _ 1 (scaled_arithmetic_degree_difference r s l m + (κ : ℝ)) ⊔
      witt_relation_span p _ r m k (ρ i) * weight_filtration_1 p (block_index r m) _ 1 c := by
    intro i
    obtain ⟨n, WittCoordinateLift, A, h1, h2⟩ := h_ne_79 h_loc_16911 h_arg_10534 h_loc_15041 h_arg_5862 q s l m κ r k hq hr hl val_151 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (L.lead i)
      (L.root i) (L.witt_triples i 0) (L.witt_triples i 1) (L.witt_triples i 2) (L.is_unit_lead_of_mul_eq_one i) (L.root_constant_coeff_injective i)
      (L.valuation_algebra_map_eq_one_of_ne_zero i 0) (L.valuation_algebra_map_eq_one_of_ne_zero i 1) (L.valuation_algebra_map_eq_one_of_ne_zero i 2) (h i) (δ i) (hh i).1 (hh i).2.1 (hh i).2.2
    exact witt_block_filtration_bound (lifted_variable_mem_weight_filtration_one m SevenIndexConstraint.beta) WittCoordinateLift A h1
      fun j => ⟨(h2 j).1, (h2 j).2.2.2, (h2 j).2.1, (h2 j).2.2.1 τ hτ⟩
  have exists_weighted_homogeneous_monic_relation : ∀ i, y i ∈ weight_filtration_1 p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (lifting_degree_bound q s l m + (κ : ℝ)) := by
    intro i
    refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one m SevenIndexConstraint.auxiliary_variable_polynomial_transform) _)
      (transform_mem_weight_filtration (h i) (hh i).1.totalDegree_le)) ?_
    · have : ((δ i : ℕ) : ℝ) ≤ κ := by exact_mod_cast (hh i).2.1
      linarith
  have h_mem_832 : ∀ i, box_slices p _ d r m i (y i) ∈
      Submodule.span _ ((box_slices p _ d r m i).toLinearMap '' S i) *
        weight_filtration_1 p (polynomial_multi_index d r m) _ 1 (scaled_arithmetic_degree_difference r s l m + (κ : ℝ)) ⊔
      witt_polynomial_span p _ d r m k ρ * weight_filtration_1 p (polynomial_multi_index d r m) _ 1 c := fun i =>
    mem_span_mul_block h_arg_13439 d r m k ρ i (S i) _ _ (bounded_field_representation_one i)
  have hF : disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) _ (auxiliary_coefficient_polynomial_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) d r (lifting_degree_bound q s l m) (geometric_stage_bound d q s l m κ) h δ 0) =
      ∏ i, box_slices p _ d r m i (y i) := by
    rw [Finset.prod_congr rfl fun i _ => block_transform_relation h_arg_13439 d r m (lifting_degree_bound q s l m) h i, ← map_prod]
    congr 1
    simp [auxiliary_coefficient_polynomial_1]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg0 : (0 : ℝ) ≤ scaled_arithmetic_degree_difference r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ lifting_degree_bound q s l m := Nat.cast_nonneg _
  have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_le_8091 : ∀ i, Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) ((box_slices p _ d r m i).toLinearMap '' S i) ≤
      weight_filtration_1 p (polynomial_multi_index d r m) _ 1 c := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (h_arg_13439 p _ d r m k ρ i).2.2 1 c Q hQ.2.1)
  have hP := (uniform_bound_of_component_bounds (witt_polynomial_span p _ d r m k ρ)
    (fun i => Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) ((box_slices p _ d r m i).toLinearMap '' S i))
    (fun i => box_slices p _ d r m i (y i)) (β := c + scaled_arithmetic_degree_difference r s l m + κ + lifting_degree_bound q s l m)
    (by linarith) (by linarith) (by linarith) h_le_8091 h_mem_832
    (fun i => (h_arg_13439 p _ d r m k ρ i).2.2 1 _ _ (exists_weighted_homogeneous_monic_relation i)) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have projective_residue_value_3 : ∏ i, Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) ((box_slices p _ d r m i).toLinearMap '' S i) ≤
      weighted_polynomial_subspaces p (PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k ρ τ (recursive_weight_bound_1 d q r s l m κ τ) (geometric_stage_bound d q s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finsetProd] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    have hN : d * (number_field_size_bound_1 s l m + 2 * polynomial_complexity_bound_1 q r s l m κ) ≤ k := (Nat.mul_le_mul_left d root_relations).trans (hS.trans hk)
    refine multi_index_filtration_bound ρ τ _ _ (c := c) (γ₀ := γ₀) ?_ le_rfl g fun i => ?_
    · show (d : ℝ) * ((number_field_size_bound_1 s l m : ℕ) + c) ≤ k
      rw [hc]; exact_mod_cast hN
    · obtain ⟨Q, hQ, h_loc_21465⟩ := hg (Finset.mem_univ i)
      rw [← h_loc_21465]
      exact ⟨(h_arg_13439 p _ d r m k ρ i).2.2 1 c Q hQ.2.1, (h_arg_13439 p _ d r m k ρ i).2.2 τ γ₀ Q hQ.2.2,
        block_span_decomposition h_arg_13439 d r m k ρ i _ _ hQ.1⟩
  have hN : d * (2 * polynomial_complexity_bound_1 q r s l m κ + scaled_arithmetic_degree_difference r s l m + κ + lifting_degree_bound q s l m) ≤ theta_table_size d q r s l m κ / 2 :=
    (Nat.mul_le_mul_left d hS2).trans ((Nat.mul_div_le_mul_div_assoc d _ 2).trans (Nat.div_le_div_right hS))
  have hR : (d : ℝ) * (c + scaled_arithmetic_degree_difference r s l m + κ + lifting_degree_bound q s l m) ≤ ((theta_table_size d q r s l m κ / 2 : ℕ) : ℝ) := by
    rw [hc]; exact_mod_cast hN
  obtain ⟨u, hu, v, wed_100, huv⟩ := Submodule.mem_sup.1 hP
  rw [hF, ← huv]
  refine add_mem (mem_mul_of_le_of_le (projective_residue_value_3.trans le_sup_left) (mem_weight_filtration_mono_2 ?_) hu)
    (mem_mul_of_le_of_le le_sup_right (mem_weight_filtration_mono_2 hR) wed_100)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio) hR

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
