import P.PolynomialSizeBounds_M30886
import P.OneMemWeightFiltration_M60250
import P.MatrixMeasureMulLe_M23272
import P.ExistsUniformGrowthExponent_M67765

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V

section h_arg_14131
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {κ S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
variable (p K) in
private def witt_weight_submodule (n : ℕ) (r : κ → WittVector p S) (w : ℝ) : Submodule K S :=
  (weighted_polynomial_subspace p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

omit [CharP K p] in
private theorem witt_weight_mul_le (n : ℕ) (r : κ → WittVector p S) (w w' : ℝ) :
    witt_weight_submodule p K n r w * witt_weight_submodule p K n r w' ≤ witt_weight_submodule p K n r (w + w') := by
  rw [Submodule.mul_le]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact ⟨P * Q, mul_mem_filtration_add hP hQ, by simp⟩

private theorem mem_witt_weight_evaluation_product (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S) :
    (1 : S) ∈ witt_weight_submodule p K n r 0 * SeparatingFormFamily.witt_evaluation_submodule p K n (fun _ : Unit => u) 0 := by
  rw [← mul_one (1 : S)]
  refine Submodule.mul_mem_mul ⟨1, ?_, by simp⟩ (hL p K n Unit S fun _ => u).2.1
  rw [← MvPolynomial.C_1]
  exact w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.constant_mem_weight_zero 1 1

private theorem witt_weight_product_mul (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w w' : ℝ} {s t : S} (hs : s ∈ witt_weight_submodule p K n r w * SeparatingFormFamily.witt_evaluation_submodule p K n (fun _ : Unit => u) w)
    (ht : t ∈ witt_weight_submodule p K n r w' * SeparatingFormFamily.witt_evaluation_submodule p K n (fun _ : Unit => u) w') :
    s * t ∈ witt_weight_submodule p K n r (w + w') * SeparatingFormFamily.witt_evaluation_submodule p K n (fun _ : Unit => u) (w + w') := by
  have h := Submodule.mul_mem_mul hs ht
  rw [mul_mul_mul_comm] at h
  refine mul_le_mul' (witt_weight_mul_le n r w w') ?_ h
  rw [Submodule.mul_le]
  intro y hy z hz
  exact (hL p K n Unit S fun _ => u).2.2.1 w w' y z hy hz

private theorem pow_mem_witt_weight (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w : ℝ} {s : S} (hs : s ∈ witt_weight_submodule p K n r w * SeparatingFormFamily.witt_evaluation_submodule p K n (fun _ : Unit => u) w)
    (e : ℕ) :
    s ^ e ∈ witt_weight_submodule p K n r (e * w) * SeparatingFormFamily.witt_evaluation_submodule p K n (fun _ : Unit => u) (e * w) := by
  induction e with
  | zero => simpa using mem_witt_weight_evaluation_product hL n r u
  | succ e ih =>
    rw [pow_succ]
    have h := witt_weight_product_mul hL n r u ih hs
    rwa [show (e : ℝ) * w + w = ((e + 1 : ℕ) : ℝ) * w by push_cast; ring] at h

omit [CharP K p] in
private theorem coeff_mul_eq_coordinate_eval (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {m j : ℕ}
    (hj : j ≤ m) :
    (r i * u).coeff j = MvPolynomial.eval₂Hom (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((exists_universal_support_polynomial p (fun _ : κ => m + 1) (exists_symplectic_action_with_shift.cartier_image_condition.AnalyticCoordinateData K (m + 1) Unit) i *
        WittVector.map MvPolynomial.C (exists_universal_support_polynomial p (fun _ : Unit => m + 1) K ())).coeff j) := by
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (exists_universal_support_polynomial p (fun _ : κ => m + 1) (exists_symplectic_action_with_shift.cartier_image_condition.AnalyticCoordinateData K (m + 1) Unit) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.eval₂Hom_X' (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
          (⟨(i, k), hk'⟩ : RelationTerm fun _ : κ => m + 1)).symm
  have hU : ∀ k ≤ m, u.coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (WittVector.map MvPolynomial.C (exists_universal_support_polynomial p (fun _ : Unit => m + 1) K ()))).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.eval₂Hom_C]
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.aeval_X (R := K) (fun v : RelationTerm (fun _ : Unit => m + 1) => u.coeff v.1.2)
      (⟨((), k), hk'⟩ : RelationTerm fun _ : Unit => m + 1)).symm
  rw [← WittVector.map_coeff, map_mul]
  refine MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.1 ?_ j hj
  rw [map_mul, map_mul, MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 hY, MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 hU]

omit [CharP K p] in
private theorem coeff_mul_mem_weight_filtration {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {j : ℕ}
    (hj : j < n) :
    (r i * u).coeff j ∈ witt_weight_submodule p K n r ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) *
      SeparatingFormFamily.witt_evaluation_submodule p K n (fun _ : Unit => u) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have int_109 : ∀ k < m + 1, (exists_universal_support_polynomial p (fun _ : Unit => m + 1) K ()).coeff k ∈
      weight_filtration_1 p _ K 1 (1 * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1))) := by
    intro k hk
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hk, ↓reduceDIte]
    refine mem_iff_support_weight_le.2 fun a ha => le_of_eq ?_
    rw [mem_weighted_polynomial_subspace_iff.1 (w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.weighted_coordinate_mem_subspace (p := p) (K := K) _) a ha]
    simp only [exists_monic_division_degree_bound]
    ring
  have h1 := (w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.universal_support_polynomial_bound_1 (p := p) (K := K) (dep := fun _ : Unit => m + 1)
      (κ := κ) (m + 1) m 1
    (1 * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_coefficient_condition_of_bound_1 m (RelationTerm fun _ : κ => m + 1) 1 1 _ int_109) j hj'
  have h2 := (w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.universal_support_polynomial_weight_bound (p := p) (K := exists_symplectic_action_with_shift.cartier_image_condition.AnalyticCoordinateData K (m + 1) Unit)
      (m + 1) m i).mul
    (w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_map_constant_bound_1 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1))
      (exists_universal_support_polynomial p (fun _ : Unit => m + 1) K ())) j hj'
  have e1 : 1 * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.mem_filtration_iff_weighted_polynomial, e2] at h2
  have h_loc_21736 := w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.mem_weighted_polynomial_iff.1 h1
  rw [e1] at h_loc_21736
  rw [coeff_mul_eq_coordinate_eval (K := K) r u i hj', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.mul_mem_mul_rev ⟨MvPolynomial.monomial a 1, mem_weighted_polynomial_subspace_iff.2 fun b hb => ?_, ?_⟩
      ⟨_, h_loc_21736 a, rfl⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_weighted_polynomial_subspace_iff.1 h2 a ha
  · change MvPolynomial.aeval (fun v : RelationTerm (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (MvPolynomial.monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem eval_monomial_mem_weight_filtration (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {n : ℕ} (r : κ → WittVector p S)
    (u : WittVector p S)
    (a : Mat_100 fun _ : κ => n) :
    ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial a 1) ∈
      witt_weight_submodule p K n r (finrank_adjoin_le_card_of_galois_labels p 1 a) * SeparatingFormFamily.witt_evaluation_submodule p K n (fun _ : Unit => u) (finrank_adjoin_le_card_of_galois_labels p 1 a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simpa [finrank_adjoin_le_card_of_galois_labels] using mem_witt_weight_evaluation_product hL n r u
  | single_add v e f _ _ ih =>
    rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have wed_100 : ev K (fun _ : κ => n) (fun i => r i * u)
        (MvPolynomial.monomial (Finsupp.single v e) 1) =
        (r v.1.1 * u).coeff v.1.2 ^ e := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      change MvPolynomial.aeval (fun v : RelationTerm (fun _ : κ => n) => (r v.1.1 * u).coeff v.1.2)
          (MvPolynomial.X v) ^ e = _
      rw [MvPolynomial.aeval_X]
    have h := witt_weight_product_mul hL n r u (pow_mem_witt_weight hL n r u (coeff_mul_mem_weight_filtration r u v.1.1 v.2) e) ih
    rw [wed_100]
    have hd : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v e + f) =
        e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) + finrank_adjoin_le_card_of_galois_labels p 1 f := by
      simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, exists_monic_division_degree_bound]
    rwa [hd]

end h_arg_14131

theorem witt_elimination_of_invariance (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η κ S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (r : κ → WittVector p S)
    (u : WittVector p S)
    {c : ℕ} (hu : SeparatingFormFamily.bounded_adjoin_representation p K n x c u) (k : ℕ) :
    witt_coordinate_span_1 p K n k (fun i => r i * u) ≤
        witt_coordinate_span_1 p K n k r * SeparatingFormFamily.witt_evaluation_submodule p K n x ((c * k : ℕ) : ℝ) := by
  classical
  have hB : ∀ d : ℝ, d ≤ k →
      SeparatingFormFamily.witt_evaluation_submodule p K n (fun _ : Unit => u) d ≤ SeparatingFormFamily.witt_evaluation_submodule p K n x ((c * k : ℕ) : ℝ) := by
    intro d hd
    refine ((hL p K n Unit S fun _ => u).1 hd).trans ?_
    have h := (hL p K n η S x).2.2.2.2.2.2.2 Unit (fun _ => u) c k fun _ => hu
    simpa [Nat.cast_mul] using h
  have hA : ∀ d : ℝ, 1 ≤ d → d ≤ k → witt_weight_submodule p K n r d ≤ witt_coordinate_span_1 p K n k r := by
    intro d h1 h2
    refine Submodule.map_mono fun P hP => ⟨mem_filtration_iff_support.2 fun a ha => ?_, mem_iff_support_weight_le.2 fun a ha => ?_⟩
    · rw [mem_weighted_polynomial_subspace_iff.1 hP a ha]; exact h1
    · rw [mem_weighted_polynomial_subspace_iff.1 hP a ha]; exact h2
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  have harnack_imaginary_part := mem_filtration_iff_support.1 hP.1 a ha
  have polynomial_differentiation := mem_iff_support_weight_le.1 hP.2 a ha
  exact Submodule.smul_mem _ _ (mul_le_mul' (hA _ harnack_imaginary_part polynomial_differentiation) (hB _ polynomial_differentiation) (eval_monomial_mem_weight_filtration hL r u a))

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open w_arith.V.is_adapted_family (specialize CompatiblePolynomialPresentation IndependentTriple pol_104)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Fintype (card)
open w_arith.AllDegreesForm_1
open w_arith.V.is_adapted_family.witt_discriminant_condition (integral_model_variable eval_witt_coordinate coordinate_weight_bound coordinate_mem_weight_filtration_1
  mem_binary_padic_weight_filtration_of_le mem_weight_filtration_of_le_3)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def witt_component_value (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S :=
  w.coeff 0 ^ p ^ (n - 1)

private def indexed_branch_variable (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem injective_index_encoding (j : μ) (f : φ) (b : Bool) :
    Function.Injective (indexed_branch_variable (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [indexed_branch_variable]

private def auxiliary_analytic_coordinate (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → AnalyticCoordinateData (padic_matrix_set_transform p) n (Option ζ)) :
    AnalyticCoordinateData (padic_matrix_set_transform p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ) :=
  ∑ f, integral_model_variable p (padic_matrix_set_transform p) n (.inl (.inr (j, .inl (f, c)))) * pull p (padic_matrix_set_transform p) n
      (indexed_branch_variable j f b) (R' f)

theorem polynomial_jet_degree_estimate (relative_integrality_2 : local_taylor_congruence.mv_polynomial_degree_condition_3) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → AnalyticCoordinateData (padic_matrix_set_transform p) n ζ) (hR : ∀ f, R f ∈ weight_filtration_1 p _ _ 1 k)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧
        τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : AnalyticCoordinateData (padic_matrix_set_transform p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ),
      P ∈ weight_filtration_1 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ weight_filtration_1 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ weight_filtration_1 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CharP S p] (x : WittCoordinateLift p ((Option ι ⊕ μ ×
          (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
            x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (padic_matrix_set_transform p) _ x P = witt_component_value p n (x (.inl (.inr (j, .inr 1)))) * ∑ f,
            witt_component_value p n (x (.inl (.inr (j, .inl (f, 2))))) *
            witt_component_value p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (padic_matrix_set_transform p) _ (Z f) (R f) ∧
        ev (padic_matrix_set_transform p) _ x Q = ∑ f, witt_component_value p n (x (.inl (.inr (j, .inl (f, 3))))) *
            witt_component_value p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (padic_matrix_set_transform p) _ (Z f) (R f) +
          witt_component_value p n (x (.inr (j, none))) * ∑ f, witt_component_value p n (x (.inl (.inr (j, .inl (f, 2))))) *
            witt_component_value p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (padic_matrix_set_transform p) _ (Z f) (R f) := by
  have hpf : polynomial_elimination_condition_8 p (padic_matrix_set_transform p) n := w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.cartier_image_condition_1 p (padic_matrix_set_transform p) n
  choose R' hR' using fun f => relative_integrality_2 p (padic_matrix_set_transform p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_16053 : ∀ f b, pull p (padic_matrix_set_transform p) n (indexed_branch_variable (ι := ι) j f b) (R' f) ∈ weight_filtration_1 p _ _ 1
      ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (injective_index_encoding j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact Alg_101.mem_weight_filtration_of_mem_unit_submodule (hR' f).1)
  have h_loc_17797 : ∀ c b, auxiliary_analytic_coordinate (ι := ι) p n j c b R' ∈ weight_filtration_1 p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) :=
      fun c b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_16053 f b)
  have h_loc_3702 : ∀ f, pull p (padic_matrix_set_transform p) n (indexed_branch_variable (ι := ι) j f true) (R' f) ∈
      weight_filtration_1 p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (injective_index_encoding j f true)).1 τ _ _ (mem_weight_filtration_of_le_3 (fun o => by
      cases o with
      | none => simpa [indexed_branch_variable] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have com_102 : ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CharP S p]
      (x : WittCoordinateLift p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (padic_matrix_set_transform p) _ x (pull p (padic_matrix_set_transform p) n (indexed_branch_variable j f b) (R' f)) =
        witt_component_value p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (padic_matrix_set_transform p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (injective_index_encoding j f b)).2.2.1 S x]
    have he : x ∘ indexed_branch_variable j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [indexed_branch_variable]
      | some i => simp only [Function.comp_apply, indexed_branch_variable, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have h_loc_12600 : ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CharP S p]
      (x : WittCoordinateLift p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (padic_matrix_set_transform p) _ x (auxiliary_analytic_coordinate p n j c b R') = ∑ f,
          witt_component_value p n (x (.inl (.inr (j, .inl (f, c))))) *
        witt_component_value p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (padic_matrix_set_transform p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [auxiliary_analytic_coordinate, map_sum, map_mul, eval_witt_coordinate hn, com_102 S x Z hx, mul_assoc]
    rfl
  refine ⟨integral_model_variable p (padic_matrix_set_transform p) n (.inl (.inr (j, .inr 1))) * auxiliary_analytic_coordinate p n j 2 true R',
    auxiliary_analytic_coordinate p n j 3 false R' + integral_model_variable p (padic_matrix_set_transform p) n (.inr (j, none)) * auxiliary_analytic_coordinate p n j 2 true R', ?_,
        ?_, ?_, ?_⟩
  · refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_weight_bound hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weight_filtration_add_2 (mem_binary_padic_weight_filtration_of_le (coordinate_weight_bound hn τ _) (hτ.2 f).2.1) (h_loc_3702 f))) (le_of_eq ?_)
    ring
  · exact mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_17797 2 true)) (by push_cast; linarith)
  · exact add_mem (mem_binary_padic_weight_filtration_of_le (h_loc_17797 3 false) (by push_cast; linarith))
      (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_17797 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := h_loc_12600 S x Z hx 2 true
    have h0 := h_loc_12600 S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, eval_witt_coordinate hn, h1]
      rfl
    · rw [map_add, map_mul, eval_witt_coordinate hn, h1, h0]
      rfl

end w_arith.FixedDegree_1

end
