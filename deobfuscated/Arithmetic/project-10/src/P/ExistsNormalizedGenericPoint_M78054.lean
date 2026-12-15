module
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.cartier_image_condition

namespace PrimePolynomialFamily
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

def integral_model_variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : AnalyticCoordinateData K n ι :=
  (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def witt_component_hom_1 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem witt_component_eq_coeff_pow {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    witt_component_hom_1 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem mem_filtration_of_le {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : AnalyticCoordinateData K n ι} (h : A ∈ weight_filtration_1 p _ K ω x) (hxy : x ≤ y) :
    A ∈ weight_filtration_1 p _ K ω y := mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hxy

def box_parametrization_bot {ι : Type} (hn : 0 < n) (l : ι) : RelationTerm fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem constant_coeff_box_parameter {ι : Type} (hn : 0 < n) (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 = (X (box_parametrization_bot hn l) : AnalyticCoordinateData K n ι) := dif_pos hn

theorem eval_universal_constant_coeff {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : WittCoordinateLift p ι S) (l : ι) :
    ev K _ x ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [constant_coeff_box_parameter hn, ev_variable]
  rfl

theorem eval_witt_coordinate {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : WittCoordinateLift p ι S) (l : ι) :
    ev K _ x (integral_model_variable p K n l) = witt_component_hom_1 p n S (x l) := by
  rw [integral_model_variable, map_pow, eval_universal_constant_coeff hn, witt_component_eq_coeff_pow]

theorem generator_mem_weight_filtration_2 {ι : Type} (hn : 0 < n) (l : ι) : integral_model_variable p K n l ∈ weight_filtration_1 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [integral_model_variable, constant_coeff_box_parameter hn, X_pow_eq_monomial]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [exists_monic_division_degree_bound, box_parametrization_bot, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

theorem prod_mem_both_filtrations {ι α : Type} (s : Finset α) (A : α → AnalyticCoordinateData K n ι) (d : α → ℝ) (h : ∀ a ∈ s, A a ∈ weight_filtration_1 p _ K 1 (d a)) :
    ∏ a ∈ s, A a ∈ weight_filtration_1 p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weight_filtration_add_2 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem aeval_mem_weight_filtration {ι : Type} (hn : 0 < n) {F : MvPolynomial ι ℤ} {c : ℕ} (hF : F.totalDegree ≤ c) :
    aeval (integral_model_variable p K n) F ∈ weight_filtration_1 p (fun _ : ι => n) K 1 c := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine zsmul_mem (mem_filtration_of_le (prod_mem_both_filtrations _ _ (fun l => (a l : ℝ) * 1) fun l _ => pow_mem_weight_filtration_4 (generator_mem_weight_filtration_2 hn l) _) ?_) _
  have := (le_totalDegree ha).trans hF
  simp only [mul_one]
  exact_mod_cast this

theorem map_aeval_int {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : ι → A) (F : MvPolynomial ι ℤ) :
    f (aeval x F) = aeval (fun l => f (x l)) F := by
  have : f.comp (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom = (aeval fun l => f (x l) : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp
  exact DFunLike.congr_fun this F

theorem witt_eval_lift {ι S : Type} [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : ι → WittVector p S) (F : MvPolynomial ι ℤ) :
    witt_vector_mv_polynomial_eval p (PrimeLocalAnalysis.padic_matrix_set_transform p) x (up p F) = aeval x F := by
  have : (witt_vector_mv_polynomial_eval p (PrimeLocalAnalysis.padic_matrix_set_transform p) x).comp (MvPolynomial.map (Int.castRingHom _)) =
      (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [witt_vector_mv_polynomial_eval]
  exact DFunLike.congr_fun this F

theorem padic_coordinate_sum_identity {α β S : Type} [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] [CharP S p] (hn : 0 < n) (x : WittCoordinateLift p (α ⊕ β) S)
    (F : MvPolynomial α ℤ) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (sum_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (β := β) (up p F)) = witt_component_hom_1 p n S (aeval (x ∘ .inl) F) := by
  rw [sum_coordinate_data, witt_eval_lift, map_pow, witt_component_eq_coeff_pow]
  congr 1
  have h₁ := map_aeval_int ((ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : α ⊕ β => n) x).toRingHom.comp WittVector.constantCoeff)
    (fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl a)) F
  have h₂ := map_aeval_int (WittVector.constantCoeff (p := p) (R := S)) (x ∘ .inl) F
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  congr 2
  funext a
  exact eval_universal_constant_coeff hn x _

theorem constant_weight_filtration_membership {ι : Type} {A : AnalyticCoordinateData K n ι} {c : ℝ} (t₀ : ℝ) (h : A ∈ weighted_polynomial_subspace p _ K 1 c) :
    A ∈ weight_filtration_1 p _ K (fun _ => t₀) (t₀ * c) := by
  refine mem_iff_support_weight_le.2 fun a ha => le_of_eq ?_
  rw [← mem_weighted_polynomial_subspace_iff.1 h a ha]
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

variable {σ ν ζ φ : Type}

def optional_variable_index_1 (σ ν : Type) (f : Option φ) : Option ζ → IndependentTriple σ ν φ ⊕ linear_transform_condition ζ φ :=
  fun o => o.elim (.inl (.inr (.inl f))) fun w => .inr (.inl (f, w))

theorem variable_inclusion_injective (f : Option φ) : Function.Injective (optional_variable_index_1 σ ν (ζ := ζ) f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [optional_variable_index_1]

def independent_triple_polynomial [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) : MvPolynomial (IndependentTriple σ ν φ) ℤ :=
  rename .inl (hom k D) * (o097893 bi σ none *
    (X (.inl none) * (∏ f : φ, X (.inr (.inl (some f)))) * ∏ f : φ, X (.inr (.inr (f, 0)))))

theorem auxiliary_relation_eq_mul_var [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) :
    auxiliary_relation_polynomial_2 k D bi = independent_triple_polynomial k D bi * X (.inr (.inl none)) := by
  rw [auxiliary_relation_polynomial_2, independent_triple_polynomial, compare_compatible_matrix_images, Fintype.prod_option]
  ring

theorem total_degree_auxiliary_quotient_le [Fintype φ] {k : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (h : (hom k D).totalDegree ≤ k) :
    (independent_triple_polynomial k D bi).totalDegree ≤ k + 2 + 2 * Fintype.card φ := by
  have prod : ∀ g : φ → IndependentTriple σ ν φ, (∏ f : φ, (X (g f) : MvPolynomial (IndependentTriple σ ν φ) ℤ)).totalDegree ≤ Fintype.card φ :=
    fun g => (totalDegree_finset_prod _ _).trans (by simp)
  have h₀ := (totalDegree_rename_le (Sum.inl : _ → IndependentTriple σ ν φ) (hom k D)).trans h
  have h₁ := prod fun f => .inr (.inl (some f))
  have h₂ := prod fun f => .inr (.inr (f, 0))
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add h₀ ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X _).le h₁)) h₂))))).trans (by omega)

theorem exi_109 [Fintype φ] [DecidableEq φ] (hH : polynomial_coordinate_conclusion) {k a : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} {bi : Option φ → ν} (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) {S : Type} [Field S] [CharP S p] (x : WittCoordinateLift p (IndependentTriple σ ν φ ⊕ linear_transform_condition ζ φ) S)
    (h0 : (aeval (x ∘ .inl) (auxiliary_relation_polynomial_2 k D bi)).coeff 0 ≠ 0)
    (hr : ∀ l, aeval (x ∘ .inl) (auxiliary_relation_polynomial_2 k D bi) * x (.inr l) = aeval (x ∘ .inl) (relation_polynomial_2 k a D b bi l)) :
    ∃ (t : WittCoordinateLift p (σ ⊕ ν) S) (y : Option φ → WittCoordinateLift p ζ S), (x (.inl (.inl none))).coeff 0 ≠ 0 ∧
      (x (.inl (.inl (some (.inr (bi none)))))).coeff 0 ≠ 0 ∧ (∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0) ∧
      (aeval t D).coeff 0 ≠ 0 ∧ (∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l) ∧
      (∀ f w, x (.inr (.inl (f, w))) = x (.inl (.inr (.inl f))) * y f w ∧ aeval t D * y f w = aeval t (b f w)) ∧
      ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
          x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) * x (.inl (.inr (.inl none))) ^ a ∧
        x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) =
          1 - x (.inl (.inr (.inr (f, 2)))) * x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ a := by
  have ne : ∀ {y : WittVector p S}, y.coeff 0 ≠ 0 → y ≠ 0 := fun h e => h (by rw [e, WittVector.zero_coeff])
  have left : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → y.coeff 0 ≠ 0 := fun h =>
    left_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have right : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → z.coeff 0 ≠ 0 := fun h =>
    right_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have split : ∀ f, aeval (x ∘ .inl) (compare_compatible_matrix_images σ ν (Finset.univ : Finset φ)) =
      aeval (x ∘ .inl) (compare_compatible_matrix_images σ ν (Finset.univ.erase f)) * x (.inl (.inr (.inr (f, 0)))) := fun f => by
    rw [compare_compatible_matrix_images, compare_compatible_matrix_images, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    simp only [map_mul, aeval_X, Function.comp]
    ring
  simp only [auxiliary_relation_polynomial_2, map_mul, aeval_rename, o097893, aeval_X] at h0 hr
  have hm := right (right h0)
  have hm' := hm
  rw [compare_compatible_matrix_images, map_mul, map_mul, aeval_X] at hm'
  have hN := left (left hm')
  have hβ := left (right h0)
  have hn : ∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0 := fun f => by
    have := right (left hm')
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), map_mul, aeval_X] at this
    exact left this
  obtain ⟨N', hN'⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hN).exists_right_inv
  choose n' hn' using fun f => (WittVector.isUnit_of_coeff_zero_ne_zero _ (hn f)).exists_right_inv
  simp only [Function.comp] at hN' hN hβ
  have ht : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * (N' * x (.inl (.inl (some l)))) := fun l => by
    rw [← mul_assoc, hN', one_mul]
  have hom' : ∀ F : MvPolynomial (σ ⊕ ν) ℤ, F.totalDegree ≤ k → aeval ((x ∘ .inl) ∘ .inl) (hom k F) =
      x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) F :=
    fun F hF => ((hH _ k).1 F hF).2.2 _ _ _ ht
  have h_loc_17854 := left h0
  refine ⟨fun l => N' * x (.inl (.inl (some l))), fun f w => n' f * x (.inr (.inl (f, w))), hN, hβ, hn,
    right (hom' D hD ▸ h_loc_17854), ht, fun f w => ⟨by rw [← mul_assoc, hn', one_mul], ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · have h := hr (.inl (f, w))
    simp only [relation_polynomial_2, map_mul, aeval_rename, o097893, aeval_X, hom' D hD, hom' _ (hb f w), Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k (ne hN)) (mul_ne_zero (ne hβ) (ne hm))) ?_
    simp only [Function.comp]
    linear_combination n' f * h + x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) (b f w) *
      x (.inl (.inl (some (.inr (bi none))))) * aeval (x ∘ .inl) (compare_compatible_matrix_images σ ν (Finset.univ : Finset φ)) * hn' f
  · have h := hr (.inr (f, 0))
    simp only [relation_polynomial_2, map_mul, map_pow, aeval_rename, o097893, aeval_X, if_true, split f, Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (ne h_loc_17854) (ne (left (split f ▸ hm)))) ?_
    linear_combination h
  · have h := hr (.inr (f, 1))
    simp only [relation_polynomial_2, map_mul, map_pow, map_sub, map_one, aeval_rename, o097893, aeval_X, one_ne_zero, if_false, split f,
      Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ne h_loc_17854) (ne (left (split f ▸ hm)))) (ne hβ)) ?_
    linear_combination h

def bound (c n k : ℕ) : ℕ := n * k * (k + 3 + 2 * c) + 2

theorem positive_degree_polynomial_family (hT : GrowthDualityHypotheses) (hH : polynomial_coordinate_conclusion) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] {k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (Q₀ : AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n σ) (R : Option φ → AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n ζ) (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) (hQ : Q₀ ≠ 0) (h_mem_811 : Q₀ ∈ weight_filtration_1 p _ _ 1 k)
    (hR : ∀ f, R f ∈ weight_filtration_1 p _ _ 1 k ∧ local_atlas_condition p n D (b f) (bi f) Q₀ (R f)) :
    ∃ P, FilteredLocalRepresentation p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (up p (auxiliary_relation_polynomial_2 k D bi)) (fun l => up p (relation_polynomial_2 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) (bound (Fintype.card φ) n k) P ∧
      ∀ (τ : IndependentTriple σ ν φ ⊕ linear_transform_condition ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weight_filtration_1 p _ _ τ (t₀ * (n * k : ℕ)) := by
  obtain ⟨-, -, -, h_loc_8750, relative_integrality_2⟩ := hT p (PrimeLocalAnalysis.padic_matrix_set_transform p) n
  choose R' h_loc_19998 _ hR' using fun f => relative_integrality_2 k (R f) hn (hR f).1
  obtain ⟨Q', h_mem_1016, h_loc_24509, hQ'⟩ := relative_integrality_2 k Q₀ hn h_mem_811
  obtain ⟨a, ha⟩ : ∃ a, n * k = a + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn hk).ne'
  have intertwine_lie_action := fun f : Option φ => h_loc_8750 (optional_variable_index_1 σ ν (ζ := ζ) f) (variable_inclusion_injective f)
  have inj : Function.Injective fun s : Option σ => (.inl (.inl (s.map .inl)) : IndependentTriple σ ν φ ⊕ linear_transform_condition ζ φ) := by
    rintro (_ | s) (_ | s') h <;> simp_all
  have h_mem_253 : ∀ f, pull p _ n (optional_variable_index_1 σ ν f) (R' f) ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (n * k : ℕ) := fun f =>
    (intertwine_lie_action f).1 1 _ _ (mem_iff_support_weight_le.2 fun c hc => (mem_weighted_polynomial_subspace_iff.1 (h_loc_19998 f) c hc).le)
  have exi_138 : n * k + 2 ≤ bound (Fintype.card φ) n k := by
    rw [bound]
    nlinarith [Nat.zero_le (n * k * (k + 2 + 2 * Fintype.card φ))]
  have val : ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] [CharP S p] (x : WittCoordinateLift p (IndependentTriple σ ν φ ⊕ linear_transform_condition ζ φ) S),
      (witt_vector_mv_polynomial_eval p (PrimeLocalAnalysis.padic_matrix_set_transform p) (x ∘ .inl) (up p (auxiliary_relation_polynomial_2 k D bi))).coeff 0 ≠ 0 →
      (∀ l, witt_vector_mv_polynomial_eval p (PrimeLocalAnalysis.padic_matrix_set_transform p) (x ∘ .inl) (up p (auxiliary_relation_polynomial_2 k D bi)) * x (.inr l) =
        witt_vector_mv_polynomial_eval p (PrimeLocalAnalysis.padic_matrix_set_transform p) (x ∘ .inl) (up p (relation_polynomial_2 k (n * k) D b bi l))) →
      ∃ (q : S) (r : Option φ → S), witt_component_hom_1 p n S (x (.inl (.inl (some (.inr (bi none)))))) ≠ 0 ∧
        ev _ _ x (pull p _ n (fun s : Option σ => .inl (.inl (s.map .inl))) Q') =
          witt_component_hom_1 p n S (x (.inl (.inl none))) ^ (n * k) * q ∧
        (∀ f, ev _ _ x (pull p _ n (optional_variable_index_1 σ ν f) (R' f)) = witt_component_hom_1 p n S (x (.inl (.inr (.inl f)))) ^ (n * k) * r f ∧
          witt_component_hom_1 p n S (x (.inl (.inl none))) * q = witt_component_hom_1 p n S (x (.inl (.inl (some (.inr (bi f)))))) * r f) ∧
        ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) *
              x (.inl (.inr (.inl none))) ^ (n * k) ∧
          x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) = 1 - x (.inl (.inr (.inr (f, 2)))) *
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ (n * k) := by
    intro S _ _ _ x h0 hr
    simp only [witt_eval_lift] at h0 hr
    obtain ⟨t, y, hN, hβ, hn', h_loc_9617, ht, hy, coefficient_linear_map_3⟩ := exi_109 hH hD hb x h0 hr
    refine ⟨ev _ _ (fun l => t (.inl l)) Q₀, fun f => ev _ _ (y f) (R f), pow_ne_zero _ hβ, ?_, fun f => ⟨?_, ?_⟩, coefficient_linear_map_3⟩
    · rw [(h_loc_8750 _ inj).2.2.1]
      exact hQ' S _ _ hN fun w => ht (.inl w)
    · rw [(intertwine_lie_action f).2.2.1]
      exact hR' f S _ _ (hn' f) fun w => (hy f w).1
    · rw [(hR f).2 S t (y f) (Ne.isUnit h_loc_9617) fun w j _ => congrArg (·.coeff j) (hy f w).2, ht, map_mul, mul_assoc]
      rfl
  refine ⟨pull p _ n (optional_variable_index_1 σ ν none) (R' none), ⟨mem_filtration_of_le (h_mem_253 none) (Nat.cast_le.2 (by omega)), fun f => ?_, ?_⟩,
    fun τ t₀ h₁ h₂ => (intertwine_lie_action none).1 τ _ _ ?_⟩
  · refine ⟨integral_model_variable p _ n (.inl (.inr (.inr (f, 2)))) * integral_model_variable p _ n (.inr (.inr (f, 0))) *
      pull p _ n (optional_variable_index_1 σ ν (some f)) (R' (some f)) +
        integral_model_variable p _ n (.inr (.inr (f, 1))) * pull p _ n (optional_variable_index_1 σ ν none) (R' none), ?_, ?_⟩
    · have is_unit_lead_of_sign_blocks : ((n * k : ℕ) : ℝ) + 2 ≤ bound (Fintype.card φ) n k := by exact_mod_cast exi_138
      exact add_mem (mem_filtration_of_le (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration_2 hn _) (generator_mem_weight_filtration_2         hn _)) (h_mem_253 _)) (by linarith))
        (mem_filtration_of_le (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration_2 hn _) (h_mem_253 _)) (by linarith))
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
      obtain ⟨q, r, hβ, -, hr', coefficient_linear_map_3⟩ := val S x h0 hr
      have hA := congrArg (witt_component_hom_1 p n S) (coefficient_linear_map_3 f).1
      have hμ := congrArg (witt_component_hom_1 p n S) (coefficient_linear_map_3 f).2
      simp only [map_mul, map_pow, map_sub, map_one] at hA hμ
      have hu : ev _ _ x (left_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (β := linear_transform_condition ζ φ) (.inr (.inr (f, 0)) : IndependentTriple σ ν φ)) = _ :=
        eval_witt_coordinate hn x (.inl (.inr (.inr (f, 0))))
      simp only [map_mul, map_sub, map_add, eval_witt_coordinate hn, hu, (hr' none).1, (hr' (some f)).1]
      refine mul_left_cancel₀ hβ ?_
      linear_combination (-(witt_component_hom_1 p n S (x (.inl (.inr (.inr (f, 2))))) *
          witt_component_hom_1 p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) * r (some f))) * hA -
        (witt_component_hom_1 p n S (x (.inl (.inl (some (.inr (bi none)))))) * witt_component_hom_1 p n S (x (.inl (.inr (.inl none)))) ^ (n * k) *
          r none) * hμ +
        (witt_component_hom_1 p n S (x (.inl (.inr (.inr (f, 2))))) * witt_component_hom_1 p n S (x (.inl (.inr (.inr (f, 1))))) *
          witt_component_hom_1 p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) *
          witt_component_hom_1 p n S (x (.inl (.inr (.inl none)))) ^ (n * k)) * ((hr' (some f)).2 - (hr' none).2)
  · refine ⟨Q', (n * k : ℕ), aeval (integral_model_variable p _ n) (independent_triple_polynomial k D bi) ^ (n * k) * integral_model_variable p _ n (.inl none) ^ a *
      integral_model_variable p _ n (.inl (some (.inr (bi none)))), n * k, by omega, h_loc_24509 hQ, h_mem_1016, Nat.cast_le.2 (by omega), ?_, ?_⟩
    · refine mem_filtration_of_le (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (aeval_mem_weight_filtration hn (total_degree_auxiliary_quotient_le bi ((hH _ k).1 D hD).1)) _)
        (pow_mem_weight_filtration_4 (generator_mem_weight_filtration_2 hn _) _)) (generator_mem_weight_filtration_2 hn _)) ?_
      have : n * k * (k + 2 + 2 * Fintype.card φ) + a * 1 + 1 ≤ bound (Fintype.card φ) n k := by
        rw [bound]
        nlinarith
      exact_mod_cast this
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
      obtain ⟨q, r, -, hq, hr', -⟩ := val S x h0 hr
      have hc : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (x ∘ .inl) (aeval (integral_model_variable p (PrimeLocalAnalysis.padic_matrix_set_transform p) n) (independent_triple_polynomial k D bi)) =
          witt_component_hom_1 p n S (aeval (x ∘ .inl) (independent_triple_polynomial k D bi)) := by
        rw [map_aeval_int (witt_component_hom_1 p n S)]
        refine (map_aeval_int (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (x ∘ .inl)).toRingHom _ _).trans ?_
        congr 2
        funext l
        exact eval_witt_coordinate hn _ l
      rw [map_sub, map_mul, map_mul, map_pow, padic_coordinate_sum_identity hn, hq, (hr' none).1, (h_loc_8750 _ Sum.inl_injective).2.2.1, map_mul,
        map_mul, map_pow, map_pow, hc, eval_witt_coordinate hn, eval_witt_coordinate hn, auxiliary_relation_eq_mul_var, map_mul, map_mul, aeval_X, mul_pow, ha]
      simp only [Function.comp]
      linear_combination (witt_component_hom_1 p n S (aeval (x ∘ .inl) (independent_triple_polynomial k D bi)) ^ (a + 1) *
        witt_component_hom_1 p n S (x (.inl (.inr (.inl none)))) ^ (a + 1) * witt_component_hom_1 p n S (x (.inl (.inl none))) ^ a) * (hr' none).2
  · have : τ ∘ optional_variable_index_1 σ ν none = fun _ => t₀ := by
      funext o
      cases o with
      | none => exact h₁
      | some w => exact h₂ w
    rw [this]
    exact constant_weight_filtration_membership t₀ (h_loc_19998 none)

end PrimePolynomialFamily

theorem multivariate_degree_estimate_1 : polynomial_growth_principle := fun hT hH _ _ _ φ _ _ _ _ _ n k hn hk =>
  ⟨PrimePolynomialFamily.bound (Fintype.card φ) n k, fun _ _ D b bi Q₀ R => PrimePolynomialFamily.positive_degree_polynomial_family hT hH hn hk D b bi Q₀ R⟩

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
