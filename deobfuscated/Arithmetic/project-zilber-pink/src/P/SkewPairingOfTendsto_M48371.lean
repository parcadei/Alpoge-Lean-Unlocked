import P.NormKroneckerEqMul_M70687
import P.SumBilinearColumnsMulTranspose_M39000

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open growth_subalgebra (G HomogeneousMonomialCircuit SeparatedWeightHypotheses)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : transform_compatible n A}

theorem ske_100 (γ : growth_subalgebra.PairedRepresentationBounds H A) {S} {y : complex_coordinate_condition n A} (h : ∀ a, -H.wt a ∉ S → (scaled_mul_mem_filtration H.L A *ᵥ y) a = 0) : y ∈ growth_subalgebra.integer_relation_submodule H A S := by
  obtain ⟨v, a, b, -⟩ := growth_subalgebra.relation_submodule_transfer (H := H) S y
  have : scaled_mul_mem_filtration H.L A *ᵥ (v - y) = 0 := funext fun i => by
    by_cases e : -H.wt i ∈ S
    · exact growth_subalgebra.kronecker_mul_vec_apply_1 b (not_not.2 e)
    · rw [mulVec_sub, Pi.sub_apply, growth_subalgebra.kronecker_mul_vec_apply_1 a e, h i e, sub_zero]; rfl
  have : v - y = 0 := by rw [← one_mulVec (v - y), ← nonsing_inv_mul _ γ.scaled_mul_mem_filtration, ← mulVec_mulVec, this, mulVec_zero]
  exact sub_eq_zero.1 this ▸ a
theorem adjoint_rationality_of_fixed_field (u : IsUnit (scaled_mul_mem_filtration H.L A).det) : ∑ i, ad H.L A ((scaled_mul_mem_filtration H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = 1 := by
  have d : ∀ i x, ((scaled_mul_mem_filtration H.L A)⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ scaled_mul_mem_filtration H.L A *ᵥ x = x i := fun i x => by
    rw [L.scaled_pairing_comm, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, dotProduct_single, mul_one]
  have : scaled_mul_mem_filtration H.L A * ∑ i, ad H.L A ((scaled_mul_mem_filtration H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = scaled_mul_mem_filtration H.L A := L.exists_endomorphism_of_transcendence_basis fun x y => by
    rw [L.dot_killing_mul_vec_eq_trace_2, ← mulVec_mulVec, sum_mulVec, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, ← neg_neg (x ⬝ᵥ _), ← L.ad_skew_adjoint, L.ad_mul_vec_eq_neg_swap _ x, L.ad_mul_vec_eq_neg_swap _ y, mulVec_neg, neg_dotProduct, dotProduct_neg,
      neg_neg, L.ad_skew_adjoint, neg_neg, d, mulVec_mulVec, mulVec_single_one]; rfl
  rw [← nonsing_inv_mul_cancel_left _ (∑ i, _) u, this, nonsing_inv_mul _ u]
theorem sq_le_sum_coeff_mul_sum_norm (γ : growth_subalgebra.PairedRepresentationBounds H A) (q : A →+* B) (s : Function.Surjective q) (sq : ∀ x ∈ RingHom.ker q, ∀ y ∈ RingHom.ker q, x * y = 0)
    {h : transform_compatible n B} (a : valuation_transform_condition H Λ h) : ∃ g, valuation_transform_condition H Λ g ∧ g.map q = h := by
  classical
  have un : ∀ g : transform_compatible n A, g.map q = h → IsUnit g.det := fun g e => by
    obtain ⟨y, hy⟩ := (analytic_at_det_of_entries a).exists_right_inv
    obtain ⟨y, rfl⟩ := s y
    have : g.det * y - 1 ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_sub, map_mul, q.map_det, RingHom.mapMatrix_apply, e, hy, map_one, sub_self]
    exact .of_mul_eq_one (y * (2 - g.det * y)) (by linear_combination -sq _ this _ this)
  choose t ht using s
  let g : transform_compatible n A := of fun i j => if H.wt i - H.wt j ∈ Λ then t (h i j) else 0
  have e : g.map q = h := Matrix.ext fun i j => by
    by_cases z : H.wt i - H.wt j ∈ Λ
    · exact (congrArg q (if_pos z)).trans (ht _)
    · exact (congrArg q (if_neg z)).trans ((map_zero q).trans (commutes_with_projection.2 a.2 i j z).symm)
  have sg : g ∈ HomogeneousMonomialCircuit H A Λ := fun i j z => if_neg z
  have hI : ∀ x, (ad H.L A (g *ᵥ x) * g - g * ad H.L A x).map q = 0 := fun x => by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_mul, Matrix.map_mul, ← map_matrix_ad, ← map_matrix_ad, ← map_mul_vec_comp_eq_comp_mul_vec, e, a.1.2, sub_self]
  have N := exists_lift_of_jacobian_ne_zero (L.matrix_to_derivation_polynomial H.L A) L.ad_mul_vec_eq_neg_swap L.exists_section_derivative_matrix (adjoint_rationality_of_fixed_field γ.scaled_mul_mem_filtration) (fun y => by
      rw [← L.ad_eq_structure_matrix, ← mul_nonsing_inv_cancel_right _ (ad H.L A y)ᵀ γ.scaled_mul_mem_filtration, L.transpose_ad_mul_eq_neg_mul_ad, neg_mul, mul_neg, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ γ.scaled_mul_mem_filtration])
    sq (mul_nonsing_inv _ (un g e)) (fun x i j => congrFun₂ (hI x) i j) rfl
  simp only [← L.ad_eq_structure_matrix] at N
  refine (fun {f : transform_compatible n A} (N : L.SurjectiveParabolicLieEndomorphism H.L f) (s : f ∈ HomogeneousMonomialCircuit H A Λ) (e' : f.map q = h) =>
    (⟨f, ⟨⟨(isUnit_iff_isUnit_det _).2 (un _ e'), N⟩, commutes_with_projection.1 s⟩, e'⟩ : ∃ g, valuation_transform_condition H Λ g ∧ g.map q = h)) N
      (sub_mem sg (sum_mem fun i _ => ?_)) ?_
  · have s1 := growth_subalgebra.single_mem_relation_submodule (H := H) (R := A) (S := {H.wt i}) rfl
    refine growth_subalgebra.mul_mem_homogeneous_circuit (S := {v | v + H.wt i ∈ Λ}) (S' := {v | v - H.wt i ∈ Λ})
      (growth_subalgebra.ad_mem_of_support_subset (growth_subalgebra.mul_vec_mem_weight_submodule sg (ske_100 γ (S := {-H.wt i}) fun b z => ?_) ?_)) (sub_mem (growth_subalgebra.mul_mem_homogeneous_circuit (S := {v | v - H.wt i ∈ Λ})
        (growth_subalgebra.ad_mem_of_support_subset (growth_subalgebra.mul_vec_mem_weight_submodule sg s1 ?_)) sg fun v x w y => ?_) (growth_subalgebra.mul_mem_homogeneous_circuit sg (growth_subalgebra.ad_mem_of_support_subset s1) ?_)) fun v x w y => ?_
    · rw [mulVec_mulVec, mul_nonsing_inv _ γ.scaled_mul_mem_filtration, one_mulVec]; exact Pi.single_eq_of_ne (fun f => z (by rw [f]; rfl)) _
    · rintro v x _ rfl; simpa using x
    · rintro v x _ rfl; simpa using x
    · have := Λ.add_mem x y; rwa [sub_add_eq_add_sub] at this
    · rintro v x _ rfl; simpa using x
    · exact Set.mem_of_eq_of_mem (show v + w = v + H.wt i + (w - H.wt i) by abel) (Λ.add_mem x y)
  · rw [Matrix.map_sub _ (map_sub q), e, sub_eq_self, ← RingHom.mapMatrix_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [RingHom.mapMatrix_apply, Matrix.map_mul, hI, mul_zero]

theorem aeval_eq_zero_iff_linear_tests : val_166 p k g g' ↔ g.map (mk (span {(p : A) ^ k})) = g'.map (mk (span {(p : A) ^ k})) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem polynomial_subspace_action : val_166 p k g g' ↔ ∃ X, g = g' + (p : A) ^ k • X := ⟨fun h => by
    choose X hX using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of X, eq_add_of_sub_eq' (Matrix.ext hX)⟩,
  fun ⟨X, e⟩ i j => Ideal.mem_span_singleton.2 ⟨X i j, congrFun₂ (sub_eq_of_eq_add' e) i j⟩⟩
theorem valuation_endomorphism_refl : val_166 p k g g := aeval_eq_zero_iff_linear_tests.2 rfl
theorem valuation_endomorphism_condition_symm (h : val_166 p k g g') : val_166 p k g' g := aeval_eq_zero_iff_linear_tests.2 (aeval_eq_zero_iff_linear_tests.1 h).symm
theorem valuation_endomorphism_trans (h : val_166 p k g g') (h' : val_166 p k g' g'') : val_166 p k g g'' := aeval_eq_zero_iff_linear_tests.2 ((aeval_eq_zero_iff_linear_tests.1 h).trans (aeval_eq_zero_iff_linear_tests.1 h'))
theorem matrix_action_mul_eq_comp {f f' : transform_compatible n A} (h : val_166 p k g g') (h' : val_166 p k f f') : val_166 p k (g * f) (g' * f') :=
  aeval_eq_zero_iff_linear_tests.2 (by rw [Matrix.map_mul, Matrix.map_mul, aeval_eq_zero_iff_linear_tests.1 h, aeval_eq_zero_iff_linear_tests.1 h'])
theorem charpoly_coeff_abs_le {j : ℕ} (e : j ≤ k) (h : val_166 p k g g') : val_166 p j g g' := fun a b =>
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e) (h a b)
theorem map_derivation_matrix_eq_sum_1 (h : val_166 p k g g') (f : A →+* B) : val_166 p k (g.map f) (g'.map f) := fun i j => Ideal.mem_span_singleton.2 (by
  simpa using map_dvd f (Ideal.mem_span_singleton.1 (h i j)))
theorem valuation_endomorphism_zero : val_166 p 0 g g' := fun _ _ => Ideal.mem_span_singleton.2 (by simp)
theorem valuation_endomorphism_cancel_right {f : transform_compatible n A} (u : IsUnit f.det) (h : val_166 p k (g * f) (g' * f)) : val_166 p k g g' := by
  simpa only [mul_nonsing_inv_cancel_right _ _ u] using matrix_action_mul_eq_comp h (valuation_endomorphism_refl (g := f⁻¹))
theorem map_eq_of_prime_congruence (h : val_166 p (k + 1) g g') {f : A →+* B} (e : (p : B) = 0) : g.map f = g'.map f := Matrix.ext fun i j =>
  sub_eq_zero.1 (by simpa [e] using map_derivation_matrix_eq_sum_1 h f i j)
theorem power_series_lift_of_generators (P : comm_ring_condition p A) {x : A} (h : ∀ j, mk (span {(p : A) ^ j}) x = 0) : x = 0 :=
  analytic_slice_decomposition.eq_zero_of_forall_pow_dvd P.2 fun j => Ideal.span_singleton_pow (p : A) j ▸ Ideal.Quotient.eq_zero_iff_mem.1 (h j)
theorem is_unit_of_congruent (P : comm_ring_condition p A) {x : A} (h : IsUnit (mk (span {(p : A) ^ (k + 1)}) x)) : IsUnit x :=
  haveI := isLocalHom_of_le_jacobson_bot (span {(p : A) ^ (k + 1)})
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ (exists_section_derivative_matrix P) _ k.succ_pos))
  (isUnit_map_iff _ x).1 h
theorem automorphism_of_adjoint_congruences (P : comm_ring_condition p A) (h : ∀ j, valuation_transform_condition H Λ (g.map (mk (span {(p : A) ^ j})))) : valuation_transform_condition H Λ g :=
  ⟨⟨(isUnit_iff_isUnit_det _).2 (is_unit_of_congruent (k := 0) P (by rw [RingHom.map_det]; exact analytic_at_det_of_entries (h 1))), fun x => Matrix.ext fun a b =>
    sub_eq_zero.1 (power_series_lift_of_generators P fun j => by
      have := (h j).1.2 (mk _ ∘ x)
      rw [map_mul_vec_comp_eq_comp_mul_vec, map_matrix_ad, map_matrix_ad, ← Matrix.map_mul, ← Matrix.map_mul] at this
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ this a b)))⟩,
   commutes_with_projection.1 fun a b z => power_series_lift_of_generators P fun j => commutes_with_projection.2 (h j).2 a b z⟩
theorem exists_congruent_valuation_transform (γ : SeparatedWeightHypotheses H A) (P : comm_ring_condition p A) (a : valuation_transform_condition H Λ (g.map (mk (span {(p : A) ^ (k + 1)})))) :
    ∃ g', valuation_transform_condition H Λ g' ∧ val_166 p (k + 1) g' g := by
  have le : ∀ {i j : ℕ}, i ≤ j → span {(p : A) ^ j} ≤ span {(p : A) ^ i} := fun e =>
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e)
  let X := fun j => {f : transform_compatible n A // valuation_transform_condition H Λ (f.map (mk (span {(p : A) ^ (k + 1 + j)})))}
  have st : ∀ j (f : X j), ∃ f' : X (j + 1), val_166 p (k + 1 + j) f'.1 f.1 := fun j f => by
    obtain ⟨y, hy, e⟩ := sq_le_sum_coeff_mul_sum_norm (γ.map (mk _)).toPairedRepresentationBounds (Ideal.Quotient.factor (le (k + 1 + j).le_succ))
      (Ideal.Quotient.factor_surjective _) (fun x hx y hy => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine (map_mul _ x y).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (j := k + 1 + j + (k + 1 + j)) (by omega) ?_))
        rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]
        exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 hx) (Ideal.Quotient.eq_zero_iff_mem.1 hy)) f.2
    choose t ht using fun a b => Ideal.Quotient.mk_surjective (y a b)
    obtain rfl : (of t).map (mk _) = y := Matrix.ext ht
    exact ⟨⟨of t, hy⟩, aeval_eq_zero_iff_linear_tests.2 e⟩
  choose F hF using st
  let s : ∀ j, X j := Nat.rec ⟨g, a⟩ F
  have hs : ∀ j, val_166 p (k + 1 + j) (s (j + 1)).1 (s j).1 := fun j => hF j _
  choose t ht using fun a b => analytic_slice_decomposition.exists_adic_limit P.2 (fun j => (s j).1 a b) fun j =>
    Ideal.span_singleton_pow (p : A) j ▸ charpoly_coeff_abs_le (by omega) (valuation_endomorphism_condition_symm (hs j)) a b
  have ht' : ∀ j, val_166 p j (of t) (s j).1 := fun j => valuation_endomorphism_condition_symm fun a b => Ideal.span_singleton_pow (p : A) j ▸ ht a b j
  have h0 : ∀ j, val_166 p (k + 1) (s j).1 g := Nat.rec valuation_endomorphism_refl fun j h => valuation_endomorphism_trans (charpoly_coeff_abs_le (by omega) (hs j)) h
  exact ⟨of t, automorphism_of_adjoint_congruences P fun j => aeval_eq_zero_iff_linear_tests.1 (ht' j) ▸ map_aeval_matrix (s j).2 (Ideal.Quotient.factor (le (by omega))), 
    valuation_endomorphism_trans (ht' (k + 1)) (h0 (k + 1))⟩

theorem analytic_reduction_of_algebraic_bounds : finite_comparison_of_smooth_adjoin := fun _ _ _ σ => let ⟨c, c0, exists_factorial_unit_threshold_of_std⟩ := σ.exists_factorial_unit_threshold_of_std
  ⟨c, c0, fun _ _ _ hp hc _ A _ _ k P com_109 => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero com_109.ne'
    exact exists_congruent_valuation_transform (exists_factorial_unit_threshold_of_std c le_rfl A (is_unit_factorial_of_lt_prime_1 hp hc (exists_section_derivative_matrix P))).1 P⟩

end finite_scale_index.period_coordinate_list.PolynomialIdeal_4
