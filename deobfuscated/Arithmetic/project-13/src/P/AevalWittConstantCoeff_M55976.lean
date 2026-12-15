import P.CoordinateRelationTerm_M23031
import P.TotalDegreePderivLeOfLeSucc_M35886
import P.PolynomialSpecializationConditionHolds_M25069
import P.EvVariable_M51214

section

namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

private lemma flatten_constant {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem polynomial_coefficient_condition_holds_8 : polynomial_coefficient_condition_35 := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : AnalyticCoordinateData K (m + 1) ι →ₐ[K] GradedVanishingFiltration (MvPolynomial (Fin n) K) n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => coordinate_relation_term_3 m (e.symm i)) (q.coeff b') *
        (∏ i, X (coordinate_relation_term_3 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (block_coordinate_index p i) b')) *
        ∏ v ∈ b'.support, X (coordinate_relation_term_1 m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (block_coordinate_index p i) b')) * monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => coordinate_relation_term_3 m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert flatten_constant (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (coordinate_relation_term_3 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (block_coordinate_index p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (block_coordinate_index p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [coordinate_relation_term_3]
    have h3 :
        Φ (∏ v ∈ b'.support, X (coordinate_relation_term_1 m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [coordinate_relation_term_1]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (reindex_integral_polynomial_model p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (block_coordinate_index p i) b) := by
    unfold reindex_integral_polynomial_model
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ eva_108
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h eva_108, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, coeff_zero_mem_weight_filtration] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm

end w_arith.V.CoprimeSumHypotheses

end

section

noncomputable section

namespace w_arith.V.CoprimeSumHypotheses

open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open Fintype (card)

private lemma witt_eval_rename_1 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    witt_vector_mv_polynomial_eval p K x (rename f P) = witt_vector_mv_polynomial_eval p K (x ∘ f) P := by
  simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_rename]

private lemma aeval_witt_constant_coeff {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (witt_vector_mv_polynomial_eval p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [witt_vector_mv_polynomial_eval, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X]

private lemma jacobian_det_reindex_witt {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (reindex_witt_polynomial e ρ i)).det = rename e (complement_jacobian ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (reindex_witt_polynomial e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [reindex_witt_polynomial, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, complement_jacobian, AlgHom.map_det]
  rfl

private lemma universal_polynomial_coeff_zero_1 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K a).coeff 0 = X (coordinate_relation_term_3 m a) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma universal_polynomial_coeff_succ {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (coordinate_relation_term_1 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl

private lemma graded_vanishing_estimate_1 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → GradedVanishingFiltration (MvPolynomial (Fin n) K) n M) (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * siegel_family_bound p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : MultivariatePolynomial_2.weighted_polynomial_relation_1 (siegel_family_bound p) w q) :
    eval₂ (aeval x₀).toRingHom g (weighted_coordinate_substitution p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (block_coordinate_index p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold weighted_coordinate_substitution
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have complex_coordinates : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * siegel_family_bound p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, complex_coordinates]
  have height_bound_prod : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * siegel_family_bound p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (siegel_family_bound p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have ten_101 : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (siegel_family_bound p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (siegel_family_bound p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [height_bound_prod, ← ten_101]
  ring

section Degree

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma weighted_submodule_mono {γ γ' : ℝ} (h : γ' ≤ γ) {Q : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ) :
    Q ∈ weighted_polynomial_submodule_1 p dep K ω γ' :=
  mem_filtration_iff_support.2 fun a ha => h.trans (mem_filtration_iff_support.1 hQ a ha)

private lemma one_mem_weighted_submodule : (1 : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω 0 := by
  classical
  refine mem_filtration_iff_support.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [← C_1, coeff_C]; simp [Ne.symm h])
  subst ha0
  simp [finrank_adjoin_le_card_of_galois_labels]

private lemma prod_mem_weighted_submodule {α : Type} (s : Finset α) (f : α → Pol_101 K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ weighted_polynomial_submodule_1 p dep K ω (γ i)) : ∏ i ∈ s, f i ∈ weighted_polynomial_submodule_1 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one_mem_weighted_submodule : (1 : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weighted_submodule (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma moment_mem_weighted_submodule (v : RelationTerm dep) (c : ℕ) :
    (X v ^ c : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω (c * (ω v.1.1 * exists_monic_division_degree_bound p v)) := by
  classical
  refine mem_filtration_iff_support.2 fun a ha => ?_
  rw [X_pow_eq_monomial, support_monomial] at ha
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]

end Degree

private lemma relation_weight_eq_sum_2 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (block_coordinate_index p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [block_coordinate_index, hi']]
  simp [block_coordinate_index]

private lemma polynomial_extension_of_coordinate_relations {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : WittCoordinateLift p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (b : Fin n × Fin M →₀ ℕ) (hb : ∀ i, L * p ^ M ≤ Finsupp.weight (block_coordinate_index p i) b) :
    eval₂ f g (monomial b 1) ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ weighted_polynomial_submodule_1 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_loc_17015 : ∀ (k : ν) (j : Fin M),
      exists_monic_division_degree_bound p (coordinate_relation_term_1 M (k, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / p ^ M := by
    intro k j
    change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / p ^ (M + 1) = _
    rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']
  have key : ∀ i, (L : ℝ) ≤
      ∑ j : Fin M, (b (i, j) : ℝ) * ((p : ℝ) ^ ((j : ℕ) + 1) / p ^ M) := by
    intro i
    have h := hb i
    rw [relation_weight_eq_sum_2] at h
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, le_div_iff₀ (pow_pos hp M)]
    exact_mod_cast h
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type, ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)),
    Fintype.prod_sum_type]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨∏ k, ∏ j : Fin M, X (coordinate_relation_term_1 M (k, j)) ^ b (e (.inr k), j), ?_, ?_⟩)
  · refine weighted_submodule_mono ?_ (prod_mem_weighted_submodule _ _ _ fun k _ => prod_mem_weighted_submodule _ _ _ fun j _ =>
      moment_mem_weighted_submodule (coordinate_relation_term_1 M (k, j)) (b (e (.inr k), j)))
    calc ((card ν * L : ℕ) : ℝ) = ∑ _k : ν, (L : ℝ) := by simp [Finset.card_univ]
      _ ≤ _ := Finset.sum_le_sum fun k _ => (key (e (.inr k))).trans (le_of_eq
          (Finset.sum_congr rfl fun j _ => by rw [h_loc_17015]; simp))
  · simp only [map_prod, map_pow, ev_variable, hg]
    rfl

private lemma polynomial_lift_of_coordinate_relations {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : WittCoordinateLift p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (T : GradedVanishingFiltration (MvPolynomial (Fin n) K) n M)
    (hT : ∀ b ∈ T.support, ∀ i, L * p ^ M ≤ Finsupp.weight (block_coordinate_index p i) b) :
    eval₂ f g T ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ weighted_polynomial_submodule_1 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  rw [T.as_sum, eval₂_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  rw [show monomial b (T.coeff b) = C (T.coeff b) * monomial b 1 by rw [C_mul_monomial, mul_one],
    eval₂_mul, eval₂_C]
  exact Ideal.mul_mem_left _ _ (polynomial_extension_of_coordinate_relations e R f g hg L b (hT b hb))

theorem polynomial_specialization_criterion_holds : polynomial_specialization_criterion_3 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ l y D w e η hη q _ hw h_mem_816
  set U := exists_universal_support_polynomial p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : WittCoordinateLift p (Fin (card (σ ⊕ ν))) (AnalyticCoordinateData K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (witt_vector_mv_polynomial_eval p K x (Matrix.of fun i j => pderiv j (reindex_witt_polynomial e ρ i)).det).coeff 0 =
      (witt_vector_mv_polynomial_eval p K U (complement_jacobian ρ)).coeff 0 := by
    rw [jacobian_det_reindex_witt, witt_eval_rename_1, hxe]
  have h_loc_20836 : aeval (fun l => (x l).coeff 0) (witt_system_polynomial (p := p) (reindex_witt_polynomial e ρ)) =
      (witt_vector_mv_polynomial_eval p K x (Matrix.of fun i j => pderiv j (reindex_witt_polynomial e ρ i)).det).coeff 0 :=
    aeval_witt_constant_coeff x _
  have hlift : (witt_vector_mv_polynomial_eval p K U (complement_jacobian ρ)).coeff 0 ^ (2 * w) * reindex_integral_polynomial_model p K e (2 ^ l) D q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (witt_vector_mv_polynomial_eval p K x (reindex_witt_polynomial e ρ v'.1)).coeff (v'.2 + 1))
        (weighted_coordinate_substitution p K D w (witt_system_polynomial (p := p) (reindex_witt_polynomial e ρ)) η q) := by
    rw [graded_vanishing_estimate_1 D w _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [h_loc_20836]; exact hη _ x v) hw, h_loc_20836, hΔ]
    refine congrArg (_ * ·) ?_
    unfold reindex_integral_polynomial_model
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_loc_25116 : (aeval fun i => (X (coordinate_relation_term_3 (2 ^ l) (e.symm i)) : AnalyticCoordinateData K (2 ^ l + 1) (σ ⊕ ν))) =
        rename fun i => coordinate_relation_term_3 (2 ^ l) (e.symm i) := algHom_ext fun i => by simp
    simp only [hx, hU, universal_polynomial_coeff_zero_1, universal_polynomial_coeff_succ, h_loc_25116]
  unfold mem_witt_ideal_saturation
  refine ⟨2 * w, ?_⟩
  rw [hlift]
  refine polynomial_lift_of_coordinate_relations e (fun i => witt_vector_mv_polynomial_eval p K U (ρ i)) _ _ (fun k j => ?_) (l - y - 4) _
    fun b hb i => ?_
  · simp only [hx]
    rw [show reindex_witt_polynomial e ρ (e (.inr k)) = rename e (ρ k) by simp [reindex_witt_polynomial],
      witt_eval_rename_1, hxe]
  · have szp_100 : ¬ ∃ i, Finsupp.weight (block_coordinate_index p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
      fun h => (mem_support_iff.1 hb) (h_mem_816 b h)
    simp only [not_exists, not_lt] at szp_100
    rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (szp_100 i)

end w_arith.V.CoprimeSumHypotheses

end

end

section

namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open Fintype (card)

theorem multivariate_degree_hypothesis_holds : multivariate_degree_hypothesis := by
  intro hU hlo_166 eva_108 h_mem_816 h_loc_17562 hch h_loc_18314 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (reindex_witt_polynomial e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold reindex_witt_polynomial
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, h_loc_6048, h_mem_2276⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (reindex_witt_polynomial e ρ) hf
  obtain ⟨q, tan_101, hc, ht, hw, h_arg_11417, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 h_loc_18314 η h_loc_6048 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (block_coordinate_index p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨reindex_integral_polynomial_model p K e (2 ^ l) (l + 10 * g + 10) q, eva_108 p K _ _ e _ _ q ht' tan_101,
    hlo_166 p K _ _ e _ _ q hc ht', h_mem_816 p K σ ν ρ l y _ _ e η h_mem_2276 q ht' hw hk, ?_⟩
  exact h_loc_17562 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw h_arg_11417

end w_arith.V.CoprimeSumHypotheses

end

section

namespace w_arith.V.CoprimeSumHypotheses

theorem polynomial_evaluation_condition_holds_3 : polynomial_evaluation_condition_39 :=
  multivariate_degree_hypothesis_holds multivariate_polynomial_condition_holds_6 polynomial_specialization_condition_holds_8 polynomial_coefficient_condition_holds_8
    polynomial_specialization_criterion_holds polynomial_degree_condition_holds_13

end w_arith.V.CoprimeSumHypotheses

end
