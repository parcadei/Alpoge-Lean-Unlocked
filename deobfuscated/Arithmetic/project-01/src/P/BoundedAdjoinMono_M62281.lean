import P.WittLiftOfMatrix_M47094

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

variable {p : ℕ} [Fact p.Prime]

private def map_relation_term {ι ι' : Type} (n : ℕ) (f : ι → ι') (v : RelationTerm fun _ : ι => n) :
    RelationTerm fun _ : ι' => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

private theorem map_relation_term_injective {ι ι' : Type} (n : ℕ) {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (map_relation_term n f) := by
  rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, l⟩, hl⟩ h
  have h' := congrArg Subtype.val h
  simp only [map_relation_term, Prod.mk.injEq] at h'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  exact ⟨hf h'.1, h'.2⟩

omit [Fact p.Prime] in
private theorem weight_rename_of_proportional {ι ι' : Type} (n : ℕ) (f : ι → ι') (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.mapDomain (map_relation_term n f) a) = finrank_adjoin_le_card_of_galois_labels p 1 a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

omit [Fact p.Prime] in
private theorem witt_lift_bound_of_reindex (K : Type) [Field K] (n : ℕ) {κ κ' S : Type} [CommRing S]
    [Algebra K S] (f : κ → κ') (hf : Function.Injective f) (r : WittCoordinateLift p κ S) (r' : WittCoordinateLift p κ' S)
    (h : ∀ i, r' (f i) = r i) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 a ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 b).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weighted_polynomial_submodule_1 p (fun _ : κ' => n) K 1 a' ⊓ weight_filtration_1 p (fun _ : κ' => n) K 1 b').map
        (ev K (fun _ : κ' => n) r').toLinearMap := by
  classical
  rintro _ ⟨P, hP, rfl⟩
  have hsupp := support_rename_of_injective (f := map_relation_term n f) (p := P) (map_relation_term_injective n hf)
  obtain ⟨h1, h2⟩ := hP
  refine ⟨rename (map_relation_term n f) P, ⟨?_, ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, weighted_polynomial_submodule_1, mem_restrictSupport_iff] at h1 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h_loc_7839 := h1 he
    simp only [Set.mem_ofPred_eq, weight_rename_of_proportional] at h_loc_7839 ⊢
    exact ha.trans h_loc_7839
  · simp only [SetLike.mem_coe, weight_filtration_1, mem_restrictSupport_iff] at h2 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h_loc_809 := h2 he
    simp only [Set.mem_ofPred_eq, weight_rename_of_proportional] at h_loc_809 ⊢
    exact h_loc_809.trans hb
  · simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
    exact congrArg (fun g => aeval g P) (funext fun v => by simp [map_relation_term, h])

section polynomial_direction_condition_1
variable {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

private theorem witt_submodule_add_le (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (w : η → WittVector p S) (a b : ℝ) :
    witt_evaluation_submodule p K n w a * witt_evaluation_submodule p K n w b ≤ witt_evaluation_submodule p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (special_linear p K n η S w).2.2.1 a b _ _ hy hz

private theorem witt_evaluation_mul_mem (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (w : η → WittVector p S)
    (M : Submodule K S) {a b : ℝ} {y z : S} (hy : y ∈ M * witt_evaluation_submodule p K n w a)
    (hz : z ∈ witt_evaluation_submodule p K n w b) : z * y ∈ M * witt_evaluation_submodule p K n w (a + b) := by
  have h1 : z * y ∈ witt_evaluation_submodule p K n w b * (M * witt_evaluation_submodule p K n w a) := Submodule.mul_mem_mul hz hy
  rw [mul_left_comm] at h1
  have h2 : witt_evaluation_submodule p K n w b * witt_evaluation_submodule p K n w a ≤ witt_evaluation_submodule p K n w (a + b) := by
    rw [add_comm a b]
    exact witt_submodule_add_le special_linear w b a
  exact mul_le_mul' le_rfl h2 h1

private theorem witt_evaluation_product_mono (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (w : η → WittVector p S)
    {M M' : Submodule K S} {a b : ℝ} (hM : M ≤ M') (hab : a ≤ b) :
    M * witt_evaluation_submodule p K n w a ≤ M' * witt_evaluation_submodule p K n w b :=
  mul_le_mul' hM ((special_linear p K n η S w).1 hab)

private theorem boa_100 (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (w : η → WittVector p S) {c c' : ℝ}
    (hc : c ≤ c') {a : WittVector p S} (ha : bounded_adjoin_representation p K n w c a) : bounded_adjoin_representation p K n w c' a := by
  intro j hj
  refine (special_linear p K n η S w).1 ?_ (ha j hj)
  gcongr

private theorem witt_map_adjoin_representation (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (w : η → WittVector p S) (b : WittVector p K) :
    bounded_adjoin_representation p K n w 0 (WittVector.map (algebraMap K S) b) := by
  intro j _
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (special_linear p K n η S w).2.1

private theorem bounded_adjoin_representation_pow (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (w : η → WittVector p S) {c : ℕ}
    {a : WittVector p S} (ha : bounded_adjoin_representation p K n w c a) (e : ℕ) :
    bounded_adjoin_representation p K n w (e * c : ℕ) (a ^ e) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := special_linear p K n η S w
  induction e with
  | zero => simpa using hint 1
  | succ e ih =>
    rw [pow_succ, show (e + 1) * c = e * c + c by ring]
    exact hmul _ _ _ _ ih ha

private theorem bounded_witt_evaluation (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) (w : η → WittVector p S) {ι : Type}
    {c d : ℕ} (x : ι → WittVector p S) (hx : ∀ l, bounded_adjoin_representation p K n w c (x l))
    (f : MvPolynomial ι (WittVector p K)) (hf : f.totalDegree ≤ d) :
    bounded_adjoin_representation p K n w (d * c : ℕ) (witt_vector_mv_polynomial_eval p K x f) := by
  classical
  obtain ⟨-, -, -, -, hint, log_height_add_le_of_finrank_le, hmul, -⟩ := special_linear p K n η S w
  have house_zero_2 : bounded_adjoin_representation p K n w (d * c : ℕ) 0 :=
    boa_100 special_linear w (by positivity) (by simpa using hint 0)
  rw [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_induction _ (bounded_adjoin_representation p K n w (d * c : ℕ)) (fun a b ha hb => (log_height_add_le_of_finrank_le _ a b ha hb).1)
    house_zero_2 fun s hs => ?_
  have key : ∀ t : Finset ι, bounded_adjoin_representation p K n w ((∑ i ∈ t, s i) * c : ℕ) (∏ i ∈ t, x i ^ s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hint 1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
      exact hmul _ _ _ _ (bounded_adjoin_representation_pow special_linear w (hx a) (s a)) ih
  have h1 := hmul 0 _ _ _ (by simpa using witt_map_adjoin_representation special_linear w (f.coeff s)) (key s.support)
  refine boa_100 special_linear w ?_ h1
  have hs' : (∑ i ∈ s.support, s i) ≤ d := (le_totalDegree hs).trans hf
  have : (∑ i ∈ s.support, s i) * c ≤ d * c := Nat.mul_le_mul_right c hs'
  exact_mod_cast (by omega : 0 + (∑ i ∈ s.support, s i) * c ≤ d * c)

end polynomial_direction_condition_1

omit [Fact p.Prime] in
private theorem total_degree_partial_derivative_le {σ R : Type} [CommRing R] (P : MvPolynomial σ R) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _)
    |>.trans' (Finset.sum_le_sum fun j _ => by simp)

omit [Fact p.Prime] in
private theorem twice_sum_refinement_le_index {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (I : Mat_100 fun _ : κ => m + 1) : 2 * ∑ a, exists_ring_maps_with_nilpotent_images p I a ≤ index p m Γ I := by
  simp only [exists_ring_maps_with_nilpotent_images, index, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hj : v.1.2 < m + 1 := v.2
  have h2 : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := by gcongr

omit [Fact p.Prime] in
private theorem coeff_eval_eq_sum_support {m : ℕ} {ι κ S : Type} [CommRing S]
    (y : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1)) (P : Pol_101 S fun _ : ι => m + 1)
    (I : Mat_100 fun _ : κ => m + 1) :
    (ev S (fun _ : ι => m + 1) y P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S (fun _ : ι => m + 1) y (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  have h : monomial I' (P.coeff I') = P.coeff I' • monomial I' (1 : S) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

private theorem polynomial_sum_le_tenth_power (c k : ℕ) :
    (c + k + 2) ^ 6 + (k * c + c) * k + (c + k + 2) ^ 4 ≤ (c + k + 2) ^ 10 := by
  set N := c + k + 2 with hN
  have h2 : 2 ≤ N := by omega
  have e1 : (k * c + c) * k ≤ N ^ 6 := by
    have : (k * c + c) * k = (k + 1) * c * k := by ring
    rw [this]
    calc (k + 1) * c * k ≤ N * N * N := by gcongr <;> omega
      _ = N ^ 3 := by ring
      _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have spe_100 : 3 * N ^ 6 ≤ N ^ 10 := by
    have : 3 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
    calc 3 * N ^ 6 ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ this
      _ = N ^ 10 := by ring
  omega

private theorem threshold_trichotomy {q θ t k a b u i s : ℕ} (hq : 0 < q) (exists_spanning_coordinates : t ≤ k)
    (hab : a + b ≤ i + s + u)
    (hi : i < (θ + 1) * q) (hs : s + 3 * q ≤ t * q) :
    q ≤ u ∨ (b + q ≤ t * q ∧ a ≤ (θ + k + 1) * q) ∨ a < θ * q := by
  have hk : t * q ≤ k * q := Nat.mul_le_mul_right q exists_spanning_coordinates
  have e1 : (θ + 1) * q = θ * q + q := by ring
  have e2 : (θ + k + 1) * q = θ * q + k * q + q := by ring
  rw [e1] at hi
  rw [e2]
  omega

theorem polynomial_specialization_condition_holds_11 : polynomial_reduction_of_extension := by
  intro special_linear hB hT hS p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v A w 𝔅 I hΓ hk exists_spanning_coordinates
    hρ hQ hxv hg hei_109 h_loc_11950 hI hA
  have tan_101 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have h_monic_15 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast tan_101
  rw [hT p m Γ θ k ((c + k + 2) ^ 4) K S σ ν κ η ρ Q x g v w I hΓ hk hρ hQ hg hI,
    coeff_eval_eq_sum_support]
  refine Submodule.sum_mem _ fun I' _ => ?_
  have hsub := hS p m Γ θ c k K S σ ν κ η ρ x v A w I' I hΓ hk hρ hxv hI
  obtain ⟨-, -, -, -, hint, log_height_add_le_of_finrank_le, hmul, h_loc_8774⟩ := special_linear p K (m + 1) η S w
  have hτ : ∀ i, bounded_adjoin_representation p K (m + 1) w ((k * c + c : ℕ) : ℝ) (witt_coordinate_matrix_lift_1 p ρ x v A i) := by
    intro i
    unfold witt_coordinate_matrix_lift_1
    refine Finset.sum_induction _ (bounded_adjoin_representation p K (m + 1) w ((k * c + c : ℕ) : ℝ))
      (fun a b ha hb => (log_height_add_le_of_finrank_le _ a b ha hb).1)
      (boa_100 special_linear w (by positivity) (by simpa using hint 0)) fun l _ => ?_
    exact hmul (k * c) c _ _ (bounded_witt_evaluation special_linear w x (fun l => (hxv l).1) _
      ((total_degree_partial_derivative_le _ _).trans (hρ i.1))) ((hxv l).2 i.2)
  have h_loc_23830 := twice_sum_refinement_le_index (p := p) hΓ I
  have hsplit := Finset.sum_compl_add_sum A (fun a => exists_ring_maps_with_nilpotent_images p I a)
  have h_le_7363 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have e1 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have e2 : (θ + k + 1) * p ^ m = θ * p ^ m + k * p ^ m + p ^ m := by ring
  have h_loc_12195 : ((c + k + 2) ^ 6 : ℕ) + ((k * c + c) * k : ℕ) + ((c + k + 2) ^ 4 : ℕ) ≤
      ((c + k + 2) ^ 10 : ℕ) := polynomial_sum_le_tenth_power c k
  have h_loc_23254 : (((c + k + 2) ^ 6 : ℕ) : ℝ) + ((k * c + c : ℕ) : ℝ) * k +
      (((c + k + 2) ^ 4 : ℕ) : ℝ) ≤ (((c + k + 2) ^ 10 : ℕ) : ℝ) := by exact_mod_cast h_loc_12195
  rw [← LinearMap.mulLeft_apply (R := K) (A := S), ← Submodule.mem_comap]
  refine SetLike.le_def.mp (iSup₂_le fun U hU => ?_) hsub
  intro e he
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
  obtain ⟨dedekind_valuation, double_le_scaled_pow⟩ := hU
  have h_loc_10156 : U ≤ k * p ^ m := by omega
  have h_loc_14941 : (U : ℝ) / (p : ℝ) ^ m ≤ k := by
    rw [div_le_iff₀ h_monic_15]
    exact_mod_cast h_loc_10156
  have h_mem_1152 : e ∈ witt_evaluation_submodule p K (m + 1) w (((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) +
      (((c + k + 2) ^ 4 : ℕ) : ℝ)) := by
    refine (mul_le_mul' ?_ le_rfl |>.trans (witt_submodule_add_le special_linear w _ _)) he
    exact (Submodule.map_mono inf_le_right).trans (h_loc_8774 _ _ _ _ hτ)
  have h_loc_16229 : ((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) ≤ ((k * c + c : ℕ) : ℝ) * k :=
    mul_le_mul_of_nonneg_left h_loc_14941 (by positivity)
  rcases threshold_trichotomy tan_101 exists_spanning_coordinates dedekind_valuation hI hA with h1 | ⟨h2, h3⟩ | h3
  ·
    have h_le_162 : index p m Γ I' ≤ (θ + k + 1) * p ^ m := by omega
    have hc := hB p m Γ θ c k ((θ + k + 1) * p ^ m) K S σ ν η ρ Q x g w I' hΓ hk hQ
      (fun l => (hxv l).1) hg h_le_162
    have lie_bracket_eq_zero_of_ne : e ∈ witt_coordinate_span_1 p K (m + 1) k (fun i : ν × Option A =>
        i.2.elim (witt_vector_mv_polynomial_eval p K x (ρ i.1)) fun a => ∑ l, witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i.1)) * v l a) *
        witt_evaluation_submodule p K (m + 1) w (((c + k + 2) ^ 4 : ℕ) : ℝ) := by
      have hinj : Function.Injective (fun i : ν × A => (i.1, (some i.2 : Option A))) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rw [h.1, h.2]
      have h_loc_25080 : (1 : ℝ) ≤ (U : ℝ) / (p : ℝ) ^ m := by
        rw [le_div_iff₀ h_monic_15, one_mul]
        exact_mod_cast h1
      have hle : witt_coefficient_span p m ρ x v A U ≤ witt_coordinate_span_1 p K (m + 1) k (fun i : ν × Option A =>
          i.2.elim (witt_vector_mv_polynomial_eval p K x (ρ i.1)) fun a =>
            ∑ l, witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i.1)) * v l a) := by
        unfold witt_coefficient_span witt_coordinate_span_1
        exact witt_lift_bound_of_reindex K (m + 1) _ hinj (witt_coordinate_matrix_lift_1 p ρ x v A) _
          (fun i => by simp [witt_coordinate_matrix_lift_1]) h_loc_25080 h_loc_14941
      exact witt_evaluation_product_mono special_linear w hle le_rfl he
    have := witt_evaluation_mul_mem special_linear w _ lie_bracket_eq_zero_of_ne hc
    refine witt_evaluation_product_mono special_linear w le_sup_right ?_ this
    have h0 : (0 : ℝ) ≤ ((k * c + c : ℕ) : ℝ) * k := by positivity
    linarith
  ·
    have hc := h_loc_11950 I' h3 h2
    have := witt_evaluation_mul_mem special_linear w _ hc h_mem_1152
    rw [mul_comm e] at this
    refine witt_evaluation_product_mono special_linear w ?_ ?_ this
    · refine le_trans ?_ le_sup_right
      exact witt_lift_bound_of_reindex K (m + 1) (fun i : ν => (i, (none : Option A)))
        (fun i j h => (Prod.mk.inj h).1) _ _ (fun i => by simp) le_rfl le_rfl
    · linarith
  ·
    have hc := hei_109 I' h3
    have := witt_evaluation_mul_mem special_linear w _ hc h_mem_1152
    rw [mul_comm e] at this
    exact witt_evaluation_product_mono special_linear w le_sup_left (by linarith) this

end w_arith.FixedDegree_1
