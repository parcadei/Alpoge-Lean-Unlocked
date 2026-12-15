import P.DerivationFrameBaseChange_M89406
import P.PadicComplexValuation_M16023
set_option autoImplicit false

namespace AlgebraicCoordinates_1.C
open E291425 MvPolynomial NumberFieldPolynomials_1
noncomputable section
section
variable {k Φ ι κ : Type} [Field k] [Field Φ] [Algebra k Φ] [Fintype ι] [Fintype κ] {v O : Place_1 k Φ} {x : Φ}
  {y : ι → Φ} {p : ι → k}
omit [Fintype ι] in
theorem valuation_compatibility_of_smul {h : Φ} (c : v.valuation_tuple_compatibility (h • y) p) : v.valuation_tuple_compatibility y p :=
  ⟨c.1, c.2.elim fun a e => ⟨a * h, fun i => by rw [mul_assoc]; exact e i⟩⟩
omit [Fintype κ] in
theorem valuation_compatible_homogeneous (c : v.valuation_tuple_compatibility y p) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : v.valuation_tuple_compatibility (fun i => aeval y (G i)) fun i => eval p (G i) :=
  ⟨fun e => c.1 (nd p (congrFun e)), c.2.elim fun s e => ⟨s ^ a, fun i => by
    rw [← aeval_smul_of_homogeneous_3 (hG i)]; exact symplectic_phase_eq zero_le_one e _⟩⟩
theorem exists_nonzero_integer_specialization [Infinite k] {A : MvPolynomial (Fin 2) k} {m : ℕ} (hA : A.IsHomogeneous m) (hx : Transcendental k x)
    (h : aeval ![x, 1] A = 0) : A = 0 := by
  have ev : ∀ {L : Type} [CommRing L] [Algebra k L] (c : L),
      Polynomial.aeval c (aeval ![Polynomial.X, 1] A : Polynomial k) = aeval ![c, 1] A := fun c => by
    rw [comp_aeval_apply]
    exact congrArg (aeval · A) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := _root_.transcendental_iff.1 hx _ ((ev x).trans h)
  refine (mul_eq_zero.1 (MvPolynomial.funext fun y => ?_)).resolve_right (X_ne_zero 1)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, map_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), aeval_smul_of_homogeneous_3 hA] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))
theorem valuation_tuple_of_integral_matrix {c : k} (h : IntegralMatrixHypotheses v x c) : v.valuation_tuple_compatibility ![x, 1] ![c, 1] :=
  ⟨fun e => one_ne_zero (congrFun e 1), 1, Fin.forall_fin_two.2 ⟨by simpa [IntegralMatrixHypotheses] using h, by simp⟩⟩
theorem valuation_compatible_at_infinity (h : O.valuation_pow_degree_le_of_total_degree_le x < 0) : O.valuation_tuple_compatibility ![x, 1] ![1, 0] :=
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  ⟨fun e => one_ne_zero (congrFun e 0), x⁻¹, Fin.forall_fin_two.2
    ⟨by simp [x0], by simpa using (O.valuation_exponent_spec_1 x⁻¹).mono (m := 1) (by rw [O.valuation_exponent_inv_3]; omega)⟩⟩
omit [Fintype ι] in
theorem valuation_tuple_smul (c : v.valuation_tuple_compatibility y p) {a : k} (a0 : a ≠ 0) : v.valuation_tuple_compatibility y (a • p) :=
  ⟨smul_ne_zero a0 c.1, c.2.elim fun u e => ⟨a • u, fun j => by
    convert (e j).smul a using 1
    rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]⟩⟩
theorem MinimalPole.valuation_pair_one_supported (h : MinimalPole O x) : O.valuation_pair_one_supported ![x, 1] = O.valuation_pow_degree_le_of_total_degree_le x ∧ ∀ v, v ≠ O → v.valuation_pair_one_supported ![x, 1] = 0 :=
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  ⟨Place_1.valuation_eq_of_exact_order (i := 0) (Fin.forall_fin_two.2 ⟨O.valuation_exponent_spec_1 x, O.order_one_iff_nonunit.mono h.neg.le⟩) (by simp [O.domain_condition_iff_valuation_le x0]),
    fun v wed_100 => Place_1.valuation_eq_of_exact_order (i := 1) (Fin.forall_fin_two.2 ⟨h.reg v wed_100, v.order_one_iff_nonunit⟩) (by simp [Place_1.order_condition_iff_div_uniformizer])⟩

variable [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ]
theorem homogeneous_eval_ne_zero_and_place (hy : y ≠ 0) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) (v : Place_1 k Φ) :
    (fun i => aeval y (G i)) ≠ 0 ∧ v.valuation_pair_one_supported (fun i => aeval y (G i)) = a * v.valuation_pair_one_supported y := by
  obtain ⟨t, ht⟩ := v.exists_center_of_proper_1 hy
  obtain ⟨i, hi⟩ := not_forall.1 (mt (nd t) ht.1)
  rw [← ht.pullback_place_iff (hG i), Place_1.pullback_place_iff (hG i)] at hi
  exact ⟨fun e => hi ((congrFun e i).symm ▸ v.local_rank_bound_of_over _), Place_1.valuation_eq_of_exact_order (i := i)
    (fun j => by simpa using (Place_1.pullback_place_iff (hG j)).1 (v.eq_zero_of_valuation_independence y _)) hi⟩
theorem MinimalPole.exists_alg_closed_valuation_extension (h : MinimalPole O x) {t : Fin 2 → k} (ht : t ≠ 0) : ∃ v : Place_1 k Φ, v.valuation_tuple_compatibility ![x, 1] t := by
  by_cases e : t 1 = 0
  · refine ⟨O, ?_⟩
    convert valuation_tuple_smul (valuation_compatible_at_infinity h.neg) (a := t 0) fun s => ht (_root_.funext (Fin.forall_fin_two.2 ⟨s, e⟩))
    exact _root_.funext (Fin.forall_fin_two.2 (by simp [e]))
  obtain ⟨a1, -, -⟩ := h.fg_adjoin_and_is_transcendence_basis (t 0 / t 1)
  obtain ⟨T, t1, t2⟩ := exists_finset_covering_complex_roots (k := k) (x - algebraMap k Φ (t 0 / t 1))
  obtain ⟨v, wed_100, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by have := a1.neg; rw [a1.reg.map_ne_zero_and_degree_eq]; omega))
  refine ⟨v, ?_⟩
  convert valuation_tuple_smul (valuation_tuple_of_integral_matrix (v.order_condition_iff_div_uniformizer.2 (.inr ((t1 v).1 wed_100)))) e
  exact _root_.funext (Fin.forall_fin_two.2 (by simp [mul_div_cancel₀ _ e]))
theorem MinimalPole.map_pow_and_aeval_of_map_mul_right (h : MinimalPole O x) (h1 : O.valuation_pow_degree_le_of_total_degree_le x = -1) (N : ℕ) : ∀ b, EquivariantDomainMap O b → O.domain_vector_condition b (-N) →
    ∃ A : MvPolynomial (Fin 2) k, A.IsHomogeneous N ∧ aeval ![x, 1] A = b := by
  induction N with
  | zero =>
    intro b r e
    obtain ⟨c, rfl⟩ := r.const ((domain_iff_le_exponent O le_rfl).1 e)
    exact ⟨C c, isHomogeneous_C _ c, aeval_C _ c⟩
  | succ N ih =>
    intro b r e
    obtain ⟨c, hc⟩ := dist_le_of_rare_residue_error (pow_ne_zero (N + 1) fun e : x = 0 => by simp [e] at h1) (e.mono (by simp [h1]))
    obtain ⟨A, a1, a2⟩ := ih _ (fun v wed_100 => (r v wed_100).fg_adjoin_and_is_transcendence_basis ((h.reg.pow _ v wed_100).smul c)) (hc.mono (by simp [h1]))
    exact ⟨_, (a1.mul (isHomogeneous_X k 1)).add ((isHomogeneous_X_pow 0 _).C_mul c), by simp [a2, Algebra.smul_def]⟩
end

variable {K : Type} [Field K] [NumberField K] {P P' : WittCoordinateLift (padic_matrix_set_transform K) 2}
theorem bounded_generated_family_transfer {ι τ : Type} (A : ι → MvPolynomial τ (padic_matrix_set_transform K)) {j : ι} (h0 : A j ≠ 0)
    (h : ∀ σ : padic_matrix_set_transform K ≃ₐ[K] padic_matrix_set_transform K, ∃ c, ∀ i, map (σ : padic_matrix_set_transform K →+* padic_matrix_set_transform K) (A i) = C c * A i) :
    ∃ (s : padic_matrix_set_transform K) (B : ι → MvPolynomial τ K), s ≠ 0 ∧ ∀ i, map (algebraMap K (padic_matrix_set_transform K)) (B i) = C s * A i := by
  obtain ⟨α, a0⟩ := exists_coeff_ne_zero h0
  choose B hB using fun i => (mem_range_map_iff_coeffs_subset (f := algebraMap K (padic_matrix_set_transform K))
    (x := C ((A j).coeff α)⁻¹ * A i)).2 fun t ht => (InfiniteGalois.mem_range_algebraMap_iff_fixed t).2 fun σ => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 ht
      obtain ⟨c, hc⟩ := h σ
      have e : ∀ i β, σ ((A i).coeff β) = c * (A i).coeff β := fun i β => by
        rw [← coeff_C_mul, ← hc, coeff_map]; rfl
      have c0 : c ≠ 0 := left_ne_zero_of_mul (e j α ▸ (map_ne_zero σ).2 a0)
      rw [coeff_C_mul, map_mul, map_inv₀, e, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ c0]
  exact ⟨_, B, inv_ne_zero a0, hB⟩
omit [NumberField K] in
theorem CompatibleLevelOperators.map {σ : padic_matrix_set_transform K ≃ₐ[K] padic_matrix_set_transform K} {τ : P.Φ →+* P.Φ} (t : CompatibleLevelOperators P σ τ) {ι : Type} {y : ι → P.Φ} (h : ∀ i, τ (y i) = y i)
    (A : MvPolynomial ι (padic_matrix_set_transform K)) : τ (MvPolynomial.aeval y A) = MvPolynomial.aeval y (map (σ : padic_matrix_set_transform K →+* padic_matrix_set_transform K) A) := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C, t.1]; rfl
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h]
theorem alg_hom_eq_of_separable_pow (d : HasBoundedRelationComplexity P) : ∃ (s : padic_matrix_set_transform K) (q : EmbeddingParameters K 2), s ≠ 0 ∧ map (algebraMap K (padic_matrix_set_transform K)) q = C s * P.H := by
  obtain ⟨s, B, a, b⟩ := bounded_generated_family_transfer (fun _ : Unit => P.H) (j := ()) P.singular_etale_chart_holds.1 fun σ => by
    obtain ⟨τ, t⟩ := d σ
    have h1 := P.singular_etale_chart_holds.2.map (σ : padic_matrix_set_transform K →+* padic_matrix_set_transform K)
    obtain ⟨R, e⟩ := (P.laurent_aeval_eq_zero_iff h1).1 (by
      rw [← t.map t.2, (P.laurent_aeval_eq_zero_iff P.singular_etale_chart_holds.2).2 dvd_rfl, map_zero])
    rcases eq_or_ne R 0 with rfl | tendsto_inv_pow_at_top_zero
    · exact ⟨0, fun _ => by rw [e, mul_zero, C_0, zero_mul]⟩
    have h2 := h1.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain P.singular_etale_chart_holds.1 tendsto_inv_pow_at_top_zero, add_le_iff_nonpos_right, Nat.le_zero,
      totalDegree_eq_zero_iff_eq_C] at h2
    exact ⟨_, fun _ => by rw [e, mul_comm, ← h2]⟩
  exact ⟨s, _, a, b ()⟩

def Non_101 {ι : Type} (m : ℕ) (A : ι → EmbeddingParameters K 1) : Prop :=
  (∀ i, (A i).IsHomogeneous m) ∧ ∀ t, (∀ i, eval t (map (algebraMap K (padic_matrix_set_transform K)) (A i)) = 0) → t = 0
def aeval_option_map_of_fixed {ι : Type} (x : P.Φ) (A : ι → EmbeddingParameters K 1) (i : ι) : P.Φ := aeval ![x, 1] (map (algebraMap K (padic_matrix_set_transform K)) (A i))
variable {O : Place_1 (padic_matrix_set_transform K) P.Φ} {x : P.Φ}

theorem exists_bounded_homogeneous_reduction (d : HasBoundedRelationComplexity P) (hO : bou_100 P O) (h : WeightedAutomorphyFactor P O x) (h1 : O.valuation_pow_degree_le_of_total_degree_le x = -1) :
    ∃ (A : Fin 3 → EmbeddingParameters K 1) (u : P.Φ), Non_101 P.e A ∧ aeval_option_map_of_fixed x A = u • P.y := by
  classical
  have exists_nonarchimedean_product_approximation := O.transcendental_of_valuation_ne_zero h.1.neg.ne
  obtain ⟨_, ⟨u, ⟨u0, u1⟩, rfl⟩, mem_subfield_of_algebraic_sequence⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ u, (u ≠ 0 ∧ ∀ i, EquivariantDomainMap O (u * P.y i)) ∧ O.valuation_pow_degree_le_of_total_degree_le u = n)
    ⟨0, fun _ ⟨u, a, e⟩ => e ▸ by simpa [P.one] using (a.2 P.b).le⟩ (by
      choose p p0 p1 p2 _ using fun i => h.1.clear (P.y i)
      refine ⟨_, ∏ i, p i, ⟨Finset.prod_ne_zero_iff.2 fun i _ => p0 i, fun i v wed_100 => ?_⟩, rfl⟩
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      simpa using (Place_1.domain_vector_condition.witt_filtration_finset_prod (s := Finset.univ.erase i) (n := fun _ => 0) fun j _ => p1 j v wed_100).mul (p2 i v wed_100))
  have shifted_commutator_sandwich_eq_zero : ∀ v, v ≠ O → v.valuation_pair_one_supported (u • P.y) = 0 := fun v wed_100 => by
    obtain ⟨i, hi⟩ : ∃ i, ¬ v.domain_vector_condition (u * P.y i) 1 := by_contra fun n => by
      obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := exists_unit_prescribed_valuations (fun s => s O x h.1.reg h1) wed_100
      have z0 : z⁻¹ ≠ 0 := inv_ne_zero fun e => by simp [e] at determinant_product_equations_of_fintype
      have := mem_subfield_of_algebraic_sequence _ ⟨z⁻¹ * u, ⟨mul_ne_zero z0 u0, fun i w hw => by
        rw [mul_assoc, Place_1.domain_mul_iff z0, w.valuation_exponent_inv_3]
        by_cases e : w = v
        · rw [e, unit_equation_ratio_height_le]; exact by_contra fun s => n ⟨i, s⟩
        · rw [four_tuple_coordinates w e hw]; exact u1 i w hw⟩, rfl⟩
      rw [O.valuation_exponent_mul z0 u0, O.valuation_exponent_inv_3] at this
      omega
    exact Place_1.valuation_eq_of_exact_order (i := i) (fun j => u1 j v wed_100) hi
  have mul_106 : O.valuation_pair_one_supported (u • P.y) = -P.e := by
    rw [P.eval_fderiv_eq_sum, ← height_smul_of_ne_zero P.y u0, E291425.ht, finsum_eq_single _ O fun v wed_100 => by rw [shifted_commutator_sandwich_eq_zero v wed_100, neg_zero], neg_neg]
  choose A a1 a2 using fun i => h.1.map_pow_and_aeval_of_map_mul_right h1 P.e _ (u1 i) (mul_106 ▸ O.domain_vector_at_coordinate (u • P.y) i)
  obtain ⟨s, B, s0, b⟩ := bounded_generated_family_transfer A (j := P.b) (fun e => u0 (by simpa [e, P.one] using (a2 P.b).symm)) fun σ => by
    obtain ⟨τ, t⟩ := d σ
    obtain ⟨c, hc⟩ := EquivariantDomainMap.const (O := O) (a := τ u / u) (fun v wed_100 => by
      obtain ⟨i, i0, ist_101⟩ := v.exists_coordinate_attaining_valuation_1 (smul_ne_zero u0 P.witt_lift_y_ne_zero)
      have r := (hO.derivation_frame_base_change t (u1 i) v wed_100).mul (v.valuation_exponent_spec_1 (u * P.y i)⁻¹)
      rwa [v.valuation_exponent_inv_3, show v.valuation_pow_degree_le_of_total_degree_le (u * P.y i) = 0 from ist_101.trans (shifted_commutator_sandwich_eq_zero v wed_100), map_mul, t.2, ← div_eq_mul_inv,
        mul_div_mul_right _ _ (right_ne_zero_of_mul i0)] at r)
      (by rw [O.ord_div ((map_ne_zero τ).2 u0) u0, hO σ τ t, sub_self])
    refine ⟨c, fun i => sub_eq_zero.1 (exists_nonzero_integer_specialization (((a1 i).map _).sub ((a1 i).C_mul c)) exists_nonarchimedean_product_approximation ?_)⟩
    rw [map_sub, ← t.map (Fin.forall_fin_two.2 ⟨h.2 σ τ t, map_one τ⟩), map_mul, aeval_C, a2, ← hc, map_mul, t.2,
      ← mul_assoc, div_mul_cancel₀ _ u0, sub_self]
  refine ⟨B, algebraMap _ _ s * u, ⟨fun i => IsHomogeneous.of_map (algebraMap K (padic_matrix_set_transform K)).injective
    (b i ▸ (a1 i).C_mul s), fun t ht => by_contra fun n => ?_⟩,
    _root_.funext fun i => by rw [aeval_option_map_of_fixed, b, map_mul, aeval_C, a2, ← mul_assoc]; rfl⟩
  obtain ⟨v, wed_100⟩ := h.1.exists_alg_closed_valuation_extension n
  obtain ⟨i, i0, ist_101⟩ := v.exists_coordinate_attaining_valuation_1 (smul_ne_zero u0 P.witt_lift_y_ne_zero)
  have r := (wed_100.pullback_place_iff (a1 i)).2 (by simpa [b, s0] using ht i)
  rw [Place_1.pullback_place_iff (a1 i), a2] at r
  replace r := ((v.domain_condition_iff_valuation_le i0).1 r).trans_eq ist_101
  by_cases e : v = O
  · rw [e, mul_106, h.1.valuation_pair_one_supported.1, h1] at r; omega
  · rw [shifted_commutator_sandwich_eq_zero v e, h.1.valuation_pair_one_supported.2 v e] at r; omega

theorem degree_eq_and_proportional (h : MinimalPole O x) {A B : Fin 3 → EmbeddingParameters K 1} {a b : ℕ} (hA : Non_101 a A) (hB : Non_101 b B) {α β : P.Φ}
    {u : Fin 3 → P.Φ} (e : aeval_option_map_of_fixed x A = α • u) (e' : aeval_option_map_of_fixed x B = β • u) : a = b ∧ ∃ c : K, ∀ i, A i = C c * B i := by
  have n1 : (![x, 1] : Fin 2 → P.Φ) ≠ 0 := fun s => one_ne_zero (congrFun s 1)
  have shifted_commutator_sandwich_eq_zero : ∀ v : Place_1 (padic_matrix_set_transform K) P.Φ, aeval_option_map_of_fixed x A ≠ 0 ∧ v.valuation_pair_one_supported (aeval_option_map_of_fixed x A) = _ := homogeneous_eval_ne_zero_and_place n1 (fun i => (hA.1 i).map _) hA.2
  have mul_106 : ∀ v : Place_1 (padic_matrix_set_transform K) P.Φ, aeval_option_map_of_fixed x B ≠ 0 ∧ v.valuation_pair_one_supported (aeval_option_map_of_fixed x B) = _ := homogeneous_eval_ne_zero_and_place n1 (fun i => (hB.1 i).map _) hB.2
  obtain ⟨a0, u0⟩ := smul_ne_zero_iff.1 (e ▸ (shifted_commutator_sandwich_eq_zero O).1)
  obtain ⟨exi_122, -⟩ := smul_ne_zero_iff.1 (e' ▸ (mul_106 O).1)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := fun v : Place_1 (padic_matrix_set_transform K) P.Φ => (v.valuation_pair_smul u0 a0).symm.trans (e ▸ (shifted_commutator_sandwich_eq_zero v).2)
  have scaled_product_le_scaled_sq := fun v : Place_1 (padic_matrix_set_transform K) P.Φ => (v.valuation_pair_smul u0 exi_122).symm.trans (e' ▸ (mul_106 v).2)
  obtain ⟨c, c0, rfl⟩ := exists_preimage_of_mem_field_range O a0 exi_122 fun v wed_100 => by
    have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection v
    have := scaled_product_le_scaled_sq v
    rw [h.valuation_pair_one_supported.2 v wed_100] at *
    omega
  obtain rfl : a = b := by
    have s := ad_mul_vec_eq_inclusion_mul_ad_mul_projection O
    rw [O.valuation_exponent_mul ((map_ne_zero _).2 c0) exi_122, O.order_constant_eq_zero, zero_add, scaled_product_le_scaled_sq, h.valuation_pair_one_supported.1] at s
    exact_mod_cast (mul_right_cancel₀ h.neg.ne s).symm
  have connected_invariant_open_comparison : ∀ i, map (algebraMap K (padic_matrix_set_transform K)) (A i) = C c * map (algebraMap K (padic_matrix_set_transform K)) (B i) := fun i =>
    sub_eq_zero.1 (exists_nonzero_integer_specialization (((hA.1 i).map _).sub (((hB.1 i).map _).C_mul c)) (O.transcendental_of_valuation_ne_zero h.neg.ne) (by
      rw [map_sub, map_mul, aeval_C, sub_eq_zero]
      exact (congrFun e i).trans ((mul_assoc _ _ _).trans (congrArg _ (congrFun e' i).symm))))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (mul_106 O).1
  obtain ⟨γ, symmetric_shear_conjugation⟩ := exists_coeff_ne_zero (show B j ≠ 0 from fun s => hj (by simp [aeval_option_map_of_fixed, s]))
  refine ⟨rfl, (A j).coeff γ / (B j).coeff γ, fun i => map_injective _ (algebraMap K (padic_matrix_set_transform K)).injective ?_⟩
  rw [connected_invariant_open_comparison, map_mul, map_C, map_div₀, ← coeff_map _ (A j), connected_invariant_open_comparison, coeff_C_mul, coeff_map,
    mul_div_cancel_right₀ _ ((map_ne_zero _).2 symmetric_shear_conjugation)]

omit [NumberField K] in
theorem DifferentialLieComparison.faithful_killing_representation {m : ℕ} (ψ : DifferentialLieComparison K 1 m) : Non_101 m ψ.F := ⟨ψ.hom, fun t h => ψ.eq_zero_of_residue_pairings t fun i => by
  rw [aeval_def, ← eval_map]; exact h i⟩
omit [NumberField K] in
theorem aeval_map_bind {L ι τ : Type} [CommRing L] [Algebra (padic_matrix_set_transform K) L] (y : τ → L) (F : ι → MvPolynomial τ K) (G : MvPolynomial ι K) :
    aeval y (map (algebraMap K (padic_matrix_set_transform K)) (bind₁ F G)) =
      aeval (fun i => aeval y (map (algebraMap K (padic_matrix_set_transform K)) (F i))) (map (algebraMap K (padic_matrix_set_transform K)) G) := by
  rw [map_bind₁, aeval_bind₁]

theorem minimal_pole_under_endomorphism {δ m : ℕ} (f : ProjectiveEndomorphismData K δ) (δ0 : 0 < δ) (o : Over (disjoint_average_norm_dist_bounds f δ0) P P') (h : MinimalPole O x) {z : P'.Φ}
    (ψ : DifferentialLieComparison K 1 m) (hψ : aeval_option_map_of_fixed x ψ.F 0 = aeval_option_map_of_fixed x ψ.F 1 * o.φ z) {A A' : Fin 3 → EmbeddingParameters K 1} {u : P.Φ} {u' : P'.Φ}
    (n : Non_101 P.e A) (e : aeval_option_map_of_fixed x A = u • P.y) (n' : Non_101 P'.e A') (e' : aeval_option_map_of_fixed z A' = u' • P'.y) :
    m * P'.e = δ * P.e ∧ ∃ c : K, ∀ i, bind₁ ψ.F (A' i) = C c * bind₁ A (f.F i) := by
  rw [mul_comm δ]
  refine degree_eq_and_proportional h ⟨fun i => (n'.1 i).aeval _ ψ.hom, fun t s => (DifferentialLieComparison.faithful_killing_representation ψ).2 t (congrFun (n'.2 _ fun i =>
      (aeval_map_bind t _ _).symm.trans (s i)))⟩ ⟨fun i => (f.hom i).aeval _ n.1, fun t s => n.2 t (congrFun
      ((disjoint_average_norm_dist_bounds f δ0).common_zero_eq_zero _ fun i => (aeval_map_bind t _ _).symm.trans (s i)))⟩ (α := aeval_option_map_of_fixed x ψ.F 1 ^ P'.e * (o.φ u' * o.c))
    (β := u ^ δ) (u := (disjoint_average_norm_dist_bounds f δ0).cont_diff_at_complex_linear_apply P.y) (_root_.funext fun i => ?_) (_root_.funext fun i => ?_)
  · have k : aeval_option_map_of_fixed x ψ.F = aeval_option_map_of_fixed x ψ.F 1 • fun i => o.φ (![z, 1] i) :=
      _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)
    refine (aeval_map_bind _ _ _).trans ((congrArg (aeval · _) k).trans ?_)
    rw [aeval_smul_of_homogeneous_3 ((n'.1 i).map _), ← alg_hom_aeval, show aeval _ _ = u' * P'.y i from congrFun e' i, map_mul, o.eq,
      Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc]
  · exact (aeval_map_bind _ _ _).trans ((congrArg (aeval · _) e).trans (aeval_smul_of_homogeneous_3 ((f.hom i).map _) _ _))

def linear_dependence_of_minpoly_degree_bound (x : P.Φ) (S : Set (Place_1 (padic_matrix_set_transform K) P.Φ)) : Set (finite_coordinate_space K 1) :=
  derivation_embedding_entry_1 '' {a | ∃ v ∈ S, v.valuation_tuple_compatibility ![x, 1] (up (derivation_embedding_entry_1 a))}
omit [NumberField K] in
theorem exists_smul_of_lift_smul {ι : Type} {t t' : ι → K} {c : padic_matrix_set_transform K} (h : up t' = c • up t) : ∃ a : K, t' = a • t := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, _root_.funext fun i => (algebraMap K (padic_matrix_set_transform K)).injective (by simpa [up] using congrFun h i)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun j => (algebraMap K (padic_matrix_set_transform K)).injective ?_⟩
  have a : algebraMap K (padic_matrix_set_transform K) (t' i) = c * algebraMap K _ (t i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact congrFun h j
omit [NumberField K] in
theorem finite_and_zero_not_mem_dependence_set {S : Set (Place_1 (padic_matrix_set_transform K) P.Φ)} (h : S.Finite) : (linear_dependence_of_minpoly_degree_bound x S).Finite ∧ 0 ∉ linear_dependence_of_minpoly_degree_bound x S := by
  refine ⟨((h.biUnion fun v _ => Set.Subsingleton.finite (s := {a | v.valuation_tuple_compatibility ![x, 1] (up (derivation_embedding_entry_1 a))})
    fun a s b s' => ?_).subset fun a z => ?_).image _, ?_⟩
  · obtain ⟨c, e⟩ := (s.plane_interpolation_bound s').elim fun _ => exists_smul_of_lift_smul
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    clear e s s'
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (e1.trans (mul_zero c)) one_ne_zero
    · obtain rfl : 0 = c := e1.trans (mul_one c)
      exact absurd (e0.trans (zero_mul a)) one_ne_zero
    · obtain rfl : 1 = c := e1.trans (mul_one c)
      exact congrArg some (e0.trans (one_mul a)).symm
  · exact z.elim fun v s => Set.mem_iUnion₂.2 ⟨v, s.1, s.2⟩
  · rintro ⟨a, ⟨v, -, s⟩, e⟩
    exact s.1 (by rw [e]; exact _root_.funext fun _ => map_zero _)
theorem WeightedAutomorphyFactor.exists_common_valuation_denominator (h : WeightedAutomorphyFactor P O x) (d : HasBoundedRelationComplexity P) {v : Place_1 (padic_matrix_set_transform K) P.Φ} (wed_100 : bou_100 P v) :
    ∃ a, v.valuation_tuple_compatibility ![x, 1] (up (derivation_embedding_entry_1 a)) := by
  by_cases e : v = O
  · exact ⟨none, by
      convert e ▸ valuation_compatible_at_infinity h.1.neg
      exact _root_.funext (Fin.forall_fin_two.2 ⟨map_one _, map_zero _⟩)⟩
  obtain ⟨c, hc⟩ := v.valuation_specialization_of_injective (h.1.reg v e)
  obtain ⟨a, rfl⟩ := h.val d wed_100 hc
  exact ⟨some a, by
    convert valuation_tuple_of_integral_matrix hc
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)⟩
omit [NumberField K] in
theorem Non_101.exists_common_valuation_denominator {ι : Type} {m : ℕ} {A : ι → EmbeddingParameters K 1} (n : Non_101 m A) {v : Place_1 (padic_matrix_set_transform K) P.Φ} {t : finite_coordinate_space K 1}
    (h : v.valuation_tuple_compatibility ![x, 1] (up t)) : v.valuation_tuple_compatibility (aeval_option_map_of_fixed x A) (up fun i => eval t (A i)) := by
  rw [show (up fun i => eval t (A i)) = fun i => eval (up t) (map (algebraMap K (padic_matrix_set_transform K)) (A i)) from
    _root_.funext fun i => MvPolynomial.map_eval (algebraMap K (padic_matrix_set_transform K)) t (A i)]
  exact valuation_compatible_homogeneous h (fun i => (n.1 i).map _) n.2
theorem weighted_automorphy_under_pullback {m : ℕ} (φ : P'.Φ →ₐ[padic_matrix_set_transform K] P.Φ) {O' : Place_1 (padic_matrix_set_transform K) P'.Φ} {z : P'.Φ} (h : WeightedAutomorphyFactor P' O' z) (d : HasBoundedRelationComplexity P')
    (ψ : DifferentialLieComparison K 1 m) (hψ : aeval_option_map_of_fixed x ψ.F 0 = aeval_option_map_of_fixed x ψ.F 1 * φ z) {S : Set (Place_1 (padic_matrix_set_transform K) P.Φ)} {S' : Set (Place_1 (padic_matrix_set_transform K) P'.Φ)}
    (hS : ∀ v ∈ S, exists_residue_specialization φ v ∈ S' ∧ bou_100 P' (exists_residue_specialization φ v)) : ψ.PrimitiveElementPresentation (linear_dependence_of_minpoly_degree_bound x S) (linear_dependence_of_minpoly_degree_bound z S') := by
  rintro _ ⟨a, ⟨v, wed_100, s⟩, rfl⟩
  obtain ⟨b, hb⟩ := h.exists_common_valuation_denominator d (hS v wed_100).2
  have shifted_commutator_sandwich_eq_zero := (DifferentialLieComparison.faithful_killing_representation ψ).exists_common_valuation_denominator s
  rw [show aeval_option_map_of_fixed x ψ.F = aeval_option_map_of_fixed x ψ.F 1 • fun i => φ (![z, 1] i) from
    _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)] at shifted_commutator_sandwich_eq_zero
  obtain ⟨c, e⟩ := ((valuation_compatibility_of_smul shifted_commutator_sandwich_eq_zero).plane_interpolation_bound ⟨hb.1, hb.2.elim fun u e => ⟨φ u, fun i => by
    simpa only [map_sub, map_mul, AlgHom.commutes] using (domain_vector_specialization φ v _).2 (e i)⟩⟩).elim fun _ => exists_smul_of_lift_smul
  exact ⟨c, fun n => hb.1 (by rw [e, n, zero_smul]; exact _root_.funext fun _ => map_zero _), b,
    ⟨_, (hS v wed_100).1, hb⟩, e⟩

end
end AlgebraicCoordinates_1.C
