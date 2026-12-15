import P.IsMeromorphicUnitAtCusp_M10354
import P.ExistsSplittingGenerator_M46822

noncomputable section
namespace w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
open Polynomial IntermediateField KaehlerDifferential NumberField Height PolynomialLinearAlgebra_1 Module
open SmoothCurve_1.CyclicInvariantDivisor SmoothCurve_1.CyclicInvariantDivisor.discriminant_error_bound

private theorem IsMeromorphicUnitAtCusp.move {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {m M N : ℕ} {s t T d : K}
    (h : IsMeromorphicUnitAtCusp σ m M N s t) (hd : d ≠ 0) (exists_valuation_witnesses : D F K t = d • D F K T) : IsMeromorphicUnitAtCusp σ m M N (s * d ^ m) T := by
  classical
  obtain ⟨Z, int_109, hs, hχ⟩ := h
  refine ⟨Z.image fun z => (z.1, z.2 * d), Finset.card_image_le.trans int_109, fun w hw => ?_, fun χ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨by rw [(hs z hz).1, exists_valuation_witnesses, smul_smul], mul_ne_zero (hs z hz).2.1 hd, (hs z hz).2.2⟩
  · obtain ⟨z, hz, le⟩ := hχ χ
    refine ⟨_, Finset.mem_image_of_mem _ hz, le_of_eq_of_le ?_ le⟩
    have := (hs z hz).2.1
    congr 2
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

private theorem transcendence_of_valuation_chain (b : witt_homogeneous_certificate.ValuationChainHypotheses) {F : Type} [Field F] [NumberField F] {C : SmoothCurve_1 F} {x : C.FieldValuedPoint}
    {n m M N κ : ℕ} (hκ : 0 < κ) (line : ∀ (σ : F →+* ℂ) (T s : C.field) (n e : ℕ) (β : Fin n → F) (p : F[X]) (R : ℝ),
      Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
      s * (∏ j, (1 - algebraMap F _ (β j) * T)) ^ e = aeval T p → IsMeromorphicUnitAtCusp σ m M N s T → ‖σ (p.coeff 0)‖ ≤ κ * R ^ m)
    {y : Fin n → C.X} {U : C.field} {α : Fin n → F} {i j : Fin n} (hα : α j ≠ α i) (hm : 0 < m) (hU : F⟮U⟯ = ⊤)
    (hx : U ∉ localRing_1 x.exists_balanced_affine_rescaling) (hy : ∀ l, regular_at_point (y l) (U - algebraMap F _ (α l))) :
    curve_point_height_condition x (Set.range y) m M N (m * vector_height α + finrank ℚ F * Real.log κ) := by
  obtain ⟨e, he, wed_100, hp, -, ht⟩ := exists_curve_valuation_equiv b C
  intro t s a s' a' par hs hs' fin
  have hW := (e x.exists_balanced_affine_rescaling).2
  have h0 : U - algebraMap F _ (α i) ∉ (e x.exists_balanced_affine_rescaling).1 := fun c => hx ((he _ _).1 (by simpa using add_mem c (hW (α i))))
  have h1 : U - algebraMap F _ (α i) ≠ 0 := fun c => h0 (c ▸ zero_mem _)
  have h_le_7708 := valuation_inv_lt_inv_iff h0
  have hT : Transcendental F (U - algebraMap F _ (α i))⁻¹ := fun c =>
    ht _ _ (mt (he _ _).2 h0) (IsAlgebraic.inv_iff.1 c)
  have hg : F⟮(U - algebraMap F _ (α i))⁻¹⟯ = ⊤ := adjoin_eq_top_of_consecutive_orders hU (by
    simpa using add_mem (inv_mem (mem_adjoin_simple_self F (U - algebraMap F _ (α i))⁻¹))
      (_root_.algebraMap_mem _ (α i)))
  have hβ (l) : aeval (U - algebraMap F _ (α i))⁻¹ (1 - .C (α l - α i) * .X : F[X]) =
      (U - algebraMap F _ (α i))⁻¹ * (U - algebraMap F _ (α l)) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]; field_simp; ring
  generalize (U - algebraMap F _ (α i))⁻¹ = T at h_le_7708 hT hg hβ
  have affine_combination_mem_target := (ValuationSubring.valuation_le_one_iff _ _).1 h_le_7708.le
  obtain ⟨inj, -⟩ := (b.sharp_mordell_conjecture_holds_1 F C m).2 T hT
  have lt := (wed_100 _ _).1 ((par t).2 ⟨1, one_mem _, (mul_one t).symm⟩)
  obtain ⟨d, hd, exists_valuation_witnesses⟩ := singular_chart_discriminant_criterion hg hW affine_combination_mem_target ((ValuationSubring.valuation_le_one_iff _ _).1 lt.le)
  obtain ⟨ε, hε⟩ := (hp x).2 d hd
  have ε0 : ε ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, aeval_tower_eq_eval_map⟩ := (par T).1 ((wed_100 _ _).2 h_le_7708)
    exact differential_factorization_obstruction hg hW hm inj.1 lt ((he _ _).2 hc) aeval_tower_eq_eval_map exists_valuation_witnesses (by simpa using hε)
  have eq (s : C.field) : s • exists_joint_modular_model F m (D F _ t) = (s * d ^ m) • exists_joint_modular_model F m (D F _ T) := by
    rw [exists_valuation_witnesses, tensor_power_smul, mul_smul]
  have key {s a} (h : Wei_100 x (Set.range y) m t s a) : ∃ (p : F[X]) (N : ℕ),
      s * d ^ m * aeval T (den (fun l => α l - α i) ^ N) = aeval T p ∧ p.coeff 0 = a * ε ^ m := by
    obtain ⟨p, N, f670928⟩ := exists_unit_factorization_at_simple_root (g := s * d ^ m) (q := den fun l => α l - α i) hT hg fun W hW mem_sup_multiples_iff => by
      obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
      obtain rfl : (e z).1 = W := congrArg _ hz
      by_cases c : z ∈ Set.range y
      · obtain ⟨l, rfl⟩ := c
        rw [den, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), map_mul, hβ]
        exact .inr (valuation_mul_lt_one_of_lt_of_le_2 (aeval_mem_of_integral_coeffs hW mem_sup_multiples_iff _) (valuation_mul_lt_one_of_lt_of_le_2 mem_sup_multiples_iff ((wed_100 _ _).1 (hy l))))
      · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.1 z) c
        obtain ⟨c, hc, aeval_tower_eq_eval_map⟩ := exists_gram_form_of_smooth_coordinates hg hW mem_sup_multiples_iff
          (by rwa [show ((e z).1 : Set C.field) = localRing_1 z from Set.ext (he z)])
        exact .inl (inj.1 ((eq s).symm.trans aeval_tower_eq_eval_map) ▸ hc)
    exact ⟨p, N, f670928, constant_coeff_of_valuation_lt_one hW h_le_7708 f670928 (valuation_sub_constant_mul_pow_lt_one hW ((wed_100 _ _).1 h.2.1) hε m)⟩
  have d0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, aeval_tower_eq_eval_map⟩ := (par T).1 ((wed_100 _ _).2 h_le_7708)
    exact differential_factorization_obstruction hg hW hm inj.1 lt ((he _ _).2 hc) aeval_tower_eq_eval_map exists_valuation_witnesses (by simp)
  have h_ne_zero_319 : (κ : F) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  have h_mem_1338 : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  have h_loc_6561 (v : InfinitePlace F) : v κ = κ := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  have main := (bound_of_disjoint_prime_supports (x := fun p : Fin n × Fin n => ε⁻¹ * (α p.1 - α p.2)) (a := fun v => a v / κ) (m := m)
    (fun c => mul_ne_zero (inv_ne_zero ε0) (sub_ne_zero.2 hα) (congrFun c (j, i)))
    (fun v => ⟨div_ne_zero (hs v).1.2.2 h_ne_zero_319, valuation_le_scaled_diameter_pow hα ε0 v.1 fun R hR le => ?_⟩)
    (fun v => ⟨(hs' v).1.2.2, valuation_le_scaled_diameter_pow hα ε0 v.1 fun R hR le => ?_⟩) fin).trans_eq
    (congrArg _ (logHeight_smul_eq_logHeight _ (inv_ne_zero ε0)))
  · have h2 : ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) =
        ∑ v : InfinitePlace F, v.mult * Real.log (v (a v / κ)) + finrank ℚ F * Real.log κ := by
      rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_div₀, h_loc_6561, Real.log_div (InfinitePlace.pos_iff.2 (hs v).1.2.2).ne' h_mem_1338.ne']
      ring
    rw [h2, add_right_comm]
    exact add_le_add_left main _
  · obtain ⟨p, N', f670928, e0⟩ := key (hs v).1
    have := line v.embedding T _ n N' _ p R hT hg hR (fun l => (v.norm_embedding_eq _).trans_le (le l))
      (by rw [← f670928]; simp [den, map_prod]) (((hs v).2 _ v.mk_embedding).move d0 exists_valuation_witnesses)
    rw [v.norm_embedding_eq, e0] at this
    change v (a v / κ * ε ^ m) ≤ _
    rwa [div_mul_eq_mul_div, map_div₀, h_loc_6561, div_le_iff₀' h_mem_1338]
  · obtain ⟨p, N, f670928, e0⟩ := key (hs' v).1
    rw [← e0]
    exact local_matrix_norm_bound hT hg v.add_le hR le f670928 inj.1 (by rw [← eq]; exact (hs' v).2)

theorem field_condition_of_witt_homogeneity : WittHomogeneityHypotheses → curve_point_bound_2 → curve_coordinate_condition_1 := by
  intro hK line n hn m M N hm
  have b := hK.toValuationChainHypotheses
  obtain ⟨c, hc1, hc⟩ := line m M N
  have ne : (⟨1, hn⟩ : Fin n) ≠ ⟨0, two_pos.trans_le hn⟩ := by simp
  refine ⟨Real.log (⌈c⌉₊ : ℕ), fun F E _ _ _ _ _ P σ h g hh => ?_⟩
  obtain ⟨u, f, hf⟩ := ((b.field_compatibility F).1 P).1.1 g
  obtain ⟨U, α, e, inj, hU, hx, hy⟩ := exists_splitting_generator b σ hf
  have le := hh.1 E u f n α hf e
  intro t s a s' a' h1 h2 h3 h4
  rw [σ.divisor] at h2 h3
  refine (transcendence_of_valuation_chain b (κ := ⌈c⌉₊) (Nat.ceil_pos.2 (by linarith)) (fun ρ T s n e β p R shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison card_orthogonal_set_le =>
    (hc E _ (b.words' E σ.C).1 ρ T s n e β p R shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison card_orthogonal_set_le).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)))
    (inj.ne ne) hm hU hx hy t s a s' a' h1 h2 h3 h4).trans ?_
  have := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) m)
  linarith

end w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
