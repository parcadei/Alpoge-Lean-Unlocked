import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val.AdjoinSet

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem map_pow_succ_of_mul (v : k → ℝ) (hm : ∀ a a', v (a * a') = v a * v a') (a : k) (n : ℕ) :
    v (a ^ (n + 1)) = v a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hm, ih]; ring

theorem valuation_polynomial_smul (X : Frame k K) (hx : Transcendental k X.x) (ψ : K) (c : k)
    (h1 : frame_function_condition X ψ) (h2 : frame_function_condition X (c • ψ)) : trdeg_of_independent_coordinate_polynomials X (c • ψ) = C c * trdeg_of_independent_coordinate_polynomials X ψ := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k X.x) : k[X] → k⟮X.x⟯) := by
    intro p q hpq
    have h := congrArg (algebraMap k⟮X.x⟯ K) hpq
    rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at h
    exact (transcendental_iff_injective.mp hx) h
  apply hinj
  rw [h2, map_mul, aeval_C, h1, LinearMap.map_smul_of_tower, Algebra.smul_def]

theorem gauss_value_const_mul (v : k → ℝ) (wed_100 : ∀ a, 0 ≤ v a) (hm : ∀ a a', v (a * a') = v a * v a')
    (a : k) (p : k[X]) (c : k) (ρ : ℝ) : pow_dvd_of_mem_sup_span v (C a * p) c ρ = v a * pow_dvd_of_mem_sup_span v p c ρ := by
  unfold pow_dvd_of_mem_sup_span
  rw [Real.mul_iSup_of_nonneg (wed_100 a)]
  congr 1
  ext j
  rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, hm, mul_assoc]

theorem vanishing_bound_nonneg (v : k → ℝ) (wed_100 : ∀ a, 0 ≤ v a) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ pow_dvd_of_mem_sup_span v p c ρ :=
  Real.iSup_nonneg fun j => mul_nonneg (wed_100 _) (pow_nonneg hρ j)

end w_arith.ValuedFieldExtensions_5.Val.AdjoinSet

namespace w_arith.ValuedFieldExtensions_5.Val

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial AdjoinSet
open scoped NNReal Classical

theorem weighted_order_bound_holds : finite_log_condition_1 := by
  intro hO hF k K _ _ _ _ X s b hb v wed_100 _ hm w φ hφ a
  have hx : Transcendental k X.x := (hO k K X s b hb).1
  have hfac : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ →
      (0 ≤ ⨆ i : Fin (finrank_adjoin_le_card_of_galois_labels X), pow_dvd_of_mem_sup_span v (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) ∧
      (⨆ i : Fin (finrank_adjoin_le_card_of_galois_labels X), pow_dvd_of_mem_sup_span v (trdeg_of_independent_coordinate_polynomials X ((a • φ * exists_real_invertible_intertwiner X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) =
        v a * ⨆ i : Fin (finrank_adjoin_le_card_of_galois_labels X), pow_dvd_of_mem_sup_span v (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ)) := by
    intro c ρ hρ
    refine ⟨Real.iSup_nonneg fun i => Real.rpow_nonneg (vanishing_bound_nonneg v wed_100 _ c hρ) _, ?_⟩
    rw [Real.mul_iSup_of_nonneg (wed_100 a)]
    congr 1
    ext i
    have eval2_smul_of_is_homogeneous : (a • φ * exists_real_invertible_intertwiner X b ^ w) ^ (i.1 + 1) = a ^ (i.1 + 1) • (φ * exists_real_invertible_intertwiner X b ^ w) ^ (i.1 + 1) := by
      rw [smul_mul_assoc, _root_.smul_pow]
    have h1 := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have h2 := (hF k K X s b hb w (a • φ) ((X.R w 0).smul_mem a hφ) (i.1 + 1)).1
    rw [eval2_smul_of_is_homogeneous] at h2 ⊢
    rw [valuation_polynomial_smul X hx _ _ h1 h2, gauss_value_const_mul v wed_100 hm, map_pow_succ_of_mul v hm,
      Real.mul_rpow (pow_nonneg (wed_100 a) _) (vanishing_bound_nonneg v wed_100 _ c hρ)]
    congr 1
    have he : (1 / (i.1 + 1 : ℝ)) = ((i.1 + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
    rw [he, Real.pow_rpow_inv_natCast (wed_100 a) (Nat.succ_ne_zero _)]
  have hq : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ (ρ / ∏ j, max ρ (v (c - b j))) ^ w := fun c ρ hρ =>
    pow_nonneg (div_nonneg hρ (Finset.prod_nonneg fun j _ => le_max_of_le_left hρ)) w
  have hgs : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ integral_and_residue_independent v X b w φ c ρ ∧ integral_and_residue_independent v X b w (a • φ) c ρ = v a * integral_and_residue_independent v X b w φ c ρ := by
    intro c ρ hρ
    unfold integral_and_residue_independent
    refine ⟨mul_nonneg (hfac c ρ hρ).1 (hq c ρ hρ), ?_⟩
    rw [(hfac c ρ hρ).2, mul_assoc]
  refine ⟨hgs, Real.iSup_nonneg fun π => (hgs _ _ (wed_100 _)).1, ?_⟩
  unfold first_factor_relation_of_product
  rw [Real.mul_iSup_of_nonneg (wed_100 a)]
  congr 1
  ext π
  exact (hgs _ _ (wed_100 _)).2

end w_arith.ValuedFieldExtensions_5.Val
