module
public import P.LieSubalgebraReduction_M77372
public import P.MapInvOfMem_M95985
public import P.AlmostAllPlacesEqOne_M00253

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height MvPolynomial AbcStatement_1 w_arith.V IsDedekindDomain Module

namespace place_normalization_condition

theorem finite_place_nat_cast_le_one_4 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (R : ℕ) :
    w (R : F) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := w.maximalIdeal) (n := R)

open Classical in
theorem placewise_coordinate_bound {F : Type} [Field F] [NumberField F] (R : ℕ) (hR : 0 < R) :
    ∃ K₁ : ℝ, ∀ {B κ η : Type} [Finite B] [Finite κ] [Finite η] (y : η → F) (i₀ : η), y i₀ ≠ 0 →
      ∀ (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
        (∀ v, j (a v) ≠ 0) → (∀ w, j (b w) ≠ 0) → (∀ w t, u (b w) t ≠ 0) →
        (∀ (v : InfinitePlace F) i, v (y i) ≤ R * v (j (a v))) →
        (∀ (w : FinitePlace F) i, w (R * y i) ≤ w (j (b w))) →
        (∀ w : FinitePlace F, w (R : F) = 1 → ∀ t, w (u (b w) t) = 1) →
        logHeight y ≤ adelic_height j u a b + K₁ := by
  have h_loc_21359 : (R : F) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (R : F)).Finite :=
    FinitePlace.hasFiniteMulSupport h_loc_21359
  refine ⟨∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log R + ∑ᶠ w : FinitePlace F, Real.log (w (R : F))⁻¹ +
    ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal), ?_⟩
  intro B κ η _ _ _ y i₀ hy j u a b h_ne_28 h_loc_6251 hu0 hinf h_loc_13710 hunit
  have h_loc_11357 : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 h_loc_21359
  have hle := ArithmeticExtensions_2.place_family_estimate y i₀ hy j u a b h_ne_28 h_loc_6251 hu0 (fun _ => (R : ℝ))
    (fun _ => by exact_mod_cast hR) (fun v i => hinf v i) (fun w => (w (R : F))⁻¹)
    (fun w => (one_le_inv₀ (h_loc_11357 w)).2 (finite_place_nat_cast_le_one_4 w R))
    (hfin.subset fun w hw h => hw (by simp [h])) (fun w i => by
      have h := h_loc_13710 w i
      rw [map_mul] at h
      rw [inv_mul_eq_div, le_div_iff₀ (h_loc_11357 w), mul_comm]
      exact h)
  beta_reduce at hle
  have hc : (∑ᶠ w : FinitePlace F,
      if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (fun w hw => by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_mulSupport]
      intro h
      exact hw (by simp [hunit w h]))]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  linarith

def Fra_100 (P : Pair) (U : Finset P.K) : Type :=
  {t : Fin P.n → U // (∀ i, (t i : P.K) ≠ 0) ∧ P.der_117 (fun i => (t i : P.K)) ≠ 0}

noncomputable instance (P : Pair) (U : Finset P.K) : Fintype (Fra_100 P U) := by
  classical
  unfold Fra_100
  infer_instance

theorem ne_zero_of_jacobian_ne_zero (P : Pair) {u : Fin P.n → P.K} (h : P.der_117 u ≠ 0) (i : Fin P.n) :
    u i ≠ 0 := by
  intro hi
  apply h
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  simp [hi]

end place_normalization_condition

open place_normalization_condition in
theorem place_normalization_condition_3 : place_normalization_condition := by
  intro h_mem_1663 P f hn hind U R hR F _ _
  classical
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with h_loc_19799
  set j₀ : Fin P.n := ⟨0, hn⟩
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := fun h => by
    have := hind.transcendental j₀
    rw [show ρ j₀ = 0 by simp [h_loc_19799, h]] at this
    exact this isAlgebraic_zero
  obtain ⟨G₀, E, C₃, hE, h_loc_18213⟩ := exists_uniform_point_bound P hind F
  obtain ⟨K₁, hK₁⟩ := placewise_coordinate_bound (F := F) R hR
  set h_loc_23199 : Fra_100 P U → Fin P.n → P.K := fun β i => (β.1 i : P.K)
  set ε : ℝ := 1 / (2 * (E + 1)) with h_arg_3884
  have hε : 0 < ε := by positivity
  have h_le_4105 : ε * E ≤ 1 / 2 := by
    rw [h_arg_3884, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₁, hG₁⟩ := h_mem_1663 (finrank ℚ F) P (Fra_100 P U) h_loc_23199 (fun β => β.2.1) (fun β => β.2.2) ε hε
  obtain ⟨C₁, hC₁⟩ := hG₁ (finrank ℚ F) (Set.mem_singleton _)
  set H₀ : ℝ := 2 * (K₁ + C₁ * (1 + Real.log |(discr F : ℝ)|) + ε * C₃) with h_arg_2794
  have hS := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  set h_loc_22139 : MvPolynomial (Fin P.n) ℚ := ∏ a ∈ hS.toFinset, Polynomial.aeval (X j₀) (minpoly ℚ a)
  have hqv : ∀ (L : Type) [Field L] [Algebra ℚ L] (x : Fin P.n → L),
      aeval x h_loc_22139 = ∏ a ∈ hS.toFinset, Polynomial.aeval (x j₀) (minpoly ℚ a) := fun L _ _ x => by
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  have hq : aeval ρ h_loc_22139 ≠ 0 := by
    rw [hqv]
    exact Finset.prod_ne_zero_iff.2 fun a _ h => hind.transcendental j₀
      ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  refine ⟨G₀ ∪ G₁ ∪ Finset.univ.image f ∪ Finset.univ.image ρ ∪ U ∪ U.image (·⁻¹) ∪
    {(f 0)⁻¹, (aeval ρ h_loc_22139)⁻¹}, fun z h_loc_9730 h_loc_12673 hinf szp_100 => ?_⟩
  have hfA : ∀ i, f i ∈ z.A := fun i => h_loc_9730 _ (by simp)
  have h_le_5125 : ∀ i, ρ i ∈ z.A := fun i => h_loc_9730 _ (by simp)
  have h_mem_845 : (f 0)⁻¹ ∈ z.A := h_loc_9730 _ (by simp)
  have hme_110 : ∀ c ∈ U, c ∈ z.A := fun c hc => h_loc_9730 _ (by simp [hc])
  have hme_106 : ∀ c ∈ U, c⁻¹ ∈ z.A := fun c hc => h_loc_9730 _ (by simp [hc])
  have h_ne_zero_426 : z.val (f 0) ≠ 0 := (map_inv_of_mem z (hfA 0) h_mem_845 eq_zero_of_rat_mul_integral).1
  have hcons : (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      (z.val (f 0))⁻¹ • fun i => z.val (f i) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [h_ne_zero_426]
    | succ k =>
      simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      show z.val (f k.succ / f 0) = (z.val (f 0))⁻¹ * z.val (f k.succ)
      rw [div_eq_mul_inv, z.residue_congr_mul (hfA _) h_mem_845, (map_inv_of_mem z (hfA 0) h_mem_845 eq_zero_of_rat_mul_integral).2, mul_comm]
  have h_loc_19094 : logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      logHeight fun i => z.val (f i) := by
    rw [hcons, logHeight_smul_eq_logHeight _ (inv_ne_zero h_ne_zero_426)]
  choose ta global_bound_of_local_estimates using hinf
  choose tb denominator_mul_height_le_prod using szp_100
  have hframe : ∀ u : Fin P.n → P.K, z.val (P.der_117 u) ≠ 0 →
      (∀ i, u i ≠ 0) ∧ P.der_117 u ≠ 0 := fun u hu => by
    have blo_104 : P.der_117 u ≠ 0 := fun h => hu (by rw [h, z.place_val_zero])
    exact ⟨ne_zero_of_jacobian_ne_zero P blo_104, blo_104⟩
  have hva : ∀ v, z.val (P.der_117 (ta v)) ≠ 0 := fun v h => by
    have h' := (global_bound_of_local_estimates v).2 0
    rw [h, map_zero, mul_zero] at h'
    exact (not_le.2 ((InfinitePlace.pos_iff (w := v)).2 h_ne_zero_426)) h'
  have hwb : ∀ w, z.val (P.der_117 (tb w)) ≠ 0 := fun w h => by
    have h' := (denominator_mul_height_le_prod w).2.1 0
    rw [h, map_zero] at h'
    exact (not_le.2 ((FinitePlace.pos_iff (w := w)).2
      (mul_ne_zero (Nat.cast_ne_zero.2 hR.ne') h_ne_zero_426))) h'
  let a : InfinitePlace F → Fra_100 P U := fun v => ⟨fun i => ⟨ta v i, (global_bound_of_local_estimates v).1 i⟩, hframe _ (hva v)⟩
  let b : FinitePlace F → Fra_100 P U := fun w => ⟨fun i => ⟨tb w i, (denominator_mul_height_le_prod w).1 i⟩, hframe _ (hwb w)⟩
  have hu0 : ∀ w t, z.val (h_loc_23199 (b w) t) ≠ 0 := fun w t =>
    (map_inv_of_mem z (hme_110 _ ((denominator_mul_height_le_prod w).1 t)) (hme_106 _ ((denominator_mul_height_le_prod w).1 t)) ((hframe _ (hwb w)).1 t)).1
  have hei_109 := hK₁ (fun i => z.val (f i)) 0 h_ne_zero_426 (fun β => z.val (P.der_117 (h_loc_23199 β)))
    (fun β t => z.val (h_loc_23199 β t)) a b hva hwb hu0 (fun v i => (global_bound_of_local_estimates v).2 i) (fun w i => (denominator_mul_height_le_prod w).2.1 i)
    (fun w h t => (denominator_mul_height_le_prod w).2.2 h t)
  have height_linear_forms_le := hC₁ F rfl z (fun g hg => h_loc_9730 g (by simp [hg])) h_loc_12673 a b
  beta_reduce at height_linear_forms_le
  have hx := h_loc_18213 z (fun g hg => h_loc_9730 g (by simp [hg])) h_loc_12673 h_le_5125
  rw [h_loc_19094] at hx
  have log_height_linear_family := logHeight_nonneg fun i => z.val (f i)
  have h_le_4204 := mul_le_mul_of_nonneg_left hx hε.le
  have h_loc_14760 : ε * E * logHeight (fun i => z.val (f i)) ≤ 1 / 2 * logHeight (fun i => z.val (f i)) :=
    mul_le_mul_of_nonneg_right h_le_4105 log_height_linear_family
  have hH : logHeight (fun i => z.val (f i)) ≤ H₀ := by
    rw [h_arg_2794]
    nlinarith
  have hmem : z.val (ρ j₀) ∈ hS.toFinset := by
    rw [Set.Finite.mem_toFinset]
    have h := PolynomialFieldExtensions.coordinate_height_le_affine_height (fun i => z.val (ρ i)) j₀
    rw [h_loc_19094] at h
    exact h.trans hH
  have hlo_100 := residue_aeval_3 z h_loc_12673 ρ h_le_5125 h_loc_22139
  refine (map_inv_of_mem z hlo_100.1 (h_loc_9730 _ (by simp)) hq).1 ?_
  rw [hlo_100.2, hqv]
  exact Finset.prod_eq_zero hmem (minpoly.aeval ℚ _)

end Corollaries_1.LogCotangent_1
