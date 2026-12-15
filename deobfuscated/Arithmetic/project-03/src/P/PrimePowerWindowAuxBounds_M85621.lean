module
public import P.ConeTangentCoordinates_M52403
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype Matrix

namespace siegel_generator_of_lift

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g)

theorem cleared_dual_pairing_identity (hL : 𝓗.EquivariantRadialContraction) {F : Type} [Field F] [CharZero F] {x : 𝒞.θ ⊕ 𝒞.η → F} (hx : 𝓗.parameter_solution_condition x)
    {v : 𝒞.θ ⊕ 𝒞.η → F} (wed_100 : ConePolynomialSystem.HomogeneousOppositeMap 𝒞 x v) (a : 𝒞.θ) (E₀ : Fin g → 𝓗.E) (e e' : 𝓗.E) :
    aeval x (𝓗.D E₀) ^ 2 * 𝓗.conjugate_dual_list_criterion x a v e e' =
      ∑ i, ∑ j, 𝓗.exists_torsion_scalar_translate x E₀ e i * 𝓗.exists_torsion_scalar_translate x E₀ e' j * 𝓗.conjugate_dual_list_criterion x a v (E₀ i) (E₀ j) := by
  obtain ⟨-, -, -, h⟩ := hL F x hx
  have hc (e e' : 𝓗.E) := (h v wed_100 a e e').2.2 E₀
  have hs (e e' : 𝓗.E) := (h v wed_100 a e e').1
  calc aeval x (𝓗.D E₀) ^ 2 * 𝓗.conjugate_dual_list_criterion x a v e e'
        = aeval x (𝓗.D E₀) * (aeval x (𝓗.D E₀) * 𝓗.conjugate_dual_list_criterion x a v e e') := by ring
    _ = ∑ i, 𝓗.exists_torsion_scalar_translate x E₀ e i * (aeval x (𝓗.D E₀) * 𝓗.conjugate_dual_list_criterion x a v e' (E₀ i)) := by
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs (E₀ i) e']
        ring
    _ = ∑ i, ∑ j, 𝓗.exists_torsion_scalar_translate x E₀ e i * 𝓗.exists_torsion_scalar_translate x E₀ e' j * 𝓗.conjugate_dual_list_criterion x a v (E₀ i) (E₀ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs (E₀ j) (E₀ i)]
        ring

theorem dual_pairing_sum_smul {F τ : Type} [Fintype τ] [Field F] (x : 𝒞.θ ⊕ 𝒞.η → F) (a : 𝒞.θ) (c : τ → F)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → F) (e e' : 𝓗.E) :
    𝓗.conjugate_dual_list_criterion x a (∑ t, c t • v t) e e' = ∑ t, c t * 𝓗.conjugate_dual_list_criterion x a (v t) e e' := by
  simp only [ConePolynomialSystem.conjugate_dual_list_criterion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

theorem homogeneous_linear_combination_1 {F τ : Type} [Fintype τ] [Field F] {x : 𝒞.θ ⊕ 𝒞.η → F} (c : τ → F)
    {v : τ → 𝒞.θ ⊕ 𝒞.η → F} (wed_100 : ∀ t, ConePolynomialSystem.HomogeneousOppositeMap 𝒞 x (v t)) :
    ConePolynomialSystem.HomogeneousOppositeMap 𝒞 x (∑ t, c t • v t) := by
  intro G hG
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, wed_100 t G hG, mul_zero]

theorem prime_power_window_aux_bounds {G G' : ℕ → ℕ} (hG : Lift G G') {s k t : ℕ} (hk : k ≤ s) (ht : t ≤ s * s) :
    G s + s + k * G (s + s * s) + k * t * s ≤ G' s := by
  have hg := hG.1
  have h1 : s ≤ G^[1] s := hg.le_iterate_of_growth 1 s
  have continuous_matrix_eq : G s ≤ G^[1] s := by simp
  have h2 : s * s ≤ G^[2] s := hg.mat_101 h1 h1
  have h3 : s + s * s ≤ G^[3] s := hg.lev_100 (hg.up h1 (by norm_num)) h2
  have h4 : G (s + s * s) ≤ G^[4] s := hg.apply_le_iterate_succ h3
  have h_le_8537 : k ≤ G^[4] s := hg.up (hk.trans h1) (by norm_num)
  have h5 : k * G (s + s * s) ≤ G^[5] s := hg.mat_101 h_le_8537 h4
  have analytic_estimate_of_local_bounds : t ≤ G^[4] s := hg.up (ht.trans h2) (by norm_num)
  have h_le_825 : k * t ≤ G^[5] s := hg.mat_101 h_le_8537 analytic_estimate_of_local_bounds
  have abv_100 : k * t * s ≤ G^[6] s := hg.mat_101 h_le_825 (hg.up h1 (by norm_num))
  have h2' : G s + s ≤ G^[2] s := hg.lev_100 continuous_matrix_eq h1
  have h_ne_zero_575 : G s + s + k * G (s + s * s) ≤ G^[6] s := hg.lev_100 (hg.up h2' (by norm_num)) (hg.up h5 (by norm_num))
  exact hG.le (hg.lev_100 h_ne_zero_575 abv_100) (by norm_num)

end siegel_generator_of_lift

open siegel_generator_of_lift in
public theorem siegel_generator_from_lift : siegel_generator_of_lift := by
  intro G G' hG h_le_6023 h_loc_15655 s g N k 𝒞 𝓗 τ L L' _ _ _ _ _ _ _ _ y x a₀ E₀ T v col hsize hL hlo_168 wed_100 A hrank
  obtain ⟨-, hL2, period_coordinates_2, exponential_coordinates⟩ := hL L' x hlo_168.isOpen
  have h_loc_8654 : aeval x (𝓗.D E₀) ≠ 0 := hlo_168.ne_zero.1
  have hx1 : x (.inl a₀) = 1 := by rw [hlo_168.base, hlo_168.one, map_one]
  set H := 𝓗.exists_torsion_scalar_translate x E₀ with hH
  set B : τ → Matrix (Fin g) (Fin g) L' :=
    fun t => Matrix.of fun i j => 𝓗.conjugate_dual_list_criterion x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2 with hB
  have h_mem_1609 (e : 𝓗.E) (t : τ) (e' : 𝓗.E) : H e ⬝ᵥ B t *ᵥ H e' = 𝓗.conjugate_dual_list_criterion x a₀ (v t) e e' := by
    have h2 := cleared_dual_pairing_identity 𝓗 hL hlo_168.isOpen (wed_100 t).1 a₀ E₀ e e'
    rw [← mul_right_inj' (pow_ne_zero 2 h_loc_8654), h2]
    simp only [hH, dotProduct, mulVec, hB, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have analytic_norm_bound_eq : aeval x (𝓗.D E₀) ^ 2 ≠ 0 := pow_ne_zero 2 h_loc_8654
    first | (field_simp; ring) | field_simp
  have heq : (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) = A := funext fun e => funext fun q => h_mem_1609 e q.1 q.2
  have h_loc_18728 : independent_columns (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) col := by rw [heq]; exact hrank
  have h_lt_130 : k ≤ g := by
    obtain ⟨row, height_bihomogeneous_le⟩ := Function.ne_iff.1 hrank.1
    have hfac : (Matrix.of fun i j => A (row i) (col j)) =
        (Matrix.of fun i l => H (row i) l) * (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l) := by
      ext i j
      rw [Matrix.mul_apply, ← heq]
      rfl
    have dif_105 : (Matrix.of fun i j => A (row i) (col j)).det ≠ 0 := height_bihomogeneous_le
    rw [hfac] at dif_105
    have hrk := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 dif_105))
    have h2 := Matrix.rank_mul_le_left (Matrix.of fun i l => H (row i) l)
      (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l)
    have h3 := Matrix.rank_le_width (Matrix.of fun i l => H (row i) l)
    simp only [Fintype.card_fin] at hrk h3
    omega
  have hsym (t : τ) : (B t).IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [hB, Matrix.of_apply, (exponential_coordinates (v t) (wed_100 t).1 a₀ (E₀ i) (E₀ j)).1]
  have h_loc_23891 {v' : 𝒞.θ ⊕ 𝒞.η → L'} (ht : ConePolynomialSystem.HomogeneousOppositeMap 𝒞 x v')
      (h0 : ∀ i j, 𝓗.conjugate_dual_list_criterion x a₀ v' (E₀ i) (E₀ j) = 0) (e e' : 𝓗.E) : 𝓗.conjugate_dual_list_criterion x a₀ v' e e' = 0 := by
    have h2 := cleared_dual_pairing_identity 𝓗 hL hlo_168.isOpen ht a₀ E₀ e e'
    simp only [h0, mul_zero, Finset.sum_const_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 h_loc_8654)
  have hind : LinearIndependent L' B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t₀
    have htan := homogeneous_linear_combination_1 c fun t => (wed_100 t).1
    have ha₀ : (∑ t, c t • v t) (.inl a₀) = 0 := by
      simp [Finset.sum_apply, (wed_100 _).2.1]
    have h0 (i j : Fin g) : 𝓗.conjugate_dual_list_criterion x a₀ (∑ t, c t • v t) (E₀ i) (E₀ j) = 0 := by
      have hij := congrFun (congrFun hc i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, hB, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply] at hij
      rw [dual_pairing_sum_smul]
      calc ∑ t, c t * 𝓗.conjugate_dual_list_criterion x a₀ (v t) (E₀ i) (E₀ j)
          = (∑ t, c t * (𝓗.conjugate_dual_list_criterion x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2)) * aeval x (𝓗.D E₀) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            field_simp
        _ = 0 := by rw [hij, zero_mul]
    have szp_100 := hlo_168.injective _ htan ha₀ (h_loc_23891 htan h0) (T t₀)
    simpa [Finset.sum_apply, (wed_100 _).2.2] using szp_100
  have hlo_136 : Submodule.span L' (Set.range H) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    rw [pi_eq_sum_univ w]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hj : (fun i => if j = i then (1 : L') else 0) = (aeval x (𝓗.D E₀))⁻¹ • H (E₀ j) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, hH]
      by_cases hji : j = i
      · subst hji
        simp [ConePolynomialSystem.exists_torsion_scalar_translate, h_loc_8654]
      · rw [if_neg hji, hL2 E₀ j i hji, mul_zero]
    rw [hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_le_8696 : card τ ≤ g * g := by
    have := hind.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hnum := hsize.deg_101
  rw [Fintype.card_sum] at hnum
  have hgs : g ≤ s := by omega
  have galois_compatibility_of_surjective_hom : k ≤ s := h_lt_130.trans hgs
  have h_mem_2368 : card τ ≤ s * s := h_le_8696.trans (Nat.mul_le_mul hgs hgs)
  have hτ1 : 1 ≤ card τ := Fintype.card_pos
  have h_le_3096 : (2 * card τ - 2) * k ≤ 2 * g ^ 3 := by
    calc (2 * card τ - 2) * k ≤ (2 * (g * g)) * g := Nat.mul_le_mul (by omega) h_lt_130
      _ = 2 * g ^ 3 := by ring
  obtain ⟨hvol, h_arg_14418⟩ := h_loc_15655 s g k 𝓗.E τ L' H B col _ (by omega) hsym hind hlo_136 h_loc_18728
    (hlo_168.positive _ h_le_3096)
  rw [heq] at h_arg_14418
  have h_loc_2947 := hlo_168.cubic_coeff_nonneg
  set r : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ → L' := fun q => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)
  have h_loc_14056 := h_le_6023 (s + s * s) g 𝒞.θ 𝓗.E τ L' (x ∘ Sum.inl) (fun t => v t ∘ Sum.inl) H B r (by omega) hvol
    (fun a e e' => period_coordinates_2 a e e') (fun a e e' t => by
      show x (.inl a) ^ 2 * _ = 𝓗.conjugate_dual_list_criterion x a (v t) e e'
      rw [h_mem_1609, (exponential_coordinates (v t) (wed_100 t).1 a₀ e e').2.1 a, hx1, one_pow, one_mul])
    (Function.ne_iff.2 ⟨a₀, by simp [hx1]⟩)
  have hC := prime_power_window_aux_bounds hG galois_compatibility_of_surjective_hom h_mem_2368
  have h_loc_1261 : ((G s + s + k * G (s + s * s) + k * card τ * s : ℕ) : ℝ) * finrank ℚ L' ≤ (G' s : ℝ) * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (Nat.cast_nonneg _)
  push_cast at h_loc_1261
  have h_loc_24146 : (((2 * card τ - 2) * k : ℕ) : ℝ) = (2 * card τ - 2) * k := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h_loc_24146] at h_arg_14418
  have h1 := mul_le_mul_of_nonneg_left h_loc_14056 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h2 := mul_le_mul_of_nonneg_left h_loc_2947 (by positivity : (0 : ℝ) ≤ k * card τ)
  refine ⟨h_lt_130, ?_⟩
  linarith
