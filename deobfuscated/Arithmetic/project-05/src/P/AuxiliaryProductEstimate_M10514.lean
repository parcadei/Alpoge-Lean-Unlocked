module
public import P.AlgOfSizeMono_M54292
public import P.EffectiveFormBoundMono_M72718
public import P.PlaceNormPowerEstimate_M02668

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AbcStatement_1 NumberField Module Height w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.MonotoneChainCompleteness.adapted_basis_valuation_height_bound

private theorem exceptional_mono_in_parameter {e e' : ℕ} {ι R : Type} [CommRing R] {x : ι → R} (hx : Exceptional_1 e' x)
    (h : e' ≤ e) : Exceptional_1 e x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, wed_100⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, wed_100⟩

private theorem auxiliary_product_estimate {H h Λ B C d m L K : ℝ} (hB : H ≤ B * (d + h)) (h₁ : h ≤ m * Λ + 2 * d * L)
    (h₂ : -(2 * d * L) ≤ m * Λ) (hB₀ : 0 ≤ B) (hd : 0 ≤ d) (hm : 1 ≤ m) (hL : 0 ≤ L) (hLK : L ≤ K)
    (weight_le : B * m ≤ C) (hBK : B * (K + K + 1) ≤ C) (hKC : K + K + 1 ≤ C) : H ≤ C * (Λ + d * C) := by
  have hH : H ≤ B * d * (1 + 2 * L) + B * (m * Λ) := by nlinarith [mul_le_mul_of_nonneg_left h₁ hB₀]
  have h_loc_12207 : B * (1 + 2 * L) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * L ≤ K + K + 1) hB₀) hBK
  have hC : 1 ≤ C := by linarith
  have e₁ : B * d * (1 + 2 * L) ≤ d * C := by nlinarith [mul_le_mul_of_nonneg_left h_loc_12207 hd]
  rcases le_or_gt 0 Λ with hΛ | hΛ
  · have e₂ : B * (m * Λ) ≤ C * Λ := by nlinarith [mul_le_mul_of_nonneg_right weight_le hΛ]
    have e₃ : d * C ≤ d * C * C := by nlinarith [mul_le_mul_of_nonneg_left hC (mul_nonneg hd (by linarith : (0 : ℝ) ≤ C))]
    nlinarith
  · have e₂ : B * (m * Λ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB₀ (by nlinarith)
    have e₄ : m * Λ ≤ Λ := by nlinarith
    have e₅ : 2 * d * L ≤ d * (C - 1) := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * L ≤ C - 1) hd]
    have e₆ : 0 ≤ C * (Λ + d * C - d) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

theorem valuation_height_estimate : adapted_basis_valuation_height_bound := by
  intro hl G G' hL hS hT hH g P T q s m t a σ hP hs hm₀ exists_homogeneous_specialization ht ha hσ h₀ hind h_loc_2874 F _ _ z hz
  have hG : Num_100 G := hL.1
  have le' : ∀ {i x : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hL.le hx hi
  have h₈ : G^[8] g ≤ G' g := le' le_rfl (by norm_num)
  have h_loc_14844 : point_complexity_bound (G^[8] g) (P.x ∘ T) z := fun f hf => mem_of_algebraic_size z hz h₈ hf
  rcases height_index_of_bounded_conjugates hG hS hH hP hσ h₀ hind z h_loc_14844 with hE | hB
  · exact Or.inl (exceptional_mono_in_parameter hE h₈)
  refine Or.inr fun c hc => ?_
  have hg₁ : g + 1 ≤ G^[1] g := hG.weight_lt_of_boundary_bound g
  have hN₃ : G (G (g + 1)) ≤ G^[3] g := hG.apply_le_iterate_succ (hG.apply_le_iterate_succ hg₁)
  have h_le_7404 : point_complexity_bound (G (G (g + 1))) (P.x ∘ T) z :=
    fun f hf => mem_of_algebraic_size z hz (le' hN₃ (by norm_num)) hf
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hg' : g ≤ G' g := le' (hG.le_iterate_of_growth 0 g) (by norm_num)
  have h_le_422 : G g ≤ G' g := le' (i := 1) le_rfl (by norm_num)
  have mem : ∀ {x : P.K}, Alg_102 g (P.x ∘ T) x → x ∈ z.A := fun hx => mem_of_algebraic_size z hz hg' hx
  have h_mem_1439 : ∀ {x : P.K}, Alg_102 g (P.x ∘ T) x → x⁻¹ ∈ z.A :=
    fun hx => mem_of_algebraic_size z hz h_le_422 (hS.1 E g _ _ hx hx).2.2.2.1
  have hb : ∀ (w : Place_1 F) l, w.norm ((z.val ∘ σ) l * (fun i => z.val (a i)) (c w) ^ m) ≤
      w.bound (counting_profile_condition_factorial (G (G (g + 1)))) := fun w l => by
    have h := absolute_value_extension_scale_bound hl hG hS hT hP hs exists_homogeneous_specialization ht (fun i => (ha i).2) hσ h_loc_2874 z h_le_7404 w (c w) (hc w) l
    rwa [residue_congr_mul z (mem (hσ l)) (pow_mem (mem (ha _).2) m), valuation_bound_of_curve_expansion z (mem (ha _).2)] at h
  have h_ne_zero_819 : z.val (σ 0) ≠ 0 := (map_inv_of_mem z (mem (hσ 0)) (h_mem_1439 (hσ 0)) h₀).2
  have hβ : ∀ i, z.val (a i) ≠ 0 := fun i => (map_inv_of_mem z (mem (ha i).2) (h_mem_1439 (ha i).2) (ha i).1).2
  obtain ⟨h₁, h₂⟩ := place_norm_power_estimate hl (z.val ∘ σ) (fun i => z.val (a i)) c _ h_ne_zero_819 hβ hb
  have analytic_extension_condition_14 : (G (G (g + 1))).factorial ≤ G^[4] g := hG.factorial_mul_exp_pow_le hN₃
  have hLK : Real.log ((counting_profile_condition_factorial (G (G (g + 1))) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast analytic_extension_condition_14)
  have hK₁ : G^[4] g + G^[4] g + 1 ≤ G^[6] g :=
    hG.lev_100 (hG.lev_100 le_rfl le_rfl) (by have := hG.add_le_iterate_succ_of_le_iterate_2 5 g; omega)
  have hKC : G^[4] g + G^[4] g + 1 ≤ G' g := le' hK₁ (by norm_num)
  have hBK : G^[8] g * (G^[4] g + G^[4] g + 1) ≤ G' g :=
    le' (hG.mat_101 le_rfl (hG.up hK₁ (by norm_num))) (by norm_num)
  have weight_le : G^[8] g * m ≤ G' g :=
    le' (hG.mat_101 le_rfl (hG.up (exists_homogeneous_specialization.trans (hG.le_iterate_of_growth 0 g)) (by norm_num))) (by norm_num)
  exact auxiliary_product_estimate hB h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hm₀)
    (Real.log_natCast_nonneg _) hLK (by exact_mod_cast weight_le) (by exact_mod_cast hBK) (by exact_mod_cast hKC)

end w_arith.MonotoneChainCompleteness
