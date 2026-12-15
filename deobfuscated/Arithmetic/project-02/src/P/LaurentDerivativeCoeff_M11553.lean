import P.ModelLiftingPrinciples_M83199

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.NumberFieldPolynomialMap
open Genus_1

section Map

variable {R S : Type} [CommRing R] [CommRing S]

private def map_cell_measure (φ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (f := (φ : R →ₙ+* S))
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private lemma coeff_map_laurent (φ : R →+* S) (f : R⸨X⸩) (n : ℤ) : (map_cell_measure φ f).coeff n = φ (f.coeff n) := rfl

private lemma map_cell_measure_const (φ : R →+* S) (r : R) : map_cell_measure φ (HahnSeries.C r) = HahnSeries.C (φ r) :=
  HahnSeries.map_C r φ

private lemma laurent_derivative_coeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = (n + 1) • f.coeff (n + 1) := by
  have := LaurentSeries.derivative_iterate_coeff (R := R) 1 f n
  simp only [Function.iterate_one] at this
  rw [this]
  simp

private lemma laurent_algebra_map_eq_constant (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private lemma map_laurent_derivative (φ : R →+* S) (f : R⸨X⸩) :
    map_cell_measure φ (LaurentSeries.derivative R f) = LaurentSeries.derivative S (map_cell_measure φ f) := by
  ext n
  simp only [coeff_map_laurent, laurent_derivative_coeff, map_zsmul]

private lemma map_bivariate_aeval {σ : Type} (φ : R →+* S) (Y : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    map_cell_measure φ (aeval Y P) = aeval (fun i => map_cell_measure φ (Y i)) (map φ P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r : 1
  simp only [RingHom.comp_apply, laurent_algebra_map_eq_constant, map_cell_measure_const]

private lemma injective_laurent_map {K L : Type} [Field K] [Field L] (φ : K →+* L) : Function.Injective (map_cell_measure φ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  have := congrArg (fun g : L⸨X⸩ => g.coeff n) hf
  simpa [coeff_map_laurent] using this

private lemma map_cross_product {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u w : Fin 3 → A) :
    crossProduct (fun i => f (u i)) (fun i => f (w i)) = fun i => f (crossProduct u w i) := by
  ext i; fin_cases i <;> simp [cross_apply]

end Map

theorem smooth_homogeneous_form_place_bound {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : ternary_form_condition δ Δ)
    (gb : homogeneous_relation_or_gradient_height_bound) (inf : archimedean_height_hypothesis) {E : Type} [Field E] [NumberField E] (v : InfinitePlace E)
    (G : CommonFormallyEtaleHypersurfaceChart E) (hG : G.IsHomogeneous δ) (hs : IsSmoothForm_1 G) (a : E) (ha0 : a ≠ 0)
    (ha : ∀ m, v (a * G.coeff m) ≤ 1) (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (n : ℕ) (H H' : CommonFormallyEtaleHypersurfaceChart E) (hb : etale_chart_series_condition G x X' ρ') (hy1 : laurent_series_condition (2 * prime_matrix_condition_of_siegel_geometry δ) y)
    (coordinate_height_bound_one : laurent_series_condition (2 * prime_matrix_condition_of_siegel_geometry δ + 1) z) (hy : BoundedFiltration {t | v t ≤ 1} y) (hz : BoundedFiltration {t | v t ≤ 1} z)
    (hc : c ≠ 0) (h_subset_83 : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hH : H.IsHomogeneous n)
    (h_le_7456 : H'.IsHomogeneous n) (eva_108 : aeval X' H' ≠ 0) (heq : y * aeval X' H' = z * aeval X' H) :
    v (value_1 Δ (C a * G)) ≤ 2 ^ (3 * δ) ^ 5 ∧
      ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * v (value_1 Δ (C a * G)) ≤
        (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 := by
  set φ : E →+* ℂ := v.embedding
  have wed_100 : ∀ t, v t = ‖φ t‖ := fun t => (InfinitePlace.norm_embedding_eq v t).symm
  set Φ := map_cell_measure φ with hΦ
  have h_loc_18469 : ∀ r, Φ (HahnSeries.C r) = HahnSeries.C (φ r) := map_cell_measure_const φ
  have h_loc_15271 : ∀ (f : E⸨X⸩) k, (Φ f).coeff k = φ (f.coeff k) := coeff_map_laurent φ
  have h_analytic_2 : ∀ (Y : Fin 3 → E⸨X⸩) (P : CommonFormallyEtaleHypersurfaceChart E), Φ (aeval Y P) = aeval (fun i => Φ (Y i)) (map φ P) :=
    map_bivariate_aeval φ
  have h_cont_57 : ∀ f, Φ (LaurentSeries.derivative E f) = LaurentSeries.derivative ℂ (Φ f) := map_laurent_derivative φ
  have h_inj_59 : Function.Injective Φ := injective_laurent_map φ
  set Gc : CommonFormallyEtaleHypersurfaceChart ℂ := map φ (C a * G)
  have hco_100 : Gc.IsHomogeneous δ := by
    exact (hG.C_mul a).map φ
  have h_loc_16179 : ∀ m, ‖Gc.coeff m‖ ≤ 1 := by
    intro m
    simp only [Gc, coeff_map, coeff_C_mul]
    rw [← wed_100]; exact ha m
  have com_102 : value_1 Δ Gc = φ (value_1 Δ (C a * G)) := by
    unfold value_1
    simp only [Gc, coeff_map]
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  have h_loc_20850 : v (value_1 Δ (C a * G)) = ‖value_1 Δ Gc‖ := by rw [com_102, wed_100]
  refine ⟨?_, ?_⟩
  · rw [h_loc_20850]; exact (gb δ Δ hδ hΔ Gc 0 hco_100 h_loc_16179).1
  have hφa : φ a ≠ 0 := (map_ne_zero φ).2 ha0
  have aev_102 : IsSmoothForm_1 Gc := by
    intro L _ ρ w h0 hpd
    have h_subset_79 : (ρ.comp φ) a ≠ 0 := by simpa using (map_ne_zero ρ).2 hφa
    apply hs L (ρ.comp φ) w
    · simp only [Gc, eval₂_map, eval₂_mul, eval₂_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left h_subset_79
    · intro i
      have := hpd i
      simp only [Gc, pderiv_map, pderiv_C_mul, eval₂_map, eval₂_mul, eval₂_C] at this
      exact (mul_eq_zero.mp this).resolve_left h_subset_79
  set h_cont_92 : Fin 3 → ℂ⸨X⸩ := fun i => Φ (X' i) with h_loc_8274
  set h_cont_107 : ℂ⸨X⸩ := HahnSeries.C (φ a)⁻¹ * Φ ρ' with h_loc_19504
  have h_loc_14348 : ∀ i, prime_factors_at_chart Gc h_cont_92 i = HahnSeries.C (φ a) * Φ (prime_factors_at_chart G X' i) := by
    intro i
    have : prime_factors_at_chart Gc h_cont_92 i = Φ (aeval X' (pderiv i (C a * G))) := by
      simp only [prime_factors_at_chart, Gc, pderiv_map, h_cont_92]; rw [h_analytic_2]
    rw [this, pderiv_C_mul]
    simp only [map_mul, aeval_C, laurent_algebra_map_eq_constant, h_loc_18469]
    rfl
  have hbc : etale_chart_series_condition Gc (φ ∘ x) h_cont_92 h_cont_107 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Gc, h_cont_92]
      rw [← h_analytic_2, map_mul, aeval_C, h1, mul_zero, map_zero]
    · intro i
      refine ⟨?_, fun n hn => ?_⟩
      · simp [h_cont_92, h_loc_15271, (h2 i).1]
      · simp [h_cont_92, h_loc_15271, (h2 i).2 n hn]
    · intro n hn
      simp [h_cont_107, HahnSeries.C_mul_eq_smul, h_loc_15271, h3 n hn]
    · simp only [h_cont_107, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hφa) ((map_ne_zero φ).2 h4.ne_zero))
    · have hd : (fun i => LaurentSeries.derivative ℂ (h_cont_92 i)) =
          fun i => Φ (LaurentSeries.derivative E (X' i)) := by
        funext i; simp only [h_cont_92]; rw [h_cont_57]
      rw [hd, h_loc_8274, map_cross_product]
      funext i
      have := congrFun h5 i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, h_loc_14348, map_mul]
      have hC : HahnSeries.C (φ a)⁻¹ * HahnSeries.C (φ a) = (1 : ℂ⸨X⸩) := by
        rw [← map_mul, inv_mul_cancel₀ hφa, map_one]
      linear_combination (-(Φ ρ' * Φ (prime_factors_at_chart G X' i))) * hC
  have hxc : (φ ∘ x) ≠ 0 := by
    intro h; apply hx; funext i
    have := congrFun h i
    simpa using this
  have hyc : laurent_series_condition (2 * prime_matrix_condition_of_siegel_geometry δ) (Φ y) :=
    ⟨by rw [h_loc_15271, hy1.1, map_one], fun n hn => by rw [h_loc_15271, hy1.2 n hn, map_zero]⟩
  have bounded_integral_weighted_coeff : laurent_series_condition (2 * prime_matrix_condition_of_siegel_geometry δ + 1) (Φ z) :=
    ⟨by rw [h_loc_15271, coordinate_height_bound_one.1, map_one], fun n hn => by rw [h_loc_15271, coordinate_height_bound_one.2 n hn, map_zero]⟩
  have h_loc_1835 : BoundedFiltration {w : ℂ | ‖w‖ ≤ 1} (Φ y) := fun k => by
    show ‖(Φ y).coeff k‖ ≤ 1
    rw [h_loc_15271, ← wed_100]; exact hy k
  have h_mem_2367 : BoundedFiltration {w : ℂ | ‖w‖ ≤ 1} (Φ z) := fun k => by
    show ‖(Φ z).coeff k‖ ≤ 1
    rw [h_loc_15271, ← wed_100]; exact hz k
  have hcc : Φ c ≠ 0 := fun h => hc (h_inj_59 (by rw [h, map_zero]))
  have hadj : ∀ f ∈ Algebra.adjoin E ({y, z} : Set E⸨X⸩),
      Φ f ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | rfl
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    | algebraMap e =>
      rw [laurent_algebra_map_eq_constant, map_cell_measure_const, ← laurent_algebra_map_eq_constant]
      exact Subalgebra.algebraMap_mem _ _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg
  have h_loc_25152 : ∀ j, Φ c * h_cont_92 j ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := fun j => by
    simp only [h_cont_92]; rw [← map_mul]; exact hadj _ (h_subset_83 j)
  have h_ne_zero_25 : aeval h_cont_92 (map φ H') ≠ 0 := by
    simp only [h_cont_92]; rw [← h_analytic_2]
    intro h; exact eva_108 (h_inj_59 (by rw [h, map_zero]))
  have h_loc_19610 : Φ y * aeval h_cont_92 (map φ H') = Φ z * aeval h_cont_92 (map φ H) := by
    simp only [h_cont_92]; rw [← h_analytic_2, ← h_analytic_2, ← map_mul, ← map_mul, heq]
  have h_loc_21658 : (0 : ℝ) < 2 ^ (3 * δ) ^ 7 := by positivity
  set m := Real.sqrt (‖value_1 Δ Gc‖ / 2 ^ (3 * δ) ^ 7)
  have hm : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w Gc = 0 → m ≤ ‖prime_factors_at_chart Gc w‖ := by
    intro w hw h0
    have := (gb δ Δ hδ hΔ Gc w hco_100 h_loc_16179).2 hw h0
    calc m ≤ Real.sqrt (‖prime_factors_at_chart Gc w‖ ^ 2) :=
          Real.sqrt_le_sqrt ((div_le_iff₀ h_loc_21658).2 (by rw [mul_comm]; exact this))
      _ = ‖prime_factors_at_chart Gc w‖ := Real.sqrt_sq (norm_nonneg _)
  have key := inf δ (2 * prime_matrix_condition_of_siegel_geometry δ) n Gc (map φ H) (map φ H') (φ ∘ x) h_cont_92 h_cont_107 (Φ c) (Φ y) (Φ z) m hδ hco_100 aev_102 hxc
    hbc hyc bounded_integral_weighted_coeff h_loc_1835 h_mem_2367 hcc h_loc_25152 (hH.map φ) (h_le_7456.map φ) h_ne_zero_25 h_loc_19610 hm
  have hS : 0 ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i => by rw [wed_100]; exact norm_nonneg _
  have hnx : ‖φ ∘ x‖ = ⨆ i, v (x i) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hS).2 fun i => ?_
      rw [Function.comp_apply, ← wed_100]
      exact le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i
    · refine ciSup_le fun i => ?_
      rw [wed_100]; exact norm_le_pi_norm (φ ∘ x) i
  have h_lt_505 : ‖h_cont_107.coeff 0‖ = v (ρ'.coeff 0) / v a := by
    simp only [h_cont_107, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, h_loc_15271, norm_mul,
      norm_inv, wed_100]
    ring
  rw [hnx, h_lt_505] at key
  rw [h_loc_20850]
  have hA : 0 ≤ (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a := by
    have h1 : 0 ≤ v (ρ'.coeff 0) := by rw [wed_100]; exact norm_nonneg _
    have h2 : 0 ≤ v a := by rw [wed_100]; exact norm_nonneg _
    exact div_nonneg (mul_nonneg (pow_nonneg hS _) h1) h2
  have hlo_102 : (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a * m ≤ 10 ^ 4 * δ := by
    rw [mul_div_assoc]; exact key
  have hsq := pow_le_pow_left₀ (mul_nonneg hA (Real.sqrt_nonneg _)) hlo_102 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) h_loc_21658.le)] at hsq
  calc ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * ‖value_1 Δ Gc‖
      = ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * (‖value_1 Δ Gc‖ / (2 : ℝ) ^ (3 * δ) ^ 7) *
          (2 : ℝ) ^ (3 * δ) ^ 7 := by field_simp
    _ ≤ ((10 : ℝ) ^ 4 * δ) ^ 2 * (2 : ℝ) ^ (3 * δ) ^ 7 := by gcongr

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.NumberFieldPolynomialMap
