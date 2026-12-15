import P.MinpolyQuotientCoeffEqSum_M45813
import P.MemBoundedLatticePointsIff_M71130
import P.MatrixDeterminantCondition_M31944

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open NumberField Module Polynomial
open ExplicitBounds_1.NumberFieldIdeals_2 (modular_size_mul_le modular_norm_bound norm_neg_2 translated_modular_norm_one height_pow_le_mul log_height_int_cast)
open ArithmeticCoefficients (pairing_degree_bound NumberFieldPresentation)

variable {F : Type} [Field F] [NumberField F]

def etale_chart_of_vector {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

def integral_vector_subgroup {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem etale_chart_eq_power_sum {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    etale_chart_of_vector θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

omit [NumberField F] in
theorem mem_congruence_module_iff {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ integral_vector_subgroup y w ↔
      ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  simp [integral_vector_subgroup, funext_iff]

theorem chart_height_le {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ}
    (hE : 0 ≤ E) (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (etale_chart_of_vector θ m i) ≤ E + d * w_arith.translated_modular_norm.lie_hom_of_commutator θ + d := by
  have h := height_sum_le_add_card Finset.univ (fun a : Fin d => m (i, a) • θ ^ (a : ℕ))
    (add_nonneg hE (mul_nonneg d.cast_nonneg (integer_invariant_nonneg θ))) fun a _ => by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.isLt.le) (integer_invariant_nonneg θ)
      linarith [modular_norm_add (m (i, a)) (θ ^ (a : ℕ)), derivation_product_le hE (hm a),
        height_pow_le_mul θ a]
  rwa [Finset.card_univ, Fintype.card_fin] at h

private theorem order_transform_degree_bound {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumberFieldPresentation F d θ f Δ co) (a : ℕ) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (polynomial_order_transform f θ a) ≤
      (d + 1) * pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F + d := by
  have hθ : w_arith.translated_modular_norm.lie_hom_of_commutator θ ≤ pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F := hT.log_height_le_of_place_bound
  have hK : 0 ≤ (d + 1) * (pairing_degree_bound d : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F :=
    mul_nonneg (by positivity) (by linarith [one_le_number_field_log_bound_1 (F := F)])
  have h := height_sum_le_add_card (Finset.range (f.natDegree - a)) (fun i => f.coeff (a + 1 + i) • θ ^ i)
    (B := (d + 1) * pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F) hK fun i hi => by
      rw [Finset.mem_range, hT.natDegree_eq] at hi
      have := mul_le_mul (Nat.cast_le.2 (by omega : i ≤ d)) hθ (integer_invariant_nonneg θ) d.cast_nonneg
      have : w_arith.derivation_finset_prod (f.coeff (a + 1 + i)) ≤ pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F :=
        hT.polynomial_witness_eq (a + 1 + i)
      linarith [modular_norm_add (f.coeff (a + 1 + i)) (θ ^ i), height_pow_le_mul θ i]
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.natDegree_eq]; exact_mod_cast d.sub_le a
  rw [Finset.card_range] at h
  exact h.trans (by linarith)

theorem integral_coordinate_estimate {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumberFieldPresentation F d θ f Δ co) {μ : Type} [Fintype μ]
    (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B) (hY : ∀ i, w_arith.translated_modular_norm.lie_hom_of_commutator (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B *
        Real.exp (Y + (d + 1) * pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F) < w)
    (h_loc_18716 : Real.log B + (d + 1) * pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, w_arith.translated_modular_norm.lie_hom_of_commutator (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    lattice_box_condition ((integral_vector_subgroup y w).comap (etale_chart_of_vector (d := d) θ)) w B := by
  classical
  intro l hl height_ratio_le
  have hD := one_le_number_field_log_bound_1 (F := F)
  have hθ : w_arith.translated_modular_norm.lie_hom_of_commutator θ ≤ pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F := hT.log_height_le_of_place_bound
  have h_loc_22355 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : 0 ≤ (d + 1) * (pairing_degree_bound d : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F :=
    mul_nonneg (by positivity) (by linarith)
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ (j : Fin d) (p : μ × Fin d),
      |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤
        Real.exp (Y + (d + 1) * pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F) := by
    intro j p
    refine (abs_int_cast_le_exp _).trans (Real.exp_le_exp.2 ?_)
    have : w_arith.derivation_finset_prod (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator (θ ^ (j : ℕ) * y p.1) +
        pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F :=
      hT.integral_power_basis_relation _ _
    have := mul_le_mul (Nat.cast_le.2 j.isLt.le) hθ (integer_invariant_nonneg θ) d.cast_nonneg
    linarith [modular_size_mul_le (θ ^ (j : ℕ)) (y p.1), height_pow_le_mul θ j, hY p.1]
  have h_mem_816 : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    refine Int.eq_zero_of_abs_lt_dvd (height_ratio_le _ ?_) ?_
    · rw [AddSubgroup.mem_comap, mem_congruence_module_iff]
      refine ⟨Δ * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [etale_chart_eq_power_sum, Pi.zero_apply, mul_zero, add_zero, mul_assoc, hT.mul_eq_sum_support_product]
    · have : |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| < w := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hsize)
        calc ∑ p, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
            ≤ ∑ _p : μ × Fin d, (B : ℝ) *
                Real.exp (Y + (d + 1) * pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F) := by
              gcongr with p
              rw [abs_mul]
              exact mul_le_mul (by exact_mod_cast hl p) (co_mul_vec_eq_map_of_real_mul_vec j p) (abs_nonneg _) (by positivity)
          _ = _ := by simp [mul_assoc]
      exact_mod_cast this
  obtain ⟨hsum, eva_108⟩ := power_basis_coordinate_orthogonality hT y l h_mem_816
  by_contra hlo_200
  refine eva_108 hlo_200 (hrel _ (fun i => ?_) hsum)
  have h := height_sum_le_add_card Finset.univ (fun a : Fin d => l (i, a) • polynomial_order_transform f θ a)
    (B := Real.log B + ((d + 1) * pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F + d))
    (by linarith [Real.log_nonneg h_loc_22355, (d.cast_nonneg : (0 : ℝ) ≤ d)]) fun a _ => by
      linarith [modular_norm_add (l (i, a)) (polynomial_order_transform f θ a), order_transform_degree_bound hT a,
        integer_weight_le_log h_loc_22355 (by exact_mod_cast hl (i, a))]
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

theorem exists_of_independent_powers_and_det {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ)
    (wed_100 : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => etale_chart_of_vector θ (v (e k)) i).det ≠ 0 := by
  classical
  let φ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hφ : ∀ m i, φ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := fun m i => by simp [φ]
  have hinj : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot'.2 fun m hm => funext fun p => by
    have h := congrFun hm p.1
    rw [hφ, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.1 hind (fun a => m (p.1, a)) h p.2
  let r : μ × Fin d → (μ → F) := fun b => φ fun p => (v b p : ℚ)
  have hr : LinearIndependent ℚ r := by
    refine LinearIndependent.map' ?_ φ hinj
    have h : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.2 wed_100
    exact Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    simp [Module.finrank_pi_fintype, hd, Fintype.card_prod, mul_comm]
  have hlo_136 : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := fun z =>
    Submodule.span_le_restrictScalars ℚ F _
      (by rw [hr.span_eq_top_of_card_eq_finrank' hcard]; trivial)
  obtain ⟨s, hs, h_loc_12334, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) :=
    Basis.mk hli (by rw [Subtype.range_coe, h_loc_12334]; exact fun z _ => hlo_136 z)
  let e₀ : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  choose e he using fun k : μ => hs (e₀.symm k).2
  have dif_105 := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp _ e₀.symm.injective))
  refine ⟨e, fun h0 => dif_105.ne_zero ?_⟩
  have h_loc_21243 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => etale_chart_of_vector θ (v (e k)) i) =
      Matrix.of fun k => ((e₀.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp [etale_chart_eq_power_sum, r, hφ, Rat.smul_def, zsmul_eq_mul]
  have h1 := congrArg (algebraMap (𝓞 F) F) h0
  rw [RingHom.map_det, h_loc_21243, map_zero] at h1
  exact h1

theorem translated_norm_bound (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
      0 ≤ L → (∀ i, w_arith.translated_modular_norm.lie_hom_of_commutator (y i) ≤ Y) → L + Y + C * w_arith.translated_modular_norm.number_field_log_bound F ≤ Real.log w →
      (∀ c : μ → 𝓞 F, (∀ i, w_arith.translated_modular_norm.lie_hom_of_commutator (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
          w_arith.translated_modular_norm.lie_hom_of_commutator (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * w_arith.translated_modular_norm.number_field_log_bound F ∧
          w_arith.translated_modular_norm.lie_hom_of_commutator (t b) ≤ 2 * Real.log w ∧ w_arith.translated_modular_norm.lie_hom_of_commutator (v b i) ≤ 2 * Real.log w := by
  classical
  obtain ⟨ValuationPullbackBounds, h_loc_1261⟩ := exists_small_congruent_integer d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (pairing_degree_bound d : ℝ)
  set C₁ : ℝ := (d + 1) * K + 2 * d + M + 2 with hC₁
  set C₂ : ℝ := max ValuationPullbackBounds 0
  refine ⟨C₁ + d * K + 3 * M + 2 * d + C₂ + 3, fun F _ _ hd y w L Y hL hY hw hrel => ?_⟩
  set C : ℝ := C₁ + d * K + 3 * M + 2 * d + C₂ + 3 with hC
  set D : ℝ := w_arith.translated_modular_norm.number_field_log_bound F
  have hD1 : 1 ≤ D := one_le_number_field_log_bound_1
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have first_period_eq : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCD : C * D = C₁ * D + d * K * D + 3 * M * D + 2 * d * D + C₂ * D + 3 * D := by
    rw [hC]; ring
  have h_le_660 : (d + 1) * K * D + (2 * d + M + 2) ≤ C₁ * D := by
    rw [hC₁]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d + M + 2) (sub_nonneg.2 hD1)]
  have h_le_4327 : 0 ≤ C₁ * D := le_trans (by positivity) h_le_660
  have h_loc_17268 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right first_period_eq hD1
  have h_loc_20489 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right has_matrix_derivative_at_ratio hD1
  have h_le_1012 : 0 ≤ d * K * D := by positivity
  have h_le_4054 : ValuationPullbackBounds * D ≤ C₂ * D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h_le_1395 : 0 ≤ C₂ * D := mul_nonneg (le_max_right _ _) (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, by simp, isEmptyElim⟩
  have h_mem_1528 : 0 ≤ Y := (integer_invariant_nonneg (y i₀)).trans (hY i₀)
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hw; linarith
  have h_loc_11357 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have exh_100 : 0 ≤ Real.log w := Real.log_nonneg h_loc_11357
  set B : ℕ := ⌊Real.exp (L - C₁ * D)⌋₊
  obtain hB0 | hB1 := Nat.eq_zero_or_pos B
  ·
    have h_loc_6968 : L < C₁ * D := by
      have := Nat.floor_eq_zero.1 hB0
      rw [← Real.exp_zero, Real.exp_lt_exp] at this
      linarith
    have h_loc_20566 : w_arith.translated_modular_norm.lie_hom_of_commutator (w : 𝓞 F) = Real.log w := by
      have := log_height_int_cast (F := F) w
      rwa [Int.cast_natCast, log_int_cast_nat hw1] at this
    refine ⟨0, fun b i => (1 : Matrix μ μ (𝓞 F)) b i, ?_, fun b i => ?_⟩
    · have : (Matrix.of fun b i => (0 : μ → 𝓞 F) b * y i + w * (1 : Matrix μ μ (𝓞 F)) b i) =
          (w : 𝓞 F) • (1 : Matrix μ μ (𝓞 F)) := by
        ext b i
        simp
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by exact_mod_cast (by omega : w ≠ 0))
    · obtain rfl | h := eq_or_ne b i
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_eq, mul_one, h_loc_20566, lie_hom_map_zero,
          translated_modular_norm_one]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_ne h, mul_zero, lie_hom_map_zero]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h_loc_22355 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have h_loc_22652 : (B : ℝ) ≤ Real.exp (L - C₁ * D) := Nat.floor_le (Real.exp_pos _).le
  have h_lt_159 : Real.exp (L - C₁ * D) < B + 1 := Nat.lt_floor_add_one _
  obtain ⟨θ, f, Δ, co, hT⟩ := exists_number_field_presentation_1 F d hd
  have hθ : w_arith.translated_modular_norm.lie_hom_of_commutator θ ≤ K * D := hT.log_height_le_of_place_bound
  have hsize : (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) < w := calc
    _ ≤ Real.exp M * Real.exp (L - C₁ * D) * Real.exp (Y + (d + 1) * K * D) := by
        gcongr
        linarith [Real.add_one_le_exp (M : ℝ)]
    _ = Real.exp (M + (L - C₁ * D) + (Y + (d + 1) * K * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (Real.log w) := Real.exp_lt_exp.2 (by linarith)
    _ = w := Real.exp_log (by linarith)
  have h_loc_18716 : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by
    linarith [(Real.log_le_iff_le_exp (by linarith)).2 h_loc_22652]
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (integral_vector_subgroup y w).comap (etale_chart_of_vector (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, mem_congruence_module_iff, map_zsmul]
    exact ⟨0, etale_chart_of_vector θ m, fun i => by simp⟩
  obtain ⟨v, h_mem_2482, dif_105, h_loc_3659⟩ := matrix_determinant_condition_2
    finite_symplectic_action_condition (μ × Fin d) _ w B (by omega) hB1 hU
    (integral_coordinate_estimate hT y w B hB1 hY hsize h_loc_18716 hrel)
  rw [← hM] at h_loc_3659
  obtain ⟨e, he⟩ := exists_of_independent_powers_and_det (NumberFieldNorm_2.linear_independent_powers d θ
      hT.linearIndependent) hd v dif_105
  choose P U hP using fun k => (mem_congruence_module_iff y w _).1 (AddSubgroup.mem_comap.1 (h_mem_2482 (e k)))
  choose T h_arg_4961 h_arg_11405 using fun k => h_loc_1261 F hd (P k) w (by exact_mod_cast (by omega : w ≠ 0))
  choose Q hQ using h_arg_4961
  have hentry : ∀ k i, T k * y i + w * (U k i + Q k * y i) = etale_chart_of_vector θ (v (e k)) i := by
    intro k i
    rw [← hP k i]
    linear_combination (-(y i)) * (by simpa using hQ k : P k - T k = w * Q k)
  have hsq : √((M : ℝ) / B) ≤ Real.exp (M + (C₁ * D - L) / 2) := by
    rw [show (M : ℝ) + (C₁ * D - L) / 2 = (2 * M + (C₁ * D - L)) / 2 by ring, Real.exp_half]
    gcongr
    rw [div_le_iff₀ (by linarith), Real.exp_add]
    have hu := Real.exp_pos (C₁ * D - L)
    have huv : Real.exp (C₁ * D - L) * Real.exp (L - C₁ * D) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 1 ≤ 2 * (Real.exp (C₁ * D - L) * B) := by
      linarith [mul_lt_mul_of_pos_left h_lt_159 hu, mul_le_mul_of_nonneg_left h_loc_22355 hu.le]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * (M : ℝ)))
      (by positivity : 0 ≤ Real.exp (C₁ * D - L) * B), mul_le_mul_of_nonneg_left h2 first_period_eq]
  have h_le_7022 : ∀ k i,
      w_arith.translated_modular_norm.lie_hom_of_commutator (etale_chart_of_vector θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have h_le_3177 : ∀ p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C₁ * D - L) / 2) := by
      intro p
      refine (h_loc_3659 (e k) p).trans ?_
      rw [show Real.log w + 2 * M + (C₁ * D - L) / 2 = Real.log w + M + (M + (C₁ * D - L) / 2)
        by ring, Real.exp_add, Real.exp_add, Real.exp_log (by linarith), mul_assoc]
      gcongr
      exact Real.add_one_le_exp _
    have := chart_height_le θ (v (e k)) i (by linarith) fun a => h_le_3177 (i, a)
    have := mul_le_mul_of_nonneg_left hθ has_matrix_derivative_at_ratio
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, by simpa only [hentry] using he, fun k i => ?_⟩
  have pol_110 : w_arith.translated_modular_norm.lie_hom_of_commutator (T k) ≤ Real.log w + ValuationPullbackBounds * D := by simpa only [log_int_cast_nat hw1] using h_arg_11405 k
  have h_loc_2078 : w_arith.translated_modular_norm.lie_hom_of_commutator (T k * y i) ≤ Real.log w + ValuationPullbackBounds * D + Y := by
    linarith [modular_size_mul_le (T k) (y i), hY i]
  refine ⟨by rw [hentry]; linarith [h_le_7022 k i], by linarith, ?_⟩
  have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = etale_chart_of_vector θ (v (e k)) i + -(T k * y i) := by
    rw [← hentry]; ring
  have h1 := height_le_mul_integral hw1 (U k i + Q k * y i)
  have h2 := modular_norm_bound (etale_chart_of_vector θ (v (e k)) i) (-(T k * y i))
  rw [norm_neg_2, ← hsub] at h2
  have h3 : max (w_arith.translated_modular_norm.lie_hom_of_commutator (etale_chart_of_vector θ (v (e k)) i)) (w_arith.translated_modular_norm.lie_hom_of_commutator (T k * y i)) ≤
      2 * Real.log w - 1 :=
    max_le (by linarith [h_le_7022 k i]) (by linarith)
  linarith

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
