module
public import P.WeightedNormMulLe_M29671
public import P.SeparatedScaleBounds_M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J h_loc_16945 h_loc_13620 lo U h_arg_14128 h_arg_7959 h_arg_12489 h_arg_1311 PrimitiveIdempotentData bounded_linear_family AnalyticMatrixFamilies h_arg_5878 h_loc_20139 h_arg_6206 h_arg_8231 h_arg_14116 h_arg_9892 h_arg_10162 h_arg_7696 h_arg_3802 h_arg_4338 h_arg_8589 : ℝ}

theorem le_foldl_local_sections (L : List ℕ) (e : ℕ → ℕ) (s : ℕ) : e s ≤ L.foldl compare_local_sections e s := by
  induction L generalizing e with
  | nil => exact le_rfl
  | cons S L ih =>
    refine le_trans ?_ (ih (compare_local_sections e S))
    simp only [compare_local_sections, Function.update_apply]
    split_ifs with hs
    · subst hs; omega
    · exact le_rfl

omit [DecidableEq Λ] in
theorem multiplicity_weight_nonneg (hη : 0 ≤ η) (s : ℕ) : 0 ≤ multiplicity_weight η m f s := by
  unfold multiplicity_weight RootEnumerationCertificate.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
  nlinarith

omit [DecidableEq Λ] in
theorem multiplicity_weight_mono (hη : 0 ≤ η) {s s' : ℕ} (hs : s ≤ s') : multiplicity_weight η m f s ≤ multiplicity_weight η m f s' := by
  unfold multiplicity_weight RootEnumerationCertificate.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))
  unfold RootEnumerationCertificate.exists_refined_invariant_approximation
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (by omega)).elim
  · simp
  · exact le_rfl

theorem residue_condition_transfer {e₀ e e' : ℕ → ℕ} {A₀ A A' : ℝ≥0} {D₀ R₀ h_loc_18639 ε₀ D R o ε D' R' o' ε' Uc U U' : ℝ}
    {g g' : ℝ → ℝ} (st : ultrascale_family w sc h η m f e₀ A₀ D₀ R₀ h_loc_18639 ε₀)
    (H : ∃ st' : ultrascale_family w sc h η m f e A D R o ε, ∀ δ : ℝ,
      prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 A₀ (indexed_root_certificate m f))) st.y lo Uc δ →
        prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 A (indexed_root_certificate m f))) st'.y lo U (g δ))
    (he : e = e') (hA : A = A') (hD : D ≤ D') (hR : R = R') (ho : o = o') (hε : ε = ε') (hU : U' ≤ U)
    (hg : ∀ δ, g δ = g' δ) :
    ∃ st' : ultrascale_family w sc h η m f e' A' D' R' o' ε', ∀ δ : ℝ,
      prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 A₀ (indexed_root_certificate m f))) st.y lo Uc δ →
        prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 A' (indexed_root_certificate m f))) st'.y lo U' (g' δ) := by
  subst he hA hR ho hε
  obtain ⟨st', hst'⟩ := H
  refine ⟨{ st' with rat := cartier_image_condition_mono st'.rat le_rfl hD le_rfl }, fun δ hδ => ?_⟩
  rw [← hg δ]
  intro Q _ hQ exh_100 J
  exact hst' δ hδ Q hQ (fun α => ⟨(exh_100 α).1, (exh_100 α).2.trans hU⟩) J

theorem log_family_bound_of_comparison (h_mem_2460 : ultrascale_idempotent_data w sc h η m f θ Hn J h_loc_16945 h_loc_13620 lo U h_arg_14128 h_arg_7959 h_arg_12489 h_arg_1311 PrimitiveIdempotentData bounded_linear_family AnalyticMatrixFamilies h_arg_5878 h_loc_20139 h_arg_6206 h_arg_4338)
    (h_loc_1327 : ultrascale_matrix_condition w sc h η m f h_loc_16945 h_loc_13620 lo U h_arg_14128 h_arg_7959 h_arg_12489 h_arg_8231 h_arg_14116 h_arg_9892 h_arg_10162 h_arg_7696 h_arg_3802 h_arg_8589)
    (hh : 0 ≤ h) (hη : 0 < η) {G : ℕ} (hG : 2 * Hn * J ≤ (2 : ℝ) ^ G) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {L : List ℕ} (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m)
    (hV : list_gap_condition G e L)
    (h_loc_2028 : ∀ α ≤ m, h_loc_16945 + 1 ≤ e α ∧ ((L.foldl compare_local_sections e α : ℕ) : ℝ) + 2 ≤ h_loc_13620) {A : ℝ≥0}
    (hA : 1 / 2 + 2 * L.sum * (θ : ℝ) ≤ A) (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((L.foldl compare_local_sections e s : ℕ) - e s : ℝ) +
        multiplicity_weight η m f m) + L.sum * PrimitiveIdempotentData + L.length * h_arg_8231 ≤ h_arg_14128)
    (hR : R + L.sum * bounded_linear_family + L.length * h_arg_14116 ≤ h_arg_7959) (h_le_1001 : 0 ≤ o) (ho : o + L.sum * AnalyticMatrixFamilies + L.length * h_arg_9892 ≤ h_arg_12489)
    (hε0 : 0 ≤ ε) (hε : ε + L.sum * h_arg_5878 + L.length * h_arg_10162 ≤ h_arg_1311) (h_loc_6184 : 0 ≤ PrimitiveIdempotentData) (h_arg_4067 : 0 ≤ h_arg_8231)
    (h_le_1210 : 0 ≤ AnalyticMatrixFamilies) (h_arg_11910 : 0 ≤ h_arg_9892) (h_loc_19339 : 0 ≤ h_arg_5878) (h_arg_5522 : 0 ≤ h_arg_10162) (hKr : 0 ≤ bounded_linear_family) (h_arg_1918 : 0 ≤ h_arg_14116)
    (hUc : Uc ≤ U) (hU : h_loc_13620 * Real.log 2 + h_arg_4338 + h_arg_8589 + (L.sum * h_loc_20139 + L.length * h_arg_7696) ≤ Uc) (hKu : 0 ≤ h_loc_20139)
    (h_arg_6523 : 0 ≤ h_arg_7696) (h_arg_10076 : 0 ≤ h_arg_4338) (h_arg_2057 : 0 ≤ h_arg_8589) (st : ultrascale_family w sc h η m f e A D R o ε) :
    ∃ st' : ultrascale_family w sc h η m f (L.foldl compare_local_sections e) (A - 2 * L.sum * θ)
        (D + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((L.foldl compare_local_sections e s : ℕ) - e s : ℝ) +
          L.sum * PrimitiveIdempotentData + L.length * h_arg_8231)
        (R + L.sum * bounded_linear_family + L.length * h_arg_14116) (o + L.sum * AnalyticMatrixFamilies + L.length * h_arg_9892) (ε + L.sum * h_arg_5878 + L.length * h_arg_10162),
      ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 A (indexed_root_certificate m f))) st.y lo Uc δ →
        prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 (A - 2 * L.sum * θ) (indexed_root_certificate m f))) st'.y lo
          (Uc - (L.sum * h_loc_20139 + L.length * h_arg_7696)) (δ + L.sum * h_arg_6206 + L.length * h_arg_3802) := by
  have exh_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hW : ∀ s, 0 ≤ h * multiplicity_weight η m f s := fun s => mul_nonneg hh (multiplicity_weight_nonneg hη.le s)
  induction L generalizing e A D R o ε Uc with
  | nil =>
    refine residue_condition_transfer (g := fun δ => δ) st ⟨st, fun δ hδ => hδ⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro δ; simp
  | cons S L ih =>
    have hS := hL S List.mem_cons_self
    have h_le_7039 : ∀ S' ∈ L, 1 ≤ S' ∧ S' ≤ m := fun S' hS' => hL S' (List.mem_cons_of_mem S hS')
    obtain ⟨hg, hV'⟩ := hV
    have hsum : (((S :: L).sum : ℕ) : ℝ) = S + L.sum := by simp
    have hlen : (((S :: L).length : ℕ) : ℝ) = L.length + 1 := by simp
    have hc : ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((compare_local_sections e S s : ℕ) - e s : ℝ) = multiplicity_weight η m f S := by
      rw [Finset.sum_eq_single S]
      · simp [compare_local_sections]
      · intro b _ hb
        simp [compare_local_sections, Function.update_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_range.2 (by omega)) hmem
    have hsplit : ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * (((S :: L).foldl compare_local_sections e s : ℕ) - e s : ℝ) =
        multiplicity_weight η m f S + ∑ s ∈ Finset.range (m + 1),
          multiplicity_weight η m f s * ((L.foldl compare_local_sections (compare_local_sections e S) s : ℕ) - compare_local_sections e S s : ℝ) := by
      rw [List.foldl_cons, ← hc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hT : 0 ≤ ∑ s ∈ Finset.range (m + 1),
        multiplicity_weight η m f s * ((L.foldl compare_local_sections (compare_local_sections e S) s : ℕ) - compare_local_sections e S s : ℝ) := by
      refine Finset.sum_nonneg fun s _ => mul_nonneg (multiplicity_weight_nonneg hη.le s) (sub_nonneg.2 ?_)
      exact_mod_cast le_foldl_local_sections L (compare_local_sections e S) s
    have polynomial_relation_iff := mul_nonneg (mul_nonneg hh exh_100) hT
    have hmono : h * multiplicity_weight η m f S * Real.log 2 ≤ h * multiplicity_weight η m f m * Real.log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (multiplicity_weight_mono hη.le hS.2) hh) exh_100
    have h_loc_2794 := mul_nonneg (mul_nonneg hh exh_100) (add_nonneg hT (multiplicity_weight_nonneg (m := m) (f := f) hη.le m))
    rw [hsplit] at hD
    rw [hsum, hlen] at hD hR ho hε hU
    rw [hsum] at hA
    have h_le_610 : (0 : ℝ) ≤ L.sum := by positivity
    have h_le_352 : (0 : ℝ) ≤ L.length := by positivity
    have hS0 : (0 : ℝ) ≤ S := by positivity
    have hθ : (0 : ℝ) ≤ θ := θ.2
    have h1 := mul_nonneg h_le_610 h_loc_6184
    have h2 := mul_nonneg h_le_352 h_arg_4067
    have h3 := mul_nonneg h_le_610 hKr
    have h4 := mul_nonneg h_le_352 h_arg_1918
    have h5 := mul_nonneg h_le_610 h_le_1210
    have abv_100 := mul_nonneg h_le_352 h_arg_11910
    have h7 := mul_nonneg h_le_610 h_loc_19339
    have h_loc_9582 := mul_nonneg h_le_352 h_arg_5522
    have h_loc_102 := mul_nonneg hS0 h_loc_6184
    have hlo_156 := mul_nonneg hS0 h_le_1210
    have h_loc_7572 := mul_nonneg h_le_610 hKu
    have h_le_5742 := mul_nonneg h_le_352 h_arg_6523
    have h13 := mul_nonneg (mul_nonneg h_le_610 hθ) zero_le_two
    have h_le_3817 := mul_nonneg hS0 hKr
    have h_lt_190 := mul_nonneg hS0 h_loc_19339
    have h_lt_382 := mul_nonneg hS0 hKu
    have h_loc_8291 := hW S
    have h_loc_8106 := mul_nonneg h_loc_8291 exh_100
    have h_le_13 := mul_nonneg (mul_nonneg A.coe_nonneg h_loc_8291) exh_100
    have h_loc_241 : (A : ℝ) * (h * multiplicity_weight η m f S * Real.log 2) ≤ 1 * (h * multiplicity_weight η m f S * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA1) h_loc_8106
    have weight_difference_bound : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1) := by
      intro s hs
      calc Hn * J * (2 : ℝ) ^ (e s + 1) = 2 * Hn * J * 2 ^ e s := by rw [pow_succ]; ring
        _ ≤ 2 ^ G * 2 ^ e s := mul_le_mul_of_nonneg_right hG (by positivity)
        _ = 2 ^ (G + e s) := by rw [pow_add]
        _ ≤ 2 ^ e (s + 1) := pow_le_pow_right₀ (by norm_num) (by have := hg s hs; omega)
    have h_le_6511 : ∀ α ≤ m, h_loc_16945 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_loc_13620 := by
      intro α hα
      refine ⟨(h_loc_2028 α hα).1, le_trans ?_ (h_loc_2028 α hα).2⟩
      have : e α ≤ (S :: L).foldl compare_local_sections e α := le_foldl_local_sections _ e α
      have : (e α : ℝ) ≤ ((S :: L).foldl compare_local_sections e α : ℕ) := by exact_mod_cast this
      linarith
    have hAC : 1 / 2 + 2 * S * (θ : ℝ) ≤ A := by linarith
    obtain ⟨scalar_tower_submodule_bound, h_loc_12910⟩ := log_profile_implication h_mem_2460 h_loc_1327 hh hη.le he0 hS.1 hS.2 weight_difference_bound h_le_6511 hAC hA1 hD0 (by linarith)
      (by linarith) h_le_1001 (by linarith) hε0 (by linarith) h_le_1210 h_loc_19339 h_loc_6184 h_arg_4067 hKr h_arg_1918 h_arg_11910 hUc (by linarith) hKu h_arg_6523 h_arg_10076 h_arg_2057 st
    have hle : (2 * S * θ : ℝ≥0) ≤ A := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have h_loc_22436 : (((A - 2 * S * θ : ℝ≥0)) : ℝ) = A - 2 * S * θ := by
      rw [NNReal.coe_sub hle]; push_cast; ring
    obtain ⟨differential_mem_sup, h_loc_5527⟩ := ih (e := compare_local_sections e S) (A := A - 2 * S * θ) (Uc := Uc - S * h_loc_20139 - h_arg_7696) (he0 := le_trans he0 (by exact_mod_cast le_foldl_local_sections [S] e 0)) (hL := h_le_7039) (hV := hV')
      (h_loc_2028 := fun α hα => ⟨le_trans (h_le_6511 α hα).1 (by exact_mod_cast le_foldl_local_sections [S] e α),
        (h_loc_2028 α hα).2⟩)
      (hA := by rw [h_loc_22436]; linarith) (hA1 := tsub_le_self.trans hA1) (hD0 := by linarith)
      (hD := by linarith) (hR := by linarith) (h_le_1001 := by linarith) (ho := by linarith)
      (hε0 := by linarith) (hε := by linarith) (hUc := by linarith) (hU := by linarith) (st := scalar_tower_submodule_bound)
    refine residue_condition_transfer (g := fun δ => δ + S * h_arg_6206 + h_arg_3802 + L.sum * h_arg_6206 + L.length * h_arg_3802) st
      ⟨differential_mem_sup, fun δ hδ => h_loc_5527 (δ + S * h_arg_6206 + h_arg_3802) (h_loc_12910 δ hδ)⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [tsub_tsub]
      congr 1
      push_cast [List.sum_cons]
      ring
    · rw [hsplit, hsum, hlen]; linarith
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; linarith
    · intro δ; rw [hsum, hlen]; ring



end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
