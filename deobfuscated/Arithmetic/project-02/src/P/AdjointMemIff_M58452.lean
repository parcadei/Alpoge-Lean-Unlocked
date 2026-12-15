import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace exists_frame_translation

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem involution_eq_self_of_not_mem {S : FiniteFieldFamily L} {β : S.monodromy_comparison_condition} (h : β ∉ S.filtration_data_of_injective_cast) : S.adj_100 β = β := by
  by_contra h'
  exact h (by simpa [FiniteFieldFamily.filtration_data_of_injective_cast] using h')

theorem adjoint_mem_iff {S : FiniteFieldFamily L} {β : S.monodromy_comparison_condition} (h : β ∈ S.filtration_data_of_injective_cast) : S.adj_100 β ∈ S.filtration_data_of_injective_cast := by
  simp only [FiniteFieldFamily.filtration_data_of_injective_cast, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.pointwise_refl_eq_1]
  exact Ne.symm h

theorem gen_involution_eq_neg {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : IntegralProjectiveFamily X b M)
    {β : S.monodromy_comparison_condition} (h : β ∈ S.filtration_data_of_injective_cast) : M.gen X (S.adj_100 β) = -M.gen X β := by
  obtain ⟨c, hc, -, hpq⟩ := (hM.par β).2.2 h
  have hp : M.par β ≠ 0 := fun hp => hc (by simpa [hp] using hpq.symm)
  have hq : M.par (S.adj_100 β) ≠ 0 := fun hq => hc (by simpa [hq] using hpq.symm)
  have hD : M.par β * X.D (M.par (S.adj_100 β)) + M.par (S.adj_100 β) * X.D (M.par β) = 0 := by
    have e := X.D.leibniz (M.par β) (M.par (S.adj_100 β))
    rw [hpq, X.D.map_algebraMap, smul_eq_mul, smul_eq_mul] at e
    exact e.symm
  simp only [AnalyticLocalSection.gen, h, adjoint_mem_iff h, ↓reduceIte]
  by_cases hd : X.D (M.par β) = 0
  · have hd' : X.D (M.par (S.adj_100 β)) = 0 := by
      rw [hd, mul_zero, add_zero] at hD
      exact (mul_eq_zero.1 hD).resolve_left hp
    simp [hd, hd']
  · have hd' : X.D (M.par (S.adj_100 β)) ≠ 0 := fun hd' => by
      rw [hd', mul_zero, zero_add] at hD
      exact (mul_eq_zero.1 hD).elim hq hd
    rw [eq_neg_iff_add_eq_zero, div_add_div _ _ hd' hd, div_eq_zero_iff]
    left
    linear_combination hD

theorem valuation_div_gen_invariant {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : IntegralProjectiveFamily X b M)
    (β : S.monodromy_comparison_condition) (x : F) : M.v (S.adj_100 β).1 (x / M.gen X (S.adj_100 β)) = M.v (S.adj_100 β).1 (x / M.gen X β) := by
  by_cases h : β ∈ S.filtration_data_of_injective_cast
  · rw [gen_involution_eq_neg hM h, div_neg, Valuation.map_neg]
  · rw [involution_eq_self_of_not_mem h]

theorem valuation_le_of_norm_le {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : IntegralProjectiveFamily X b M)
    (i : S.ι) (c : Ω) (x : F) : M.v i (algebraMap Ω F c * x) = b c * M.v i x := by
  rw [map_mul, hM.ext]

theorem lt_one_of_level_neg_1 {x : ℝ≥0} (h : 0 < eta_100 x) : x < 1 := by
  have hx : x ≠ 0 := by rintro rfl; simp [eta_100] at h
  have hl : Real.log x < 0 := by simp only [eta_100] at h; linarith
  exact_mod_cast (Real.log_neg_iff (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx))).1 hl

theorem one_lt_of_negative_weight {x : ℝ≥0} (h : eta_100 x < 0) : 1 < x := by
  have hx : x ≠ 0 := by rintro rfl; simp [eta_100] at h
  have hl : 0 < Real.log x := by simp only [eta_100] at h; linarith
  by_contra hle
  push Not at hle
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast hle)
  linarith

theorem exists_nonnegative_prime_weights (k : NormalLevelSubgroup) {t : Ω} (hB : TrivialPolynomialReduction L t) (b : AbsoluteValueExtensionPoint L t) (d : Derivation ℤ Ω Ω) (hd : d t = 1)
    (hL : ∀ c, d (algebraMap L Ω c) = 0) :
    ∃ c : L, ∀ x, b.1 (((t - algebraMap L Ω c) • d) x) ≤ b.1 x := by
  have key : ∀ (c : L) (u : Ω), u ≠ 0 → b.1 u < 1 → b.1 (((t - algebraMap L Ω c) • d) u) ≤ b.1 u →
      ∃ c : L, ∀ x, b.1 (((t - algebraMap L Ω c) • d) x) ≤ b.1 x := fun c u hu hu1 hdu =>
    ⟨c, (k.comap_height_estimate L Ω t hB b _ u (fun c' => ⟨0, by simp [Derivation.smul_apply, hL]⟩) hu hu1 hdu).1⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · have ht : 1 < b.1 t := one_lt_of_negative_weight (by rw [h]; norm_num)
    have exc_101 : t ≠ 0 := by rintro rfl; simp at ht
    refine key 0 t⁻¹ (inv_ne_zero exc_101) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ht) (le_of_eq ?_)
    rw [Derivation.smul_apply, Derivation.leibniz_inv, hd, map_zero, sub_zero, smul_eq_mul, smul_eq_mul, mul_one,
      pow_two, mul_neg, ← mul_assoc, mul_inv_cancel₀ exc_101, one_mul, Valuation.map_neg]
  · have hu1 : b.1 (t - algebraMap L Ω c) < 1 := lt_one_of_level_neg_1 (by rw [h]; norm_num)
    have hu0 : t - algebraMap L Ω c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      simp [eta_100] at h
    refine key c _ hu0 hu1 (le_of_eq ?_)
    rw [Derivation.smul_apply, map_sub, hd, hL, sub_zero, smul_eq_mul, mul_one]

theorem div_mem_of_order_bound [IsCurveFunctionField Ω F] (hC : Bou_101) (y : Place_1 Ω F) {a g : F} (h : y.finrank_le_sum_local_contributions (y.valuation_pow_degree_le_of_total_degree_le g) a) :
    a / g ∈ y.R := by
  by_cases hg : g = 0
  · simp [hg]
  · exact (valuation_aeval_le_pow y.R hg).1 ((valuation_le_iff_order_bound hC y hg).2 h)

theorem weighted_sum_div_sub_identity {ρ : ℕ} (T φ ana_103 ad f₀ gen : F) (κ hh lam f : Fin ρ → F) :
    ((f₀ - φ + ∑ j, T * κ j * (lam j - f j)) - (f₀ - ∑ j, T * κ j * f j)) / gen =
      (T * ana_103 / ad - φ) / gen - T * ((ana_103 / ad - ∑ j, κ j * hh j) / gen) -
        ∑ j, T * κ j * ((hh j - lam j) / gen) := by
  have h1 : ∑ j, T * κ j * (lam j - f j) = ∑ j, T * κ j * lam j - ∑ j, T * κ j * f j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, T * κ j * ((hh j - lam j) / gen) = (∑ j, T * κ j * hh j - ∑ j, T * κ j * lam j) / gen := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : T * ((ana_103 / ad - ∑ j, κ j * hh j) / gen) = (T * ana_103 / ad - ∑ j, T * κ j * hh j) / gen := by
    rw [show ∑ j, T * κ j * hh j = T * ∑ j, κ j * hh j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  rw [h1, h2, h3]
  ring

theorem weighted_sum_div_cancel {ρ : ℕ} (T ana_103 ad f₀ gen : F) (κ lam f : Fin ρ → F) :
    T * (∑ j, κ j * lam j - ana_103 / ad) / gen =
      ((f₀ - T * ana_103 / ad + ∑ j, T * κ j * (lam j - f j)) - (f₀ - ∑ j, T * κ j * f j)) / gen := by
  have h1 : ∑ j, T * κ j * (lam j - f j) = ∑ j, T * κ j * lam j - ∑ j, T * κ j * f j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : T * ∑ j, κ j * lam j = ∑ j, T * κ j * lam j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, mul_sub, h4]
  ring

theorem sub_add_sum_div {ρ : ℕ} (x y z : F) (c l : Fin ρ → F) :
    (x - y + ∑ j, c j * l j) / z = -((y - x) / z) + ∑ j, c j * (l j / z) := by
  rw [add_div, Finset.sum_div]
  simp only [mul_div_assoc]
  ring

end exists_frame_translation

open exists_frame_translation in
theorem intermediate_place_criterion : intermediate_valuation_locality := by
  intro k transcendence_basis_specialization_step hR hK L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF
  have hM := hP.model
  obtain ⟨d0, h_arg_13755, h_arg_9148, h_arg_1508⟩ := hE.lift
  obtain ⟨c, hc⟩ := exists_nonnegative_prime_weights k hB b d0 h_arg_13755 h_arg_9148
  refine ⟨c, ?_⟩
  set τ := t - algebraMap L Ω c
  have hlift : CompatibleReductionLift (τ • d0) (τ • E.a) := fun x => by
    rw [Derivation.smul_apply, Derivation.smul_apply, h_arg_1508 x, Algebra.smul_def, smul_eq_mul, map_mul]
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F E.X
  have hmem : ∀ j, η j ∈ E.X.R 2 0 := fun j => by
    rw [← hE.span]
    exact Submodule.subset_span ⟨j, rfl⟩
  have galois_compatibility_of_surjective_hom : ∀ j, translated_coordinate_estimate E.X (τ • E.a) (η j) = τ * E.κ j := fun j => by
    rw [show translated_coordinate_estimate E.X (τ • E.a) (η j) = θ (τ • d0) ⟨η j, hmem j⟩ from hθ _ _ hlift ⟨η j, hmem j⟩,
      hE.pair j, show translated_coordinate_estimate E.X E.a (η j) = θ d0 ⟨η j, hmem j⟩ from hθ _ _ h_arg_1508 ⟨η j, hmem j⟩,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨C, hC⟩ := k.family L Ω F t hB E.X
  have h_loc_23654 : ∀ j, b.1 (τ * E.κ j) ≤ frame_valuation E.X 2 b.1 (η j) := fun j => by
    have h := k.comap_height_valuation_bound L Ω F t hB hg C b (τ • d0) (τ • E.a) hlift (.inl hc) (η j) (by rw [hC]; exact hmem j)
    rw [← galois_compatibility_of_surjective_hom j]
    simpa only [witt_homogeneous_certificate.ν, hC] using h
  have hwb : ∀ j, w j ≠ 0 ∧ b.1 (w j) ≤ 1 := fun j => by
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := h
      obtain ⟨c', hc', hb', hpq⟩ := (hM.par β).2.2 (hP.sub hβ)
      have e := (algebraMap Ω F).injective ((hA.width β hβ).symm.trans hpq)
      rw [e]
      exact ⟨hc', hb'.le⟩
    · push Not at h
      rw [hA.one j h]
      simp
  have uniform_point_valuation_bound : ∀ j, frame_valuation E.X 2 b.1 (η j) = b.1 (w j) := fun j => by
    have h := hA.on (Pi.single j (w j) : Fin ρ → Ω)
    have hs : ∑ i, (Pi.single j (w j) : Fin ρ → Ω) i • (w i)⁻¹ • η i = η j := by
      rw [Fintype.sum_eq_single j (fun i hi => by simp [hi]), Pi.single_eq_same, smul_smul,
        mul_inv_cancel₀ (hwb j).1, one_smul]
    have hsup : (Finset.univ.sup fun i => b.1 ((Pi.single j (w j) : Fin ρ → Ω) i)) = b.1 (w j) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · by_cases hi : i = j
        · subst hi
          simp
        · simp [hi]
      · simpa using Finset.le_sup (f := fun i => b.1 ((Pi.single j (w j) : Fin ρ → Ω) i)) (Finset.mem_univ j)
    rw [← hs, ← hsup]
    exact h
  have hbase : ∀ j, b.1 (τ * E.κ j) ≤ b.1 (w j) := fun j => (h_loc_23654 j).trans_eq (uniform_point_valuation_bound j)
  have hcj : ∀ j, b.1 (τ * E.κ j) ≤ 1 := fun j => (hbase j).trans (hwb j).2
  obtain ⟨⟨f₀, hf₀⟩, hloc⟩ := hK L Ω F t hB E.X b S M hM.pre (τ • d0) (τ • E.a) hlift hc
  have h_loc_11950 : ∀ β y, M.Over y β → y.valuation_pow_degree_le_of_total_degree_le (M.gen E.X β) = E.X.K y :=
    (k.form.filtered_piece_le_homogeneous_image L Ω F t hB hg E.X b S M hM).2.1
  obtain ⟨g, h_arg_11927⟩ : ∃ g : F, g = f₀ - ∑ j, algebraMap Ω F τ * algebraMap Ω F (E.κ j) * f j := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : S.monodromy_comparison_condition → F, ∀ β, g' β = f₀ - (τ • E.a) (M.par β) / E.X.D (M.par β) +
      ∑ j, algebraMap Ω F τ * algebraMap Ω F (E.κ j) * (lam β j - f j) := ⟨_, fun _ => rfl⟩
  have hy : ∀ β y, M.Over y β → (g' β - g) / M.gen E.X β ∈ y.R := by
    intro β y hyo
    have hK1 := (k.has_100.field_algebra_condition_4 Ω F y _).2 ((hloc β).1 y hyo)
    rw [show (τ • E.a) y.exists_bounded_homogeneous_reduction = algebraMap Ω F τ * E.a y.exists_bounded_homogeneous_reduction by
      rw [Derivation.smul_apply, Algebra.smul_def]] at hK1
    have hR1 : (E.a y.exists_bounded_homogeneous_reduction / E.X.D y.exists_bounded_homogeneous_reduction - ∑ j, algebraMap Ω F (E.κ j) * E.transfer_derivation_bounds y.R j) / M.gen E.X β ∈ y.R := by
      apply div_mem_of_order_bound k.has_100 y
      rw [h_loc_11950 β y hyo]
      simpa only [Algebra.smul_def] using hE.reg y
    have dimension_eq : ∀ j, (E.transfer_derivation_bounds y.R j - lam β j) / M.gen E.X β ∈ y.R := fun j =>
      (k.has_100.field_algebra_condition_4 Ω F y _).2 (hF.reg β y hyo j)
    rw [hg' β, h_arg_11927, weighted_sum_div_sub_identity (algebraMap Ω F τ) _ (E.a y.exists_bounded_homogeneous_reduction) (E.X.D y.exists_bounded_homogeneous_reduction) f₀ (M.gen E.X β)
      (fun j => algebraMap Ω F (E.κ j)) (E.transfer_derivation_bounds y.R) (lam β) f]
    exact sub_mem (sub_mem hK1 (mul_mem (y.coefficient_map_eq τ) hR1))
      (sum_mem fun j _ => mul_mem (mul_mem (y.coefficient_map_eq τ) (y.coefficient_map_eq _)) (dimension_eq j))
  have h_loc_5629 : ∀ i j (x : F), M.v i x ≤ 1 →
      M.v i (algebraMap Ω F τ * algebraMap Ω F (E.κ j) * x) ≤ 1 := fun i j x hx => by
    rw [← map_mul, valuation_le_of_norm_le hM]
    exact mul_le_one' (hcj j) hx
  have hv1 : ∀ β, M.v β.1 (g' β / M.gen E.X β) ≤ 1 := fun β => by
    rw [hg' β, sub_add_sum_div]
    refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact (hf₀ β).1) ?_
    exact Valuation.map_sum_le _ fun j _ => h_loc_5629 _ j _ (hF.mab_100 β j)
  have hgg : ∀ i (x : F), M.v i (x / x) ≤ 1 := fun i x => by
    by_cases hx : x = 0 <;> simp [hx]
  have polynomial_span_condition_holds : ∀ β, M.v (S.adj_100 β).1 (g' β / M.gen E.X β) ≤ 1 := fun β => by
    rw [hg' β, sub_add_sum_div]
    refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact (hf₀ β).2) ?_
    refine Valuation.map_sum_le _ fun j _ => ?_
    have e : lam β j - f j = (lam (S.adj_100 β) j - f j) - (if (β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β then
        M.gen E.X β / (M.par β * M.par (S.adj_100 β)) else 0) := by
      rw [hF.jump_1 β j]
      ring
    rw [e, sub_div, mul_sub]
    refine Valuation.map_sub_le _ (h_loc_5629 _ j _ (by rw [← valuation_div_gen_invariant hM]; exact hF.mab_100 (S.adj_100 β) j)) ?_
    split_ifs with h_exists_120
    · have hpp : M.par β * M.par (S.adj_100 β) = algebraMap Ω F (w j) := by
        obtain ⟨h_lt_9 | h_lt_9, rfl⟩ := h_exists_120
        · exact hA.width β h_lt_9
        · have e' := hA.width (S.adj_100 β) h_lt_9
          rw [S.pointwise_refl_eq_1, hA.adj_100, mul_comm] at e'
          exact e'
      rw [hpp, show algebraMap Ω F τ * algebraMap Ω F (E.κ j) * (M.gen E.X β / algebraMap Ω F (w j) / M.gen E.X β) =
          algebraMap Ω F (τ * E.κ j * (w j)⁻¹) * (M.gen E.X β / M.gen E.X β) by
        simp only [map_mul, map_inv₀]
        ring, valuation_le_of_norm_le hM]
      have hw : b.1 (τ * E.κ j * (w j)⁻¹) ≤ 1 :=
        calc b.1 (τ * E.κ j * (w j)⁻¹) = b.1 (τ * E.κ j) * b.1 (w j)⁻¹ := map_mul _ _ _
          _ ≤ b.1 (w j) * b.1 (w j)⁻¹ := mul_le_mul_of_nonneg_right (hbase j) (by positivity)
          _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (hwb j).1, map_one]
      exact mul_le_one' hw (hgg _ _)
    · simp
  have h_loc_7943 : ∀ β, M.v β.1 (g / M.gen E.X β) ≤ 1 :=
    hR L Ω F t hB hg E.X b S M hM P hP g fun β => ⟨g' β, hv1 β, polynomial_span_condition_holds β, fun y hyo => by
      rw [← neg_sub, neg_div]
      exact (k.has_100.field_algebra_condition_4 Ω F y _).1 (neg_mem (hy β y hyo))⟩
  refine ⟨fun j => hcj j, fun β => ?_, fun β o ho => ?_⟩
  · have hX : τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β =
        (g' β - g) / M.gen E.X β := by
      rw [hg' β, h_arg_11927]
      simp only [Derivation.smul_apply, Algebra.smul_def]
      exact weighted_sum_div_cancel _ _ _ _ _ _ _ _
    rw [hX]
    simp only [AnalyticLocalSection.Pol_101, Set.mem_ofPred_eq]
    refine ⟨fun y hyo => (k.has_100.field_algebra_condition_4 Ω F y _).1 (hy β y hyo), ?_, ?_⟩ <;> rw [sub_div]
    · exact Valuation.map_sub_le _ (hv1 β) (h_loc_7943 β)
    · exact Valuation.map_sub_le _ (polynomial_span_condition_holds β) (by rw [← valuation_div_gen_invariant hM]; exact h_loc_7943 (S.adj_100 β))
  · have h := ((hloc β).2 o ho).1
    convert h using 1
    simp only [Derivation.smul_apply, Algebra.smul_def]
    ring

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
