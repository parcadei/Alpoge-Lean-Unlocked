import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

namespace Bounded_1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

theorem exists_nonzero_scale_valuation_le_one (b : Valuation Ω ℝ≥0) (T : Finset Ω) : ∃ l : Ω, l ≠ 0 ∧ ∀ a ∈ T, b (l * a) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a T _ ih =>
    obtain ⟨l, hl, h⟩ := ih
    by_cases ha : b (l * a) ≤ 1
    · refine ⟨l, hl, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ha
      · exact h x hx
    · have eva_108 : l * a ≠ 0 := fun e => ha (by simp [e])
      have hgt : 1 < b (l * a) := lt_of_not_ge ha
      refine ⟨l * (l * a)⁻¹, mul_ne_zero hl (inv_ne_zero eva_108), fun x hx => ?_⟩
      rw [show l * (l * a)⁻¹ * x = (l * x) / (l * a) by ring, map_div₀, div_le_one₀ (zero_lt_one.trans hgt)]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact (h x hx).trans hgt.le

theorem sum_smul_mem_integer_span (b : Valuation Ω ℝ≥0) {ι W : Type} [AddCommGroup W] [Module Ω W] (s : Finset ι)
    (S : Set W) (f : ι → Ω) (v : ι → W) (hf : ∀ e ∈ s, b (f e) ≤ 1) (hs : ∀ e ∈ s, v e ∈ S) :
    ∑ e ∈ s, f e • v e ∈ Submodule.span b.integer S :=
  Submodule.sum_mem _ fun e he =>
    Submodule.smul_mem _ (⟨f e, (Valuation.mem_integer_iff _ _).2 (hf e he)⟩ : b.integer)
      (Submodule.subset_span (hs e he))

theorem eq_of_cube_eq (V : ValuationSubring F) {x y : V.ValueGroup} (h : x ^ 3 = y ^ 3) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (pow_lt_pow_left₀ hxy zero_le (by norm_num)).ne
  · exact hxy
  · exact absurd h (pow_lt_pow_left₀ hxy zero_le (by norm_num)).ne'

theorem exists_scaled_basis_vector_mem_chart {E : Ext Ω F ρ r} {n : ℕ} (b : Valuation Ω ℝ≥0) {d : Finset (ValuedLinearData Ω F ρ)}
    (hd : SmallRangeSequence E n d) (j : Fin ρ) : ∃ l : Ω, l ≠ 0 ∧ l • (Pi.single j 1 : Fin ρ → Ω) ∈ exists_ball_differentiable_scaled_chart b d := by
  have hmem : (Pi.single j 1 : Fin ρ → Ω) ∈ Submodule.span Ω (eval_sum_smul_basis d : Set (Fin ρ → Ω)) := by
    rw [hd.base.2]; exact Submodule.mem_top
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hmem
  obtain ⟨l, hl, hT⟩ := exists_nonzero_scale_valuation_le_one b (d.biUnion fun i => (eval_sum_smul_basis d).image fun e => i.c * f e)
  refine ⟨l, hl, fun i hi => ?_⟩
  have : i.c • l • (Pi.single j 1 : Fin ρ → Ω) = ∑ e ∈ eval_sum_smul_basis d, (l * (i.c * f e)) • e := by
    rw [← hf, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_smul, smul_smul]; ring_nf
  rw [this]
  exact sum_smul_mem_integer_span b _ _ _ (fun e => e) (fun e he => hT _ (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image_of_mem _ he⟩))
    fun e he => he

theorem valued_linear_data_comparison {E : Ext Ω F ρ r} {n : ℕ} {b₀ : Valuation Ω ℝ≥0} {d d' : Finset (ValuedLinearData Ω F ρ)}
    (hd : CommonFormallyEtaleHypersurfaceChart L t E n b₀ d) (hd' : SmallRangeSequence E n d') {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V)
    {i : ValuedLinearData Ω F ρ} (hi : i ∈ d') : i.g ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := by
  have hs := hd.adm.sec V hV
  have hs' := hd'.sec V hV
  have finite_family_of_valuation_bound : exists_injective_matrix_extension d' V = exists_injective_matrix_extension d V := eq_of_cube_eq V (hs'.1.trans hs.1.symm)
  have hsg : exists_combined_theta_data d' V = exists_combined_theta_data d V := eq_of_cube_eq V (hs'.2.1.trans hs.2.1.symm)
  obtain ⟨u, x, σ, hu, -, -, hvu, -, ⟨p, -, -, w, hlo_136⟩, -⟩ := hd.exists_integral_tuple_of_valuation_bound V fun a _ => hV a
  have hbasis : ∀ j, ((Pi.single j u : Fin ρ → F), (0 : F)) ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := by
    intro j
    obtain ⟨l, hl, hball⟩ := exists_scaled_basis_vector_mem_chart b₀ hd.adm j
    have h1 : u • up F (l • (Pi.single j 1 : Fin ρ → Ω)) ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := by
      unfold exists_kernel_vector_or_bounded_multiplier
      rw [hlo_136]
      exact Submodule.subset_span (Set.mem_union_left _ ⟨_, hball, rfl⟩)
    have h2 := smul_mem_integral_differential_span (hV l⁻¹) h1
    convert h2 using 1
    ext k
    · simp only [up, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j
      · subst hk
        have hl' : algebraMap Ω F l ≠ 0 := (map_ne_zero _).2 hl
        simp only [Pi.single_eq_same, mul_one]
        rw [map_inv₀, mul_comm u, ← mul_assoc, inv_mul_cancel₀ hl', one_mul]
      · simp [hk]
    · simp [up]
  obtain ⟨i₁, hi₁, he₁⟩ := Finset.exists_mem_eq_sup d
    (let ⟨i', hi', _⟩ := hd.adm.base.1; ⟨i', hi'⟩) fun i => V.valuation i.g.2
  have hle : V.valuation i.g.2 ≤ V.valuation i₁.g.2 := by
    rw [← he₁]
    have h : V.valuation i.g.2 ≤ exists_combined_theta_data d' V := Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.g.2) hi
    exact h.trans_eq hsg
  set q := i.g.2 / i₁.g.2 with h_arg_8980
  have hq : q ∈ V := by
    by_cases h0 : i₁.g.2 = 0
    · simp [h_arg_8980, h0]
    · exact (valuation_aeval_le_pow V h0).1 hle
  have rat_norm_inv_two_le_one : q * i₁.g.2 = i.g.2 := by
    by_cases h0 : i₁.g.2 = 0
    · have : i.g.2 = 0 := by simpa [h0] using hle
      simp [h_arg_8980, h0, this]
    · exact div_mul_cancel₀ _ h0
  have hδ : ∀ k, (i.g.1 k - q * i₁.g.1 k) / u ∈ V := by
    intro k
    rw [← valuation_aeval_le_pow V hu, hvu]
    have e : i.g.1 k - q * i₁.g.1 k =
        (i.g.1 k - i.g.2 * E.transfer_derivation_bounds V k) - q * (i₁.g.1 k - i₁.g.2 * E.transfer_derivation_bounds V k) := by
      rw [← rat_norm_inv_two_le_one]; ring
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · exact finite_family_of_valuation_bound ▸ hs'.2.2 i hi k
    · rw [map_mul]
      exact mul_le_of_le_one_left' (V.valuation_le_one ⟨q, hq⟩) |>.trans (hs.2.2 i₁ hi₁ k)
  have heq : i.g = q • i₁.g + ∑ k, ((i.g.1 k - q * i₁.g.1 k) / u) • ((Pi.single k u : Fin ρ → F), (0 : F)) := by
    ext m
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [div_mul_cancel₀ _ hu]; ring
    · rw [Prod.snd_add, Prod.snd_sum]
      simp [rat_norm_inv_two_le_one]
  rw [heq]
  refine add_mem (smul_mem_integral_differential_span hq (Submodule.subset_span ?_)) (Submodule.sum_mem _ fun k _ => smul_mem_integral_differential_span (hδ k) (hbasis k))
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi₁)

theorem valuation_scale_le_image_bound {E : Ext Ω F ρ r} {n : ℕ} {d d' : Finset (ValuedLinearData Ω F ρ)} (hd : SmallRangeSequence E n d) (hd' : SmallRangeSequence E n d')
    {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {i : ValuedLinearData Ω F ρ} (hi : i ∈ d') :
    V.valuation i.s ≤ (d.image ValuedLinearData.s).sup V.valuation := by
  have finite_family_of_valuation_bound : exists_injective_matrix_extension d' V = exists_injective_matrix_extension d V := eq_of_cube_eq V ((hd'.sec V hV).1.trans (hd.sec V hV).1.symm)
  rw [Finset.sup_image]
  have h : V.valuation i.s ≤ exists_injective_matrix_extension d' V := Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.s) hi
  exact h.trans_eq finite_family_of_valuation_bound

theorem independent_image_criterion {d : Finset (ValuedLinearData Ω F ρ)} {V : ValuationSubring F} (c : Ω) {y : GermExpressionBound F ρ}
    (h : y ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V) : c • y ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c))) V := by
  unfold exists_kernel_vector_or_bounded_multiplier at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i.cont_diff_at_smul_fderiv_apply c, Finset.mem_image_of_mem _ hi, rfl⟩))
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : c • (a • x) = a • (c • x) := by
      change c • ((a : F) • x) = (a : F) • (c • x)
      rw [← algebraMap_smul F c, ← algebraMap_smul F c, smul_smul, smul_smul, mul_comm]
    rw [e]
    exact Submodule.smul_mem _ a hx

end Bounded_1

open Bounded_1 in
theorem ideal_height_condition_holds_1 : ideal_height_condition_10 := by
  intro _ transcendence_basis_specialization_step _ L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b₀ n d d' hd hd'
  have hG : ∀ i ∈ d', ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • i.g ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := fun i hi =>
    transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields Ω F (GermExpressionBound F ρ) (integral_and_residue_independent d) i.g fun V hV => valued_linear_data_comparison hd hd' hV hi
  have hS : ∀ i ∈ d', ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • i.s ∈ exists_kernel_vector_or_bounded_multiplier (d.image ValuedLinearData.s) V := fun i hi =>
    transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields Ω F F (d.image ValuedLinearData.s) i.s fun V hV => (mem_lattice_iff_valuation_le V _ _).2 (valuation_scale_le_image_bound hd.adm hd' hV hi)
  have hE : ∀ i ∈ d', ∃ f : (Fin ρ → Ω) → Ω, ∑ e ∈ eval_sum_smul_basis d, f e • e = i.e := fun i _ => by
    have hm : i.e ∈ Submodule.span Ω (eval_sum_smul_basis d : Set (Fin ρ → Ω)) := by
      rw [hd.adm.base.2]; exact Submodule.mem_top
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hm
    exact ⟨f, hf⟩
  choose! SiegelGeometry h_subset_71 using hG
  choose! holds_for_admissible_forms h_le_13 using hS
  choose! even_coordinate_form hfE using hE
  obtain ⟨i₀, hi₀, hc₀⟩ := hd.adm.base.1
  refine ⟨d'.biUnion fun i => SiegelGeometry i ∪ holds_for_admissible_forms i ∪ (eval_sum_smul_basis d).image (even_coordinate_form i) ∪ {i.c / i₀.c}, ?_⟩
  intro b c c' hc h_loc_15872 hA i hi
  have hA' : ∀ a, a ∈ SiegelGeometry i ∪ holds_for_admissible_forms i ∪ (eval_sum_smul_basis d).image (even_coordinate_form i) ∪ {i.c / i₀.c} → b.1 (c' * a) ≤ b.1 c :=
    fun a ha => hA a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)
  have hbc : 0 < b.1 c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h_loc_18716 : ∀ a, b.1 (c' * a) ≤ b.1 c → b.1 (c' / c * a) ≤ 1 := fun a h => by
    rw [show c' / c * a = c' * a / c by ring, map_div₀, div_le_one₀ hbc]; exact h
  have hb : b.1 (c' / c) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hbc]; exact h_loc_15872
  have hcc : c * (c' / c) = c' := by field_simp
  refine ⟨fun V hV => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hmul : ∀ a ∈ SiegelGeometry i, algebraMap Ω F (c' / c) * algebraMap Ω F a ∈ V := fun a ha => by
      rw [← map_mul]; exact hV _ (h_loc_18716 a (hA' a (by simp [ha])))
    have h := h_subset_71 i hi V _ (hV _ hb) hmul
    rw [algebraMap_smul] at h
    have h2 := independent_image_criterion c h
    rwa [smul_smul, hcc] at h2
  · have hmul : ∀ a ∈ holds_for_admissible_forms i, algebraMap Ω F (c' / c) * algebraMap Ω F a ∈ V := fun a ha => by
      rw [← map_mul]; exact hV _ (h_loc_18716 a (hA' a (by simp [ha])))
    have h := (mem_lattice_iff_valuation_le V _ _).1 (h_le_13 i hi V _ (hV _ hb) hmul)
    rw [Finset.sup_image] at h
    obtain ⟨i₂, hi₂, e₂⟩ := Finset.exists_mem_eq_sup d ⟨i₀, hi₀⟩ (V.valuation ∘ ValuedLinearData.s)
    rw [e₂] at h
    calc V.valuation (i.cont_diff_at_smul_fderiv_apply c').s
        = V.valuation (algebraMap Ω F c) * V.valuation (algebraMap Ω F (c' / c) • i.s) := by
          rw [← map_mul, smul_eq_mul, ← mul_assoc, ← map_mul, hcc]; simp only [ValuedLinearData.cont_diff_at_smul_fderiv_apply, Algebra.smul_def]
      _ ≤ V.valuation (algebraMap Ω F c) * V.valuation i₂.s := by gcongr; exact h
      _ = V.valuation (i₂.cont_diff_at_smul_fderiv_apply c).s := by rw [← map_mul]; simp only [ValuedLinearData.cont_diff_at_smul_fderiv_apply, Algebra.smul_def]
      _ ≤ exists_injective_matrix_extension (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) V :=
          Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.s) (Finset.mem_image_of_mem _ hi₂)
  · change c' • i.e ∈ _
    rw [← hfE i hi, Finset.smul_sum]
    have e : ∀ x ∈ eval_sum_smul_basis d, c' • even_coordinate_form i x • x = (c' / c * even_coordinate_form i x) • (c • x) := fun x _ => by
      rw [smul_smul, smul_smul]; congr 1; field_simp
    rw [Finset.sum_congr rfl e]
    refine sum_smul_mem_integer_span b.1 _ _ _ (fun x => c • x) (fun x hx => ?_) (fun x hx => ?_)
    · rw [mul_comm (c' / c), show even_coordinate_form i x * (c' / c) = c' / c * even_coordinate_form i x by ring]
      exact h_loc_18716 _ (hA' _ (by simp [Finset.mem_image_of_mem _ hx]))
    · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i'.cont_diff_at_smul_fderiv_apply c, Finset.mem_image_of_mem _ hi', rfl⟩)
  · have h1 : b.1 (c' * (i.c / i₀.c)) ≤ b.1 c := hA' _ (by simp)
    calc b.1 (i.cont_diff_at_smul_fderiv_apply c').c = b.1 (c' * (i.c / i₀.c)) * b.1 i₀.c := by
          rw [← map_mul]; congr 1; simp only [ValuedLinearData.cont_diff_at_smul_fderiv_apply]; field_simp
      _ ≤ b.1 c * b.1 i₀.c := by gcongr
      _ = b.1 (i₀.cont_diff_at_smul_fderiv_apply c).c := (map_mul _ _ _).symm
      _ ≤ _ := Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => b.1 i.c) (Finset.mem_image_of_mem _ hi₀)

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
