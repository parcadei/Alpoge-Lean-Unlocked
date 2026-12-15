import P.GermEmbedding_M47192

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor
open DenseRationalPlaceSystem

private theorem local_absolute_value_estimate {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} (j : A →+* A') (v : FinitePlace L) (O' : Subring L)
    (h_loc_12522 : ∀ a, a ∈ O' ↔ v a ≤ 1) (φ : A' →ₐ[L] L) (B : Set A) (hB : ∀ f ∈ B, v (φ (j f)) ≤ 1) {f : A'}
    (hf : f ∈ Submodule.span O' (j '' B)) : v (φ f) ≤ 1 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact hB b hb
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (FinitePlace.add_le v _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [Subring.smul_def, map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul ((h_loc_12522 a).1 a.2) hx (by positivity) zero_le_one

theorem number_field_abs_value_bound_1 : absolute_value_specialization_condition := by
  intro sums_1 abelian_height_galois_bound extension has_100 model finrank_quotient_eq_index splitting exists_uniform_weight_relation aeval_unramified_of_derivations_eq_zero scaled_ball_mean_le_integral g n r ε B hg hε0 congruent_one_pow hB hM F _ _ hF A I S hA hI h_loc_1568 hn h_loc_10644
  subst hn
  have := finrank_quotient_eq_index F g A I hA hI
  obtain ⟨L, _, _, _, χ, h_loc_19729, exists_weighted_homogeneous_monic_relation, hinj, h_mem_816, hσ⟩ := splitting F A I h_loc_1568 inferInstance
  have := h_loc_19729
  obtain ⟨⟨A', j, hj⟩, ring_hom_ext_of_surjective_mod⟩ := extension F L A
  have hlift := (ring_hom_ext_of_surjective_mod A' j hj).2 L
  have hχ' : ∀ i, ∃ φ : A' →ₐ[L] L, ∀ f, φ (j f) = χ i f := fun i =>
    hlift (χ i : A →+* L) fun c => by simp
  choose χ' hχ' using hχ'
  have hA' : laurent_genus_condition g A' := has_100 F L g A A' j hj hA
  have h_inj_67 : Function.Injective χ' := fun a b hab =>
    hinj (AlgHom.ext fun f => by rw [← hχ' a f, ← hχ' b f, hab])
  obtain ⟨h_loc_11385, hfin, h_loc_5752⟩ := sums_1.2.2.1 F L
  set S' := (hfin (S : Set (FinitePlace F)) S.finite_toSet).toFinset with hS'
  have h_loc_19554 : (S' : Set (FinitePlace L)) = exists_field_extension_of_integral L (S : Set (FinitePlace F)) := by simp [S']
  have hbelow : ∀ v : FinitePlace L, ∃ w : FinitePlace F, v ∈ exists_field_extension_of_integral L {w} := by
    intro v
    have wed_100 : v ∈ exists_field_extension_of_integral L (Set.univ : Set (FinitePlace F)) := h_loc_11385 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := wed_100
    exact ⟨w, w, rfl, hw⟩
  have h_loc_22223 : ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ exists_field_extension_of_integral L {w} → ∀ (ι : A →ₐ[F] F⸨X⸩) (μ : F)
      (O : Subring F) (B₀ : Subalgebra O A), (∀ a, a ∈ O ↔ w a ≤ 1) → Submodule.span F (B₀ : Set A) = ⊤ →
      Module.Finite O (B₀ ⧸ I.comap B₀.val) → Algebra.FormallyUnramified O (B₀ ⧸ I.comap B₀.val) →
        bounded_character_family χ B₀ v := by
    intro w v wed_100 ι μ O B₀ hO hlo_136 hfinite hunr
    refine exists_uniform_weight_relation F L A _ I χ v O B₀ (fun a ha => ?_) hlo_136 hfinite hunr hinj h_mem_816
    exact ((h_loc_5752 w v wed_100 a).1).2 ((hO a).1 ha)
  have h_loc_13533 : ∀ v ∉ S', sharp_mordell_character_bound g χ' v.1 := by
    intro v wed_100
    obtain ⟨w, hw⟩ := hbelow v
    have h_loc_23872 : w ∉ S := fun h_loc_23872 => wed_100 (by
      rw [← Finset.mem_coe, h_loc_19554]
      obtain ⟨w', hw', hww'⟩ := hw
      exact ⟨w, h_loc_23872, (Set.mem_singleton_iff.1 hw') ▸ hww'⟩)
    obtain ⟨ι, μ, O, B₀, hdisc, hO, hB₀, hlo_136, hsmooth, hfinite, hunr⟩ := h_loc_10644 w h_loc_23872
    obtain ⟨ι', O', B', ⟨h_le_2929, h_loc_12522, hB', h_loc_12334, h_arg_5304⟩, h_loc_24726⟩ :=
      model F L g A A' j w v ι μ O B₀ hg hj hA hw ⟨hdisc, hO, hB₀, hlo_136, hsmooth⟩
    have hst := h_loc_22223 w v hw ι μ O B₀ hO hlo_136 hfinite hunr
    refine ⟨ι', algebraMap F L μ, O', B', h_le_2929, h_loc_12522, hB', h_loc_12334, h_arg_5304, fun i => ⟨fun f hf => ?_, ?_⟩⟩
    · have hf' : f ∈ Submodule.span O' (j '' (B₀ : Set A)) := by
        rw [← SetLike.mem_coe, ← h_loc_24726]; exact hf
      exact local_absolute_value_estimate j v O' h_loc_12522 (χ' i) B₀
        (fun b hb => by rw [hχ' i b]; exact (hst i).1 b hb) hf'
    · intro k hk
      obtain ⟨b, hb, hb1⟩ := (hst i).2 k hk
      refine ⟨j b, ?_, ?_⟩
      · rw [← SetLike.mem_coe, h_loc_24726]
        exact Submodule.subset_span ⟨b, hb, rfl⟩
      · change v (χ' i (j b) - χ' k (j b)) = 1
        rw [hχ' i b, hχ' k b]; exact hb1
  have h_loc_3154 : finrank ℚ F * finrank F L = finrank ℚ L := Module.finrank_mul_finrank ℚ F L
  have h_loc_11313 : 0 < finrank F L := by
    rcases Nat.eq_zero_or_pos (finrank F L) with h | h
    · have := (finrank_pos : 0 < finrank ℚ L); rw [← h_loc_3154, h, mul_zero] at this; omega
    · exact h
  have hLr : finrank ℚ L ≤ r * (finrank F (A ⧸ I)).factorial := by
    rw [← h_loc_3154]; exact Nat.mul_le_mul hF exists_weighted_homogeneous_monic_relation
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_loc_19258, hsum⟩ := hM L hLr A' χ' S' hA' h_inj_67 h_loc_13533
  have h_loc_11276 : ∀ w ∉ (S : Set (FinitePlace F)), Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨ι, μ₀, O, B₀, -, hO, -, hlo_136, -, hfinite, hunr⟩ := h_loc_10644 w hw
    exact aeval_unramified_of_derivations_eq_zero F L A _ χ B₀ w hσ fun v wed_100 => h_loc_22223 w v wed_100 ι μ₀ O B₀ hO hlo_136 hfinite hunr
  have h_loc_19495 := abelian_height_galois_bound F L S S.finite_toSet h_loc_11276
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_loc_8884 : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E := fun i => (IsScalarTower.toAlgHom F L E).comp (χ i)
  have h_loc_1443 : ∀ i f, h_loc_8884 i f = algebraMap L E (χ' i (j f)) := fun i f => by
    simp [h_loc_8884, hχ' i f]
  refine ⟨E, inferInstance, inferInstance, inferInstance, h_loc_8884, μ, ν, ?_, ?_, ?_, ?_, h_loc_19258, ?_⟩
  · intro a b hab
    exact hinj (AlgHom.ext fun f => (algebraMap L E).injective (congrArg (fun φ => φ f) hab))
  · intro i f hf
    simp [h_loc_8884, h_mem_816 i f hf]
  · intro v
    obtain ⟨ι', hι'⟩ := hμ v
    exact scaled_ball_mean_le_integral F L E g _ A A' j h_loc_8884 χ' v.1 ι' (μ v) hj h_loc_1443 hι'
  · intro v
    obtain ⟨ι', hι'⟩ := hν v
    exact scaled_ball_mean_le_integral F L E g _ A A' j h_loc_8884 χ' v.1 ι' (ν v) hj h_loc_1443 hι'
  ·
    refine hsum.trans ?_
    rw [← Module.finrank_mul_finrank F L E, Nat.cast_mul, mul_comm (finrank F L : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [h_loc_19554]
    set d := finrank F L with hd
    set m := (finrank F (A ⧸ I)).factorial
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h_loc_11313
    have hdm : (d : ℝ) ≤ m := by exact_mod_cast exists_weighted_homogeneous_monic_relation
    have exh_100 : Real.log d ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hle_124 : 0 ≤ Real.log d := Real.log_nonneg hdR
    have h_loc_23428 : (finrank ℚ L : ℝ) ≤ r * d := by
      rw [← h_loc_3154]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (Nat.cast_nonneg _)
    have h1 : (finrank ℚ L : ℝ) * Real.log d ≤ r * d * m :=
      (mul_le_mul h_loc_23428 exh_100 hle_124 (by positivity)).trans (by rw [mul_assoc])
    have h2 := mul_le_mul_of_nonneg_left h_loc_19495 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have h3 : (1 + ε) * ((finrank ℚ L : ℝ) * Real.log d) ≤ 2 * (r * d * m) :=
      mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
    have h4 : B ≤ d * B := le_mul_of_one_le_left hB hdR
    nlinarith [h2, h3, h4]

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor
