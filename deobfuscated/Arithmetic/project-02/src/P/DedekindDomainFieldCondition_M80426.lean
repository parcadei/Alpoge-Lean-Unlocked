import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace dedekind_domain_field_condition_1
theorem faithful_smul_subalgebra {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K) :
    FaithfulSMul A K :=
  (faithfulSMul_iff_algebraMap_injective A K).2 Subtype.val_injective

end dedekind_domain_field_condition_1

theorem dedekind_domain_field_condition_1 : field_independence_condition := by
  classical
  intro b sd va F _ _ C x j I hj hI h_loc_1568
  obtain ⟨-, -, hgen, -⟩ := b.words' F C
  have ht : ∃ t, (j t).order = 1 := hj.1
  obtain ⟨frame_residual, h_arg_12935, h_arg_6945⟩ := b.dedekind_condition_6 F C.field C.prime_matrix_condition_of_siegel_geometry j hgen ht
  set n : ℕ := (-(j frame_residual).order).toNat with hn
  have h_loc_11950 : (j frame_residual).order = -(n : ℤ) := by omega
  have form_nonneg_of_mem : 0 < n := by omega
  obtain ⟨trace_bound_of_entry_bounds, hfin, nonvanishing_on_closed_ball_of_frequently⟩ := sd F C.field C.prime_matrix_condition_of_siegel_geometry j hgen ht frame_residual n h_arg_12935 h_loc_11950 form_nonneg_of_mem
  have hfd : FiniteDimensional (IntermediateField.adjoin F {frame_residual}) C.field :=
    Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, h_loc_17024, hden, -⟩ := b.closure F C.field frame_residual trace_bound_of_entry_bounds hfd
  set A := integralClosure (Algebra.adjoin F {frame_residual}) C.field with h_arg_14139
  have hA : ∀ f, f ∈ A ↔ Field.regular_at_laurent_place j f := fun f => nonvanishing_on_closed_ball_of_frequently f
  have : IsDedekindDomain A := h_loc_17024
  have : FaithfulSMul A C.field := dedekind_domain_field_condition_1.faithful_smul_subalgebra A
  have hfr : IsFractionRing A C.field := by
    refine IsFractionRing.of_field (R := A) (K := C.field) (surj := fun z => ?_)
    obtain ⟨c, hc, hc0, hcz⟩ := hden z
    have h_loc_24499 : c ∈ A := isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {frame_residual}))
    refine ⟨⟨c * z, hcz⟩, ⟨c, h_loc_24499⟩, ?_⟩
    change z = c * z / c
    field_simp
  have h_loc_23921 := (b.absolute_value_extension_laws F C.field C.prime_matrix_condition_of_siegel_geometry j hgen ht).1
  have h_inj_42 : Function.Injective j := j.toRingHom.injective
  have h_loc_3608 : ∀ s : A, j s.1 ∈ regular_away_from_pole_algebra j := fun s => (h_loc_23921 _).2 ⟨s.1, (hA _).1 s.2, rfl⟩
  let φ : A →+* regular_away_from_pole_algebra j :=
    { toFun := fun s => ⟨j s.1, h_loc_3608 s⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s s' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun s s' => Subtype.ext (by simp) }
  have hφ : ∀ s : A, (φ s).1 = j s.1 := fun s => rfl
  have hsurj : ∀ f (a : regular_away_from_pole_algebra j), j f = a.1 → ∃ s : A, s.1 = f ∧ φ s = a := by
    intro f a h
    obtain ⟨f', hf', h_loc_6930⟩ := (h_loc_23921 a.1).1 a.2
    have : f' = f := h_inj_42 (h_loc_6930.trans h.symm)
    subst this
    exact ⟨⟨f', (hA _).2 hf'⟩, rfl, Subtype.ext h_loc_6930⟩
  set J : Ideal A := I.comap φ with h_loc_2352
  have h_loc_16021 : J ≠ ⊥ := by
    intro blo_104
    apply hI
    rw [Submodule.eq_bot_iff] at blo_104 ⊢
    intro a ha
    obtain ⟨f, hf, period_pairing_add_left_1⟩ := (h_loc_23921 a.1).1 a.2
    obtain ⟨s, hs, hsa⟩ := hsurj f a period_pairing_add_left_1
    have : s ∈ J := by rw [h_loc_2352, Ideal.mem_comap, hsa]; exact ha
    rw [blo_104 s this, map_zero] at hsa
    exact hsa.symm
  have h_loc_911 : J.IsRadical := by
    intro s ⟨m, hm⟩
    rw [h_loc_2352, Ideal.mem_comap] at hm ⊢
    exact h_loc_1568 ⟨m, by simpa [map_pow] using hm⟩
  have h_iff_56 : ∀ s : A, s ∈ J ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum A, J ≤ v.asIdeal → s ∈ v.asIdeal := by
    intro s
    refine ⟨fun hs v wed_100 => wed_100 hs, fun H => h_loc_911 ?_⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨h_prime_5, hp⟩
    have hp0 : p ≠ ⊥ := fun e => h_loc_16021 (le_bot_iff.1 (e ▸ h_prime_5))
    exact H ⟨p, hp, hp0⟩ h_prime_5
  have hTfin : {v : IsDedekindDomain.HeightOneSpectrum A | J ≤ v.asIdeal}.Finite := by
    have := Ideal.finite_factors h_loc_16021
    simpa only [Ideal.dvd_iff_le] using this
  let W : IsDedekindDomain.HeightOneSpectrum A → ValuationSubring C.field :=
    fun v => (v.valuation C.field).valuationSubring
  have h_le_6360 : ∀ v s, (s : A).1 ∈ W v := fun v s => v.valuation_le_one (K := C.field) s
  have over_object : ∀ v, Over F (W v) := fun v c => by
    have : algebraMap F C.field c ∈ A := (hA _).2 (fun P hP _ => hP c)
    exact h_le_6360 v ⟨_, this⟩
  have hlt : ∀ v (f : C.field), (W v).valuation f < 1 ↔ v.valuation C.field f < 1 := fun v f =>
    ((Valuation.isEquiv_valuation_valuationSubring (v.valuation C.field)).lt_one_iff_lt_one).symm
  have h_ne_176 : ∀ v, W v ≠ ⊤ := by
    intro v wed_100
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have h1 : v.valuation C.field s.1 < 1 := (v.valuation_lt_one_iff_mem (K := C.field) s).2 hs
    have h_ne_zero_1215 : s.1 ≠ 0 := fun e => hs0 (Subtype.ext e)
    have h2 : s.1⁻¹ ∈ W v := wed_100 ▸ ValuationSubring.mem_top _
    rw [Valuation.val_lt_one_iff _ h_ne_zero_1215] at h1
    exact absurd h2 (not_le.2 h1)
  obtain ⟨-, e, he⟩ := b.dedekind_domain_data_1 F C
  let z : IsDedekindDomain.HeightOneSpectrum A → C.X := fun v => e.symm ⟨W v, over_object v⟩
  have hloc : ∀ v, (W v).toSubring = localRing_1 (z v) := by
    intro v
    have := (he (z v)).1
    simp only [z, Equiv.apply_symm_apply] at this
    exact this
  have h_mem_816 : ∀ v f, regular_at_point (z v) f ↔ v.valuation C.field f < 1 := fun v f =>
    ((va F C (z v) (W v) (hloc v)).1 f).trans (hlt v f)
  have hclosed : ∀ v, IsClosed {z v} := fun v => (va F C (z v) (W v) (hloc v)).2.1.2 (h_ne_176 v)
  have eva_108 : ∀ v, z v ≠ x.exists_balanced_affine_rescaling := by
    intro v wed_100
    have h1 : frame_residual ∈ localRing_1 (z v) := by
      rw [← hloc v]
      exact h_le_6360 v ⟨frame_residual, (hA _).2 h_arg_12935⟩
    rw [wed_100, ← hj.2] at h1
    omega
  have h_le_4222 : ∀ f (a : regular_away_from_pole_algebra j), j f = a.1 →
      (a ∈ I ↔ ∀ y ∈ hTfin.toFinset.image z, regular_at_point y f) := by
    intro f a h
    obtain ⟨s, finite_place_sum_of_projective_image, hsa⟩ := hsurj f a h
    have key : a ∈ I ↔ s ∈ J := by rw [h_loc_2352, Ideal.mem_comap, hsa]
    rw [key, h_iff_56, Finset.forall_mem_image]
    refine forall_congr' fun v => ?_
    rw [Set.Finite.mem_toFinset, h_mem_816, ← finite_place_sum_of_projective_image]
    exact imp_congr_right fun _ => (v.valuation_lt_one_iff_mem (K := C.field) s).symm
  refine ⟨hTfin.toFinset.image z, ?_, ?_, h_le_4222⟩
  · intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact hclosed v
  · intro hx
    obtain ⟨v, -, wed_100⟩ := Finset.mem_image.1 hx
    exact eva_108 v wed_100

end w_arith.SmoothCurve_1
