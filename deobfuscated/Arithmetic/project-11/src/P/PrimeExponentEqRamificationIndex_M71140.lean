import P.PermutedDensityOperator_M66992

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.MarkedSubalgebraFamily

open NumberField IsDedekindDomain

namespace MarkedSubalgebra

theorem generator_pow_index_mem {G : Type*} [Group G] {I J : Subgroup G} {γ : G} (hγ : γ ∈ I)
    (hI : I ≤ Subgroup.zpowers γ) (hJI : J ≤ I) {k : ℕ} (hk : Nat.card I = k * Nat.card J)
    (blo_104 : Nat.card J ≠ 0) : γ ^ k ∈ J := by
  have hcard : Nat.card (J.subgroupOf I) = Nat.card J :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hJI).toEquiv
  have hidx : (J.subgroupOf I).index = k := by
    have h := (J.subgroupOf I).card_mul_index
    rw [hcard, hk, mul_comm k] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero blo_104) h
  have hcomm : ∀ a b : I, a * b = b * a := by
    intro a b
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hI a.2)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hI b.2)
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← hm, ← hn, ← zpow_add, add_comm]
  have : (J.subgroupOf I).Normal := ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  have h := Subgroup.pow_index_mem (J.subgroupOf I) (⟨γ, hγ⟩ : I)
  rw [hidx, Subgroup.mem_subgroupOf] at h
  simpa using h

variable {L : Type} [Field L] [NumberField L]

theorem inertia_condition_iff_mem (w : IntegralPolynomialModel.number_field_prime_space L) (g : L ≃ₐ[ℚ] L) :
    IntegralPolynomialModel.faltings_field_condition w g ↔ g ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L) := by
  have aeval_smul_of_homogeneous_2 : ∀ x : 𝓞 L, algebraMap (𝓞 L) L (g • x) = g (algebraMap (𝓞 L) L x) := fun _ => rfl
  rw [Ideal.mem_inertia]
  constructor
  · intro h x
    rw [← w.valuation_lt_one_iff_mem (K := L)]
    change w.valuation L (algebraMap (𝓞 L) L (g • x - x)) < 1
    rw [map_sub, aeval_smul_of_homogeneous_2]
    exact h _ (w.valuation_le_one x)
  · intro h y hy
    obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer y hy
    have hd : (d : 𝓞 L) ∉ w.asIdeal := d.2
    have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun hm =>
      hd (by simpa using w.asIdeal.sub_mem hm (h d))
    have hr : (g • n - n) * d - n * (g • (d : 𝓞 L) - d) ∈ w.asIdeal :=
      w.asIdeal.sub_mem (w.asIdeal.mul_mem_right _ (h n)) (w.asIdeal.mul_mem_left _ (h d))
    have h_loc_20873 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by
      rw [← map_mul, hnd]
    have heq : (g y - y) * (algebraMap (𝓞 L) L d * algebraMap (𝓞 L) L (g • (d : 𝓞 L))) =
        algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
      simp only [map_sub, map_mul, aeval_smul_of_homogeneous_2]
      linear_combination (algebraMap (𝓞 L) L d) * h_loc_20873 - g (algebraMap (𝓞 L) L d) * hnd
    have wed_100 := congrArg (w.valuation L) heq
    rw [map_mul, map_mul, (w.valuation_eq_one_iff_notMem).mpr hd,
      (w.valuation_eq_one_iff_notMem).mpr hgd, mul_one, mul_one] at wed_100
    rw [wed_100]
    exact (w.valuation_lt_one_iff_mem (K := L) _).mpr hr

theorem prime_exponent_eq_ramification_index {F : Type} [Field F] [NumberField F] (P : IntegralPolynomialModel.number_field_prime_space F) {q : ℕ}
    (hq : q.Prime)
    (h_loc_17231 : (q : 𝓞 F) ∈ P.asIdeal) : IntegralPolynomialModel.submodule_exponent P (q : F) = (P.asIdeal.ramificationIdx ℤ :
        ℤ) := by
  have tan_101 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hlo_136 : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime tan_101).mpr (Nat.prime_iff_prime_int.mp hq)
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(q : ℤ)}, hlo_136, by simpa using tan_101⟩
  have h_loc_14332 : Ideal.span {(q : ℤ)} = P.asIdeal.under ℤ := by
    have hmax : (Ideal.span {(q : ℤ)}).IsMaximal := hlo_136.isMaximal (by simpa using tan_101)
    refine hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simpa [Ideal.mem_under] using h_loc_17231
  have : P.asIdeal.LiesOver v.asIdeal := ⟨h_loc_14332⟩
  have h := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
  rw [v.intValuation_singleton tan_101 rfl, Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot] at h
  have hcast : (q : F) = algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) q) := by simp
  rw [IntegralPolynomialModel.submodule_exponent, hcast, P.valuation_of_algebraMap, ← h, ← WithZero.exp_nsmul]
  simp

end MarkedSubalgebra

open MarkedSubalgebra in
theorem integral_model_galois_condition_1 : IntegralPolynomialModel.automorphism_pow_fixes_embedding := by
  intro L F _ _ _ _ _ σ w P q γ hw hγ hP y
  let _ : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L :=
    IsScalarTower.of_algebraMap_eq (fun x => by simp [RingHom.algebraMap_toAlgebra])
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  have : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ F L
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  set W := w.asIdeal
  have h_loc_19122 : P.asIdeal = W.under (𝓞 F) := by
    ext x
    rw [Ideal.mem_under, ← P.valuation_lt_one_iff_mem (K := F), hP,
      ← w.valuation_lt_one_iff_mem (K := L)]
    rfl
  have h_loc_17231 : (q : 𝓞 F) ∈ P.asIdeal := by
    rw [h_loc_19122, Ideal.mem_under, map_natCast]
    exact hw.2
  have h_loc_11950 : (IntegralPolynomialModel.submodule_exponent P (q : F)).toNat = (W.under (𝓞 F)).ramificationIdx ℤ := by
    rw [prime_exponent_eq_ramification_index P hw.1 h_loc_17231, h_loc_19122, Int.toNat_natCast]
  have hI : Nat.card (W.inertia (L ≃ₐ[ℚ] L)) = W.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (W.under ℤ) W,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ W (L ≃ₐ[ℚ] L)]
  have blo_104 : Nat.card (W.inertia (L ≃ₐ[F] L)) = W.ramificationIdx (𝓞 F) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (W.under (𝓞 F)) W,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ W (L ≃ₐ[F] L)]
  have h_loc_3154 : W.ramificationIdx ℤ =
      (W.under (𝓞 F)).ramificationIdx ℤ * W.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (W.under (𝓞 F)) W
  let φ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictScalarsHom ℚ
  have hφ : ∀ h x, φ h x = h x := fun _ _ => rfl
  have h_inj_167 : Function.Injective φ := fun a b hab => AlgEquiv.ext fun x => by
    rw [← hφ, hab, hφ]
  have hJI : (W.inertia (L ≃ₐ[F] L)).map φ ≤ W.inertia (L ≃ₐ[ℚ] L) := by
    rintro _ ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_inertia] at hh
    rw [Ideal.mem_inertia]
    exact hh
  have h_le_4373 : Nat.card ((W.inertia (L ≃ₐ[F] L)).map φ) = W.ramificationIdx (𝓞 F) := by
    rw [← blo_104]
    exact Subgroup.card_map_of_injective h_inj_167
  have hmem := generator_pow_index_mem ((inertia_condition_iff_mem w γ).mp hγ.1)
    (fun h hh => hγ.2 h ((inertia_condition_iff_mem w h).mpr hh)) hJI
    (k := (W.under (𝓞 F)).ramificationIdx ℤ) (by rw [hI, h_le_4373, h_loc_3154]) Nat.card_pos.ne'
  obtain ⟨h, -, hh⟩ := Subgroup.mem_map.mp hmem
  rw [h_loc_11950, ← hh, hφ]
  exact h.commutes y

end ExplicitBounds_1.NumberFieldPolynomials_7.MarkedSubalgebraFamily
