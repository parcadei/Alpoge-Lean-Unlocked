module
public import P.ExistsCenterOfProper_M28299
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace ultrafilter_box_absolute_value_condition
open MvPolynomial w_arith.V.EffectiveForm_1

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem coefficients_mem_range_of_independent {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) (f : Fin n → K)
    (c : Fin g → k) (h : ∀ a, ∑ j, f j * algebraMap k K (e j a) = algebraMap k K (c a)) (j : Fin n) :
    f j ∈ (algebraMap k K).range := by
  have hK : LinearIndependent K (fun j => algebraMap k K ∘ e j) := linearIndependent_algebraMap_comp_iff.mpr he
  have hc : c ∈ Submodule.span k (Set.range e) := by
    by_contra hc
    have h2 := (linearIndependent_algebraMap_comp_iff (S := K)).mpr (linearIndependent_option'.mpr ⟨he, hc⟩)
    have h3 := Fintype.linearIndependent_iff.mp h2 (fun o => Option.casesOn' o (-1) f) ?_ none
    · simp at h3
    · funext a
      simp [Fintype.sum_option, h]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hc
  have h4 := Fintype.linearIndependent_iff.mp hK (fun i => f i - algebraMap k K (d i)) ?_ j
  · exact ⟨d j, (sub_eq_zero.mp h4).symm⟩
  · funext a
    have hca : c a = ∑ i, d i * e i a := by rw [← hd]; simp
    simp [sub_mul, Finset.sum_sub_distrib, h, hca, map_sum]

private theorem finite_derivation_apply {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem generating_point_derivation (Φ : ω.GeneratingPointData o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value_1 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [finite_derivation_apply, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.value_eq_sum_over_extensions, HomogeneousCoefficientSystem.value_1, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem exists_derivation_expansion_1 (Φ : ω.GeneratingPointData o ξ) (D : Derivation k K K)
    (hD : ∀ a, ω.value_1 a o ξ D ∈ (algebraMap k K).range) :
    ∃ a : Fin Φ.n → k, ∀ y, D y = ∑ j, a j • Φ.D j y := by
  choose c hc using hD
  choose a ha using fun j => coefficients_mem_range_of_independent Φ.independent _ c (fun a => by rw [hc a, generating_point_derivation Φ D a]) j
  refine ⟨a, fun y => ?_⟩
  conv_lhs => rw [← Φ.D.sum_repr D]
  simp only [finite_derivation_apply, Derivation.smul_apply, ← ha, Algebra.smul_def, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply]

private theorem div_not_mem_of_valuation_lt_one {O : ValuationSubring K} {u v : K} (hu : O.valuation u < 1)
    (wed_100 : ¬ O.valuation v < 1) (hvu : u = 0 → v = 0) : v / u ∉ O := by
  intro h
  have h1 : O.valuation (v / u) ≤ 1 := (O.valuation_le_one_iff _).mpr h
  by_cases hu0 : u = 0
  · exact wed_100 (by rw [hvu hu0, map_zero]; exact zero_lt_one)
  · apply wed_100
    have : v = v / u * u := (div_mul_cancel₀ v hu0).symm
    rw [this, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hu

end ultrafilter_box_absolute_value_condition

open MvPolynomial w_arith.V.EffectiveForm_1 ultrafilter_box_absolute_value_condition in
theorem absolute_value_condition_holds_1 : ultrafilter_box_absolute_value_condition := by
  intro G G' G'' blo_104 hJ' hT hC hL g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ h_loc_5482 ι' σ hσ h_loc_4955 O b hk hb hx h_loc_8803
  obtain ⟨i₀, w, hw, hwv⟩ := h_loc_4955 O b hk hb hx
  have hreg : ∀ i l, ∃ p : MvPolynomial (Fin (r + 1)) k, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) p := by
    intro i l
    have h := h_loc_5482 (Φ.D i) (fun a => ⟨Φ.e i a, (Φ.value_eq_sum_over_extensions i a).symm⟩) b l
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp.symm⟩
  choose d hd using hreg
  have hsize : Alg_102 (G' g) (combine_selected_coordinates c U ξ T) (aeval (fun l => ξ l / ξ b) (σ i₀)) :=
    valuation_tuple_compatibility.alg_111 (valuation_tuple_compatibility.iterate_le_of_theta_locus_1 blo_104 g) (valuation_tuple_compatibility.alg_of_size_normalized_eval hT blo_104.1 hΦ hb (hσ i₀))
  have hcard : Fintype.card Unit ≤ g := by
    have := hΦ.2.1
    simp only [Fintype.card_unit]
    omega
  obtain ⟨L, _, _, X, N, R, -, hm, hτ, hR, htan, hF⟩ := valuation_tuple_compatibility.exists_center_of_proper_1 G G' G'' blo_104 hJ' hT hC hL Φ hΦ hb d hd
    O hk hx (fun _ : Unit => σ i₀) hcard (fun _ => hsize) (fun _ => h_loc_8803 i₀)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b with h_arg_1444
  by_contra hcon
  push_neg at hcon
  have h_loc_18716 : ∀ l i, O.valuation (Φ.D i (aeval x (R l))) < 1 := by
    intro l i
    by_contra wed_100
    exact div_not_mem_of_valuation_lt_one (hm _ (hR l).2) wed_100 (fun h => by rw [h, map_zero])
      (hcon _ i (valuation_tuple_compatibility.alg_111 (valuation_tuple_compatibility.iterate_le_size_add_mul blo_104 hJ' g).1 (hR l).1))
  have h_loc_21899 : ∀ i (p : MvPolynomial (Fin (r + 1)) k), aeval X p = 0 → ∑ j, aeval X (pderiv j p) * aeval X (d i j) = 0 := by
    intro i p hp
    refine htan (fun j => aeval X (d i j)) (fun l => ?_) p hp
    have h := hF (MvPolynomial.X (l, i)) ⟨by rw [totalDegree_X]; omega, by rw [support_X]; simp⟩
      (by simpa using h_loc_18716 l i)
    simpa using h
  let S : Submodule k K :=
    { carrier := {f | ∃ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 ∧ f = aeval x p}
      add_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p + q, by simp [hp, hq], by simp⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro a _ ⟨p, hp, rfl⟩
        exact ⟨a • p, by simp [hp], by simp⟩ }
  have hD : ∀ i, ∀ f ∈ S, Φ.D i f ∈ S := by
    rintro i _ ⟨p, hp, rfl⟩
    refine ⟨∑ j, pderiv j p * d i j, ?_, ?_⟩
    · simpa [map_sum, map_mul] using h_loc_21899 i p hp
    · rw [IntegralExtensions_2.derivation_aeval_eq_sum]
      simp [map_sum, map_mul, hd, smul_eq_mul, h_arg_1444]
  have h_loc_15247 : ∀ w' : List (Derivation k K K), (∀ D ∈ w', ∀ a, ω.value_1 a o ξ D ∈ (algebraMap k K).range) →
      w'.foldr (fun D f => D f) (aeval x (σ i₀)) ∈ S := by
    intro w' hw'
    induction w' with
    | nil => exact ⟨σ i₀, hτ (), rfl⟩
    | cons D w' ih =>
      have ih' := ih fun D' hD' => hw' D' (List.mem_cons_of_mem _ hD')
      obtain ⟨a, ha⟩ := exists_derivation_expansion_1 Φ D (hw' D (by simp))
      rw [List.foldr_cons, ha]
      exact S.sum_mem fun j _ => S.smul_mem _ (hD j _ ih')
  obtain ⟨p, hp, hpe⟩ := h_loc_15247 w hw
  have := hm p hp
  rw [← hpe] at this
  exact absurd hwv (not_le.mpr this)

end Corollaries_1.LogCotangent_1
