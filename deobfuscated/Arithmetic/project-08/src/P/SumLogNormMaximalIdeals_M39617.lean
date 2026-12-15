import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace reduction_at_place
open NumberField IsDedekindDomain

theorem sum_log_norm_maximal_ideals {F : Type} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (FinitePlace F)) :
    finite_place_set_weight (S : Set (FinitePlace F)) =
      ∑ l ∈ S.image FinitePlace.maximalIdeal, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [finite_place_set_weight, finsum_mem_coe_finset, Finset.sum_image]
  intro a _ b _ h
  exact FinitePlace.maximalIdeal_injective h

theorem finite_place_weight_image {F : Type} [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))] [DecidableEq (FinitePlace F)]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    finite_place_set_weight ((S.image FinitePlace.mk : Finset (FinitePlace F)) : Set (FinitePlace F)) =
      ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [sum_log_norm_maximal_ideals, Finset.image_image]
  have h : (FinitePlace.maximalIdeal ∘ FinitePlace.mk : HeightOneSpectrum (𝓞 F) → _) = id :=
    funext FinitePlace.maximalIdeal_mk
  rw [h, Finset.image_id]

theorem bivariate_degree_unique (hF : dedekind_field_condition_7) {k K : Type} [Field k] [PerfectField k] [Field K]
    [Algebra k K] {g g' : ℕ} (h : rational_bivariate_degree_condition k K g) (h' : rational_bivariate_degree_condition k K g') : g = g' :=
  (((hF k K).1 g).1 h).2.symm.trans (((hF k K).1 g').1 h').2

end reduction_at_place

theorem number_field_dedekind_condition_4 : field_coordinate_condition_4 := by
  classical
  intro hFG h_loc_8922 hW h_loc_18205 hCE h_loc_18705 hPR g r ε B
  constructor
  · intro hI F E K _ _ _ _ _ _ _ j S hr hK ht h_loc_10644 m hm
    obtain ⟨C, ⟨e⟩⟩ := hCE F K (((hFG F K).1 g).1 hK).1
    have h_mem_990 : C.prime_matrix_condition_of_siegel_geometry = g :=
      reduction_at_place.bivariate_degree_unique hFG (hW F C).2.2.1 ((h_loc_8922 F C.field K e g).1 hK)
    obtain ⟨t, ht⟩ := ht
    obtain ⟨x, hx⟩ :=
      (h_loc_18205 F C).2.1 (j.comp (e : C.field →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
    have hlo_168 : C.uniform_mordell_bound_1 (S.image NumberField.FinitePlace.maximalIdeal) := by
      intro l hl
      have hw : NumberField.FinitePlace.mk l ∉ S := fun h =>
        hl (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.maximalIdeal_mk l⟩)
      have hr' := (h_loc_8922 F C.field K e g).2.1 _ (h_loc_10644 _ hw)
      rw [← h_mem_990] at hr'
      exact (h_loc_18705 F C (NumberField.FinitePlace.mk l) _ (hPR F l)).2 hr'
    have h := hI F E C x (j.comp (e : C.field →ₐ[F] K)) _ hr h_mem_990 hx hlo_168 m hm
    rwa [(h_loc_8922 F C.field K e g).2.2 j, ← reduction_at_place.sum_log_norm_maximal_ideals] at h
  · intro hP F E _ _ _ _ _ C x j S hr hg hx hlo_168 m hm
    have hW' := (hW F C).2.2.1
    rw [hg] at hW'
    have h := hP F E C.field j (S.image NumberField.FinitePlace.mk) hr hW' hx.1 ?_ m hm
    · rwa [reduction_at_place.finite_place_weight_image] at h
    · intro w hw
      have hl : w.maximalIdeal ∉ S := fun h =>
        hw (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.mk_maximalIdeal w⟩)
      have hr' := (h_loc_18705 F C (NumberField.FinitePlace.mk w.maximalIdeal) _ (hPR F _)).1 (hlo_168 _ hl)
      rwa [NumberField.FinitePlace.mk_maximalIdeal, hg] at hr'

end w_arith.SmoothCurve_1
