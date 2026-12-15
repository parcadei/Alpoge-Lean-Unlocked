module
public import P.UniformBoundOnCompactFlats_M86488

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace additive_model_transfer
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem vanishing_of_field_points {T : PolynomialGroupFunctor ρ} {t : ℕ} (E : AdditiveGroupFunctorLift T t) {B : Type} [CommRing B]
    [Algebra k B] (P : E.WittCoordinateLift B)
    (dif_105 : ∀ b : B, (∀ (L : Type) [Field L] [Algebra k L] (ψ : B →ₐ[k] L), E.proj (E.map ψ P) = 0 →
      ψ b = 0) → b = 0)
    (h : B) [Nontrivial (Localization.Away h)] {j : Fin (r + 1)} {z : Fin (r + 1) → Localization.Away h}
    (hz : T.EtaleSolution (E.proj (E.map (IsScalarTower.toAlgHom k B (Localization.Away h)) P)) j z) :
    ∃ v : Fin t → (Localization.Away h)ˣ,
      E.map (IsScalarTower.toAlgHom k B (Localization.Away h)) P = E.witt_transform_of_linear_independent (.ofMul v) := by
  set ι := IsScalarTower.toAlgHom k B (Localization.Away h)
  have h_loc_7392 : ∀ (L : Type) [Field L] [Algebra k L] (ψ : Localization.Away h →ₐ[k] L),
      E.proj (E.map (ψ.comp ι) P) = 0 → T.EtaleSolution (0 : T.WittCoordinateLift L) j fun l => ψ (z l) := by
    intro L _ _ ψ hψ
    have h1 := T.etale_solution_map_iff ψ hz
    rwa [← E.proj_map, E.map_map, hψ] at h1
  have hlift : ∀ (L : Type) [Field L] [Algebra k L] (ψ : B →ₐ[k] L), ψ h ≠ 0 →
      ∃ ψ' : Localization.Away h →ₐ[k] L, ψ'.comp ι = ψ := by
    intro L _ _ ψ hh
    exact ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (f := ψ) (isUnit_iff_ne_zero.2 hh),
      AlgHom.ext fun b => by simp [ι, IsLocalization.Away.lift_eq]⟩
  have log_height_linear_family : h ≠ 0 := by
    intro h0
    have : (0 : B) ∈ Submonoid.powers h := ⟨1, by simp [h0]⟩
    exact not_subsingleton _ (IsLocalization.subsingleton (S := Localization.Away h) this)
  obtain ⟨L, _, _, ψ, hψ, h_integrable_56⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ψ : B →ₐ[k] L),
      E.proj (E.map ψ P) = 0 ∧ ψ h ≠ 0 :=
    by_contra fun hno => log_height_linear_family (dif_105 h fun L _ _ ψ hψ => by_contra fun eva_108 =>
      hno ⟨L, inferInstance, inferInstance, ψ, hψ, eva_108⟩)
  obtain ⟨ψ', hψ'⟩ := hlift L ψ h_integrable_56
  have h_mem_1950 := h_loc_7392 L ψ' (by rw [hψ']; exact hψ)
  have hj : T.AnalyticGroupCoordinatesAtOne j := T.smooth_coordinates_of_affine_open h_mem_1950
  obtain ⟨j₀, e, he⟩ := T.cover (0 : T.WittCoordinateLift k)
  have h_loc_24662 : e j ≠ 0 := by
    intro h_loc_24662
    have hme_113 := T.etale_solution_map_iff (Algebra.ofId k L) he
    rw [map_zero] at hme_113
    have h2 := congrFun (T.integral_scheme_condition_1 hme_113 h_mem_1950) j₀
    have h3 := (T.etale_solution_reindex_iff hme_113).1
    simp only [Algebra.ofId_apply, h_loc_24662, map_zero, Pi.smul_apply, smul_eq_mul, zero_mul] at h2 h3
    rw [h2] at h3
    exact zero_ne_one h3
  have lie_bracket_eq_zero_of_ne : T.EtaleSolution (0 : T.WittCoordinateLift k) j ((e j)⁻¹ • e) := T.smul hj he (inv_mul_cancel₀ h_loc_24662)
  have h_le_1280 : ∀ l, z l = algebraMap k _ (((e j)⁻¹ • e) l) := by
    intro l
    obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, ha⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers h) (z l - algebraMap k _ (((e j)⁻¹ • e) l))
    dsimp only at ha
    have h_loc_16679 : a * h = 0 := dif_105 _ fun L _ _ ψ hψ => by
      by_cases h_integrable_56 : ψ h = 0
      · rw [map_mul, h_integrable_56, mul_zero]
      obtain ⟨ψ', hψ'⟩ := hlift L ψ h_integrable_56
      have hme_113 := T.etale_solution_map_iff (Algebra.ofId k L) lie_bracket_eq_zero_of_ne
      rw [map_zero] at hme_113
      have h2 := congrFun (T.integral_scheme_condition_1 (h_loc_7392 L ψ' (by rw [hψ']; exact hψ)) hme_113) l
      rw [(T.etale_solution_reindex_iff hz).1, map_one, one_smul] at h2
      have h3 : ψ' (IsLocalization.mk' (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)) = 0 := by
        rw [ha, map_sub, h2, AlgHom.commutes, Algebra.ofId_apply, sub_self]
      have h4 := congrArg ψ' (IsLocalization.mk'_spec (Localization.Away h) a
        (⟨h ^ N, N, rfl⟩ : Submonoid.powers h))
      rw [map_mul, h3, zero_mul] at h4
      rw [map_mul, ← hψ', AlgHom.comp_apply]
      change ψ' (algebraMap B _ a) * _ = 0
      rw [← h4, zero_mul]
    rw [← sub_eq_zero, ← ha, IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨h, Submonoid.mem_powers h⟩, by rw [mul_comm]; exact h_loc_16679⟩
  have h_loc_6961 : T.EtaleSolution (0 : T.WittCoordinateLift (Localization.Away h)) j z := by
    have h1 := T.etale_solution_map_iff (Algebra.ofId k (Localization.Away h)) lie_bracket_eq_zero_of_ne
    rw [map_zero] at h1
    rwa [show z = fun l => Algebra.ofId k _ (((e j)⁻¹ • e) l) from funext fun l => by
      rw [h_le_1280 l, Algebra.ofId_apply]]
  obtain ⟨v, wed_100⟩ := (E.exact _).1 (T.ext hz h_loc_6961)
  exact ⟨Additive.toMul v, wed_100.symm⟩

theorem witt_lift_natural_equivalence {T : PolynomialGroupFunctor ρ} {t : ℕ} (E : AdditiveGroupFunctorLift T t) {r' : ℕ} {ι' : Type}
    {ρ' : ι' → MvPolynomial (Fin (r' + 1)) k} (T' : PolynomialGroupFunctor ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], E.WittCoordinateLift R ≃+ T'.WittCoordinateLift R)
    (hφ : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : E.WittCoordinateLift R),
      φ S (E.map f P) = T'.map f (φ R P)) :
    ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ (u : Fin t → Lˣ) (o : Fin (r' + 1)) (y : Fin (r' + 1) → L),
      T'.EtaleSolution (φ L (E.witt_transform_of_linear_independent (.ofMul u))) o y → (∀ l, y l ∈ O) → ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := by
  classical
  suffices H : ∀ o, ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.EtaleSolution (φ L (E.witt_transform_of_linear_independent (.ofMul u))) o y → (∀ l, y l ∈ O) → ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O by
    choose T₀ hT₀ using H
    exact ⟨Finset.univ.biUnion T₀, fun L _ _ O hO u o y hy h_mem_1530 => hT₀ o L O
      (fun c hc => hO c (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, hc⟩)) u y hy h_mem_1530⟩
  intro o
  by_cases ho : T'.AnalyticGroupCoordinatesAtOne o
  swap
  · exact ⟨∅, fun L _ _ O _ u y hy => absurd (T'.smooth_coordinates_of_affine_open hy) ho⟩
  obtain ⟨J, blo_104⟩ : ∃ J : Ideal (MvPolynomial (Fin (r' + 1)) k), ∀ p, p ∈ J ↔
      ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
        T'.EtaleSolution (φ L (E.witt_transform_of_linear_independent (.ofMul u))) o y → aeval y p = 0 :=
    ⟨{ carrier := {p | ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
          T'.EtaleSolution (φ L (E.witt_transform_of_linear_independent (.ofMul u))) o y → aeval y p = 0}
       add_mem' := fun ha hb L _ _ u y hy => by rw [map_add, ha L u y hy, hb L u y hy, add_zero]
       zero_mem' := fun L _ _ u y hy => map_zero _
       smul_mem' := fun c p hp L _ _ u y hy => by rw [smul_eq_mul, map_mul, hp L u y hy, mul_zero] },
      fun _ => Iff.rfl⟩
  let π : MvPolynomial (Fin (r' + 1)) k →ₐ[k] MvPolynomial (Fin (r' + 1)) k ⧸ J := Ideal.Quotient.mkₐ k J
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k J
  have h_loc_17047 : ∀ p, aeval (fun l => π (X l)) p = π p := fun p => (DFunLike.congr_fun (aeval_unique π) p).symm
  have h_loc_5765 : ∀ p, π p = 0 ↔ ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.EtaleSolution (φ L (E.witt_transform_of_linear_independent (.ofMul u))) o y → aeval y p = 0 := fun p => by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, blo_104]
  obtain ⟨PB, h_loc_24806⟩ := T'.exists_etale_solution (x := fun l => π (X l)) ho
    (by
      rw [← sub_eq_zero, ← map_one π, ← map_sub, h_loc_5765]
      intro L _ _ u y hy
      simp [(T'.etale_solution_reindex_iff hy).1])
    (fun i => by
      rw [h_loc_17047, h_loc_5765]
      intro L _ _ u y hy
      exact (T'.etale_solution_reindex_iff hy).2 i)
  set P := (φ _).symm PB
  have hψ : ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.EtaleSolution (φ L (E.witt_transform_of_linear_independent (.ofMul u))) o y →
      ∃ ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L, (∀ p, ψ (π p) = aeval y p) ∧
        E.map ψ P = E.witt_transform_of_linear_independent (.ofMul u) := by
    intro L _ _ u y hy
    let ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L :=
      Ideal.Quotient.liftₐ J (aeval y) fun p hp => (blo_104 p).1 hp L u y hy
    have h_ne_zero_614 : ∀ p, ψ (π p) = aeval y p := fun p =>
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J (aeval y) fun p hp => (blo_104 p).1 hp L u y hy) p
    refine ⟨ψ, h_ne_zero_614, (φ L).injective ?_⟩
    rw [hφ, show φ _ P = PB from (φ _).apply_symm_apply PB]
    have h1 := T'.etale_solution_map_iff ψ h_loc_24806
    rw [show (fun l => ψ (π (X l))) = y from funext fun l => by rw [h_ne_zero_614, aeval_X]] at h1
    exact T'.ext h1 hy
  have dif_105 : ∀ b : MvPolynomial (Fin (r' + 1)) k ⧸ J, (∀ (L : Type) [Field L] [Algebra k L]
      (ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L), E.proj (E.map ψ P) = 0 → ψ b = 0) → b = 0 := by
    intro b hb
    obtain ⟨p, rfl⟩ := hπ b
    rw [h_loc_5765]
    intro L _ _ u y hy
    obtain ⟨ψ, h_ne_zero_614, h_loc_13337⟩ := hψ L u y hy
    rw [← h_ne_zero_614]
    exact hb L ψ (by rw [h_loc_13337]; exact (E.exact _).2 ⟨_, rfl⟩)
  obtain ⟨n, c, h, j, hch, hz⟩ := uniform_bound_on_compact_flats T (E.proj P)
  choose z hz using hz
  have wed_100 : ∀ i, ∃ v : Fin t → (Localization.Away (h i))ˣ, Nontrivial (Localization.Away (h i)) →
      E.map (IsScalarTower.toAlgHom k _ (Localization.Away (h i))) P = E.witt_transform_of_linear_independent (.ofMul v) := by
    intro i
    by_cases hn : Nontrivial (Localization.Away (h i))
    · haveI := hn
      obtain ⟨v, wed_100⟩ := vanishing_of_field_points E P dif_105 (h i) (by rw [E.proj_map]; exact hz i)
      exact ⟨v, fun _ => wed_100⟩
    · exact ⟨fun _ => 1, fun h' => absurd h' hn⟩
  choose v wed_100 using wed_100
  choose a ha using fun i m => coordinate_transition_compatible (C := Localization.Away (h i)) (h i) ((v i m : Localization.Away (h i)))
  choose a' ha' using fun i m => coordinate_transition_compatible (C := Localization.Away (h i)) (h i)
    (((v i m)⁻¹ : (Localization.Away (h i))ˣ) : Localization.Away (h i))
  obtain ⟨T₀, hT₀⟩ := exists_finite_scalar_test π hπ (Finset.univ.image c ∪ Finset.univ.image h ∪
    Finset.univ.biUnion fun i => Finset.univ.image (a i) ∪ Finset.univ.image (a' i))
  refine ⟨T₀, fun L _ _ O hO u y hy h_mem_1530 m => ?_⟩
  obtain ⟨ψ, h_ne_zero_614, h_loc_13337⟩ := hψ L u y hy
  have hF := hT₀ L O hO ψ (fun l => by rw [h_ne_zero_614, aeval_X]; exact h_mem_1530 l)
  have hc : ∀ i, ψ (c i) ∈ O := fun i => hF _ (by simp)
  have hh : ∀ i, ψ (h i) ∈ O := fun i => hF _ (by simp)
  have hai : ∀ i m, ψ (a i m) ∈ O ∧ ψ (a' i m) ∈ O := fun i m =>
    ⟨hF _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)),
     hF _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩))⟩
  obtain ⟨i, mul_vec_mem_kernel, h_arg_2536⟩ := exists_unit_of_dot_product_eq_one O hc hh (by simpa using congrArg ψ hch)
  let ψ' : Localization.Away (h i) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (h i)) (h i) (f := ψ) (isUnit_iff_ne_zero.2 mul_vec_mem_kernel)
  have hcomp : ∀ b, ψ' (algebraMap _ (Localization.Away (h i)) b) = ψ b := fun b => by
    simp [ψ', IsLocalization.Away.lift_eq]
  haveI : Nontrivial (Localization.Away (h i)) := ψ'.toRingHom.domain_nontrivial
  have hu : E.witt_transform_of_linear_independent (.ofMul u) = E.map ψ' (E.witt_transform_of_linear_independent (.ofMul (v i))) := by
    rw [← wed_100 i ‹_›, E.map_map, ← h_loc_13337,
      show ψ'.comp (IsScalarTower.toAlgHom k _ (Localization.Away (h i))) = ψ from AlgHom.ext fun b => hcomp b]
  rw [E.map_units_compatibility] at hu
  have hum := congrFun (Additive.ofMul.injective (E.algebra_map_injective hu)) m
  have hv1 : ψ' (v i m : Localization.Away (h i)) ∈ O := ha i m L O ψ'.toRingHom
    (by simpa [hcomp] using (hai i m).1) (by simpa [hcomp] using h_arg_2536)
  have polynomial_span_condition_holds : ψ' (((v i m)⁻¹ : (Localization.Away (h i))ˣ) : Localization.Away (h i)) ∈ O :=
    ha' i m L O ψ'.toRingHom (by simpa [hcomp] using (hai i m).2) (by simpa [hcomp] using h_arg_2536)
  refine ⟨?_, ?_⟩
  · rw [hum]
    exact hv1
  · rw [← Units.val_inv_eq_inv_val, hum, Units.coe_map_inv]
    exact polynomial_span_condition_holds

end additive_model_transfer
end Corollaries_1.LogCotangent_1
