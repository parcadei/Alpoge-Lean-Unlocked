import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M40155

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel

open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace base_condition_holds_3

theorem ring_map_comp_compatible {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : FixedPairDecomposition R g) (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [FixedPairDecomposition.map, FixedPairDecomposition.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem map_coefficient {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : FixedPairDecomposition R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

theorem is_unit_nat_cast_subalgebra {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S.toSubring) := by
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem : (n : K)⁻¹ ∈ S.toSubring := by
    rw [Subalgebra.mem_toSubring]
    have h : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [h]
    exact S.algebraMap_mem _
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [hK]

theorem is_unit_nat_of_small {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : S) := by
  have h := (Ne.isUnit (Nat.cast_ne_zero.2 hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ S)
  simpa using h

theorem eventually_eq_of_germ_eq {f h : ℂ → ℂ}
    (H : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (h : Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = h t :=
  Filter.Germ.coe_eq.1 H

theorem exists_punctured_ball_of_eventually {p : ℂ → Prop} (H : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p t) :
    ∃ r > (0 : ℝ), ∀ t ∈ ball (0 : ℂ) r \ {0}, p t := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 H)
  exact ⟨r, hr, fun t ht => h t ht.1 ht.2⟩

theorem ring_hom_ext_of_adjoin_eq_top {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
    {t : Set R} (ht : Algebra.adjoin ℚ t = ⊤) (φ₁ φ₂ : R →+* B) (h : ∀ a ∈ t, φ₁ a = φ₂ a) :
    φ₁ = φ₂ := by
  have H := AlgHom.ext_of_adjoin_eq_top ht (φ₁ := φ₁.toRatAlgHom) (φ₂ := φ₂.toRatAlgHom) h
  ext x
  exact DFunLike.congr_fun H x

end base_condition_holds_3

theorem base_condition_holds_3 : meromorphic_valuation_of_comparison := by
  intro cells core_condition_12 reps descend G g N e R _ _ _ C ρ ρ' D Φ hg hN hC h_loc_3500 hD h_exists_127 hiso
  classical
  have local_basis_condition := cells.specializes_to_endomorphism_polynomial.core_identity_2
  have product_locus_dimension_bound_1 := cells.specializes_to_endomorphism_polynomial.generate
  have intermediate_field_matrix_condition_8 := cells.specializes_to_endomorphism_polynomial.submodule_eq_2
  have h_loc_18716 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_loc_18421 := (local_basis_condition G.O g D hD).2.2.2.2.2.1 G.K G.O.subtype
  have h_loc_7527 : (D.map G.O.subtype).theta_value_entry_nonvanishing := h_loc_18421.1
  have h_loc_4957 : (D.map G.O.subtype).RelatedMatrixImages := h_loc_18421.2.2.1 h_exists_127
  obtain ⟨T, hT⟩ := descend G.K g (C.map ρ') (D.map G.O.subtype) (G.s ^ e) Φ hg hiso h_loc_4957.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (bounded_standard_monomials g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
  let S : Subalgebra ℚ G.K := (⊤ : Subalgebra ℚ R).map ρ'.toRatAlgHom ⊔
    Algebra.adjoin ℚ (extra : Set G.K)
  have h_loc_5273 : S.FG := (Subalgebra.FG.map _ ⟨t, ht⟩).sup (Subalgebra.fg_adjoin_finset _)
  have h_mem_1920 : ∀ a, ρ' a ∈ S := fun a =>
    (le_sup_left : _ ≤ S) (Subalgebra.mem_map.2 ⟨a, Algebra.mem_top, rfl⟩)
  have hex : ∀ x ∈ extra, x ∈ S := fun x hx =>
    (le_sup_right : _ ≤ S) (Algebra.subset_adjoin (Finset.mem_coe.2 hx))
  have hsS : (G.s : G.K) ∈ S := hex _ (by simp [extra])
  have h_loc_20718 : ((G.s⁻¹ : G.Kˣ) : G.K) ∈ S := hex _ (by simp [extra])
  let ιS : S →+* G.K := (S.val : S →+* G.K)
  have h_inj_90 : Function.Injective ιS := Subtype.val_injective
  let h_loc_16305 : R →+* S := ρ'.codRestrict S h_mem_1920
  have h_loc_2492 : ιS.comp h_loc_16305 = ρ' := by ext x; rfl
  let complex_transform : Sˣ := ⟨⟨G.s, hsS⟩, ⟨_, h_loc_20718⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let μ₀ : Sˣ := complex_transform ^ e
  have h_loc_13615 : Units.map (ιS : S →* G.K) complex_transform = G.s := Units.ext rfl
  have hμ₀ : ιS (μ₀ : S) = ((G.s ^ e : G.Kˣ) : G.K) := by
    rw [← h_loc_13615, ← map_zpow]
    rfl
  let C₀ : FixedPairDecomposition S g := C.map h_loc_16305
  have h_loc_21256 : C₀.theta_value_entry_nonvanishing := ((local_basis_condition R g C hC).2.2.2.2.2.1 S h_loc_16305).1
  have h_loc_131 : C₀.map ιS = C.map ρ' := by
    simp only [C₀, base_condition_holds_3.ring_map_comp_compatible, h_loc_2492]
  have h_mem_1053 : ∀ j w, (D.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (product_locus_dimension_bound_1 G.K S.toSubring g (D.map G.O.subtype) hg
      (base_condition_holds_3.is_unit_nat_cast_subalgebra S _ h_loc_18716) h_loc_7527).2 h_loc_4957 ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨D₀, h_arg_11691, h_arg_12450, -, -⟩ := (local_basis_condition G.K g (D.map G.O.subtype) h_loc_7527).2.2.2.2.2.2 S ιS h_inj_90
    (fun j w => ⟨⟨_, h_mem_1053 j w⟩, rfl⟩)
  obtain ⟨Φ₀, h_mem_2415⟩ := hT S ιS C₀ D₀ μ₀ h_inj_90
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (base_condition_holds_3.is_unit_nat_of_small S _ h_loc_18716) h_loc_21256 h_arg_11691 h_loc_131 h_arg_12450 hμ₀
  obtain ⟨r₀, hr₀, E, hE⟩ := reps G S h_loc_5273
  have h_loc_18476 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (∀ a ∈ t, E u (h_loc_16305 a) = ρ (u ^ N) a) ∧ E u (complex_transform : S) = u := by
    refine Filter.Eventually.and ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_
    · refine base_condition_holds_3.eventually_eq_of_germ_eq ?_
      rw [← (hE (h_loc_16305 a)).2.1]
      exact h_loc_3500 a
    · refine base_condition_holds_3.eventually_eq_of_germ_eq ?_
      rw [← (hE (complex_transform : S)).2.1]
      exact G.coord
  obtain ⟨r₁, hr₁, hr₁'⟩ := base_condition_holds_3.exists_punctured_ball_of_eventually h_loc_18476
  have hlo_102 : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, C₀.map (E u) = C.map (ρ (u ^ N)) := by
    intro u hu
    have hu' : u ∈ ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    have hh : (E u).comp h_loc_16305 = ρ (u ^ N) :=
      base_condition_holds_3.ring_hom_ext_of_adjoin_eq_top ht _ _ fun a ha => (hr₁' u hu').1 a ha
    simp only [C₀, base_condition_holds_3.ring_map_comp_compatible, hh]
  have finite_family_of_valuation_bound : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, E u (complex_transform : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  set r := min r₀ r₁
  have h_loc_24420 : 0 < r := lt_min hr₀ hr₁
  have hball : ball (0 : ℂ) r ⊆ ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _)
  let h_loc_902 := fun u : ℂ => ((intermediate_field_matrix_condition_8 S).2 μ₀).2 Φ₀ h_mem_2415.1 |>.2.2.1 ℂ (E u)
  let C' : ℂ → FixedPairDecomposition ℂ g := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (h_loc_902 u).choose
  have h_loc_11985 : D₀.card_mul_error_le = D.card_mul_error_le := congrArg FixedPairDecomposition.card_mul_error_le h_arg_12450
  have h_ne_zero_817 : ∀ j w, ((D₀.c j w : S) : G.K) = ((D.c j w : G.O) : G.K) := fun j w =>
    congrArg (fun K => FixedPairDecomposition.c K j w) h_arg_12450
  refine ⟨C', ⟨hN, r, h_loc_24420, ?_, ?_, Ψ, ?_, ?_⟩, by simp [C']⟩
  · intro j w
    have hmem : (D₀.c j w : S).1 ∈ G.O := by rw [h_ne_zero_817]; exact (D.c j w).2
    refine (((hE (D₀.c j w)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte, base_condition_holds_3.map_coefficient, Function.update_self]
      exact congrArg G.ev (Subtype.ext (h_ne_zero_817 j w).symm)
    · simp only [C', hu, ↓reduceIte, base_condition_holds_3.map_coefficient, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte]
      exact ⟨trivial, ((local_basis_condition G.O g D hD).2.2.2.2.2.1 ℂ G.ev).1⟩
    · simp only [C', hu, ↓reduceIte]
      exact ⟨h_loc_11985, ((local_basis_condition S g D₀ h_arg_11691).2.2.2.2.2.1 ℂ (E u)).1⟩
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    rw [← hlo_102 u hu]
    show ((h_loc_902 u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(h_loc_902 u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (h_loc_902 u).choose_spec
    have H := ((local_basis_condition S g C₀ h_loc_21256).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 D₀ μ₀ Φ₀ (h_loc_902 u).choose h_arg_11691 h_mem_2415
      hspec.1 hspec.2
    have h_loc_6669 : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) complex_transform = u := Units.ext (finite_family_of_valuation_bound u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, C', u.ne_zero, ↓reduceIte]
    generalize (h_loc_902 u).choose = h_arg_14328 at H ⊢
    rw [h_loc_6669, hlo_102 u hu'] at H
    exact H

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
