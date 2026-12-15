import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace valued_subfield_property_3

open IsLocalRing Polynomial IntermediateField

variable {M : ProjectiveImageCriterion} (Γ : DifferentialMatrixModel M)

theorem residue_eq_zero_iff_valuation_lt_one_1 (hC : boundedness_dedekind_hypothesis) (f : Γ.V) : Γ.ρ f = 0 ↔ Γ.V.valuation f.1 < 1 :=
  (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.exists_theta_mem_mul_with_smul_identity).1 f

theorem valuation_lt_one_iff_mem_maximal_ideal_2 (hC : boundedness_dedekind_hypothesis) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ maximalIdeal M.O := by
  rw [← residue_eq_zero_iff_valuation_lt_one_1 Γ hC ⟨_, Γ.base a⟩, Γ.const, map_eq_zero_iff _ (algebraMap M.extended_coordinate_values Γ.L).injective,
    residue_eq_zero_iff]

theorem algebra_map_mem_valuation_iff_1 (hC : boundedness_dedekind_hypothesis) (a : M.F) :
    algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range := by
  constructor
  · intro ha
    rcases ValuationRing.isInteger_or_isInteger M.O a with h | h
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, hb⟩
    · obtain ⟨b, hb⟩ := h
      by_cases hu : IsUnit b
      · refine ⟨(hu.unit⁻¹ : M.Oˣ), ?_⟩
        have hb' : algebraMap M.O M.F b = a⁻¹ := hb
        rw [← inv_inv a, ← hb', map_units_inv]
        rfl
      · have hm : b ∈ maximalIdeal M.O := hu
        have hlt := (valuation_lt_one_iff_mem_maximal_ideal_2 Γ hC b).2 hm
        have hb' : algebraMap M.O M.K b = (algebraMap M.F M.K a)⁻¹ := by
          rw [IsScalarTower.algebraMap_apply M.O M.F M.K, show algebraMap M.O M.F b = a⁻¹ from hb,
            map_inv₀]
        by_cases ha0 : a = 0
        · exact ⟨0, by simp [ha0]⟩
        exfalso
        have eva_108 : algebraMap M.F M.K a ≠ 0 := by simpa using ha0
        have h1 : Γ.V.valuation (algebraMap M.F M.K a) *
            Γ.V.valuation (algebraMap M.O M.K b) = 1 := by
          rw [← map_mul, hb', mul_inv_cancel₀ eva_108, map_one]
        have hle := (Γ.V.valuation_le_one_iff _).2 ha
        have : Γ.V.valuation (algebraMap M.F M.K a) * Γ.V.valuation (algebraMap M.O M.K b) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt
        exact absurd h1 (ne_of_lt this)
  · rintro ⟨b, rfl⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact Γ.base b


section AnalyticLocalSection

variable {C : Subalgebra M.O M.K} (h_loc_16063 : (C : Set M.K) ⊆ Γ.V)

def exists_adjoin_lift : C →+* Γ.V where
  toFun c := ⟨c.1, h_loc_16063 c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def pol_102 : Ideal C := (maximalIdeal Γ.V).comap (exists_adjoin_lift Γ h_loc_16063)

instance : (pol_102 Γ h_loc_16063).IsPrime := Ideal.comap_isPrime _ _

theorem mem_jacobian_system_iff (c : C) : c ∈ pol_102 Γ h_loc_16063 ↔ Γ.V.valuation c.1 < 1 :=
  Γ.V.valuation_lt_one_iff (exists_adjoin_lift Γ h_loc_16063 c)

theorem specialization_zero_iff (hC : boundedness_dedekind_hypothesis) (c : C) :
    Γ.ρ (exists_adjoin_lift Γ h_loc_16063 c) = 0 ↔ c ∈ pol_102 Γ h_loc_16063 := by
  rw [residue_eq_zero_iff_valuation_lt_one_1 Γ hC, mem_jacobian_system_iff]
  rfl

theorem residue_adjoin_lift_aeval {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (exists_adjoin_lift Γ h_loc_16063 (aeval (⟨w, hw⟩ : C) g)) = aeval (Γ.ρ z) (g.map (residue M.O)) := by
  have h := Polynomial.ringHom_ext
    (f := (Γ.ρ.comp (exists_adjoin_lift Γ h_loc_16063)).comp (aeval (⟨w, hw⟩ : C)).toRingHom)
    (g := (aeval (Γ.ρ z)).toRingHom.comp (mapRingHom (residue M.O))) (fun a => ?_) ?_
  · exact DFunLike.congr_fun h g
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
      coe_mapRingHom, map_C]
    exact Γ.const a
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
      coe_mapRingHom, map_X]
    exact congrArg Γ.ρ (Subtype.ext hz.symm)

theorem is_unit_residue_prime_compl (hC : boundedness_dedekind_hypothesis) (s : (pol_102 Γ h_loc_16063).primeCompl) :
    IsUnit ((Γ.ρ.comp (exists_adjoin_lift Γ h_loc_16063)) s) :=
  isUnit_iff_ne_zero.2 fun h => s.2 ((specialization_zero_iff Γ h_loc_16063 hC s).1 h)

def dist_le_of_rare_residue_error (hC : boundedness_dedekind_hypothesis) : Localization.AtPrime (pol_102 Γ h_loc_16063) →+* Γ.L :=
  IsLocalization.lift (M := (pol_102 Γ h_loc_16063).primeCompl) (is_unit_residue_prime_compl Γ h_loc_16063 hC)

theorem localization_map_mk_mul (hC : boundedness_dedekind_hypothesis) (c : C) (s : (pol_102 Γ h_loc_16063).primeCompl) :
    Γ.ρ (exists_adjoin_lift Γ h_loc_16063 c) =
      Γ.ρ (exists_adjoin_lift Γ h_loc_16063 s) * dist_le_of_rare_residue_error Γ h_loc_16063 hC (IsLocalization.mk' _ c s) := by
  unfold dist_le_of_rare_residue_error
  exact (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (pol_102 Γ h_loc_16063))
    (is_unit_residue_prime_compl Γ h_loc_16063 hC) c _ s).1 rfl

theorem is_local_hom_specialization (hC : boundedness_dedekind_hypothesis) : IsLocalHom (dist_le_of_rare_residue_error Γ h_loc_16063 hC) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (pol_102 Γ h_loc_16063).primeCompl x
  dsimp only at hx
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hc
  have h := localization_map_mk_mul Γ h_loc_16063 hC c s
  rw [(specialization_zero_iff Γ h_loc_16063 hC c).2 hc] at h
  have hs : Γ.ρ (exists_adjoin_lift Γ h_loc_16063 s) ≠ 0 := fun h0 => s.2 ((specialization_zero_iff Γ h_loc_16063 hC s).1 h0)
  exact hx.ne_zero ((mul_eq_zero.1 h.symm).resolve_left hs)

def exists_residue_specialization (hC : boundedness_dedekind_hypothesis) : (pol_102 Γ h_loc_16063).ResidueField →+* Γ.L :=
  haveI := is_local_hom_specialization Γ h_loc_16063 hC
  IsLocalRing.ResidueField.lift (dist_le_of_rare_residue_error Γ h_loc_16063 hC)

theorem specialization_residue_eq (hC : boundedness_dedekind_hypothesis) (x : Localization.AtPrime (pol_102 Γ h_loc_16063)) :
    exists_residue_specialization Γ h_loc_16063 hC (residue _ x) = dist_le_of_rare_residue_error Γ h_loc_16063 hC x := by
  have := is_local_hom_specialization Γ h_loc_16063 hC
  exact IsLocalRing.ResidueField.lift_residue_apply _ _

theorem residue_specialization_surjective_1 (hC : boundedness_dedekind_hypothesis)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) :
    Function.Surjective (exists_residue_specialization Γ h_loc_16063 hC) := by
  intro y
  obtain ⟨f, rfl⟩ := Γ.exists_theta_mem_mul_with_smul_identity y
  obtain ⟨s, hs, wed_100, finite_place_sum_of_projective_image⟩ := hloc f.1 f.2
  have commuting_matrix_polynomial_relation : (⟨s, hs⟩ : C) ∈ (pol_102 Γ h_loc_16063).primeCompl := by
    show ¬ _ ∈ pol_102 Γ h_loc_16063
    rw [mem_jacobian_system_iff]
    simp [wed_100]
  refine ⟨residue _ (IsLocalization.mk' _ (⟨s * f.1, finite_place_sum_of_projective_image⟩ : C) ⟨⟨s, hs⟩, commuting_matrix_polynomial_relation⟩), ?_⟩
  rw [specialization_residue_eq]
  have h := localization_map_mk_mul Γ h_loc_16063 hC ⟨s * f.1, finite_place_sum_of_projective_image⟩ ⟨⟨s, hs⟩, commuting_matrix_polynomial_relation⟩
  have h2 : exists_adjoin_lift Γ h_loc_16063 ⟨s * f.1, finite_place_sum_of_projective_image⟩ = exists_adjoin_lift Γ h_loc_16063 ⟨s, hs⟩ * f := rfl
  have hs0 : Γ.ρ (exists_adjoin_lift Γ h_loc_16063 ⟨s, hs⟩) ≠ 0 := fun h0 => commuting_matrix_polynomial_relation ((specialization_zero_iff Γ h_loc_16063 hC _).1 h0)
  rw [h2, map_mul] at h
  exact (mul_left_cancel₀ hs0 h).symm

end AnalyticLocalSection


section Finite

variable {C : Subalgebra M.O M.K} (h_loc_16063 : (C : Set M.K) ⊆ Γ.V)

theorem lift_aeval_mem_simple_extension {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (exists_adjoin_lift Γ h_loc_16063 (aeval (⟨w, hw⟩ : C) g)) ∈ M.extended_coordinate_values⟮Γ.ρ z⟯ := by
  rw [residue_adjoin_lift_aeval Γ h_loc_16063 hw z hz]
  exact IntermediateField.algebra_adjoin_le_adjoin M.extended_coordinate_values _ (aeval_mem_adjoin_singleton M.extended_coordinate_values _)

set_option maxHeartbeats 800000 in
include h_loc_16063 in
theorem exists_finite_generators_affine_image (hC : boundedness_dedekind_hypothesis) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) (z : Γ.V) (hz : z.1 = w) :
    FiniteDimensional M.extended_coordinate_values⟮Γ.ρ z⟯ Γ.L := by
  classical
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := pol_102 Γ h_loc_16063
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hfin : Module.Finite p'.ResidueField q.ResidueField := inferInstance
  have mem_adjoint_orbit_approximation_1 : ∀ g : M.O[X], exists_residue_specialization Γ h_loc_16063 hC (algebraMap M.O[X] q.ResidueField g) ∈ M.extended_coordinate_values⟮Γ.ρ z⟯ := by
    intro g
    change exists_residue_specialization Γ h_loc_16063 hC (residue _ (algebraMap C (Localization.AtPrime q)
      (aeval (⟨w, hw⟩ : C) g))) ∈ _
    rw [specialization_residue_eq]
    unfold dist_le_of_rare_residue_error
    rw [IsLocalization.lift_eq]
    exact lift_aeval_mem_simple_extension Γ h_loc_16063 hw z hz g
  have hg' : ∀ g : M.O[X], exists_residue_specialization Γ h_loc_16063 hC (algebraMap p'.ResidueField q.ResidueField
      (residue _ (algebraMap M.O[X] (Localization.AtPrime p') g))) ∈ M.extended_coordinate_values⟮Γ.ρ z⟯ := by
    intro g
    have e : residue (Localization.AtPrime p') (algebraMap M.O[X] _ g) =
      algebraMap M.O[X] p'.ResidueField g := rfl
    rw [e, ← IsScalarTower.algebraMap_apply]
    exact mem_adjoint_orbit_approximation_1 g
  have hbase : ∀ a : p'.ResidueField,
      exists_residue_specialization Γ h_loc_16063 hC (algebraMap p'.ResidueField q.ResidueField a) ∈ M.extended_coordinate_values⟮Γ.ρ z⟯ := by
    intro a
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p'.primeCompl x
    dsimp only
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime p') g s
    have hs : residue (Localization.AtPrime p') (algebraMap M.O[X] _ (s : M.O[X])) ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact IsLocalization.map_units _ s
    have heq : residue _ (IsLocalization.mk' (Localization.AtPrime p') g s) =
        residue _ (algebraMap M.O[X] (Localization.AtPrime p') g) /
          residue _ (algebraMap M.O[X] (Localization.AtPrime p') (s : M.O[X])) := by
      rw [eq_div_iff hs, ← map_mul, hspec]
    rw [heq, map_div₀, map_div₀]
    exact div_mem (hg' g) (hg' s)
  obtain ⟨T, hT⟩ := hfin.fg_top
  refine Module.Finite.of_fg_top ⟨T.image (exists_residue_specialization Γ h_loc_16063 hC), ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨r, rfl⟩ := residue_specialization_surjective_1 Γ h_loc_16063 hC hloc y
  have hr : r ∈ Submodule.span p'.ResidueField (T : Set q.ResidueField) := hT ▸ Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rw [Finset.coe_image]
    exact ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : exists_residue_specialization Γ h_loc_16063 hC (a • x) =
        exists_residue_specialization Γ h_loc_16063 hC (algebraMap p'.ResidueField q.ResidueField a) * exists_residue_specialization Γ h_loc_16063 hC x := by
      rw [← map_mul, ← Algebra.smul_def a x]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hbase a⟩ : M.extended_coordinate_values⟮Γ.ρ z⟯) hx

end Finite

section Gen

variable {C : Subalgebra M.O M.K} (h_loc_16063 : (C : Set M.K) ⊆ Γ.V)

include h_loc_16063 in
theorem valuation_aeval_lt_one_iff_mem_span (hC : boundedness_dedekind_hypothesis) {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.extended_coordinate_values (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) (g : M.O[X]) :
    Γ.V.valuation (aeval (⟨w, hw⟩ : C) g).1 < 1 ↔ g ∈ Ideal.span {Polynomial.C π} := by
  rw [← mem_jacobian_system_iff Γ h_loc_16063, ← specialization_zero_iff Γ h_loc_16063 hC, residue_adjoin_lift_aeval Γ h_loc_16063 hw z hz,
    Ideal.mem_span_singleton, Polynomial.C_dvd_iff_dvd_coeff]
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  constructor
  · intro h n
    have h0 : g.map (residue M.O) = 0 := (transcendental_iff.1 ht) _ h
    have := congrArg (fun p => Polynomial.coeff p n) h0
    simp only [coeff_map, coeff_zero, residue_eq_zero_iff, hm] at this
    exact Ideal.mem_span_singleton.1 this
  · intro h
    have h0 : g.map (residue M.O) = 0 := by
      ext n
      rw [coeff_map, coeff_zero, residue_eq_zero_iff, hm]
      exact Ideal.mem_span_singleton.2 (h n)
    rw [h0, map_zero]

include h_loc_16063 in
theorem localized_maximal_ideal_description (hC : boundedness_dedekind_hypothesis) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.extended_coordinate_values (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    maximalIdeal (Localization.AtPrime (pol_102 Γ h_loc_16063)) =
      Ideal.span {algebraMap C (Localization.AtPrime (pol_102 Γ h_loc_16063)) (algebraMap M.O C π)} := by
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := pol_102 Γ h_loc_16063
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hu : Algebra.IsUnramifiedAt M.O[X] q := inferInstance
  have h := ((Algebra.isUnramifiedAt_iff_map_eq M.O[X] p' q).1 hu).2
  have hp' : p' = Ideal.span {Polynomial.C π} := by
    ext g
    rw [← valuation_aeval_lt_one_iff_mem_span Γ h_loc_16063 hC hw z hz ht hπ g, ← mem_jacobian_system_iff Γ h_loc_16063]
    rfl
  rw [← h, hp', Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply M.O[X] C]
  congr 3
  exact aeval_C _ _

end Gen


section Local

variable {C : Subalgebra M.O M.K} (h_loc_16063 : (C : Set M.K) ⊆ Γ.V)

theorem valuation_prime_compl_eq_one (s : (pol_102 Γ h_loc_16063).primeCompl) : Γ.V.valuation (s : C).1 = 1 :=
  le_antisymm ((Γ.V.valuation_le_one_iff _).2 (h_loc_16063 (s : C).2))
    (not_lt.1 fun h => s.2 ((mem_jacobian_system_iff Γ h_loc_16063 _).2 h))

theorem is_unit_map_prime_compl (s : (pol_102 Γ h_loc_16063).primeCompl) : IsUnit (algebraMap C M.K s) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have := valuation_prime_compl_eq_one Γ h_loc_16063 s
  rw [show (s : C).1 = 0 from h, map_zero] at this
  exact zero_ne_one this

def exists_map_of_aeval_eq_zero_iff : Localization.AtPrime (pol_102 Γ h_loc_16063) →+* M.K :=
  IsLocalization.lift (M := (pol_102 Γ h_loc_16063).primeCompl) (is_unit_map_prime_compl Γ h_loc_16063)

theorem localization_image_mul_den (c : C) (s : (pol_102 Γ h_loc_16063).primeCompl) :
    exists_map_of_aeval_eq_zero_iff Γ h_loc_16063 (IsLocalization.mk' _ c s) * (s : C).1 = c.1 := by
  unfold exists_map_of_aeval_eq_zero_iff
  have := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (pol_102 Γ h_loc_16063))
    (is_unit_map_prime_compl Γ h_loc_16063) c _ s).1 rfl
  rw [mul_comm]
  exact this.symm

theorem initial_term_algebra_map (c : C) : exists_map_of_aeval_eq_zero_iff Γ h_loc_16063 (algebraMap C _ c) = algebraMap C M.K c :=
  IsLocalization.lift_eq _ _

theorem valuation_localization_image_le_one (x : Localization.AtPrime (pol_102 Γ h_loc_16063)) : Γ.V.valuation (exists_map_of_aeval_eq_zero_iff Γ h_loc_16063 x) ≤ 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (pol_102 Γ h_loc_16063).primeCompl x
  dsimp only
  have h := congrArg Γ.V.valuation (localization_image_mul_den Γ h_loc_16063 c s)
  rw [map_mul, valuation_prime_compl_eq_one, mul_one] at h
  rw [h]
  exact (Γ.V.valuation_le_one_iff _).2 (h_loc_16063 c.2)

theorem valuation_lt_one_of_nonunit (x : Localization.AtPrime (pol_102 Γ h_loc_16063)) (hx : ¬ IsUnit x) :
    Γ.V.valuation (exists_map_of_aeval_eq_zero_iff Γ h_loc_16063 x) < 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (pol_102 Γ h_loc_16063).primeCompl x
  dsimp only at hx ⊢
  rw [IsLocalization.AtPrime.isUnit_mk'_iff] at hx
  have h := congrArg Γ.V.valuation (localization_image_mul_den Γ h_loc_16063 c s)
  rw [map_mul, valuation_prime_compl_eq_one, mul_one] at h
  rw [h]
  exact (mem_jacobian_system_iff Γ h_loc_16063 c).1 (not_not.1 hx)

theorem exists_initial_term_preimage [IsFractionRing C M.K] [ValuationRing (Localization.AtPrime (pol_102 Γ h_loc_16063))]
    (f : M.K) (hf : f ∈ Γ.V) : ∃ x, exists_map_of_aeval_eq_zero_iff Γ h_loc_16063 x = f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) f
  have analytic_polynomial_condition_of_special_linear : algebraMap C M.K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap C (Localization.AtPrime (pol_102 Γ h_loc_16063)) a)
    (algebraMap C _ b)
  · have h1 := congrArg (exists_map_of_aeval_eq_zero_iff Γ h_loc_16063) hc
    rw [map_mul, initial_term_algebra_map, initial_term_algebra_map] at h1
    have ha : algebraMap C M.K a ≠ 0 := by
      rintro h
      exact analytic_polynomial_condition_of_special_linear (by rw [← h1]; exact mul_eq_zero_of_left h _)
    have hc0 : exists_map_of_aeval_eq_zero_iff Γ h_loc_16063 c ≠ 0 := by
      rintro h
      exact analytic_polynomial_condition_of_special_linear (by rw [← h1]; exact mul_eq_zero_of_right _ h)
    by_cases hu : IsUnit c
    · refine ⟨((hu.unit⁻¹ : (Localization.AtPrime (pol_102 Γ h_loc_16063))ˣ) : _), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, ← h1]
      field_simp
    · exfalso
      have hlt := valuation_lt_one_of_nonunit Γ h_loc_16063 c hu
      have height_bound_prod : (algebraMap C M.K a / algebraMap C M.K b) * exists_map_of_aeval_eq_zero_iff Γ h_loc_16063 c = 1 := by
        rw [← h1]
        field_simp
      have := congrArg Γ.V.valuation height_bound_prod
      rw [map_mul, map_one] at this
      have hle := (Γ.V.valuation_le_one_iff _).2 hf
      exact absurd this (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt))
  · have h1 := congrArg (exists_map_of_aeval_eq_zero_iff Γ h_loc_16063) hc
    rw [map_mul, initial_term_algebra_map, initial_term_algebra_map] at h1
    exact ⟨c, by rw [← h1]; field_simp⟩

end Local


theorem algebra_map_ne_zero_of_ne_zero {a : M.O} (ha : a ≠ 0) : algebraMap M.O M.K a ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)

theorem configuration_map_normalization (hC : boundedness_dedekind_hypothesis) (h_le_1955 : dedekind_ideal_condition_5) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.exists_curve_derivation_bound) (h_mem_256 : (c.1 : Set M.K) ⊆ Γ.V) (z : Γ.V) (hz : z.1 = c.2)
    (ht : Transcendental M.extended_coordinate_values (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ IsNoetherianRing Γ.V ∧
      ∀ f ∈ Γ.V, Γ.V.valuation f < 1 → ∃ g ∈ Γ.V, f = algebraMap M.O M.K π * g := by
  obtain ⟨hfr, hw, het⟩ := M.atlas.exists_chart_for_parameter_fiber c hc
  have h_loc_7548 : IsNoetherianRing c.1 := (h_le_1955 M.O M.K c.1 c.2 (M.atlas.exists_chart_for_parameter_fiber c hc)).1
  let D := Localization.AtPrime (pol_102 Γ h_mem_256)
  have : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (pol_102 Γ h_mem_256).primeCompl D h_loc_7548
  have hmax := localized_maximal_ideal_description Γ h_mem_256 hC hw het z hz ht hπ
  have exc_101 : algebraMap c.1 D (algebraMap M.O c.1 π) ≠ 0 := by
    intro h
    have h' := IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors (pol_102 Γ h_mem_256))
      (h.trans (map_zero _).symm)
    exact algebra_map_ne_zero_of_ne_zero hπ.ne_zero (congrArg Subtype.val h')
  have exists_bounded_lattice_generators_1 : ¬ IsField D := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact exc_101
  have : ValuationRing D := ((IsDiscreteValuationRing.TFAE D exists_bounded_lattice_generators_1).out 5 2).1
    (⟨⟨_, hmax⟩⟩ : (maximalIdeal D).IsPrincipal)
  have hsurj := exists_initial_term_preimage Γ h_mem_256 (C := c.1)
  refine ⟨fun f hf => ?_, ?_, fun f hf hlt => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    obtain ⟨⟨c', s⟩, rfl⟩ := IsLocalization.mk'_surjective (pol_102 Γ h_mem_256).primeCompl x
    refine ⟨(s : c.1).1, (s : c.1).2, valuation_prime_compl_eq_one Γ h_mem_256 s, ?_⟩
    dsimp only
    rw [mul_comm, localization_image_mul_den]
    exact c'.2
  · let ψ : D →+* Γ.V := (exists_map_of_aeval_eq_zero_iff Γ h_mem_256).codRestrict Γ.V
      fun x => (Γ.V.valuation_le_one_iff _).1 (valuation_localization_image_le_one Γ h_mem_256 x)
    refine isNoetherianRing_of_surjective D Γ.V ψ fun f => ?_
    obtain ⟨x, hx⟩ := hsurj f.1 f.2
    exact ⟨x, Subtype.ext hx⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    have hx : ¬ IsUnit x := by
      intro hu
      have h1 : exists_map_of_aeval_eq_zero_iff Γ h_mem_256 x * exists_map_of_aeval_eq_zero_iff Γ h_mem_256 ((hu.unit⁻¹ : Dˣ) : D) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      have := congrArg Γ.V.valuation h1
      rw [map_mul, map_one] at this
      exact absurd this
        (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_localization_image_le_one Γ h_mem_256 _)) hlt))
    have hxm : x ∈ maximalIdeal D := (IsLocalRing.mem_maximalIdeal x).2 hx
    rw [hmax, Ideal.mem_span_singleton'] at hxm
    obtain ⟨y, rfl⟩ := hxm
    refine ⟨exists_map_of_aeval_eq_zero_iff Γ h_mem_256 y, (Γ.V.valuation_le_one_iff _).1 (valuation_localization_image_le_one Γ h_mem_256 y), ?_⟩
    rw [map_mul, initial_term_algebra_map, mul_comm, ← IsScalarTower.algebraMap_apply]

theorem coordinate_transcendental (z y : Γ.V) (ht : Transcendental M.extended_coordinate_values (Γ.ρ z))
    (h1 : FiniteDimensional M.extended_coordinate_values⟮Γ.ρ y⟯ Γ.L) : Transcendental M.extended_coordinate_values (Γ.ρ y) := by
  intro halg
  have h2 : FiniteDimensional M.extended_coordinate_values M.extended_coordinate_values⟮Γ.ρ y⟯ :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have h3 : FiniteDimensional M.extended_coordinate_values Γ.L := Module.Finite.trans M.extended_coordinate_values⟮Γ.ρ y⟯ Γ.L
  exact ht (Algebra.IsAlgebraic.isAlgebraic (Γ.ρ z))

end valued_subfield_property_3

theorem valued_subfield_property_3 : submodule_condition := by
  intro h_le_1955 _ hC M Γ
  obtain ⟨c, hc, h_mem_256, z, hz, ht⟩ := Γ.tangent_finrank_eq_trdeg_of_adjoin_eq_top
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  obtain ⟨hloc, h_loc_7548, hmax⟩ := valued_subfield_property_3.configuration_map_normalization Γ hC h_le_1955 hc h_mem_256 z hz ht hπ
  obtain ⟨-, hw, het⟩ := M.atlas.exists_chart_for_parameter_fiber c hc
  have h_mem_1101 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
  have hϖ : Γ.V.valuation (algebraMap M.O M.K π) < 1 := (valued_subfield_property_3.valuation_lt_one_iff_mem_maximal_ideal_2 Γ hC π).2 h_mem_1101
  let ϖ : Γ.V := ⟨_, Γ.base π⟩
  have h_ne_zero_1094 : ϖ ≠ 0 := fun h => valued_subfield_property_3.algebra_map_ne_zero_of_ne_zero hπ.ne_zero (congrArg Subtype.val h)
  have h_subset_68 : IsLocalRing.maximalIdeal Γ.V = Ideal.span {ϖ} := by
    ext f
    rw [Ideal.mem_span_singleton', ValuationSubring.valuation_lt_one_iff]
    constructor
    · intro h
      obtain ⟨g, hg, he⟩ := hmax f.1 f.2 h
      exact ⟨⟨g, hg⟩, Subtype.ext (by rw [he, mul_comm]; rfl)⟩
    · rintro ⟨g, rfl⟩
      change Γ.V.valuation (g.1 * ϖ.1) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Γ.V.valuation_le_one_iff _).2 g.2)) hϖ
  have h_loc_3646 : ¬ IsField Γ.V := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, h_subset_68, Ideal.span_singleton_eq_bot]
    exact h_ne_zero_1094
  have h_loc_6526 : IsDiscreteValuationRing Γ.V :=
    ((IsDiscreteValuationRing.TFAE Γ.V h_loc_3646).out 2 1).1
      (inferInstance : ValuationRing Γ.V)
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 h_subset_68
  have ten_101 : ∀ y : Γ.V, y ≠ 0 →
      ∃ n : ℕ, Γ.V.valuation y.1 = Γ.V.valuation (algebraMap M.O M.K π) ^ n := by
    intro y hy
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hirr
    refine ⟨n, ?_⟩
    have hy' : y.1 = ((u : Γ.V) : M.K) * (algebraMap M.O M.K π) ^ n := by
      rw [hu]
      simp [ϖ]
    rw [hy', map_mul, map_pow, Γ.V.valuation_unit u, one_mul]
  refine ⟨h_loc_6526, ⟨Γ.ρ z, ht, valued_subfield_property_3.exists_finite_generators_affine_image Γ h_mem_256 hC hw het hloc z hz⟩, fun f => ?_,
    valued_subfield_property_3.algebra_map_mem_valuation_iff_1 Γ hC, fun c' hc' h_mem_1999 => ?_⟩
  · by_cases eq_zero_of_rat_mul_integral : f = 0
    · exact ⟨0, by simp [eq_zero_of_rat_mul_integral]⟩
    rcases Γ.V.mem_or_inv_mem f with h | h
    · obtain ⟨n, hn⟩ := ten_101 ⟨f, h⟩ fun h0 => eq_zero_of_rat_mul_integral (congrArg Subtype.val h0)
      refine ⟨algebraMap M.O M.F π ^ n, ?_⟩
      rw [map_pow, ← IsScalarTower.algebraMap_apply, map_pow]
      exact hn
    · obtain ⟨n, hn⟩ := ten_101 ⟨f⁻¹, h⟩ fun h0 => eq_zero_of_rat_mul_integral (inv_eq_zero.1 (congrArg Subtype.val h0))
      refine ⟨(algebraMap M.O M.F π ^ n)⁻¹, ?_⟩
      rw [map_inv₀, map_pow, ← IsScalarTower.algebraMap_apply, map_inv₀, map_pow, ← inv_inv f,
        map_inv₀ Γ.V.valuation f⁻¹]
      exact congrArg _ hn
  · obtain ⟨-, hw', h_loc_21322⟩ := M.atlas.exists_chart_for_parameter_fiber c' hc'
    have hsep := M.atlas.separated Γ.V c' hc' c hc h_mem_1999 h_mem_256
    have h_loc_12753 : ∀ f ∈ Γ.V, ∃ s ∈ c'.1, Γ.V.valuation s = 1 ∧ s * f ∈ c'.1 := by
      intro f hf
      obtain ⟨t, mem_base_of_mem_dvr_localizations, hvt, htf⟩ := hloc f hf
      obtain ⟨s1, hs1, hv1, h_arg_8682⟩ := hsep _ htf
      obtain ⟨s2, det_eq_weight_two_minor, polynomial_span_condition_holds, h_arg_5784⟩ := hsep _ mem_base_of_mem_dvr_localizations
      refine ⟨s1 * (s2 * t), c'.1.mul_mem hs1 h_arg_5784, ?_, ?_⟩
      · rw [map_mul, map_mul, hv1, polynomial_span_condition_holds, hvt, one_mul, one_mul]
      · have e : s1 * (s2 * t) * f = s2 * (s1 * (t * f)) := by ring
        rw [e]
        exact c'.1.mul_mem det_eq_weight_two_minor h_arg_8682
    refine ⟨h_loc_12753, fun y hy => ?_⟩
    exact valued_subfield_property_3.coordinate_transcendental Γ z y ht (valued_subfield_property_3.exists_finite_generators_affine_image Γ h_mem_1999 hC hw' h_loc_21322 h_loc_12753 y hy)

end w_arith.SmoothCurve_1
