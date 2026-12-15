import P.IdealComapInvEqMap_M18127
import P.CompatiblePairingCone_M38855

noncomputable section

open CategoryTheory AlgebraicGeometry w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.IdealLocus

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}}

theorem affine_chart_factorization {Y : ProjectiveImageCriterion k K} (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι b = η)
    (h_loc_8341 : ∀ b c (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.exists_chart_for_parameter_fiber b) ∉ q.asIdeal)
    (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.exists_chart_for_parameter_fiber b ≤ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c)).toRingHom) ≫ ι b =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_right : Y.exists_chart_for_parameter_fiber c ≤ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c)).toRingHom) ≫ ι c := by
  have := hopen c
  have hs : Y.x b / Y.x c ∈ Y.exists_chart_for_parameter_fiber c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hh : Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c).val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.exists_chart_for_parameter_fiber b ≤ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c)).toRingHom) ≫ ι b = η := by
    rw [← Category.assoc, ← Spec.map_comp, ← hη b]
    rfl
  have hr : ∀ Q, ∃ q, (ι c).base q = (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
      (le_sup_left : Y.exists_chart_for_parameter_fiber b ≤ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c)).toRingHom) ≫ ι b).base Q := by
    intro Q
    have hu : (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.exists_chart_for_parameter_fiber b) ∉
        (PrimeSpectrum.comap (Subalgebra.inclusion
          (le_sup_left : Y.exists_chart_for_parameter_fiber b ≤ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c)).toRingHom Q).asIdeal := by
      intro hmem
      have h_loc_11548 : Subalgebra.inclusion (le_sup_left : Y.exists_chart_for_parameter_fiber b ≤ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ ∈ Q.asIdeal := hmem
      have bounded_field_representation_one : Subalgebra.inclusion (le_sup_left : Y.exists_chart_for_parameter_fiber b ≤ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ *
          (⟨Y.x b / Y.x c, (le_sup_right : Y.exists_chart_for_parameter_fiber c ≤ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c) hs⟩ :
            ↥(Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c)) = 1 := by
        apply Subtype.ext
        have := Y.x_ne b
        have := Y.x_ne c
        simp only [Subalgebra.coe_inclusion, Subalgebra.coe_mul, Subalgebra.coe_one]
        field_simp
      exact Q.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h_loc_11548 (isUnit_iff_exists_inv.mpr ⟨_, bounded_field_representation_one⟩))
    obtain ⟨q', hq'⟩ := (h_loc_8341 b c _).mpr hu
    exact ⟨q', hq'⟩
  obtain ⟨hAB, h_loc_5482⟩ := generic_point_factorization (A := Y.exists_chart_for_parameter_fiber c) (B := Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c) (ι c) η (hη c)
    _ hh hr
  exact h_loc_5482

theorem generic_point_chart_compatibility_1 {Y : ProjectiveImageCriterion k K} (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι b = η)
    (h_loc_8341 : ∀ b c (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.exists_chart_for_parameter_fiber b) ∉ q.asIdeal)
    (J : X.IdealSheafData) (b c : Fin (Y.M + 1)) (a : Y.exists_chart_for_parameter_fiber b) (ha : a ∈ chart_vanishing_ideal_1 J (ι b)) :
    ∃ (e : ℕ) (a' : Y.exists_chart_for_parameter_fiber c), a' ∈ chart_vanishing_ideal_1 J (ι c) ∧ (a' : K) = a * (Y.x b / Y.x c) ^ e := by
  have h := congrArg (fun φ => chart_vanishing_ideal_1 J φ) (affine_chart_factorization ι hopen η hη h_loc_8341 b c)
  simp only [chart_vanishing_ideal_base_change] at h
  have hz : Subalgebra.inclusion (le_sup_left : Y.exists_chart_for_parameter_fiber b ≤ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c) a ∈
      (chart_vanishing_ideal_1 J (ι c)).map (Subalgebra.inclusion
        (le_sup_right : Y.exists_chart_for_parameter_fiber c ≤ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c)).toRingHom := by
    rw [← h]
    exact Ideal.mem_map_of_mem _ ha
  have hs : Y.x b / Y.x c ∈ Y.exists_chart_for_parameter_fiber c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hB : ∀ y ∈ Y.exists_chart_for_parameter_fiber b ⊔ Y.exists_chart_for_parameter_fiber c, ∃ n : ℕ,
      ((⟨Y.x b / Y.x c, hs⟩ : Y.exists_chart_for_parameter_fiber c) : K) ^ n * y ∈ Y.exists_chart_for_parameter_fiber c := by
    intro y hy
    rw [sup_comm] at hy
    exact exists_pow_ratio_mul_mem_chart Y c b y hy
  obtain ⟨n, a', ha', he⟩ := exists_power_mul_mem_ideal le_sup_right ⟨_, hs⟩ hB
    (chart_vanishing_ideal_1 J (ι c)) hz
  refine ⟨n, a', ha', ?_⟩
  rw [← he]
  simp only [Subalgebra.coe_inclusion]
  ring

end w_arith.Hyperbolic_1.IdealLocus
