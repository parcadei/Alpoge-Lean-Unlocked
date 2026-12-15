import P.PadicComplexValuation_M12641
import P.WittCoordinateLift_M17593
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
open scoped Classical
theorem finite_representatives_eventually_eq {X : Type} {a : Germ root_coroot_span X} {f : ℕ → X} (h : a = f) : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a n = f n := h ▸ germ_representative_eventually_eq f
theorem ncard_eventual_representative_set {X : Type} [Nonempty X] {T : ℕ → Finset X} {e : ℕ} (h : ∀ᶠ n in root_coroot_span, (T n).card = e) :
    {x : Germ root_coroot_span X | ∀ᶠ n in root_coroot_span, exists_finite_level_representatives x n ∈ T n}.ncard = e := by
  obtain ⟨g, hg⟩ := (h.mono fun n h => show ∃ g : Fin e → X, g.Injective ∧ ∀ x, x ∈ T n ↔ ∃ i, x = g i from
    ⟨fun i => ((T n).equivFinOfCardEq h).symm i, Subtype.val_injective.comp (Equiv.injective _),
      fun x => ⟨fun m => ⟨(T n).equivFinOfCardEq h ⟨x, m⟩, by simp⟩, fun ⟨_, y⟩ => y ▸ Subtype.property _⟩⟩).choice
  have : {x : Germ root_coroot_span X | ∀ᶠ n in root_coroot_span, exists_finite_level_representatives x n ∈ T n} = Set.range fun i => ((fun n => g n i : ℕ → X) : Germ root_coroot_span X) := by
    ext x
    refine (eventually_congr (hg.mono fun n a => a.2 _)).trans (Ultrafilter.eventually_exists_iff.trans
      (exists_congr fun i => ?_))
    exact ⟨fun a => ((representative_germ_eq x).symm.trans (Germ.coe_eq.2 a)).symm, fun a => finite_representatives_eventually_eq a.symm⟩
  rw [this, Set.ncard_range_of_injective fun i j k => ((Germ.coe_eq.1 k).and hg).exists.elim fun n a => a.2.1 a.1]
  simp
theorem proportional_iff_eventually_proportional {x y : Fin 3 → Q} : (∃ c : Q, x = c • y) ↔ ∀ᶠ n in root_coroot_span, ∃ c : base_field, exi_110 n x = c • exi_110 n y := by
  refine ⟨fun ⟨c, e⟩ => (eventually_all.2 fun i => level_representative_mul c (y i)).mono fun n h => ⟨exists_finite_level_representatives c n, e ▸ funext h⟩, fun h => ?_⟩
  obtain ⟨c, h⟩ := h.choice
  refine ⟨(c : Germ root_coroot_span base_field), funext fun i => finite_level_representatives_congr.2 ?_⟩
  filter_upwards [h, level_representative_mul (c : Germ root_coroot_span base_field) (y i), germ_representative_eventually_eq c] with n a b d
  exact (congrFun a i).trans (b.trans (congrArg (· * _) d)).symm
theorem homogeneous_fraction_mem_local_relation {κ : Type} [Field κ] {A B : GeneratedDegreeBound κ 2} {d : ℕ} (a : A.IsHomogeneous d) (b : B.IsHomogeneous d) : exists_fraction_of_adjoin_eq A B ∈ local_pair_relation κ := by
  have x0 : algebraMap (GeneratedDegreeBound κ 2) (DifferentialGeneratingSystem κ) (X 0) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero 0)
  have k : ∀ A : GeneratedDegreeBound κ 2, A.IsHomogeneous d → ∃ y ∈ local_pair_relation κ, algebraMap _ (DifferentialGeneratingSystem κ) A = algebraMap (GeneratedDegreeBound κ 2) _ (X 0) ^ d * y :=
    fun A h => ⟨aeval (fun i => exists_fraction_of_adjoin_eq (X i) (X 0)) A, Algebra.adjoin_le (S := (local_pair_relation κ).toSubalgebra) (Set.range_subset_iff.2
      fun i => IntermediateField.subset_adjoin _ _ ⟨(i, 0), rfl⟩) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨A, rfl⟩),
      (DFunLike.congr_fun (aeval_unique (IsScalarTower.toAlgHom κ _ (DifferentialGeneratingSystem κ))) A).trans ((congrArg (aeval · A)
        (funext fun i => (mul_div_cancel₀ _ x0).symm)).trans (E291425.aeval_smul_of_homogeneous_3 h _ _))⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := k A a
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := k B b
  rw [exists_fraction_of_adjoin_eq, y2, determinant_product_equations_of_fintype, mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  exact div_mem mixed_anticommutator_eq_scaled_delta map_zeta_ratio_inv_action
theorem exists_aeval_compatible_specialization {κ W : Type} [Field κ] [Field W] (Θ : GeneratedDegreeBound κ 2 →+* W) (h : ∀ A d, A.IsHomogeneous d → Θ A = 0 → A = 0) :
    ∃ θ : DifferentialGeneratingSystem κ →+* RatFunc W, ∀ A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ (exists_fraction_of_adjoin_eq A B) = RatFunc.C (Θ A / Θ B) := by
  obtain ⟨g, g1, g2⟩ : ∃ g : GeneratedDegreeBound κ 2 →+* RatFunc W, Function.Injective g ∧ ∀ A d, A.IsHomogeneous d →
      g A = RatFunc.C (Θ A) * RatFunc.X ^ d := by
    refine ⟨(algebraMap _ _).comp ((Polynomial.mapRingHom Θ).comp E291425.polynomial_expansion_hom.toRingHom), (IsFractionRing.injective _ _).comp
      ((injective_iff_map_eq_zero _).2 fun A z => ?_), fun A d a => by simp [E291425.homogeneous_expansion_eq a]⟩
    rw [← sum_homogeneousComponent A]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous _ _) (by
      simpa [E291425.coeff_eq_homogeneous_component] using congrArg (·.coeff d) z)
  refine ⟨IsFractionRing.lift g1, fun A B d a b => ?_⟩
  rw [exists_fraction_of_adjoin_eq, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, g2 A d a, g2 B d b,
    mul_div_mul_right _ _ (pow_ne_zero _ RatFunc.X_ne_zero), map_div₀]
theorem power_series_lift_C {κ : Type} [Field κ] (c : κ) : algebraMap κ (DifferentialGeneratingSystem κ) c = exists_fraction_of_adjoin_eq (C c) 1 := by rw [exists_fraction_of_adjoin_eq, map_one, div_one]; rfl

end AlgebraicCoordinates_1.admissible_local_sections.U
