import P.ModelLiftingPrinciples_M83199
import P.AevalSmulOfIsHomogeneous_M80705
import P.ExistsChartForParameterFiber_M84631
import P.PolynomialFirstOrderRemainder_M49913

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
open AffineRatioCover PolynomialReindex absolute_value_condition_12



private theorem exists_homogeneous_relation {L : Type} [Field L] {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ)
    (eval2_smul_of_is_homogeneous : IsSmoothForm_1 G) (k : Fin 3) (x : Fin 3 → L) (hk : x k = 1) (hx : eval x G = 0) :
    ∃ j ≠ k, eval x (pderiv j G) ≠ 0 := by
  by_contra eva_108
  push Not at eva_108
  have h := congrArg (eval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, hx, smul_zero] at h
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [eva_108 j hj, mul_zero]) (by simp), hk, one_mul] at h
  have h0 := eval2_smul_of_is_homogeneous L (RingHom.id L) x hx fun i => by
    by_cases hi : i = k
    · subst hi; exact h
    · exact eva_108 i hi
  have := congrFun h0 k
  simp [hk] at this

private theorem mem_of_integral_fraction {L K : Type} [Field L] [Field K] [Algebra L K] (R : Subalgebra L K)
    [IsIntegrallyClosed R] {x : K} (a b : R) (hx : x = a / b) (hint : IsIntegral R x) : x ∈ R := by
  have hinj : Function.Injective (Algebra.ofId R K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing R) hinj
  have hφ : ∀ r : R, φ (algebraMap R (FractionRing R) r) = r := fun r => by simp [φ]
  have hy : φ (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) = x := by
    rw [map_div₀, hφ, hφ, hx]
  rw [← hy] at hint
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing R)).1 inferInstance
    ((isIntegral_algHom_iff φ φ.toRingHom.injective).1 hint)
  rw [← hy, ← hr, hφ]; exact r.2

private theorem integrally_closed_of_intersection {L K : Type} [Field L] [Field K] [Algebra L K] (A R₁ R₂ : Subalgebra L K)
    (h₁ : A ≤ R₁) (h₂ : A ≤ R₂) (h : R₁ ⊓ R₂ ≤ A) [IsIntegrallyClosed R₁] [IsIntegrallyClosed R₂] :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hinj : Function.Injective (Algebra.ofId A K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing A) hinj
  have hφ : ∀ r : A, φ (algebraMap A (FractionRing A) r) = r := fun r => by simp [φ]
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hb : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have h_le_7069 : ((b : A) : K) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  have hx' : φ x = (a : K) / ((b : A) : K) := by
    rw [eq_div_iff h_le_7069]
    have := congrArg φ hab
    rwa [map_mul, hφ, hφ] at this
  have hint : IsIntegral A (φ x) := (isIntegral_algHom_iff φ φ.toRingHom.injective).2 hx
  have hmem : ∀ (R : Subalgebra L K) [IsIntegrallyClosed R], A ≤ R → φ x ∈ R := fun R _ hR => by
    let : Algebra A R := (Subalgebra.inclusion hR).toAlgebra
    have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact mem_of_integral_fraction R (Subalgebra.inclusion hR a) (Subalgebra.inclusion hR b) hx' hint.tower_top
  have hA : φ x ∈ A := h ⟨hmem R₁ h₁, hmem R₂ h₂⟩
  refine ⟨⟨φ x, hA⟩, φ.toRingHom.injective ?_⟩
  change φ _ = φ x
  rw [hφ]

private theorem linear_independent_of_distinct_laurent_orders {R : Type} [Field R] (N : ℕ) (f : ℕ → R⸨X⸩)
    (hf : ∀ j, Genus_1.laurent_series_condition (N + j) (f j)) :
    @LinearIndependent ℕ R R⸨X⸩ f _ _ Algebra.toModule := by
  classical
  let : Module R R⸨X⸩ := Algebra.toModule
  have key : ∀ (r : R) (y : R⸨X⸩) (n : ℤ), (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := fun r y n => by
    have hC : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [hC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra eva_108
  set t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i, by simp [t, hi, eva_108]⟩
  have hm : t.max' ht ∈ t := t.max'_mem ht
  simp only [Algebra.smul_def] at hg
  have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-((N + t.max' ht : ℕ) : ℤ))) hg
  simp only [HahnSeries.coeff_sum, key, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single (t.max' ht), (hf _).1, mul_one] at hc
  · exact (Finset.mem_filter.1 hm).2 hc
  · intro j hj hjm
    by_cases h_ne_zero_181 : g j = 0
    · simp [h_ne_zero_181]
    · have h_loc_6798 : j ∈ t := Finset.mem_filter.2 ⟨hj, h_ne_zero_181⟩
      have hlt : j < t.max' ht := lt_of_le_of_ne (t.le_max' j h_loc_6798) hjm
      rw [(hf j).2 _ (by push_cast; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_filter.1 hm).1 h


theorem discriminant_theorem : discriminant_condition := by
  intro cells block_diagonal_adjoint h_arg_9661 pm δ L _ G X hpos
  obtain ⟨hG, eval2_smul_of_is_homogeneous, h_monic_17, h_loc_24386, hX1, ρ, h_loc_19016⟩ := id hpos
  have hmem : ∀ y, y ∈ exists_lift_of_reduction X ↔ plane_parametrization_condition X y := ((block_diagonal_adjoint δ L G hG).2 _ X ρ h_loc_19016).1
  have hc : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → L) i := fun i => (h_loc_19016.2.1 i).1
  have hreg : ∀ y, y ∈ exists_lift_of_reduction X ↔
      (∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H := fun y => by
    rw [hmem, exists_homogeneous_representatives X y (by simpa using hc 0) (by simpa using hc 1) (by simpa using hc 2)]
  have h_ne_zero_66 : X 0 ≠ 0 := by
    rw [h_loc_24386]; exact HahnSeries.single_ne_zero one_ne_zero
  have hψ : ∀ k, X k ≠ 0 → aeval (fun i => X i * (X k)⁻¹) G = 0 := fun k hk => by
    have := aeval_smul_of_is_homogeneous hG (X k)⁻¹ X
    simp only [mul_comm _ (X k)⁻¹] at this ⊢
    rw [this, h_loc_19016.1, mul_zero]
  have hnorm : ∀ k, X k ≠ 0 → IsAlgClosed L →
      IsIntegrallyClosed (Algebra.adjoin L (Set.range fun i => X i * (X k)⁻¹)) := fun k hk _ =>
    projective_chart_smoothness _ k G (mul_inv_cancel₀ hk) (hψ k hk)
      (exists_homogeneous_relation hG eval2_smul_of_is_homogeneous k)
  have standard_coordinate_data : ∀ y, X 2 = 0 →
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H :=
    fun y h => ⟨1, 0, isHomogeneous_zero _ _ _, by simp [h]⟩
  by_cases h2 : X 2 = 0
  · have heq : exists_lift_of_reduction X = Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := by
      ext y; rw [hreg, mem_ratio_algebra_iff_homogeneous X 0 h_ne_zero_66]; exact ⟨fun h => h.1, fun h => ⟨h, standard_coordinate_data y h2⟩⟩
    refine ⟨fun hL => heq ▸ hnorm 0 h_ne_zero_66 hL, (X 0)⁻¹, inv_ne_zero h_ne_zero_66, fun i => ?_⟩
    rw [heq, mem_ratio_algebra_iff_homogeneous X 0 h_ne_zero_66]
    exact ⟨1, MvPolynomial.X i, isHomogeneous_X _ _, by field_simp [h_ne_zero_66]; simp⟩
  · have hle₁ : exists_lift_of_reduction X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [mem_ratio_algebra_iff_homogeneous X 0 h_ne_zero_66]; exact hy.1
    have hle₂ : exists_lift_of_reduction X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [mem_ratio_algebra_iff_homogeneous X 2 h2]; exact hy.2
    have hinf : ∀ y, y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) →
        y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) → y ∈ exists_lift_of_reduction X := fun y h₁ h₂ => by
      rw [mem_ratio_algebra_iff_homogeneous X 0 h_ne_zero_66] at h₁; rw [mem_ratio_algebra_iff_homogeneous X 2 h2] at h₂; exact (hreg y).2 ⟨h₁, h₂⟩
    refine ⟨fun hL => ?_, ?_⟩
    · have := hnorm 0 h_ne_zero_66 hL
      have := hnorm 2 h2 hL
      exact integrally_closed_of_intersection _ _ _ hle₁ hle₂ fun y hy => hinf y hy.1 hy.2
    · obtain ⟨D, hD, h_arg_9603⟩ := pm δ L G X hpos
      have h_loc_222 : (fun i => (X i).map (RingHom.id L)) = X := by
        funext i; ext n; simp [HahnSeries.map_coeff]
      have h_loc_16903 : D.map (RingHom.id L) = D := by
        cases D; simp only [Genus_1.FixedPairDecomposition.map, Genus_1.FixedPairDecomposition.mk.injEq, true_and]; funext j; ext n; simp [HahnSeries.map_coeff]
      have h_loc_16034 : D.ring = exists_lift_of_reduction X := by
        have := h_arg_9603 L (RingHom.id L); rwa [h_loc_16903, h_loc_222] at this
      have hmonic := (cells.specializes_to_endomorphism_polynomial.core_identity_2 L (prime_matrix_condition_of_siegel_geometry δ) D hD).2.1
      have extended_function_family : ∀ j, D.f (2 * prime_matrix_condition_of_siegel_geometry δ + j) ∈ exists_lift_of_reduction X := fun j => by
        rw [← h_loc_16034]; exact Algebra.subset_adjoin ⟨_, rfl⟩
      obtain ⟨c, hc0, h_subset_83⟩ := homogeneous_curve_independence_bound δ G X hG h_monic_17 h_loc_19016.1 h_ne_zero_66 (by rw [hX1]) h2
        (fun j => D.f (2 * prime_matrix_condition_of_siegel_geometry δ + j))
        (linear_independent_of_distinct_laurent_orders (2 * prime_matrix_condition_of_siegel_geometry δ) _ fun j => hmonic _ (Nat.le_add_right _ _))
        (fun j => hle₁ (extended_function_family j)) (fun j => hle₂ (extended_function_family j))
      exact ⟨c, hc0, fun i => hinf _ (h_subset_83 i).1 (h_subset_83 i).2⟩


end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
