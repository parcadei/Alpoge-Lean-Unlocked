module
public import P.ExistsChartForParameterFiber_M33429
public import P.DerivationMvPolynomialAeval_M61376
import P.AevalSmulOfHomogeneous_M19194
import P.MapInvOfMem_M70993

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace PointedFieldExtension
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} (Z : PointedFieldExtension k r)

private theorem derivation_tangent (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    w_arith.AmpleCotangent_1.Tangent_1 ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.coordinate_ne_zero_3, fun i => ⟨hρ i, ?_⟩⟩
  rw [← derivation_mv_polynomial_aeval, hρ i, map_zero]

private theorem radial_tangent_of_homogeneous {deg : ι → ℕ} (exists_weighted_homogeneous_monic_relation : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) : w_arith.AmpleCotangent_1.Tangent_1 ρ Z.ξ Z.ξ := by
  refine ⟨Z.coordinate_ne_zero_3, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (exists_weighted_homogeneous_monic_relation i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

private theorem derivation_constraint_of_etale (δ : Derivation ℚ Z.K Z.K) (h : ∀ l, δ (Z.ξ l) = 0) : δ = 0 :=
  derivation_eq_zero_on_generators Z.ξ Z.adjoin δ h

private theorem derivation_pairing_eq_sum {deg : ι → ℕ} (exists_weighted_homogeneous_monic_relation : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : HomogeneousMatrixFamily ρ) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (a : Fin ω.g) {b : Fin (r + 1)}
    (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.gram_form_eq_quadratic_of_sum ω a δ = ∑ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.derivation_tangent hρ δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.exists_index_of_distinct_coordinates Z.K Z.ξ Z.ξ (Z.radial_tangent_of_homogeneous exists_weighted_homogeneous_monic_relation hρ)).mpr ⟨1, by simp⟩ a b
  have h_loc_5629 : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun l _ => h_loc_5629 l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end PointedFieldExtension

theorem number_field_extension_condition_holds_14 : homogeneous_form_span_and_bracket := by
  intro k _ _ r ι ρ deg exists_weighted_homogeneous_monic_relation ω Z hρ
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb
    have hmem : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M ∈ Z.exists_chart_for_parameter_fiber b := by
      intro l
      have h : aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M =
          aeval (fun l => Z.ξ l / Z.ξ b) (ω.c a b l) := by
        rw [div_eq_iff (pow_ne_zero _ hb), mul_comm,
          ← (ω.homogeneous a b l).aeval_smul_of_homogeneous]
        rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
      rw [h, PointedFieldExtension.exists_chart_for_parameter_fiber, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    have hu : ∀ l, Z.ξ l / Z.ξ b ∈ Z.exists_chart_for_parameter_fiber b := fun l => Algebra.subset_adjoin ⟨l, rfl⟩
    have h : (fun i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) =
        ∑ l, (⟨_, hmem l⟩ : Z.exists_chart_for_parameter_fiber b) • Z.prime_factors_at_chart (Z.ξ l / Z.ξ b) := by
      funext i
      rw [Z.derivation_pairing_eq_sum exists_weighted_homogeneous_monic_relation ω hρ a hb]
      simp [PointedFieldExtension.prime_factors_at_chart, Finset.sum_apply, Subalgebra.smul_def]
    rw [h]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hu l, rfl⟩)
  · by_contra eva_108
    obtain ⟨f, eq_zero_of_rat_mul_integral, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr eva_108)
    set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
    have hf : ∀ w, f w = ∑ i, v i * w i := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
    have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
      intro u
      simp
    have complex_function_pairing : ∀ a, Z.gram_form_eq_quadratic_of_sum ω a (∑ i, v i • Z.D i) = 0 := by
      intro a
      have h : Z.gram_form_eq_quadratic_of_sum ω a (∑ i, v i • Z.D i) = f (fun i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) := by
        rw [hf]
        simp only [PointedFieldExtension.gram_form_eq_quadratic_of_sum, hδ, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h]
      exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
    have hT := Z.derivation_tangent hρ (∑ i, v i • Z.D i)
    have szp_100 : ∀ a b, ∑ l, aeval Z.ξ (ω.c a b l) * (∑ i, v i • Z.D i) (Z.ξ l) = 0 := by
      intro a b
      have hg := ω.glue Z.K Z.ξ _ hT a b Z.o
      rw [Z.one, one_pow, one_mul] at hg
      rw [hg]
      exact mul_eq_zero_of_right _ (complex_function_pairing a)
    obtain ⟨t, ht⟩ := (ω.exists_index_of_distinct_coordinates Z.K Z.ξ _ hT).mp szp_100
    have exc_101 : t = 0 := by
      have h := congrFun ht Z.o
      simp only [Z.one, Derivation.map_one_eq_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h
      exact h.symm
    have prime_bound_le : ∑ i, v i • Z.D i = 0 :=
      Z.derivation_constraint_of_etale _ fun l => by simpa [exc_101] using congrFun ht l
    have height_cons_one_le_sum : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v prime_bound_le
    exact eq_zero_of_rat_mul_integral (LinearMap.ext fun w => by simp [hf, height_cons_one_le_sum])
  · intro nonvanishing_on_closed_ball_of_frequently a δ δ'
    have hc := nonvanishing_on_closed_ball_of_frequently Z.K Z.ξ (fun l => δ (Z.ξ l)) (fun l => δ' (Z.ξ l)) (Z.derivation_tangent hρ δ)
      (Z.derivation_tangent hρ δ') a Z.o Z.one (by simp [Z.one]) (by simp [Z.one])
    rw [Finset.sum_comm] at hc
    have h_loc_19942 : ∀ l, δ' (Z.ξ l) * ∑ j, δ (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) -
        δ (Z.ξ l) * ∑ j, δ' (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) =
        ∑ j, aeval Z.ξ (pderiv j (ω.c a Z.o l)) *
          (δ (Z.ξ j) * δ' (Z.ξ l) - δ (Z.ξ l) * δ' (Z.ξ j)) := by
      intro l
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← sub_eq_zero, ← hc]
    simp only [PointedFieldExtension.gram_form_eq_quadratic_of_sum, map_sum, Derivation.leibniz, smul_eq_mul, derivation_mv_polynomial_aeval,
      Derivation.commutator_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by linear_combination h_loc_19942 l

end Corollaries_1.GeneratedCotangent_1
