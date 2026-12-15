module
public import P.ChartDenPowMemSpanMinors_M19866

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

namespace CompatibleCoordinateModel

variable (π : CompatibleCoordinateModel F B)

private def chart_coordinate_linear_map_1 :
    local_sq_error_cutoff_estimate B F.coord F.order →ₗ[B] (Fin g → F.rank_condition_eq) × Fin g × F.CommonFormallyEtaleHypersurfaceChart → B where
  toFun s l := π.form l.2.2
    ⟨_, π.polynomial_eq_1.mem_error_cutoff_succ F.selected_coordinate_ne_zero_of_minor_ne_zero l.1 l.2.1 F.origin s.2⟩
  map_add' s t := by
    ext l
    rw [Pi.add_apply, ← map_add]
    congr 1
    ext
    simp [add_div, mul_add]
  map_smul' b s := by
    ext l
    rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    ext
    simp [smul_div_assoc]

private theorem project_origin_coordinate_pow_eq_zero :
    π.chart_coordinate_linear_map_1 ⟨F.coord F.origin ^ F.order, coordinate_pow_mem _ _ _⟩ = 0 := by
  ext l
  refine (congrArg (π.form l.2.2) (Subtype.ext ?_)).trans (map_zero _)
  simp [div_self (pow_ne_zero F.order (F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin))]

private theorem det_projected_evaluations_eq_zero (s : Fin (F.rank + 1) → local_sq_error_cutoff_estimate B F.coord F.order)
    (γ : Fin (F.rank + 1) → (Fin g → F.rank_condition_eq) × Fin g × F.CommonFormallyEtaleHypersurfaceChart) :
    (Matrix.of fun i j => π.chart_coordinate_linear_map_1 (s j) (γ i)).det = 0 := by
  have : IsDomain B := π.injective.isDomain (algebraMap B K)
  let one : local_sq_error_cutoff_estimate B F.coord F.order := ⟨F.coord F.origin ^ F.order, coordinate_pow_mem _ _ _⟩
  have h_linIndep_45 : ¬LinearIndependent B fun k => Option.elim k one s := fun h => by
    have := h.cardinal_le_rank.trans π.rank_le
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp h_linIndep_45
  have hsum : ∑ j, c (some j) • π.chart_coordinate_linear_map_1 (s j) = 0 := by
    have bounded_field_representation_one : π.chart_coordinate_linear_map_1 one = 0 := π.project_origin_coordinate_pow_eq_zero
    have h1 : π.chart_coordinate_linear_map_1 (c none • Option.elim none one s) = 0 := by
      rw [map_smul]
      exact (congrArg _ bounded_field_representation_one).trans (smul_zero _)
    have := congrArg π.chart_coordinate_linear_map_1 hc
    rw [Fintype.sum_option, map_add, h1, zero_add, map_sum] at this
    simpa only [map_smul, Option.elim, map_zero] using this
  have eva_108 : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have h_loc_23187 : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply π.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, h_loc_23187, one, Algebra.smul_def, F.selected_coordinate_ne_zero_of_minor_ne_zero] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (h_loc_23187 j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, eva_108, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hsum (γ i)

end CompatibleCoordinateModel

private theorem span_one_tmul_eq_top {M : Type} [AddCommGroup M] [Module B M] :
    Submodule.span T (Set.range fun s : M => (1 : T) ⊗ₜ[B] s) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x with
  | tmul a s =>
    rw [show a ⊗ₜ[B] s = a • ((1 : T) ⊗ₜ[B] s) by rw [smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

private theorem mem_ratios_iff_mem_range {π : CompatibleCoordinateModel F B} {𝒟 : approximate_root_translation_type F B T} (hlo_168 : filtration_condition F B T)
    (h_loc_15005 : π.LargeParameterHypotheses 𝒟) (z : T ⊗[B] witt_transform_of_linear_independent B F.coord) :
    z ∈ 𝒟.exists_polynomial_of_independent_ratios F.order ↔ z ∈ LinearMap.range (base_change_coordinate_map F B T F.order) := by
  obtain ⟨-, -, -, h_loc_84, h_loc_23654, -⟩ := h_loc_15005
  rw [← (hlo_168.2.2.2.2 F.order le_rfl).2 z]
  change (∀ c, 𝒟.pole c ^ F.order * z ∈ 𝒟.exists_chart_for_parameter_fiber c) ↔ _
  simp only [h_loc_84, h_loc_23654]

theorem polynomial_evaluation_condition_20 : polynomial_vanishing_condition_15 := by
  intro complex_function_pairing R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ hlo_168 h_loc_15005 h_mem_44 z γ
  have hmem : ∀ t, base_change_coordinate_map F B T F.order t ∈ 𝒟.exists_polynomial_of_independent_ratios F.order := fun t =>
    (mem_ratios_iff_mem_range hlo_168 h_loc_15005 _).2 ⟨t, rfl⟩
  let v : T ⊗[B] local_sq_error_cutoff_estimate B F.coord F.order →ₗ[T] Fin (F.rank + 1) → T :=
    LinearMap.pi fun i => μ.form (γ i) ∘ₗ 𝒟.translation_linear_map ∘ₗ
      (base_change_coordinate_map F B T F.order).codRestrict _ hmem
  let Φ := (Matrix.detRowAlternating (n := Fin (F.rank + 1)) (R := T)).compLinearMap v
  have hΦ : Φ.toMultilinearMap = 0 := by
    refine MultilinearMap.ext_of_span_eq_top (g := fun _ s => (1 : T) ⊗ₜ[B] s)
      (fun _ => span_one_tmul_eq_top) fun s => ?_
    have wed_100 : ∀ j i, v ((1 : T) ⊗ₜ[B] s j) i =
        algebraMap B T (π.chart_coordinate_linear_map_1 (s j) (γ i)) := fun j i =>
      complex_function_pairing R K g F B T π 𝒟 μ h_loc_15005 h_mem_44 (s j) _ (LinearMap.baseChange_tmul _ _ _)
        (γ i).1 (γ i).2.1 (γ i).2.2
    change (Matrix.of fun j i => v ((1 : T) ⊗ₜ[B] s j) i).det = 0
    simp_rw [wed_100]
    rw [← Matrix.det_transpose]
    refine ((RingHom.map_det (algebraMap B T) _).symm.trans ?_).trans (map_zero (algebraMap B T))
    exact congrArg _ (π.det_projected_evaluations_eq_zero s γ)
  choose t ht using fun j => (mem_ratios_iff_mem_range hlo_168 h_loc_15005 _).1 (z j).2
  have hz : ∀ j, (base_change_coordinate_map F B T F.order).codRestrict _ hmem (t j) = z j := fun j =>
    Subtype.ext (ht j)
  rw [← Matrix.det_transpose]
  refine Eq.trans ?_ (congrArg (fun φ => φ t) hΦ)
  change _ = (Matrix.of fun j i => v (t j) i).det
  congr 1
  ext j i
  simp [v, hz]

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
