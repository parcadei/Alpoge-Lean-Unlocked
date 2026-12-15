module
public import P.LocalDivisorSpaces_M06901

public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem field_operator_mem_generated (P : GeneratingPointData B ν g y) (hy : ∀ a, y a ≠ 0) (E : Fin g → ν)
    (i : Fin g) {f : K} (hf : f ∈ witt_transform_of_linear_independent B y) : P.field E i f ∈ witt_transform_of_linear_independent B y := by
  unfold witt_transform_of_linear_independent at *
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hx
    exact chart_coordinate_le_transform B y c (P.field_mem_chart hy E i (div_coordinate_mem_chart_1 y a c))
  | algebraMap r => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hz) (mul_mem hz' hx)

private def generating_point_coordinate_derivation (P : GeneratingPointData B ν g y) : Derivation B (witt_transform_of_linear_independent B y) (Fin g → K) where
  toFun t j := P.deriv j t
  map_add' a b := by ext j; simp
  map_smul' r a := by ext j; simp
  map_one_eq_zero' := by ext j; simp
  leibniz' a b := by ext j; simp [Subalgebra.smul_def]

private theorem differential_coordinates_eq_deriv (P : GeneratingPointData B ν g y) (t : witt_transform_of_linear_independent B y) :
    generating_point_coordinate_derivation P t = fun j => P.deriv j t :=
  rfl

private abbrev derivation_coordinate_map (P : GeneratingPointData B ν g y) : Ω[witt_transform_of_linear_independent B y⁄B] →ₗ[witt_transform_of_linear_independent B y] Fin g → K :=
  (generating_point_coordinate_derivation P).liftKaehlerDifferential

private theorem kaehler_coordinates_apply (P : GeneratingPointData B ν g y) (t : witt_transform_of_linear_independent B y) :
    derivation_coordinate_map P (KaehlerDifferential.D B (witt_transform_of_linear_independent B y) t) = fun j => P.deriv j t :=
  (generating_point_coordinate_derivation P).liftKaehlerDifferential_comp_D t

private theorem generating_point_map_injective (P : GeneratingPointData B ν g y) (hP : generating_point_condition_1 P) :
    Function.Injective (derivation_coordinate_map P) := by
  refine (injective_iff_map_eq_zero _).mpr fun ω hω => ?_
  have hmem : ω ∈ Submodule.span (witt_transform_of_linear_independent B y) (Set.range (KaehlerDifferential.D B (witt_transform_of_linear_independent B y))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  obtain ⟨n, u, v, rfl⟩ := Submodule.mem_span_set'.mp hmem
  choose w hw using fun i => (v i).2
  simp only [← hw] at hω ⊢
  refine hP n u w fun j => ?_
  have h := congrFun hω j
  simpa [map_sum, kaehler_coordinates_apply, differential_coordinates_eq_deriv, Subalgebra.smul_def] using h


private theorem exists_local_coordinate_pairs (P : GeneratingPointData B ν g y) {c : ι} {x : Fin g → K}
    (hx : x ∈ Submodule.span (exists_chart_for_parameter_fiber B y c) (Set.range fun a j => P.deriv j (y a / y c))) :
    ∃ (m : ℕ) (u v : Fin m → witt_transform_of_linear_independent B y),
      (∀ i, (u i : K) ∈ exists_chart_for_parameter_fiber B y c ∧ (v i : K) ∈ exists_chart_for_parameter_fiber B y c) ∧
        derivation_coordinate_map P (∑ i, u i • KaehlerDifferential.D B (witt_transform_of_linear_independent B y) (v i)) = x := by
  obtain ⟨n, f, w, hw⟩ := Submodule.mem_span_set'.mp hx
  choose a ha using fun i => (w i).2
  refine ⟨n, fun i => ⟨f i, chart_coordinate_le_transform B y c (f i).2⟩,
    fun i => ⟨y (a i) / y c, div_mem_coordinate_field B y (a i) c⟩,
    fun i => ⟨(f i).2, div_coordinate_mem_chart_1 y (a i) c⟩, ?_⟩
  rw [← hw]
  ext j
  simp [map_sum, differential_coordinates_eq_deriv, Subalgebra.smul_def, ← ha]

private theorem sum_field_mul_index (P : GeneratingPointData B ν g y) (E : Fin g → ν) (f : K)
    (j : Fin g) :
    ∑ i, P.field E i f * P.index_eq (E i) j = algebraMap B K (P.minor E) * P.deriv j f := by
  have h := congrFun (P.matrix_relation_of_mem_span E fun j => P.deriv j f) j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [GeneratingPointData.field]

private theorem minor_update_eq_delta (P : GeneratingPointData B ν g y) (E : Fin g → ν) (k i : Fin g) :
    algebraMap B K (P.minor (Function.update E k (E i))) =
      if i = k then algebraMap B K (P.minor E) else 0 := by
  split_ifs with h
  · rw [h, Function.update_eq_self]
  · rw [P.matrix_strict_bound]
    refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
    ext l
    simp [Function.update_of_ne h, Function.update_self]

private theorem cofactor_sum_eq_mul_minor (P : GeneratingPointData B ν g y) (E : Fin g → ν) (k : Fin g)
    (c : Fin g → K) :
    ∑ j, P.polynomial_list_entry E k j * ∑ i, c i * P.index_eq (E i) j = c k * algebraMap B K (P.minor E) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (c _), ← Finset.mul_sum, P.minor_update_expansion,
    minor_update_eq_delta]
  simp

private theorem coordinate_factor_mul_inv {u : B} (hu : IsUnit u) (i : Fin g) :
    coordinate_factor_2 u i * coordinate_factor_2 (↑hu.unit⁻¹ : B) i = 1 := by
  unfold coordinate_factor_2
  split_ifs <;> simp

theorem matrix_linear_independence_condition_1 : coefficient_degree_condition_1 := by
  intro B K ι ν _ _ _ _ g y P E hy hu hP
  have hinj := generating_point_map_injective P hP
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  have hrange : ∀ e, ∃ ω, derivation_coordinate_map P ω = P.index_eq e := fun e =>
    have ⟨_, _, _, _, h⟩ := exists_local_coordinate_pairs P (P.index_mem_span_ratio_derivatives hy c₀ e)
    ⟨_, h⟩
  choose ω hω using hrange
  set A := algebraMap B K
  set small_range_measure_transfer : B := ↑hu.unit⁻¹
  let s : Fin g → B := fun i => coordinate_factor_2 (P.minor E) i * small_range_measure_transfer
  let h_loc_494 : Fin g → B := fun i => coordinate_factor_2 small_range_measure_transfer i
  let e : Fin g → Ω[witt_transform_of_linear_independent B y⁄B] := fun i => s i • ω (E i)
  have h_loc_7179 : ∀ i, derivation_coordinate_map P (e i) = s i • P.index_eq (E i) := fun i => by
    simp [e, hω]
  have hlo_119 : ∀ i, h_loc_494 i * s i = small_range_measure_transfer := fun i => by
    linear_combination small_range_measure_transfer * coordinate_factor_mul_inv hu i
  have finite_family_of_valuation_bound : ∀ i, s i * (P.minor E * h_loc_494 i) = 1 := fun i => by
    linear_combination coordinate_factor_2 (P.minor E) i * h_loc_494 i * hu.val_inv_mul +
      coordinate_factor_mul_inv hu i
  let coeff : witt_transform_of_linear_independent B y → Fin g → witt_transform_of_linear_independent B y := fun v i =>
    ⟨h_loc_494 i • P.field E i v, Subalgebra.smul_mem _ (field_operator_mem_generated P hy E i v.2) _⟩
  have hcoeff : ∀ v i, (coeff v i : K) = A (h_loc_494 i) * P.field E i v := fun v i =>
    Algebra.smul_def _ _
  have hD : ∀ v, KaehlerDifferential.D B (witt_transform_of_linear_independent B y) v = ∑ i, coeff v i • e i := by
    intro v
    apply hinj
    rw [kaehler_coordinates_apply]
    ext j
    simp only [map_sum, LinearMap.map_smul, h_loc_7179, Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def]
    calc P.deriv j v = ∑ i, A small_range_measure_transfer * (P.field E i v * P.index_eq (E i) j) := by
          rw [← Finset.mul_sum, sum_field_mul_index, ← mul_assoc, ← map_mul, hu.val_inv_mul,
            map_one, one_mul]
      _ = _ := Finset.sum_congr rfl fun i _ => by
          change _ = (coeff v i : K) * _
          rw [hcoeff, ← hlo_119 i, map_mul]
          ring
  have hli : LinearIndependent (witt_transform_of_linear_independent B y) e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h := congrArg (fun ω => ∑ j, P.polynomial_list_entry E k j * derivation_coordinate_map P ω j) hc
    simp only [map_sum, LinearMap.map_smul, h_loc_7179, Finset.sum_apply, Pi.smul_apply, map_zero,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    simp only [Algebra.smul_def] at h
    have hk := cofactor_sum_eq_mul_minor P E k fun i => algebraMap (witt_transform_of_linear_independent B y) K (c i) * A (s i)
    have h2 : algebraMap (witt_transform_of_linear_independent B y) K (c k) * A (s k) * A (P.minor E) = 0 := by
      rw [← hk]
      simpa only [mul_assoc] using h
    have h' := congrArg (· * A (h_loc_494 k)) h2
    simp only [zero_mul] at h'
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, finite_family_of_valuation_bound, map_one, mul_one] at h'
    exact Subtype.ext h'
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span (witt_transform_of_linear_independent B y) (Set.range e) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [hD v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Module.Basis.mk hli commuting_matrix_polynomial_relation, fun v i => ?_, fun c a => ?_⟩
  · have h : KaehlerDifferential.D B (witt_transform_of_linear_independent B y) v =
        ∑ i, coeff v i • Module.Basis.mk hli commuting_matrix_polynomial_relation i := by
      simp only [Module.Basis.mk_apply, hD v]
    rw [h, Module.Basis.repr_sum_self, hcoeff, ← mul_assoc, ← map_mul, coordinate_factor_mul_inv,
      map_one, one_mul]
  · obtain ⟨m, u, v, hmem, com_102⟩ :=
      exists_local_coordinate_pairs P (Submodule.smul_of_tower_mem _ (s a) (P.index_mem_span_ratio_derivatives hy c (E a)))
    refine ⟨m, u, v, hmem, ?_⟩
    rw [Module.Basis.mk_apply]
    exact hinj (by rw [h_loc_7179, com_102])

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
